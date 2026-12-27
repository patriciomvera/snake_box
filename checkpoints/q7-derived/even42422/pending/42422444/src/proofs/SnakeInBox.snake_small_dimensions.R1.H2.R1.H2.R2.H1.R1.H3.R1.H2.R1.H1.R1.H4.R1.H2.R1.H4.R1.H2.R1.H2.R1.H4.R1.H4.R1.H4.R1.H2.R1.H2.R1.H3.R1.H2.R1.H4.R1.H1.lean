import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s44042 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1044946172144058442) (lf 1106053)) (node (lf 22542605918217) (lf 9150566945342316298294) (lf 22542605918217) (lf 22542605918217)) (node (lf 1450145) (lf 1157552661139882058) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 747687700647411732) (lf 1826911) (lf 1826911))) (node (node (lf 24191134990349) (lf 9371873814539030609944) (lf 24191134990349) (lf 24191134990349)) (node (lf 97318390243469) (lf 9371927887421373104206) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 8560027915313891016712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 130849803452436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697059465) (lf 9297942731852075089960) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879653521) (lf 1157554856002420748) (lf 11879653521) (lf 11879653521)) (node (lf 61028197523471) (lf 6125057699778824273932) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440148023) (lf 8781397866791225835556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 51129237069845) (lf 9150539918246993887276) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399583387) (lf 141297579884570) (lf 103916399583387) (lf 103916399583387)) (node (lf 1540282755513507910) (lf 6125057700878335901710) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3375377) (lf 882798990016790570) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289447) (lf 9371864826031473524794) (lf 128104984289447) (lf 128104984289447)) (node (lf 116561655931012) (lf 17247944820) (lf 116561655931012) (lf 116561655931012)) (node (lf 17114587351) (lf 1044926379994693652) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835717) (lf 8043618171436002656284) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189316623) (lf 9298276025712291807322) (lf 26941189316623) (lf 26941189316623)) (node (lf 113263389532298) (lf 909801896485994504) (lf 113263389532298) (lf 113263389532298)) (node (lf 1957999) (lf 8560036932408750424090) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 9371864816135868874792) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337380) (lf 1157552657113350158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405532684431) (lf 7453250294686092181516) (lf 131405532684431) (lf 131405532684431)) (node (lf 140754200232120) (lf 8781532974780047196196) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 86441664369572614550798350) (lf 8855274920576303972398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107741) (lf 91262820859937) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 7231889366900686536718) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 909820591136653354) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432581) (lf 9297933711458680799248) (lf 84122371432581) (lf 84122371432581)) (node (lf 31888924573739) (lf 8855355999663247949896) (lf 31888924573739) (lf 31888924573739)) (node (lf 117661167575174) (lf 8781289765007005958152) (lf 117661167575174) (lf 117661167575174)) (node (lf 2105567) (lf 111055640870932) (lf 2105567) (lf 2105567))) (node (node (lf 96216999387275) (lf 6862963501421172195358) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 141296371138568) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 6124958620587021942796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788145326) (lf 909811792090644506) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10330573028833030774804) (lf 7600842279266732589100) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292327) (lf 141303216979988) (lf 12819292327) (lf 12819292327)) (node (lf 7583965257) (lf 8707773006888699510796) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792886373586534460) (lf 7305676356389798494246) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319065) (lf 9371927869829187059758) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 1157552658992398378) (lf 8523341883) (lf 8523341883)) (node (lf 6241869899) (lf 7453367389375915655182) (lf 6241869899) (lf 6241869899)) (node (lf 3375405) (lf 1062958370958917682) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597722763) (lf 9298239956233342550032) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 9298276015816687157320) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 6051225685288554807304) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500509225) (lf 1071965570347876372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574581174410) (lf 8043735266125826129950) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3288719401) (lf 76974471151628) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629901) (lf 909804095509004300) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057856689) (lf 8707773014585280905242) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107389979) (lf 9371765739143089799212) (lf 6107389979) (lf 6107389979)) (node (lf 12416622745) (lf 1157532866709061658) (lf 12416622745) (lf 12416622745)) (node (lf 1794261) (lf 1062927584632930318) (lf 1794261) (lf 1794261)) (node (lf 1153061708313116862) (lf 8560172046994641551398) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1368103) (lf 9298086853637220974644) (lf 1368103) (lf 1368103)) (node (lf 9371806279240076607646) (lf 7785037857) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 8781695092272004923406) (lf 6241820749) (lf 6241820749)) (node (lf 3457353) (lf 130849669234738) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 9463472261) (lf 3514795) (lf 1062977063327989864) (lf 9463472261)) (node (lf 26940786647049) (lf 9298276005921082507318) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 111058593857569) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 891802890870751252) (lf 6376087583) (lf 6376087583))) (node (node (lf 112709673787531) (lf 6641539521041959993372) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 9298276019115222040654) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 747672308289945608) (lf 1663051) (lf 1663051)) (node (lf 68177238007852) (lf 738675004639838234) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 7674638256168252850312) (lf 7600896320263237877800) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3691421747) (lf 141296773791758) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300559) (lf 8560027917512914272268) (lf 114912858300559) (lf 114912858300559)) (node (lf 65978684325942) (lf 7305676355290286866468) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 85837127663781805736230924) (lf 9150666019036560490540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 104466222637210) (lf 90168610930724) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777879) (lf 7305649321597894688782) (lf 1777879) (lf 1777879)) (node (lf 3490065) (lf 1062942977795964970) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 9298086856935755857978) (lf 97318121808009) (lf 97318121808009)) (node (lf 47284235075655) (lf 6272523563778688778248) (lf 47284235075655) (lf 47284235075655)) (node (lf 17114587295) (lf 91267384262676) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046280383705464964) (lf 8043699236229295472668) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61027123585067) (lf 9372063014101892137072) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388921925) (lf 74774575726600) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 747682208457998362) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429708441) (lf 9371873823335123632168) (lf 14429708441) (lf 14429708441)) (node (lf 12617973941) (lf 141296774594574) (lf 12617973941) (lf 12617973941)) (node (lf 8781587041621250719886) (lf 765688910386118668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389353531) (lf 8781541981979301953572) (lf 8389353531) (lf 8389353531))) (node (node (lf 14966579355) (lf 8855337970971087274030) (lf 14966579355) (lf 14966579355)) (node (lf 16980091067) (lf 1157532867514368038) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 8781415869095107444750) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 1071950177588068394) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187370117) (lf 9297969740255699828752) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816082665643) (lf 8855365006862502707272) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166964805) (lf 738665108095533064) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105565) (lf 7785037844) (lf 2105565) (lf 2105565))) (node (node (lf 96217938927759) (lf 6862999530218191224862) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 74770146402312) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 7305550241306580729868) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722695729) (lf 84670180376602) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14563877001) (lf 6715425585324827770924) (lf 14563877001) (lf 14563877001)) (node (lf 8120639543) (lf 1157515274522755098) (lf 8120639543) (lf 8120639543)) (node (lf 14027448521) (lf 8781695091172493295628) (lf 14027448521) (lf 14027448521)) (node (lf 140754468700348) (lf 8781415882289246978086) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 28590255439909) (lf 9372062977818008420398) (lf 28590255439909) (lf 28590255439909)) (node (lf 8523341871) (lf 141298653642794) (lf 8523341871) (lf 8523341871)) (node (lf 14832853195) (lf 882783600075374606) (lf 14832853195) (lf 14832853195)) (node (lf 3359023) (lf 1044946171204288562) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403045515) (lf 6862891440528599253016) (lf 10403045515) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 9298086866831360507980) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107668906183) (lf 7231817306008113594376) (lf 128107668906183) (lf 128107668906183)) (node (lf 65977744687144) (lf 1062960569982205972) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 9346855575561) (lf 9298140884738121613342) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 738678858970333196) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 76973598736396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9445818464106941382832) (lf 1062934182240288794) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073885339) (lf 8855274919476792344620) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 909815645750247450) (lf 16711622809) (lf 16711622809)) (node (lf 64327403610181) (lf 6051225688587089690638) (lf 64327403610181) (lf 64327403610181)) (node (lf 1056889) (lf 882796794349125670) (lf 1056889) (lf 1056889))) (node (node (lf 3624255527) (lf 9372080995515052818484) (lf 3624255527) (lf 3624255527)) (node (lf 1564861) (lf 1157536168062566468) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 738675003700232212) (lf 6241755165) (lf 6241755165)) (node (lf 3457357) (lf 8781560013969997512772) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 8043681238323460374586) (lf 57727112224777) (lf 57727112224777)) (node (lf 5637734469) (lf 1157555961688080488) (lf 5637734469) (lf 5637734469)) (node (lf 8523604047) (lf 1071946878649925652) (lf 8523604047) (lf 8523604047))) (node (node (lf 86321394720901) (lf 6641602571436743295004) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 9372026969911710318676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6040420427) (lf 765686706799460360) (lf 6040420427) (lf 6040420427)) (node (lf 139104396091565) (lf 8560027925209495666714) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 417819) (lf 9297996775047603634216) (lf 417819) (lf 417819)) (node (lf 1482805) (lf 1157518572252381198) (lf 1482805) (lf 1482805)) (node (lf 122609439695047) (lf 747674507313201164) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528306077785) (lf 891802890870865956) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 990895282853224602) (lf 7600869301964008489006) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548349) (lf 1157536165915082788) (lf 1548349) (lf 1548349)) (node (lf 1761479) (lf 6272640660667535507470) (lf 1761479) (lf 1761479)) (node (lf 3424531) (lf 7453367404769078444074) (lf 3424531) (lf 3424531)))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 9298140900131284402234) (lf 128104447385737) (lf 128104447385737)) (node (lf 5772001351) (lf 5682236760618164142088) (lf 5772001351) (lf 5772001351)) (node (lf 761945) (lf 909820588183601172) (lf 761945) (lf 761945))) (node (node (lf 1171471) (lf 9150566931048665137180) (lf 1171471) (lf 1171471)) (node (lf 61027123585039) (lf 88520082333708) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928551710789) (lf 8707745983091911983112) (lf 59928551710789) (lf 59928551710789)) (node (lf 69276682272814) (lf 7453250302382673575962) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 14429905055) (lf 9371927866530652176424) (lf 14429905055) (lf 14429905055)) (node (lf 1499191) (lf 108856349040660) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 1044912086343630860) (lf 1712209) (lf 1712209)) (node (lf 8322236474) (lf 8707773020082839044132) (lf 8322236474) (lf 8322236474))) (node (node (lf 8191210140627843104910) (lf 9371864819434403758126) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12684992669) (lf 1157554857747251238) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 891790796242960398) (lf 14564368585) (lf 14564368585)) (node (lf 3473695) (lf 909834881834975282) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261177481) (lf 8043618164838932889616) (lf 110512261177481) (lf 110512261177481)) (node (lf 95669055742090) (lf 9150539933640156676168) (lf 95669055742090) (lf 95669055742090)) (node (lf 57729259986953) (lf 882780298318872584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777825) (lf 1044942872669356052) (lf 1777825) (lf 1777825))) (node (node (lf 113810124955787) (lf 8043618172535514284062) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458745999) (lf 1157533965012746248) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629963) (lf 639588120685297676) (lf 130306960629963) (lf 130306960629963)) (node (lf 111225898279995991730552880) (lf 8707745992987516633114) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 7600869300864496861228) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 765700457674129434) (lf 3825541145) (lf 3825541145)) (node (lf 16174948557) (lf 738668406630416398) (lf 16174948557) (lf 16174948557)) (node (lf 8523800671) (lf 909818389160411174) (lf 8523800671) (lf 8523800671))) (node (node (lf 99517413531813) (lf 9371783757939645825076) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 108860308766770) (lf 12819325087) (lf 12819325087)) (node (lf 14967070875) (lf 8707754993589701623822) (lf 14967070875) (lf 14967070875)) (node (lf 3408193) (lf 111058593857586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624369291) (lf 8043492068447412797464) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 9298239989218691383372) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 8707556831907562078216) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355549880520) (lf 1062977062656868372) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 44531361882121) (lf 6641602578033813061672) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703057) (lf 76969169657868) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139655) (lf 6272586616372495335436) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528305913909) (lf 84670315135002) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120409073868939) (lf 7600977387255553949740) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228341811) (lf 1157552657918656538) (lf 4228341811) (lf 4228341811)) (node (lf 12544308438262711230484) (lf 7231817309306648477710) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2105593) (lf 8781559997477323096102) (lf 2105593) (lf 2105593))) (node (node (lf 819750800968704134) (lf 9297996782744185028662) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105535) (lf 141300398456900) (lf 2105535) (lf 2105535)) (node (lf 16980353243) (lf 882790193923571732) (lf 16980353243) (lf 16980353243)) (node (lf 3424597) (lf 1062957272118689860) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1122439) (lf 3539313) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 9371846811632964010042) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111478853765) (lf 141303082811500) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 91262820859924) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479126669) (lf 9150395794262824747036) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 9298276023513268551766) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410282221707) (lf 765686711228645384) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554573168812) (lf 6272640667264605274138) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 3557007381) (lf 7896107275837910876200) (lf 3557007381) (lf 3557007381)) (node (lf 64324987412501) (lf 882794047180668942) (lf 64324987412501) (lf 64324987412501)) (node (lf 122609439694991) (lf 8781397853597086302220) (lf 122609439694991) (lf 122609439694991)) (node (lf 113643749955257345633878072) (lf 1071946878650040356) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 52228882915343) (lf 9371765740242601426990) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074909) (lf 141298250973220) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 7453232281387094294542) (lf 8120901719) (lf 8120901719)) (node (lf 3473689) (lf 891806192492920874) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92918464454791) (lf 8043492064049366286352) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560118009301034123400) (lf 9372026955618059157562) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118211393151111) (lf 7305550239107557474312) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194915959185433296928) (lf 93466273333268) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25290780835855) (lf 9372080982320913285148) (lf 25290780835855) (lf 25290780835855)) (node (lf 131403519221931) (lf 141303082745889) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162573) (lf 8560199052099731406856) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773255855) (lf 765696606833295386) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117659959230598) (lf 9372062974519473537064) (lf 117659959230598) (lf 117659959230598)) (node (lf 65425170161715) (lf 141302814277652) (lf 65425170161715) (lf 65425170161715)) (node (lf 5436465169) (lf 76973733199884) (lf 5436465169) (lf 5436465169)) (node (lf 8389566557) (lf 1062939679932645412) (lf 8389566557) (lf 8389566557))) (node (node (lf 270361) (lf 9298086850338686091310) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 141298653085738) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1071934784022134798) (lf 14564270233) (lf 14564270233)) (node (lf 3424553) (lf 107759924707378) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7379454313395251101828) (lf 7600959357463881646096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131685) (lf 9298140907827865796680) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135164195684672269221896) (lf 1062924286098046984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 107760058925076) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 9150485867354883948574) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 1157555955245629448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 765688905285664780) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192107185) (lf 8560181047596826542106) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 8855247897879028072492) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639145) (lf 84671052791834) (lf 12416639145) (lf 12416639145)) (node (lf 16174948497) (lf 882783596853755918) (lf 16174948497) (lf 16174948497)) (node (lf 140203773386943) (lf 91267250143270) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 98967590600869) (lf 7822347327737772490804) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325175) (lf 141300800766002) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 8707773007988211138574) (lf 1810525) (lf 1810525)) (node (lf 3522881) (lf 127551268519986) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 9371765728147973521432) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 9372081008709192351820) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 6125057697579801018376) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621220008) (lf 1071986461069115412) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849072136) (lf 7600842277067709333544) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686383) (lf 1157532865769537548) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 8559982881516640485388) (lf 43435743043599) (lf 43435743043599)) (node (lf 65978550091828) (lf 7305658340891777351716) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 981886983818403978) (lf 9371864818334892130348) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 32439015923739) (lf 1071945232335880218) (lf 32439015923739) (lf 32439015923739)) (node (lf 120960776315076) (lf 8707556835206096961550) (lf 120960776315076) (lf 120960776315076)) (node (lf 3482023) (lf 1044926380934758438) (lf 3482023) (lf 3482023))) (node (node (lf 100067236438150) (lf 9150512902146787754038) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105533) (lf 1157554859894734918) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1062934181702746132) (lf 14832803997) (lf 14832803997)) (node (lf 3490135) (lf 8781695123058330501190) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 1138821) (lf 3440993) (lf 8781713139655863271498) (lf 1138821)) (node (lf 57727112241189) (lf 9298140897932261146678) (lf 57727112241189) (lf 57727112241189)) (node (lf 2105521) (lf 1157554860163170378) (lf 2105521) (lf 2105521)) (node (lf 6376087639) (lf 765702099425329172) (lf 6376087639) (lf 6376087639))) (node (node (lf 41784394776589) (lf 9372026936926361485336) (lf 41784394776589) (lf 41784394776589)) (node (lf 130304007577765) (lf 9150666037728258162766) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 8707601867903835865096) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 7919796244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6493974569610265067656) (lf 9371729708147047514152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16174686377) (lf 1157555955514064908) (lf 16174686377) (lf 16174686377)) (node (lf 61029271330831) (lf 738667308058443788) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826975031351) (lf 747687705881919524) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85835946946058649289785356) (lf 9298113870836938735660) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105015911211163) (lf 88521021767706) (lf 105015911211163) (lf 105015911211163)) (node (lf 1540295950055702615) (lf 6272631653468280750094) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 3408145) (lf 891806189405749290) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 8043708259921224646714) (lf 101716168335497) (lf 101716168335497)) (node (lf 116561924366468) (lf 5239505895649074839560) (lf 116561924366468) (lf 116561924366468)) (node (lf 14967038111) (lf 1062940778772611092) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552966797) (lf 9150422815860589019164) (lf 112711552966797) (lf 112711552966797)) (node (lf 34637770743847) (lf 9372063002007264231514) (lf 34637770743847) (lf 34637770743847)) (node (lf 119860459298954) (lf 1044909887320375304) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826572574799) (lf 8707610884998695272474) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 8855364989270316662824) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 1157554856136638478) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131406606491791) (lf 8560054939110678544396) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153058409375531192) (lf 882795694837497892) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10551960982613844549646) (lf 9297996778346138517550) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685107381) (lf 91268122558502) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 7453250295785603809294) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 8781695107665167712298) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454789) (lf 9371720687753653223440) (lf 92918464454789) (lf 92918464454789)) (node (lf 3087368235) (lf 9150503904843137646664) (lf 3087368235) (lf 3087368235)) (node (lf 117661570228358) (lf 639585921662042120) (lf 117661570228358) (lf 117661570228358)) (node (lf 1826977) (lf 127550328553492) (lf 1826977) (lf 1826977))) (node (node (lf 113809185431691) (lf 7600833264370896437278) (lf 113809185431691) (lf 113809185431691)) (node (lf 131403384971431) (lf 725164211529007112) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 6272532573176966791180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017433774) (lf 1044919782925025306) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 10330573028833030774792) (lf 8855220876281263800364) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 104465954168998) (lf 17247928340) (lf 104465954168998) (lf 104465954168998)) (node (lf 5436416017) (lf 8781559983183671934988) (lf 5436416017) (lf 5436416017)) (node (lf 139104127525053) (lf 7453250308979743342630) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319057) (lf 9150666020136072118318) (lf 1319057) (lf 1319057)) (node (lf 4228309039) (lf 1157554858015686698) (lf 4228309039) (lf 4228309039)) (node (lf 6376087627) (lf 8560172033800502018062) (lf 6376087627) (lf 6376087627)) (node (lf 3391789) (lf 1071965570347876402) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403029131) (lf 9372026932528314974224) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 9372062992111659581512) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 6125012661583527231496) (lf 128106595147973) (lf 128106595147973)) (node (lf 65978214719560) (lf 108859436351508) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 7600842271574581174406) (lf 8043744273325080887326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3288719377) (lf 141296639574028) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 1044912086343385100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818464107210014928) (lf 8707908122574102265882) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 102815008792731) (lf 7379535393577343860780) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 891801247240732698) (lf 16711622837) (lf 16711622837)) (node (lf 1794263) (lf 1071934784021889038) (lf 1794263) (lf 1794263)) (node (lf 2105473) (lf 8707745999584586399782) (lf 2105473) (lf 2105473))) (node (node (lf 30239724216359) (lf 9371873829932193398836) (lf 30239724216359) (lf 30239724216359)) (node (lf 516145) (lf 17247928370) (lf 516145) (lf 516145)) (node (lf 8389369941) (lf 1044913186795225102) (lf 8389369941) (lf 8389369941)) (node (lf 3490121) (lf 7919796274) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 1071984262448529512) (lf 11074084997)) (node (lf 57727649128485) (lf 9372062982216054931510) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 111059332415562) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054863) (lf 909817289648668692) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 6862900449926877265948) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 9372062995410194464846) (lf 130303739076749) (lf 130303739076749)) (node (lf 50033081294923) (lf 7231871349203642138632) (lf 50033081294923) (lf 50033081294923)) (node (lf 61579966644268) (lf 7231862351899992031258) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7674638256168252833928) (lf 8043618178033072422952) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 725164211931660302) (lf 3959857203) (lf 3959857203)) (node (lf 131405666967751) (lf 8707601870102859120652) (lf 131405666967751) (lf 131405666967751)) (node (lf 69277219209270) (lf 7453250307880231714852) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 103914386186381) (lf 9372026947921477763116) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844155546) (lf 141298250432548) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384967) (lf 7453223274187839537166) (lf 14564384967) (lf 14564384967)) (node (lf 3522833) (lf 1071950177184923690) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9371873833230728282170) (lf 128104984289445) (lf 128104984289445)) (node (lf 47284235075655) (lf 630578717978099720) (lf 47284235075655) (lf 47284235075655)) (node (lf 778333) (lf 93461844148244) (lf 778333) (lf 778333))) (node (node (lf 7527046286980976582794) (lf 9371864809538799108124) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049810447) (lf 9372081028500401651824) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162635) (lf 74774709944328) (lf 59928820162635) (lf 59928820162635)) (node (lf 69276749652046) (lf 765696602404110362) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 12282175623) (lf 8855401018067335692328) (lf 12282175623) (lf 12282175623)) (node (lf 12349513892) (lf 93469293232148) (lf 12349513892) (lf 12349513892)) (node (lf 8781650092566125297806) (lf 882782497342373900) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523571259) (lf 891802893958037540) (lf 8523571259) (lf 8523571259))) (node (node (lf 122606218076303) (lf 9150485876150976970798) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058221) (lf 1157533967026012198) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 765690009763528718) (lf 14564384969) (lf 14564384969)) (node (lf 3359007) (lf 1071950177722286122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261111941) (lf 9371765723749927010320) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218878664843) (lf 9150512912042392404040) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729259987013) (lf 747672307484491784) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810593) (lf 7919255572) (lf 1810593) (lf 1810593))) (node (node (lf 113810124972175) (lf 8043591150937750011934) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015105872015) (lf 74775448141832) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 7453124193896525578252) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991999184976) (lf 84670314594330) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 972878685320454280) (lf 6862999537914772619308) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825639465) (lf 747682203089248282) (lf 3825639465) (lf 3825639465)) (node (lf 16174948559) (lf 1044912087149379596) (lf 16174948559) (lf 16174948559)) (node (lf 1153060608667254972) (lf 765703204037279782) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 2953117733) (lf 9372080992216517935150) (lf 2953117733) (lf 2953117733)) (node (lf 8523341855) (lf 107756703334433) (lf 8523341855) (lf 8523341855)) (node (lf 14832853147) (lf 882783600209592334) (lf 14832853147) (lf 14832853147)) (node (lf 3391797) (lf 1062960569982206002) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11476787339) (lf 8043483061248158040088) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 9371873843126332932172) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 7305604282303086018568) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 1071967769371164692) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854093) (lf 9371927861033094037534) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703085) (lf 1157515273583230988) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 76973732954124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818463007429755056) (lf 1062934182374506522) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008776331) (lf 9297996777246626889772) (lf 102815008776331) (lf 102815008776331)) (node (lf 1531963) (lf 909811795781828634) (lf 1531963) (lf 1531963)) (node (lf 64327672045637) (lf 6125012664882062114830) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056881) (lf 7453376409769309945894) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 7379535399074901999670) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 1157552660737228868) (lf 1564857) (lf 1564857)) (node (lf 8389369885) (lf 747682203089190932) (lf 8389369885) (lf 8389369885)) (node (lf 3490125) (lf 909834884653596740) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 89462576903014139050622984) (lf 8855337977568157040698) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5637767237) (lf 141302814376040) (lf 5637767237) (lf 5637767237)) (node (lf 6375989279) (lf 90167738400788) (lf 6375989279) (lf 6375989279))) (node (node (lf 95117487743109) (lf 9371720694350722990108) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 9372081013107238862932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6040436811) (lf 7231889363602151653384) (lf 6040436811) (lf 6040436811)) (node (lf 132507057627309) (lf 8707601877799440515098) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 150636448661524) (lf 9371783751342576058408) (lf 150636448661524) (lf 150636448661524)) (node (lf 33538661834789) (lf 78068681285646) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 7231871351402665394188) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 909817289648783396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414157133615939724) (lf 9371756733043346669614) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 1157552658589745188) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 747675606824828942) (lf 1777753) (lf 1777753)) (node (lf 3522835) (lf 8707746001783609655338) (lf 3522835) (lf 3522835)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 9371927876426256826426) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211393167559) (lf 6272532570977943535624) (lf 118211393167559) (lf 118211393167559)) (node (lf 761937) (lf 1044928579017981972) (lf 761937) (lf 761937))) (node (node (lf 25840603766799) (lf 9298140883638609985564) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 88521021857818) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 42336231399437) (lf 8781532959386884407304) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735759) (lf 8560054946807259938842) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100066162573446) (lf 9298239969427482083368) (lf 100066162573446) (lf 100066162573446)) (node (lf 31339772796967) (lf 108860308766740) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465229) (lf 1062926485121548300) (lf 5436465229) (lf 5436465229)) (node (lf 8456454202) (lf 8781559996377811468324) (lf 8456454202) (lf 8456454202))) (node (node (lf 1318945) (lf 8043708253324154880046) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 1157555957258895398) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 909805195020877838) (lf 16711885013) (lf 16711885013)) (node (lf 3490079) (lf 1044942872669356082) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261243017) (lf 9150422809263519252496) (lf 110512261243017) (lf 110512261243017)) (node (lf 102266125508746) (lf 8855401035659521736776) (lf 102266125508746) (lf 102266125508746)) (node (lf 57730333745221) (lf 891787497707831304) (lf 57730333745221) (lf 57730333745221)) (node (lf 2105553) (lf 1062957271447273492) (lf 2105553) (lf 2105553))) (node (node (lf 113811198697611) (lf 9297996769550045495326) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 1157536164036034568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 693631310173995020) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225898279994892218925104) (lf 8781532969282489057306) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 7822230229749414133804) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 1157518573057687578) (lf 8120639529) (lf 8120639529)) (node (lf 14027432081) (lf 747675606019375118) (lf 14027432081) (lf 14027432081)) (node (lf 8523800639) (lf 1044926379994791974) (lf 8523800639) (lf 8523800639))) (node (node (lf 95119098552453) (lf 7527172400960118521908) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325179) (lf 141300532297778) (lf 17114325179) (lf 17114325179)) (node (lf 122610245001371) (lf 8781541969884674048014) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440961) (lf 1062977062656868402) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624500363) (lf 6641602569237720039448) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577771) (lf 9372026965513663807564) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 8781343808202534502408) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355549880488) (lf 1071984262045827092) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 82208726765350394861289480) (lf 8855211866882985787432) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879702701) (lf 76974471397388) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 693631311784656908) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329169461) (lf 6272640672762163413028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 837756402579759242) (lf 8043699245025388494892) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 34638576050203) (lf 1062938033081122842) (lf 34638576050203) (lf 34638576050203)) (node (lf 102762974726248130400518164) (lf 7305604285601620901902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105585) (lf 909818391979180070) (lf 2105585) (lf 2105585))) (node (node (lf 100067236446375) (lf 9371783759039157452854) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548473) (lf 141300398473284) (lf 1548473) (lf 1548473)) (node (lf 14832853149) (lf 891797393312530452) (lf 14832853149) (lf 14832853149)) (node (lf 3539285) (lf 1071964471373447236) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335525) (lf 8043699252721969889338) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924391109) (lf 141303082827884) (lf 116561924391109) (lf 116561924391109)) (node (lf 17114587355) (lf 882796790993436692) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552868493) (lf 9297969746852769595420) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 9150666044325327929434) (lf 1433647) (lf 1433647)) (node (lf 120410416439435) (lf 765686711362863112) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957301805228) (lf 747682203894595610) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 5704491029) (lf 8855337967672552390696) (lf 5704491029) (lf 5704491029)) (node (lf 64325255864357) (lf 1157532865903755278) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405532717199) (lf 765688905822715916) (lf 131405532717199) (lf 131405532717199)) (node (lf 136904835801273) (lf 90167738515492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551816850933027127310) (lf 7379535394676855488558) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8389107765) (lf 141298250989604) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 8560036925811680657422) (lf 5973401625) (lf 5973401625)) (node (lf 3490073) (lf 8707773023381373927466) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499207) (lf 6641602564839673528336) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118009301034107016) (lf 9298276008120105762874) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117661570236615) (lf 7453124191697502322696) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 93466407550996) (lf 1827037) (lf 1827037))) (node (node (lf 42882966880271) (lf 8043537107742221467678) (lf 42882966880271) (lf 42882966880271)) (node (lf 97318524477583) (lf 17247928353) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458639373) (lf 639588114242846732) (lf 51132458639373) (lf 51132458639373)) (node (lf 139654084813006) (lf 765696606967513114) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 117659959279750) (lf 9372080988917983051816) (lf 117659959279750) (lf 117659959279750)) (node (lf 65424633258023) (lf 141303082745876) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436448841) (lf 7453367388276404027404) (lf 5436448841) (lf 5436448841)) (node (lf 8389566525) (lf 1071946879053185060) (lf 8389566525) (lf 8389566525))) (node (node (lf 270353) (lf 9371873826633658515502) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 1157532867782803498) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 78073110609934) (lf 16711884953) (lf 16711884953)) (node (lf 3457321) (lf 107760058925106) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7379454317793297612932) (lf 9150485859658302554128) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 9371927884122838220872) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877768) (lf 1071931485487005704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 909835981346619412) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6420178585566483398790) (lf 8043699237328807100446) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959783715618958) (lf 141296371925000) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 76969169551372) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192074449) (lf 8707755000186771390490) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959676955) (lf 9150395803058917769260) (lf 3959676955) (lf 3959676955)) (node (lf 12416639129) (lf 141297579343898) (lf 12416639129) (lf 12416639129)) (node (lf 8855378520966094717072) (lf 891790796242714638) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140754603065566) (lf 91267384360998) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 94569275629700) (lf 8043708256622689763380) (lf 94569275629700) (lf 94569275629700)) (node (lf 12819226783) (lf 141302814277682) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 8781559984283183562766) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1071986461069115442) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 9297996766251510611992) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059277) (lf 9150539936938691559502) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668906121) (lf 6272631650169745866760) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621220008) (lf 129750157590548) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 82209907429036952849055752) (lf 8043564134837543878696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686313) (lf 1157533965281181708) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 8707556834106585333772) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177573347380) (lf 7453232293481722200100) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 981886983952621706) (lf 8855364991469339918380) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 3959840811) (lf 1071941382367461402) (lf 3959840811) (lf 3959840811)) (node (lf 1761367) (lf 8781343811501069385742) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 8781713119864653971494) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 9371873831031705026614) (lf 1384489) (lf 1384489)) (node (lf 1515697) (lf 1157555959406379078) (lf 1515697) (lf 1515697)) (node (lf 16980353229) (lf 1071941381091704852) (lf 16980353229) (lf 16980353229)) (node (lf 3539287) (lf 8707908148962381332554) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1138823) (lf 3473761) (lf 1062960570519355466) (lf 1138823)) (node (lf 31338833174537) (lf 9150666024534118629430) (lf 31338833174537) (lf 31338833174537)) (node (lf 2105505) (lf 1157555959674814538) (lf 2105505) (lf 2105505)) (node (lf 6376087631) (lf 90163309215764) (lf 6376087631) (lf 6376087631))) (node (node (lf 41784394874893) (lf 9372080980121890029592) (lf 41784394874893) (lf 41784394874893)) (node (lf 130304007577741) (lf 9298239990318203011150) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262142083443769480) (lf 738665113464373256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792233005) (lf 6125057707475405668378) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674566190327676371080) (lf 9371765736944066543656) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686353) (lf 141296640360460) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 7305649320498383061004) (lf 114912858300615) (lf 114912858300615)) (node (lf 69277286588502) (lf 747687706016137252) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 85837127663781805736280084) (lf 8855419034664868462636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855787295844155546) (lf 141297579900954) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12618104422856315822150) (lf 738668407570071566) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3440913) (lf 909820588183666730) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 8855364999165921312826) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 630578715964833800) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1071947978161569812) (lf 17114587343) (lf 17114587343))) (node (node (lf 6346382602072256233604) (lf 9297996768450533867548) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 9372081016405773746266) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860593516682) (lf 1062924286098292744) (lf 119860593516682) (lf 119860593516682)) (node (lf 69826572574767) (lf 8781397861293667696666) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 9150512894450206359592) (lf 46732801187861) (lf 46732801187861)) (node (lf 103366442524836) (lf 1157555955648282638) (lf 103366442524836) (lf 103366442524836)) (node (lf 8781650092566125297862) (lf 8781415867995595816972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523849819) (lf 7453376408669798318116) (lf 8523849819) (lf 8523849819))) (node (node (lf 10671579279) (lf 9371783754641110941742) (lf 10671579279) (lf 10671579279)) (node (lf 12685107373) (lf 882796790993436705) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 8560054940210190172174) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 8781713122063677227050) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110510650499205) (lf 7600869285471334072336) (lf 110510650499205) (lf 110510650499205)) (node (lf 3892674603) (lf 9298077857433082495048) (lf 3892674603) (lf 3892674603)) (node (lf 1646665) (lf 639585921796259848) (lf 1646665) (lf 1646665)) (node (lf 1810649) (lf 129749620244500) (lf 1810649) (lf 1810649))) (node (node (lf 96216999387271) (lf 8043555122140730982430) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105904783) (lf 1157516372826439688) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082885) (lf 639588116256112652) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 1062934181702942746) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107194376) (lf 9297942734051098345516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655849) (lf 17247944724) (lf 3825655849) (lf 3825655849)) (node (lf 7583965201) (lf 909804098328018956) (lf 7583965201) (lf 7583965201)) (node (lf 140754468831452) (lf 8560054953404329705510) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1351717) (lf 9298239972726016966702) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 1157555957527330858) (lf 4228309023) (lf 4228309023)) (node (lf 6107521051) (lf 8707745986390446866446) (lf 6107521051) (lf 6107521051)) (node (lf 3457325) (lf 108859436351538) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476770955) (lf 9372062961325334003728) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 9372081006510169096264) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 6272586614173472079880) (lf 110514274869385) (lf 110514274869385)) (node (lf 65978214719528) (lf 108859570569236) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 7600842271574514024582) (lf 8855419026968287068190) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583703087) (lf 725164211797442572) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 1062926485121302540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014896) (lf 1044919783730774042) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120407194837147) (lf 7527109346167288709164) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 891797397272313882) (lf 12416524441) (lf 12416524441)) (node (lf 14631485652) (lf 78073110364174) (lf 14631485652) (lf 14631485652)) (node (lf 1056895) (lf 8781532975879558823974) (lf 1056895) (lf 1056895))) (node (node (lf 3087335463) (lf 9150548929844295155764) (lf 3087335463) (lf 3087335463)) (node (lf 466993) (lf 17247944754) (lf 466993) (lf 466993)) (node (lf 6241820701) (lf 8781713106670514438158) (lf 6241820701) (lf 6241820701)) (node (lf 3539273) (lf 8781541999571487998020) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 9372080996614564446262) (lf 31338833158153) (lf 31338833158153)) (node (lf 46184589230149) (lf 141300801126474) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523604055) (lf 1044925280483049492) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 8043492070646436053020) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304812884109) (lf 9372081009808703979598) (lf 130304812884109) (lf 130304812884109)) (node (lf 49483258363979) (lf 8560036922513145774088) (lf 49483258363979) (lf 49483258363979)) (node (lf 68177036410924) (lf 7305649328194964455450) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 221205) (lf 8855274917277769089064) (lf 221205) (lf 221205)) (node (lf 3959873587) (lf 1157509776159227918) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 738667312487628812) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 8781415881189735350308) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 9298276000423524368428) (lf 121508719730843) (lf 121508719730843)) (node (lf 103366643761306) (lf 1157532867380150308) (lf 103366643761306) (lf 103366643761306)) (node (lf 14967038151) (lf 8707601871202370748430) (lf 14967038151) (lf 14967038151)) (node (lf 3358995) (lf 93466273398826) (lf 3358995) (lf 3358995)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 8855419042361449857082) (lf 101716168319113) (lf 101716168319113)) (node (lf 5235081287) (lf 7231754255613330292744) (lf 5235081287) (lf 5235081287)) (node (lf 778329) (lf 882798990016725012) (lf 778329) (lf 778329))) (node (node (lf 7527046286980775231620) (lf 9371873816738053865500) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34637770711055) (lf 9372081032898448162936) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 7453367386077380771848) (lf 44535388921869) (lf 44535388921869)) (node (lf 69276749652014) (lf 7231889373497756303386) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14429659271) (lf 9150548923247225389096) (lf 14429659271) (lf 14429659271)) (node (lf 12617949348) (lf 141298653020180) (lf 12617949348) (lf 12617949348)) (node (lf 8781650092566125265038) (lf 891789696731332620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8456732762) (lf 891802894092255268) (lf 8456732762) (lf 8456732762))) (node (node (lf 12819095695) (lf 9371846805035894243374) (lf 12819095695) (lf 12819095695)) (node (lf 12685058205) (lf 1157536166049300518) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 765690009897746446) (lf 16711885015) (lf 16711885015)) (node (lf 3408159) (lf 93466408157226) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001391241) (lf 7379535378184181071888) (lf 92919001391241) (lf 92919001391241)) (node (lf 837765199746654346) (lf 9298086864632337252424) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 40136939708425) (lf 765686706262409224) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777873) (lf 891820483057057812) (lf 1777873) (lf 1777873))) (node (node (lf 113811198713999) (lf 8043600158137004769310) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458746023) (lf 141296371384328) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 8707502790911056789516) (lf 130305886871749) (lf 130305886871749)) (node (lf 111225898279995991999184944) (lf 7305793443383040573466) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1269787) (lf 7379508371979579588652) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 747686059164614682) (lf 3825639449) (lf 3825639449)) (node (lf 14027448465) (lf 1044912087283597324) (lf 14027448465) (lf 14027448465)) (node (lf 2089087) (lf 882796790993535014) (lf 2089087) (lf 2089087))) (node (node (lf 3489988645) (lf 9371765743541136310324) (lf 3489988645) (lf 3489988645)) (node (lf 12819325111) (lf 107760797122610) (lf 12819325111) (lf 12819325111)) (node (lf 121510733373595) (lf 7453376396575170412558) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424565) (lf 1071967769371164722) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13624270987) (lf 9297861658262689251352) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 9298140910026889052236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147913) (lf 7453178234893030866952) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 111058459639828) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898509) (lf 9372026940224896368670) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 1157516373094875148) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898083468) (lf 6051225687487578062860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867093) (lf 1071941381495046170) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120407194820747) (lf 9371783753541599313964) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094124083) (lf 1157536165243994138) (lf 4094124083) (lf 4094124083)) (node (lf 64327135043605) (lf 6272586617472006963214) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105599) (lf 8707755006783841157158) (lf 2105599) (lf 2105599))) (node (node (lf 96218610196615) (lf 7527109351664846848054) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564849) (lf 1157554859760517188) (lf 1564849) (lf 1564849)) (node (lf 14832853205) (lf 765696601867108372) (lf 14832853205) (lf 14832853205)) (node (lf 3539277) (lf 909834884787814468) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 882795696314450053) (lf 3482023) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 89464347826477860678582280) (lf 9150485882748046737466) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117111747322053) (lf 141302814392424) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 90167872618516) (lf 8523603999) (lf 8523603999))) (node (node (lf 112709673787525) (lf 6862999529118679597084) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 9150666042126304673878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410416455883) (lf 8707628889501600137224) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127393965) (lf 8781388854094412939290) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1946361877) (lf 7527172394363048755240) (lf 1946361877) (lf 1946361877)) (node (lf 29140480991253) (lf 78073983025166) (lf 29140480991253) (lf 29140480991253)) (node (lf 113813078204559) (lf 8560036924712169029644) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950812216) (lf 1044925280483164196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224588) (lf 7896026214343152943150) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4094124077) (lf 1157554857613033508) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 7231871352502177021966) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 8781532978078582079530) (lf 3408153) (lf 3408153)))) (node (node (node (lf 39585103085577) (lf 3506559) (lf 39585103085577) (lf 39585103085577)) (node (lf 6789194545579406164104) (lf 9150666026733141884986) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113812943986823) (lf 639585917232857096) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056861) (lf 1062942977795899412) (lf 1056861) (lf 1056861))) (node (node (lf 43432789811215) (lf 9371927859933582409756) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524510375) (lf 141298653020193) (lf 97318524510375) (lf 97318524510375)) (node (lf 59929625469003) (lf 882780301540491272) (lf 59929625469003) (lf 59929625469003)) (node (lf 140203907735727) (lf 8707628899397204787226) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117658348617862) (lf 9372026945722454507560) (lf 117658348617862) (lf 117658348617862)) (node (lf 65424767508531) (lf 141300532297748) (lf 65424767508531) (lf 65424767508531)) (node (lf 5436465225) (lf 1071933684510507020) (lf 5436465225) (lf 5436465225)) (node (lf 2072701) (lf 909817292467552292) (lf 2072701) (lf 2072701))) (node (node (lf 270367) (lf 8855364992568851546158) (lf 270367) (lf 270367)) (node (lf 16980091037) (lf 141298385190950) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1044913185855258638) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 1062957271447273522) (lf 3522847) (lf 3522847)))) (node (node (node (lf 6198790635083801870468) (lf 9297996761853464100880) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102266259726474) (lf 9150548940839411433544) (lf 102266259726474) (lf 102266259726474)) (node (lf 57729259970569) (lf 909801896485748744) (lf 57729259970569) (lf 57729259970569)) (node (lf 1712289) (lf 1071964470836232212) (lf 1712289) (lf 1712289))) (node (node (lf 113810124955783) (lf 9371783745845017919518) (lf 113810124955783) (lf 113810124955783)) (node (lf 8781505959783715651750) (lf 1157552656710696968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 738667307118788620) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 882790197145141274) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 7896017206044386557996) (lf 3959660571) (lf 3959660571)) (node (lf 8120639513) (lf 84665751052314) (lf 8120639513) (lf 8120639513)) (node (lf 16174948553) (lf 765690004797292558) (lf 16174948553) (lf 16174948553)) (node (lf 8523735135) (lf 1062940778772709414) (lf 8523735135) (lf 8523735135))) (node (node (lf 99517145063557) (lf 9150485879449511854132) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292335) (lf 111055640870945) (lf 12819292335) (lf 12819292335)) (node (lf 14698504347) (lf 891790799464349710) (lf 14698504347) (lf 14698504347)) (node (lf 3473729) (lf 1071984262045827122) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7453250302387237781643) (lf 7822194189957278826520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 9298276018015710412876) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 693629117190586376) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033337000) (lf 127551134302228) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 82209907356971112272592904) (lf 7379481348182792060968) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11879702697) (lf 882794047046451212) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 7231817308207136849932) (lf 52232104534087) (lf 52232104534087)) (node (lf 68177774944340) (lf 747687701452734500) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 981871590655615114) (lf 8855355984270085161004) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341803) (lf 1157554856941944858) (lf 4228341803) (lf 4228341803)) (node (lf 14564368581) (lf 7453178238191565750286) (lf 14564368581) (lf 14564368581)) (node (lf 3416479) (lf 8707908129171172032550) (lf 3416479) (lf 3416479))) (node (node (lf 95668787273862) (lf 9371846809433940754486) (lf 95668787273862) (lf 95668787273862)) (node (lf 1548465) (lf 1157536168196784198) (lf 1548465) (lf 1548465)) (node (lf 14832804045) (lf 909811792090447892) (lf 14832804045) (lf 14832804045)) (node (lf 3359063) (lf 107760059318340) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 8855355991966666555450) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965060) (lf 141303217029230) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070879) (lf 891803990382395412) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049477) (lf 9371765730346996776988) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189349415) (lf 9298239996915272777818) (lf 26941189349415) (lf 26941189349415)) (node (lf 119860593524939) (lf 882780298319118344) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554371571884) (lf 7231871359099246788634) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 5704687637) (lf 9298059825442386935848) (lf 5704687637) (lf 5704687637)) (node (lf 64325524299813) (lf 1157533965415399438) (lf 64325524299813) (lf 64325524299813)) (node (lf 131406606491847) (lf 7231889365801174908940) (lf 131406606491847) (lf 131406606491847)) (node (lf 140754200363224) (lf 90167872733220) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 10551960966121102983182) (lf 7600896323561772761134) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 4094009373) (lf 765703206922960934) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 8781397854696597929998) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 8781559999676346351658) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325703) (lf 6862963493724590800912) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400875) (lf 9372062984415078187066) (lf 1400875) (lf 1400875)) (node (lf 963883583378350214) (lf 8559928836122088685576) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1827033) (lf 107756703334420) (lf 1827033) (lf 1827033))) (node (node (lf 42884040622095) (lf 6420241643651337650206) (lf 42884040622095) (lf 42884040622095)) (node (lf 131403519221927) (lf 1157502079175065608) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551661581) (lf 5682236762817187397644) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654084812974) (lf 882790193923768346) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1253401) (lf 6641611587432091074604) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 130849265950740) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965261) (lf 8707745985290935238668) (lf 7583965261) (lf 7583965261)) (node (lf 68727329366109) (lf 765703199473877030) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319071) (lf 9150548926545760272430) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 1157533967294447658) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 78073244827662) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3506473) (lf 909835981346619442) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7379454317793767399558) (lf 9371864802941729341456) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 9298239987019668127816) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485861384) (lf 74774575480840) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 1044943972181000212) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600770206283894702214) (lf 9371864810638310735902) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959233624260750) (lf 141296371941384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 882782497342128140) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074417) (lf 8781541976481743814682) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6107160603) (lf 9297969755648862617644) (lf 6107160603) (lf 6107160603)) (node (lf 16711622839) (lf 882794047985975322) (lf 16711622839) (lf 16711622839)) (node (lf 14698602709) (lf 909805195020632078) (lf 14698602709) (lf 14698602709)) (node (lf 140754603065534) (lf 7305793449980110340134) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 98967322140804) (lf 8855364995867386429492) (lf 98967322140804) (lf 98967322140804)) (node (lf 17114325167) (lf 141303082745906) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 909805197839646734) (lf 6241869901) (lf 6241869901)) (node (lf 3375433) (lf 129750157590578) (lf 3375433) (lf 3375433)))) (node (node (node (lf 42334217707533) (lf 9371783742546483036184) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884139) (lf 9298113889528636407886) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 738665109035188232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 129750291808276) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 8855220874082240544808) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 1157536164304470028) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330887) (lf 8781343810401557757964) (lf 61029271330887) (lf 61029271330887)) (node (lf 69827109511255) (lf 8560036937906308562980) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 9298086849239174463532) (lf 1286173) (lf 1286173)) (node (lf 3959840795) (lf 1157555956453589018) (lf 3959840795) (lf 3959840795)) (node (lf 65426915254343) (lf 693632415725469710) (lf 65426915254343) (lf 65426915254343)) (node (lf 3547567) (lf 1071947978564812838) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 9371900852629469298742) (lf 26940786663461) (lf 26940786663461)) (node (lf 1515681) (lf 141300532674630) (lf 1515681) (lf 1515681)) (node (lf 14832738461) (lf 84670180179988) (lf 14832738461) (lf 14832738461)) (node (lf 3359067) (lf 8781695125257353756746) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 9262121092) (lf 3490145) (lf 1071967769774112842) (lf 9262121092)) (node (lf 57727112241161) (lf 9372026953419035902006) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445588753034933305504) (lf 141300801110090) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 882795691481792532) (lf 8523604059) (lf 8523604059))) (node (node (lf 95117487743115) (lf 6346391615862070296604) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 9372026966613175435342) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443753096) (lf 6272640657369000624136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68177238007884) (lf 6272631660065350516762) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 7674638256168252850316) (lf 7379535391378320605224) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 32439284441139) (lf 141296640376844) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967755) (lf 7453223273088327909388) (lf 131405666967755) (lf 131405666967755)) (node (lf 69277286588470) (lf 765702099962249252) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 85837127663781805736280076) (lf 9298140892434703007788) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 104466222637226) (lf 1157518573728776228) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564384967) (lf 7231862345302922264590) (lf 14564384967) (lf 14564384967)) (node (lf 3457297) (lf 1044928579018047530) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 9150512904345811009594) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834058006599) (lf 5682227753418909384712) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 91267250044948) (lf 14966972575) (lf 14966972575))) (node (node (lf 7526974222789667537028) (lf 9371783744745506291740) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026049810471) (lf 9298276037806919712880) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1071931485487251464) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 747682208323780634) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282224793) (lf 9298086847040151207976) (lf 12282224793) (lf 12282224793)) (node (lf 103366442524836) (lf 141296774578190) (lf 103366442524836) (lf 103366442524836)) (node (lf 8191291231262545068174) (lf 765688910251900940) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523849787) (lf 8707755005684329529380) (lf 8523849787) (lf 8523849787))) (node (node (lf 12819095707) (lf 7600959373956556062766) (lf 12819095707) (lf 12819095707)) (node (lf 12685107357) (lf 882796795087323174) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 8707628892800135020558) (lf 8120901657) (lf 8120901657)) (node (lf 3490077) (lf 1062942978467528746) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325701) (lf 9150395787665754980368) (lf 92919001325701) (lf 92919001325701)) (node (lf 3892690987) (lf 9371864833728054919240) (lf 3892690987) (lf 3892690987)) (node (lf 44535120453701) (lf 693629111150739464) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810641) (lf 130849266090004) (lf 1810641) (lf 1810641))) (node (node (lf 113809185431687) (lf 8043564129339985739806) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458746027) (lf 1157518571849728008) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323595) (lf 7231763265011608305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856946281) (lf 1071941381091901466) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416393353) (lf 9371729710346070769708) (lf 12416393353) (lf 12416393353)) (node (lf 3825655833) (lf 738678859909857306) (lf 3825655833) (lf 3825655833)) (node (lf 14027448525) (lf 909804098462236684) (lf 14027448525) (lf 14027448525)) (node (lf 140754468831420) (lf 8707628905994274553894) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 29140078370853) (lf 9372026949020989390894) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 141298653626410) (lf 4228243487) (lf 4228243487)) (node (lf 12765570287955624935450) (lf 8781532962685419290638) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3506477) (lf 108859570569266) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624254603) (lf 9372080975723843518480) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 8855365009061525962828) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 693629112761401352) (lf 128107132035271) (lf 128107132035271)) (node (lf 61579698176040) (lf 1044946171204288532) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 1187857) (lf 9150566932148176764958) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 1157509776025010188) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 1071933684510261260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107209818288) (lf 8781713113267584204826) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102814874558603) (lf 8043618180232095678508) (lf 102814874558603) (lf 102814874558603)) (node (lf 16711622825) (lf 1157533966220705818) (lf 16711622825) (lf 16711622825)) (node (lf 1744981) (lf 78073244581902) (lf 1744981) (lf 1744981)) (node (lf 1056893) (lf 882796794214907942) (lf 1056893) (lf 1056893))) (node (node (lf 3624206375) (lf 9372026952319524274228) (lf 3624206375) (lf 3624206375)) (node (lf 96718788214909369626001440) (lf 1157533969039278148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 1062927585304739854) (lf 8389369933) (lf 8389369933)) (node (lf 3391821) (lf 8560199085085080240196) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 7600959380553625829434) (lf 57728185999397) (lf 57728185999397)) (node (lf 5100863557) (lf 1157554862176436328) (lf 5100863557) (lf 5100863557)) (node (lf 6376054815) (lf 1062939679260966932) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 9371657643955939688476) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 9150666041026793046100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5235114059) (lf 8707610875103090622472) (lf 5235114059) (lf 5235114059)) (node (lf 139104396091597) (lf 7453223280784909303834) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 417813) (lf 9150422822457658785832) (lf 417813) (lf 417813)) (node (lf 31889461510195) (lf 1157516373229092878) (lf 31889461510195) (lf 31889461510195)) (node (lf 131405666967695) (lf 6272640659568023879692) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528440393833) (lf 882795691481907236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990879889489084556) (lf 9372080991117006307372) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 104466155389082) (lf 1157533966891794468) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827031) (lf 8781388847497343172622) (lf 1827031) (lf 1827031)) (node (lf 3391763) (lf 93466407616554) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 9150566947541339553850) (lf 128105521160357) (lf 128105521160357)) (node (lf 5771952199) (lf 639585915219591176) (lf 5771952199) (lf 5771952199)) (node (lf 1056863) (lf 891806189405683732) (lf 1056863) (lf 1056863))) (node (node (lf 7527046286980976582788) (lf 8855419025868775440412) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 141296371245064) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688581) (lf 8560172030501967134728) (lf 51132458688581) (lf 51132458688581)) (node (lf 61580100878382) (lf 7305676349792728727578) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 14429905049) (lf 9298140890235679752232) (lf 14429905049) (lf 14429905049)) (node (lf 103366442524836) (lf 141300398063636) (lf 103366442524836) (lf 103366442524836)) (node (lf 8781650092016033906830) (lf 909804095509250060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8456732730) (lf 8560199067492894195748) (lf 8456732730) (lf 8456732730))) (node (node (lf 14966579343) (lf 9298077843139431333934) (lf 14966579343) (lf 14966579343)) (node (lf 16980091061) (lf 1157552658723962918) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 882783596854001678) (lf 14564384921) (lf 14564384921)) (node (lf 3440927) (lf 891820483057057842) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187435657) (lf 7527109330774125920272) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266259734699) (lf 9371873840927309676616) (lf 102266259734699) (lf 102266259734699)) (node (lf 44535120453641) (lf 74770146295816) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105561) (lf 909834881834975252) (lf 2105561) (lf 2105561))) (node (node (lf 96217938911371) (lf 9371765731446508404766) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 1157532865501102088) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 8781289767206029213708) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279995991998988336) (lf 8560172040397571784730) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2080612379) (lf 7527082324569524437036) (lf 2080612379) (lf 2080612379)) (node (lf 8120639541) (lf 747682209196195866) (lf 8120639541) (lf 8120639541)) (node (lf 14027432137) (lf 693632409685622798) (lf 14027432137) (lf 14027432137)) (node (lf 8523800687) (lf 891803990382493734) (lf 8523800687) (lf 8523800687))) (node (node (lf 3490021413) (lf 8043618184630142189620) (lf 3490021413) (lf 3490021413)) (node (lf 12819325103) (lf 108856349179937) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 8560181040999756775438) (lf 14967070923) (lf 14967070923)) (node (lf 3375425) (lf 111058459639858) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476885643) (lf 9371648634557661675544) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 9371927886321861476428) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 8559982879317617229832) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 111058593857556) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 9372080983420424912926) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703081) (lf 1157518572118163468) (lf 7583703081) (lf 7583703081)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 1071941381629263898) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120409073901723) (lf 7527172396562072010796) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124075) (lf 1044923634571608090) (lf 4094124075) (lf 4094124075)) (node (lf 12544200349672429617172) (lf 693632411296284686) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2105597) (lf 8781541983078813581350) (lf 2105597) (lf 2105597))) (node (node (lf 100617059360903) (lf 8043618185729653817398) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564833) (lf 1157555959272161348) (lf 1564833) (lf 1564833)) (node (lf 14832853197) (lf 84665750994964) (lf 14832853197) (lf 14832853197)) (node (lf 3391829) (lf 1044942873609175108) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678565896) (lf 9298059835337991585850) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713432342661) (lf 1157555961956515948) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 765703198936973332) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293082253) (lf 8043591149838238384156) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 9372026971011221946454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813212455051) (lf 8781415865796572561416) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573168844) (lf 738675009069023258) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 3556974613) (lf 7600959370658021179432) (lf 3556974613) (lf 3556974613)) (node (lf 64324987412517) (lf 141296774037518) (lf 64324987412517) (lf 64324987412517)) (node (lf 131406606491851) (lf 8707610877302113878028) (lf 131406606491851) (lf 131406606491851)) (node (lf 113643749955258445145505848) (lf 1062939679261081636) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 9150404811357684154414) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 1157555957124677668) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 7305658328797149446158) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 8707755008982864412714) (lf 3424537) (lf 3424537)))) (node (node (node (lf 39585103151113) (lf 9371648630159615164432) (lf 39585103151113) (lf 39585103151113)) (node (lf 8560118009301034123428) (lf 9298239979323086733370) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118210990497927) (lf 7231763262812585050120) (lf 118210990497927) (lf 118210990497927)) (node (lf 729169) (lf 1071950177184858132) (lf 729169) (lf 729169))) (node (node (lf 43433863553039) (lf 9372026939125384740892) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524510351) (lf 141302814277665) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 8560181037701221892104) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507191861423) (lf 8781415875692177211418) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117659959279768) (lf 9298275998224501112872) (lf 117659959279768) (lf 117659959279768)) (node (lf 65424767508519) (lf 141300800765972) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965263) (lf 76973598982156) (lf 7583965263) (lf 7583965263)) (node (lf 8389566573) (lf 909817292601770020) (lf 8389566573) (lf 8389566573))) (node (node (lf 270365) (lf 9150512897748741242926) (lf 270365) (lf 270365)) (node (lf 9298010295745849426076) (lf 141298385207334) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 1062927584633176078) (lf 16711885001) (lf 16711885001)) (node (lf 3375401) (lf 1071964470836232242) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7379382255801213173892) (lf 9371783738148436525072) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 9150566955237920948296) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 1044909887320129544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9445732885817342951584) (lf 107759924707348) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198697607) (lf 8043681222930297585694) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781442908838841073806) (lf 1157554855733985288) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 747674506507747340) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107217) (lf 882790197279359002) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107144219) (lf 8043591158634331406380) (lf 6107144219) (lf 6107144219)) (node (lf 12416639157) (lf 88521021210650) (lf 12416639157) (lf 12416639157)) (node (lf 14027399313) (lf 78068681179150) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711701987074490430) (lf 1071947978161668134) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 810742502202318980) (lf 9371864822732938641460) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819292319) (lf 111059332055090) (lf 12819292319) (lf 12819292319)) (node (lf 999920078253801626) (lf 8560199055398266290190) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3506497) (lf 127551134302258) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 7600869289869380583448) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 9372062994310682837068) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 693629117324804104) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355079848104) (lf 127551268519956) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 82209907429036952849072140) (lf 7527055300772736909352) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879702673) (lf 882782501436162060) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556295) (lf 7305604284502109274124) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177774944308) (lf 7231871364596804927524) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 981886983952629915) (lf 9298077842039919706156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341787) (lf 1071941381091762202) (lf 4228341787) (lf 4228341787)) (node (lf 14832804037) (lf 8559982882616152113166) (lf 14832804037) (lf 14832804037)) (node (lf 3449251) (lf 8781695105466144456742) (lf 3449251) (lf 3449251))) (node (node (lf 100066833784966) (lf 9371864823832450269238) (lf 100066833784966) (lf 100066833784966)) (node (lf 1548449) (lf 1157552660871446598) (lf 1548449) (lf 1548449)) (node (lf 16980353237) (lf 1044919782924828692) (lf 16980353237) (lf 16980353237)) (node (lf 3424599) (lf 8560199086184591867974) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 128104447402149) (lf 9298077849736501100602) (lf 128104447402149) (lf 128104447402149)) (node (lf 112163609419908) (lf 141303217045614) (lf 112163609419908) (lf 112163609419908)) (node (lf 14967038159) (lf 909818389160312852) (lf 14967038159) (lf 14967038159))) (node (node (lf 112710479093893) (lf 7527109337371195686940) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060971) (lf 9372026973210245202010) (lf 61026184060971) (lf 61026184060971)) (node (lf 981897982156300426) (lf 891787497708077064) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1135039063399170220) (lf 7305658335394219212826) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 29139004497941) (lf 9371846801737359360040) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 1157536164438687758) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609439662223) (lf 7305676342096147333132) (lf 122609439662223) (lf 122609439662223)) (node (lf 140754200363192) (lf 8560172045895129923620) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10551960982613844549658) (lf 8043618181331607306286) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8389107757) (lf 1157518573862993958) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 765690005334343694) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 909820591002435626) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261111943) (lf 7527046280379342618640) (lf 110512261111943) (lf 110512261111943)) (node (lf 32438747504683) (lf 9372080998813587701818) (lf 32438747504683) (lf 32438747504683)) (node (lf 113263121064070) (lf 8707502788712033533960) (lf 113263121064070) (lf 113263121064070)) (node (lf 1827025) (lf 108856349179924) (lf 1827025) (lf 1827025))) (node (node (lf 42884040736783) (lf 6641602572536254922782) (lf 42884040736783) (lf 42884040736783)) (node (lf 105015105904807) (lf 74775447896072) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 6051171644292049518604) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436039342) (lf 891797393312727066) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10330573015638421438472) (lf 7527055302971760164908) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12416639143) (lf 130850541649940) (lf 12416639143) (lf 12416639143)) (node (lf 5436448785) (lf 8707754992490189996044) (lf 5436448785) (lf 5436448785)) (node (lf 68727329366077) (lf 7231889380094826070054) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 9371909855430677545006) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 1157536166317735978) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 7305793436785970806798) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 1044943972181000242) (lf 3522857) (lf 3522857)))) (node (node (node (lf 7379454317793767399556) (lf 9371873810140984098832) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 9372026963314640552008) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 74774709698568) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 1062958370958917652) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7600842263877932630150) (lf 8043708244528061857822) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 1157503178955145228) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 891789696731086860) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856721) (lf 891797396399898650) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738740763) (lf 9371756731943835041836) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 882790198017556506) (lf 12416622761) (lf 12416622761)) (node (lf 1761493) (lf 1044913185855012878) (lf 1761493) (lf 1761493)) (node (lf 140754602934462) (lf 7453367402570055188518) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 98967590576260) (lf 9150512901047276126260) (lf 98967590576260) (lf 98967590576260)) (node (lf 17114325151) (lf 141303216980018) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 8707908115977032499214) (lf 6241869853) (lf 6241869853)) (node (lf 3424585) (lf 129750291808306) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217805837) (lf 9371864807339775852568) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 9298140911126400680014) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 7453223270889304653832) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 130849669234708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059469) (lf 9150368779262130241576) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686381) (lf 1157552656979132428) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 693631316213841932) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827109511223) (lf 8707610890496253411364) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15944730714125) (lf 9371873825534146887724) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959775259) (lf 88521021751322) (lf 3959775259) (lf 3959775259)) (node (lf 65427317907527) (lf 693632415859687438) (lf 65427317907527) (lf 65427317907527)) (node (lf 3383707) (lf 1071947978699030566) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174565) (lf 9371909859828724056118) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105529) (lf 141300532691014) (lf 2105529) (lf 2105529)) (node (lf 16980353181) (lf 84670314397716) (lf 16980353181) (lf 16980353181)) (node (lf 3375457) (lf 1044946172009840714) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p44042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10544fb867f15ae11dc60751298c9e19242bc51278a8a03ea892c7950281448e17885450da544861cd8740a23f22740518194a23b0e842f587190e82445640e90f3905620a24f9c7730ede1a5c34c89f30cfa1db43b88a0b140e28343b18649080a0fe4879890506a60bbc88591150e32207440f87750eee20a440886d30c6615143a0884b0742026c88851158eda1dc450585990b3e27fc2af89fca2171dbc3b68771141628341ff83f90dde0ca44e65101a1ee212c01690fb829621e287bc653080a100c04d810aa1e71db487987730ede1a641ff83f921ee44544e650f78eda1dc450587730ede27cc50690f58dde19c460950f38ee61dbc34c876d0ee2282c50683ff07f20fc484489cd0dde43cc883910aa1e71dcc3b7869908060ffc824827f22022c1401f90fb004208d24f9c76d0ee6281c3b88a0b0cb627d432e89050cb21dbc50686530c9e100c1ff86992112273437790f5047608e42429049005207e487989f2a1eb1db43b88a0b0ede28343b98a070cba24141ff8699211227343778be30cb627d401f90f52092087487b89f3a20e27ca87ac76d0ee2282c3b78a0d139a1bbc87a511b8dde2f8c87ad0f51731446636780b10d420b6288bc76f0eda28343b88a0b13fa1bb408a511583a20cba889c77d0f3944460ca889ca21f00fc0258006a21b01a48104b45968a1c3c59c510b870e27ca884c9fb0c26233a883cbc706f62f8a882cbc31602097c5ca50fd8ee61dbc34c41158eda0fe43248405032a22745828b4302fe2e0487e8b430eda0fe43248405032a2274881811510f1440e327840507fe00640a551018eda192420283ff07f2440c037800716860654880889ca2072e04582876d0c920fe42028193113a05fc5a150fd8eda192420283ff07f22d0c0ca889d21fa001c880d10117320cbc4e6831517c544063b6864f080a0ffc81b800b13fa052c0908878a1fb2c143b68653080a100c1fc90fd00de01a408390fb03ee212c10e8079051e258287fc06f000d43de87b90f9000e43f65da876d08060fc40378069178e2c9c16982a5133143ee593876d0ca610142018adb021203a442550f987f20fc41c450f78eda193c324840507fe0fe487b800b206e003c0a58b43032a27f443c8121113943de5f1876d07fe0fe45cc8327139a43d618a8b42a1e71db43b98a070ede28341fc83f1070e092434c89610d023062878c06902f543be0d28174a1db1dcc3b686baa1d7018c00350e9a18e2dd2873c6530c9e00440048486a1cb100c1f8802900460b4a871c40307e2009400f82d2a1c3164422150df804e110a86ec069000d436e18f81cea1b32d040878bdea1af1dcc3b78696a1ab1db43128656a1a70f440b581b0a1a30bec0e88234a19f1da42cc86030c7143362cc876906920f0c38090cb87ce1c5c84d87d2a17f153c85f5087a10e0622851c6410eda428a864c3f10c8206c20b3c167000d431e03180a8a18b18e4841882f0ffd430e0df83a7079a101a860c2f3052942fe20a847ea16f152430c90b7214e195c24a90bd8b62108a375c7730aaa1baa57acaf515f2101a85dc4150bea139285cc7730dd542de2f685ef084542d624a8526a1671f441f350b18d8e1aba853c549214e195a857c5d70ac942b624a84e8a15707e411a50a983a208ea853c4610a4d429621a8006a1471af429650a180c6029284fc599210d42763be880aa1371ddc40f50878c721e8441588008307421c0c1509990561f0a403c77b100e18e284bc39f0f8d425631e85268f8f179c342826d09861f1c3f5c8090fd520be418882ea12720ac3e55091847200a4242508f86fa3e02846c2fb07560744574caeb15d2101a845c2fb0756074414747cd83120c8c3d188210f9942260e883ab064d421e3d383e70ef61f5a5cecb9d173e101a596c029000d2cae5958b2d080d421624584c08eaf1d943088756a1071d943ab508190561e8283fc76b0da241f61f38813102a1f5283dc7670ed61a2283cc82b101d41de231843aa0eb019413b80a48feb20c43fa50738ee61dbc3b68a8d0d4a2a12838c2a7055e2c42837c6530c920064003800d001213b2487c40307f2004c0088298921b194c20284030136041a483c7730ee2243c483865b121941b614d8246a0d70a941234a518ee2193c32485790ada2942834c06120792a563b987711529419e003800b051d418e8318be4a0cb1644013813aa0c704445c2506183f6081c1018add1736417e00581daa0bb13e4249505b8ee61dc482cc671088a10b282bc445089611445f98add20ab003420f4b6782222d9a829c00d000d414634b8c1a952b197c3308a94a09f1dcc3b79044a09b00442678422a0931dcc3b79048a0970064003504984f21a62823c4630ce141162668696a087080c0e65041855e07a281fc44b085940f60088006a077048c5a15039896e124281bc64f0c92004c2bc503582222db2819cb7d02222f7a818c03b021140be07e801700c2037a816c703139140ae38189c58e022a2a4a2c7730ede27144a250299722080c6005027971a080c5f5502580c2008c003502383f607924e2c7730ede1a0c34289c4928b251433f8942a043007c003501f84ce12dc80ec17f0109406e0309019802e001a80bc061000d40562588412a0271dcc3b682c30d7940461538246a01f2f041538c10a01b1504177865f0da1) (q (ReplayFast.packedGroup 6 0xbc085884a920b1db43b98a07018a27d42a087711416196c3b78a0d0d9a2584340876305d61b4c40787750f8627cc60c86ef139a0e7c1ff83f904da071419746cd8eda1dcc5038771141603144fa865b13e61dbc50683ff07f21b3437789cd120a27dc33f8c0f065e27ee3b9877103a219ea4ccc4090af124163b687711416045443c8355037203144fa85a30ee6281c4cc89050136212c1789135224d24164cc876d0ee2282c3b78a0d0d9a1bbc4e6811510f20d543b98a07018a27d432d85a30a8227cc329864908060fe42768299081207140e8845d120a1f9417782170efa1efa366c76d0ee2282c08a887906aa1dcc50380c513ea196c2d1854113e61dbc50687630ca6192460c87190cfe208c4fb87790fc2266422e86cd081213b24ccc76d022a21e406289f5005600bc87b884a822b1db43b98a070ede28344f9910b183219fc4fb8999007a193c32485792206243c003808f0229266601e876d0ee6281c3b88a0b018a27d432d89f30ede28343278649080a0ffc1fc89610d02303c60c86ef139a15e4197814b001a227611881da8d9b01dc3b68773140e1dc450580c513ea196c2d185410ec60d5438c881f0eee1b340dc8785113a025c42582f101f51b3603b876d0ee6281c3b88a0b018a27d432d85a30ede28343b1911d222e19fc425809b13ed10de8818006807b1db43b98a070ee2282c06289f50cb627cc3b78a0d007a108448789610bc61a04607403d8eda27f406285e30c92194c4f9876d0ede28343b98a07018a27d421b89f709da01dc27180670ee2282c32d840307fe303c340896101360284051884b113a447c1a98355069e241443c89cd03a208ec01e80068bc71dcc3b88670886f19fc2058bec818b27cc3b6877114161dcc503876f141a178c4fb867f018a27f43768c18818b1db43b98a070bc627dc29e876f141a19fc2f386cd00561d8c329864f0c9210141fc89ff081210dc242865921a2031442582f10da6203c3ba87e7098601dc03d9110818b1db43b98a070ede28342f189f70cfe1b3401589f30ca610142018109018a031c4cc89fb0d821a9c60b50d18ca61b34015864f086e121432c89ff083210243b68773140e178c4fb853d0ede283433f85e70ec6101420190d100ee130c3f38775101e1b4c178884b119f41a4084443793fe106420489f30eda1dcc503876f141a178c4fb867f157214f42f386cd00561dc4505876308060ffc1f88463004e303c32e8905047608e40fc90d100ee233c26184370fce1dd43c18801101e18e487d884b01520bc407b8277223143ee3b68653080a100c08480cd01924422868c76d0bc627dc366802b0ca61014201810b2276212a4ffc6cd0056193c329847f004e10141ff814b0b2204e2467c0270eda1dcc503876f141a178c4fb867f0d9a00ac4f98653080a100c03180612192042459188cf109602d44fd84330275178e366802b0ee61dc4329864f0bc627fc20a8673090d27fe3b68773140e178c48286cd00561dbc506864f080a0ffc4ff868122022582596c027000d27fe3b7876d141a1dc450589fd0dda27cc60c45e38bc627cc60c876d0ee2282c3b78a0d0c9e192437689fd082a15e22f1c6cd005627cc3b6877114161dcc503876f141a194c327864907fe1a0487d896121ee212c2f184e309da121c23f806700ee02840518659113a10dc88b86ef139a2cb486844378eda1dc4505859913fe10dc00351178ede1db450683a10bd61dcc503854505e206ec3b88a0b0ec6101488b511f8ede1db450683a10bd61dcc503854505e206ec3b88a0b0ec61014376859f222f1c6440e881f0eea1ddc3d087851006061c07b8639029a066405890c9119d178e3b68773140e1dbc506868112c243ec366802b0ee2282c3b1864f0c9210141ff83f9081210544fe86ed0b3e178c88b86590e3220743ba87ef0ae6052c43c8121223d445e3b7876d141a10544fe877114161bb420b8773140e1b34015868112c227cc329864f08060ffc1fc8485047200a40fc8c130d8e3074161913105291b364f9876d0ee2282c3b98a070ede283420183ff0d9a196432e8905222e2b5c11d868112c207444e686ef15b5445e3b68773140e1dc450586cd0cba2414897913300a600fc028804b10f2212c0dc85a70a8a445c4fb913922771db43b98a070ede283433f89f30c92101420183f9160201ec03e889d12c2064c87f8294a22f1db43b98a070ee2282c366865d120a0144425805310f244cc89789f30ca6192489d84ed082a445a89ec071000d44ee3b68773140e15143b88a0b0b4e06e489cc077226f03ec89ac7850eee44ae3cb81428d9b43ec366912b225143ee3b687711416193c20283ff06aa44cc87d5131811e001a366c76d0ee2282c4fe876f141a1bb456d876d0ee2282c4fe859f0ede283437687630e32207c3bb87850ee6281c366867f13ee1a044b089f30ca61924897912709da11dc609512780ee026c42581bb224d1b364f9876d0ee2282c3b98a070ede28343b18ad7181e11b423b912f0d9a20443bb881f226644c44fe86ed0b3e1c62899c35306aa24140298878a26327cc56b8c0f08ee44a2366c9f30eda1dcc50387630ca6192432086d30d9a14f429b85450d4227dc4fd884b09da03f4296512f85de0bc44828051109544b6327840507fe052a895c9f30eda1dcc503876f141a) (ReplayFast.packedGroup 6 0x502490c6ef2075059e3b6876f14f2059c3b88a7707fe0fe4193911b13ad2376012800691570ffc1fc832490bb11dc20f48278ee61dc4113867282c7058c0b390d70eda1dbc53c877314e61924202840307f20a644bc8681220a209c42e817d1156064c03780070032058c0b390d70ee61db4539876f14f20fe4201829912f21a048828649080a209c42e817d1156064c037800716022e541ff8ad701d22c8c010823517620804490482782ce435c3b9876d14e61dbc53c83f908060a644bc8681220a058c32984050216041c136c06b2031058e136816721ae1db43b78a790ee629cc3b88649080a100c1fc8163104e0a644bc868116022b5c0ca88ab00f2217443fc043008a19ea413c16304da19640b390d70ee21db453b876f14f21dcc53987630c9e10141ff80770012282c56b8aaf02961a0443f89790b4e0d54049871910ba209c178854501f61f363be878a82c7059c86b876d0ede29e43b98a730c9e10141ff83f90056058c0a5887f0f9a2174049809112f222ac3408b3b023e281a3e6c7710eda29dc20283ff0056193c0b1814b10fe004486b876f14f21dcc539802f0f9a25e404e88ab11ba275c377811f168523761fc816707fe0c923e6c681081e2fb20b1c02b07fe100c0b3876d0f9a248411a80030002435c3b78a790ee629cc3298649080a0fe414c810b12f221743409105160201e407488ab1646064c160824d02c6036a3e6c77103f64344136c16721ae1dc43b68a770ee629cc20183f904da0a643e689210cba237487380090126291c56a803110b923763b8876d14ee1dcc53987cd124219740b38b9321ae09b44cc8007004a2ebc100801915a920b60168ad48f9b059c86b826d13320fe4201829907fe08ec11b87c580360dc6004800684db059c86b876d0ee229dc3b78a790ee629cc324840508060ffc1fc89790d02303c32d865d148e2484848823b00a2012c42e817d115609b488290ff032509b6054806500ce018c4f941678ee21db453b877314e6059c490865d21ae1dbc53c826d06e21cdc60743718ee21dcc0b3867284db1dc43b68a770ee629cc0b389210cba19cc6094167957601dc0e2876d0ee229dc3b78a790ee629cc3b18167148e150432d826d12f2074487a89d684db0bac340839f04da1b4c83c87c282cf2aec03b81c50eda1dbc53c877314e60dc4015805110ba06ec178854501f61e0c3ba87c302ce275c0e889790d020e7c13641678eda0dc4029887f00a221743b88a770ede29e4377816686e32aec007876d0ee229dc3b78a790ca61924202840307f20dc437789d703a21f040c880630152001c00f81088f83194c2028403015e02b4030810886e32aec0078077038a1dc43b68a770ede29e4329864f080a100c1ff837110ba042403087c1115602b42f583a103a2275c1a787c5023e27da3e2c1b70f991f063298403080a04240588abb00ee071486b876d0ede29e43b98a730ec619241fc809712f20bac340839f157209b43e087c50efe1de43d5882d03221d040a6862b033a069446e43719576003c324840507f2039c1b881d1015e02a440fc06303210dc63b6864f080a0ffc4eb89f702cf1dc43b68a77069e1dbc53c839b0ee629cc17881bb01ce2aec00781c50ec6192420283f90b4e424c08f88ab0322018c0548277222e1dd43e5832102ce0f9c3e98777103e442a0b3c76d02ce23740b183711441059e3b683bf078e28844d890e302cd445e3b8876d14ee0d3c3b1881d22171c6432c9091000d424e3b8876d14ee169c1a7876f14f20e6c0dd81c506461f2c3ba91249577071486b87710eda29dc3b78a790ee629cc3278649080a100c1ff83f91576196432d865d148e2484888885d222e06ec885829503a2275c1cd81951156424c11c814b10fe404c08f8b410d8e2cea849c34f0056014c43f85a7023e051419190930f294246329864f08060ffc01f9090a2171db43b88a770ee629cc55d865b148e1974490911110ba435c3b78a790c9210141fc89790d022c0403c910aa22f1db43b88a770ee629cc55d865b148e1974490911110ba435c3b78a790c9210141fc86ef13ae07440ea897902fa442a888c653080a100c028810aa217065445551098ee243463b98672957743443b687710ee6192420283f9032a22ac339876d1576275c86890d70ede29e43b98a730ca6101420181d103aa08c44bc810b02fa2172880c7730ee2087c33950fb97620d0c866c33b00792aee3b8876d14ee1dbc53c86ef15760e6c868877314e6194c20284030ce619c40fd8231043e11140858bb510ba07940f382f1081e43345f8842f08c62ff2868d0d70eda1dbc53c8c0f159f1cdc6094a6f97b604445b84a0d8042001a505c7710eda29dc3b78a7907fe0fe43778a07865e275a4ffc7a110561e524fec779102527de0a5887e93eb031c00349f38eda1dbc53c86490c820fe41f8838b0bae2736510872914dd266620183f905320194148417d82fa095c3408079015e2c024b0c7730ee2304c5cc82310cf524165688acf08962b523f0c8150fc121e601c80069097004c366c00d0475045620183ff046e08e4062c00b203100f63b987710ede1db43b1864f0c9228345038a0b018a27d42a085a30cb600f4366896105d61a0436988110eee1f7c08a899908b9045648280770eda045443c80c513ea194c20284030056))) (q (ReplayFast.packedGroup 6 0x3cc3b9876d05da0ba417189351316271c023908b0496001a077c7730eda013c029886305da24d2075c7d10f5a1e543b7876d0ee62aac1d081b701e61dc455487630ca61014201834f0426220c38a862d0b322a5c094812f11da00f41e283e7034602c4083886301de1dcc3b683e301d6068c09488ec81df1db43b9877115521c542d18a5f0b322a5c31687950426220c1a787d10f5a1dbc55583a1036e03cc3b18129025e23b401e83c507ce068c17680ef126a014c55e47158eda1dcc3b88aa90f2a084c441834f0ede2aac3778311103a1e0c0db87630c9e10141ff87190f7604940a59103152200ac3bf80070e2a233c4318b45124203ea5a2c0f30ee61db429f854302c6297c20a8b0c924300ac07987730eda100c1fc83f105da0ba417189351316271c029824b14be0a3c2a1909301ea02c416948cf809a013c48f4715880a1db43b9877115521e5410988830f760d3c3b78aab0dde1d8c40e87150fa21eb41d081b701e6194c201817f01da2a5c094812f11da00f41e2819b07ce02c407588ce81db20043d6876f0eda1dcc55585eb036e03cc3b88aa90ec6194c20284030e0200f409388ed0c1e18e40ce80b101da233e08388628f771db43b8877315521dbc55586ef16851dfe0248047123d084e1a781b70b4e047c0a040f38ede1db43b98aab0ee22aa403b877f110606e42d383550426279c8a88649080a0fe40c8892101e643aa192cb451685084e3b9877122a619cc3b9876d22a60c948ac8935115607148a681e101e61db43b8877315521dfc44183550b4e06e44678863005a0bb40a182130f3220543dd48cf8ca6101420188ce864b454c49080f30efe0ffc1fc8055064a454c49080f322b945668a99159124203cc3bf86530c9e0ffc1fc848700aa0c948aec08703b543460dc90d0a2b70ffc1fc8328a2b32484079877f00b627da8a9c76d0ee6454c079877f07fe0fe419281c503a2262c099876f0eda1dcc555839f1242454c476914d01e61dc4554877f11060d540dc80770ec60fe41f881eb138e0f1c16f83e70fa21dd43e18269047a08fc51c8385a1d60e128abc3e702861f4c8aac8210f2d24863b687731241454e51080f30eda1dcc00389218022003c3bf88830ede2aac3b88aa90c9e19241ff83f9124144d689a8bfca2a322dc2f5811f224227fc0a0514f8fa60f9a510c40500c228828a6c0f3229e4534003514f8ee61dfc3b8840307fe003c004823513ee19cc87349218af20cbc548892113cd45363b7876d0ee62aac324864107f20fc4032806300ce0e2c2eb8a390e522a7a8a5c7730eda1af2895c5210d81207e3b9876d08060fc405882a505a6271a079c0f3003e194c202840300320422079c01901e51de63b9876d0ca6428c36040f381e61db43b988630ca6100c1ff8027103e297c2a1801f0bc608e448281ed21461de240fc01f0ee603cc013864f0ca611fc00280010c82100c1ff83f1103e1de429390a3099e07b416980a904ee08d23bcc0f30eda1dcc431877115521dfc44185a7037201dc3b78aab0ec62a1c4cc89c70d8202dc1718b25163a03dc27e84f70f0e2c7c3bc84cf100a059c2f3863893331dcc3b6840307e207b43bbc6bb05b503ce3b6877310c60014000877f110606e403b8935005a0bb400c89f713321ddc3c280fb01e614e40588a87214a207a4ccc02d0eda1dc43b98aa906aa169c0dc912a8ef706e4412877b133145262e28a9e903f1db43b986530806101408488630c9e190429c85430a7e2a1c52f81670a4e133c23f477fa206451403b87730eda10141fc83f1000e0194030806300ce207c86488b711da452401e812f152e183c3bf815122951eae1558bb28eff1dbc3b6877315560e842f581b707f20fc40c3879f0efe1eac0cf83bf22970e2c51c51498ede1db43b98aab074217ac0db86490c820f148a581870f3e1dfc3d5819f0c1245228a5c76d0ee6192432081532293175c54f51478dde0ca44f351458c9e10141ff80090295207e324840507f2207a586c7730eda194c324840508060fe4272849900da01c424b8a9f020e064c8648a8710c622dc47680b502a62c328a1c8090f35450617286d2a01f44e489f844b201e2eba89fcbab177a0a9c5fd513b854e2b1a89ccbbb17de0a9c5d4513595b611345f8513380da2832539c65f14e544be3b9876d059e1af2893cbf7180213dc60851258dde0d3c50386310e3144861d08188940f1bbc8904905940e24145f3845117d52abe338803f0ce5247e3b9876d123e196c557491f8ee61db448f8a5ea23f100c1ff90a8905b1974416511da1f61ffa88dc63922331e5c4108802a22f1de43c3510b89ee2a2a406c80d21f720c43d550f580e6001a868c14513fe0622849c21d03b9288603190c8810f021c0034a07920a115450349f38ee61dbc3b689f314422aaa505c40307f20a644f98a0aa0f301cc14a503b80ce001a55dcbdd18360ffc1f890fa955f198449a4a7797e612c4606491f8cba247a539c03115a9291e3b7876d0ee22ab43b98aab0ca6193c2438a650cb600bc56a4a218d06263a505c76f0eda1dcc5558653080a100c1fc810b0532219c4c7807d0d062c024f9c7730eda27ca503c44d17ed27de3b987710cf61db45548883126a297c330803315a927ce33f86851315275e3b987710ca6193c23f867093630e2412a49998f36) (q (ReplayFast.packedGroup 6 0x3ac3b7876d0d0201e445c477d801a119420f477590121e9a1e2c3c5116a229c0af888e878b0f1446a815314651d0657f8b7102fe2ce238ac515094918b620a84ec8ae715cc1be837f1771183e3be87b48ae72d4c1bd8b5a86471dcc3b781670d3e27cc19144c1a0fa1b4a1f1c0eb0ee21db451e865d12250f160ac815111d50f0e1bf824486471db420183f916020a54191883700fe210a191c07b00fa224a079cbaf182a0cec5ed40eb8ee61db4324840507f203cc0758195116d015e232805686431a7c4f98b0084d32db425b8ae6825b06dc09642138b3e06dc1aa8121025b05144ff8184824f02d459140ef851e1a62076c3f908060a3c3b9876f02ce1a7c4f9910481d71dbc3b68773155617ac3b88aa90ec60ffc1fc80eb0eea20a407680ef0cfa281c19789e681df04b407680eb0eea03cc3b9876d0ca6192420183ff07f20fc414c84ed09d2262c109826915d20984577807320de03bc0938a91082a297a134c2130eda1dcc07983f9080603b414c898b0c92194c09684e9080a01e4131826710c62e1c085807320dd084e3b6877301e60fe420180ed0532262c3248653025a13a42028b01220a01e4039886320de042a096c0ed01e61dcc3b6840307f2059c86b8299131627cc03f8b0081db1dbc3b982130d2e1dcc3b6876f15561dc455483a101d61dd441485eb0ec6084c33e87410dda2a4409680ed001603cc20a8b0d2095084e09680ed001603ac3ba87ef0ede1db43b98aab0bd603cc3b88aa90ca6192420183f9042613b42748409082a2a44376859f0ae60484441805320de41e40ed42138ee61db43b78aab0ee22aa41ff83f9228e03b409680eb0eea059c00588290ede1db43b98aab074217ac07987630ca6101420183f90e8227cc14a821300f6218c083803b00d6001a109c0f3160904b6076800b01d61dd4414876f0eda1dcc55583a10bd603cc3b88aa90ec6194c3248a5f025a2a4437687410cfa108427681670337102c5f8416d8cfa194c324840307f201bc038829509d227cc0b3412d81da002c0e280eb0eea20a43e587c30ede1db43b98aab074217ac079877115521d8c20183f9025a084c10e816d13ce1bbc1a78a07023e0c8433e88832206001c134806900de066c14a898a84d31dbc3b687731556192432083f907e20e2451c872906fa0dec54f8b5300e6175a109c0ed001603cc3b9876d0ee22aa432984050806247c33d8aff003205fc02c8b7121ba041a0b6c0ed0016071407587750f861db43b981d1043a08c44c5819b0c9e19242bc841f02da04520cdc76f0eda1dcc55583a101e6194c2028403020e218c03c82e915da09a456f823d103d05b63b7877301e6194c324806d0d3213a2096c1c501d61dd43e5876f0eda1dcc55583a10ee22aa4096915b13cd058e0368006825b1bbc1a7832281db03ac3ba876f0eda1dcc55587711552058c37789e702da04b43b6877301d61dd407780ed152105b63b9876d01de2a443298403080a03cc08588630fce1dbc55585eb0c9e19241ff816d029615e44418409082a059c03d853f0336130a0b1c7730eda03ac3ba80ef152220a43d0876f15560e842f587630e8219f40b180ed02d9066e4f98abd03a200b449a416d8eda1dcc20283ff0c9e052c441811f13ce194c20180f30216218c52f89f7024e074403c898a82c71db43b9865308061014079810b10c61dbc55585eb036e1924890807b02c613b420a812d94be1db43b9865308061014079810b10c6193c1ff814b158200bc44140ef8eda1dcc3298403080a03cc085886310521fbc3d0876f15560e842f581b70ee22aa43b186490dda167c3a0867d01de44842b9807b081213b40b140ef8ee61db4327840507fe048407741278eda1dcc3298403080a03cc08588630c9e0ffc55e802f01df052c44140ed8eda1dcc3298403080a03cc085886301d61dd43f387a10ede2aac1d085eb036e19243209129081210540b3807b0a7e061c260814d0912175c8a440eb8ede1db43b98aab074206dc07987711552194c3278649080a100c3ca80eb13ce03b444185a706aa050c0a0802b0242042c5488863005a00bc49a8a5f115607140e8898b00f215e41748409082a059c29f87c681db2074079876d0ee21dcc55487630ca6101420180ef152e166409388630216233c026804f126a19ec1a98aff16721c5c0bf80ec824f1db43b88773155203bc54b80eb13ce04b4093835302da24d2093c76d0ee603ac4f380ef152e1f440db876f0eda1dcc55583a10ec604b41f388010c9e10141ff83f9029605b4093800b065d049e881840507fe193c0a580e700b2001c3b687710ee62aa42cc876f155617ac0db80f30ec6194c320812711da183c1e38639138e14fc29c8163150e2c34069849708ca149a093c7730eda19042028127007a0eec1e18a39138e033c869416d880a0ffc327814b0056440c3b687710ee62aa42cc88010f061dbc55585eb036e1d8c029804714be150c31c90cf01f2183c54f80b111da43240b68006825b03cc3b9876d0c9e10141ff82ed05d20b8c49a898b138e422c125814b008e10da077c76d0ee61f443b78aab074206dc3b88aa90ec604a4097812d11da00f41a483c507ce1db43b980eb13ce1eb40db80f30ee22aa4329864f080a100c1ff814b01de084c431804d020e233c33d80b116722bfc0bf819a8427) (ReplayFast.packedGroup 6 0xffc1fc804b0212219c04581270296065444288b9011a04840cc8a930f6a42fc2428a79220201ec003879d06421de486b824b21811ed6045876d0ede194c2018405009604244338771155a03ac532865b0bc62c8456a80e915fd1e6e3b987710c9e11fc53286711209049e045876d0ede194c201840500960424433864f0c920ffc1fc814b032a221445c812700260664046cae3158203a4584408b80961ddc3b7876d080a19041f8808b11de06c404690ea81171dbc3b6808b117201dc3298403080a012c08488670ee22ab4075864f07fe052c442808d024e10243bf8a65090a1e6c016893b0c662c2459a80b520b51e6e025876d0ede194c20184050212219c04588b9024e193c0758771155a01dc1ff814b110a10243bf8a65090a02343b98ac10c6619ca3bfc5a70a8a0bc40dd865b005e03ec22e878b0fb61f92093c76d0ede10141ff864f02962214329864908fe15e45328a93005e0484560408d8ede1db4329864f0022003c23f88ab226a2992045c7770ede1db409388ef0116023400341278eee1dbc3b684050c820fc40d890eb011b004404f809d0f7e263a045c76d0ede194c20184050096042443380eb0ee61904033808b011a149c4c7869f14f22a3434181268287101432483f90f69012e3b7876d0ee22ab4075802b0286196c32e8a6512760bbc0298051110a219c0dc83550b4e151402591368c671dbc3b683ff07f222e4090811f152627a420a832f03a202ba025c76d0ede03ac3b88aad0286196c532865d127601444338053110a012c329864f0cb211f4177802b0eee101432483f900ee18cc10e879d0d421dfc0ca88b900f2047c4c781d113d11dfe03b80eb0a8a1dbc3b68771155a22142d3835503721d8c0a2879b1012205c36786d311721dfc03d898f14f2074420a89e915261bc45a146d3880a19241fc819302da001a319c07701d61db43b78771155a050c32d8a650cba24ec02988850cb20664192c76f0eda1dc41928aac83331dbc3b684050c920ffc1fc8195065e22e408f89e882871dbc3b68771155a06643dd819905de050c23b86330eda1dbc4418867037600ac47688090f1203e407d86d3102620544118771155a1d8c489893b00a608c444285a711561c62369c07701d61dbc3b687630ca6192436886d3116e19f43e18be6922707ec88448ed8eda1dbc44188670332050c23b863305de00ac3b88aad01d61d8c3de88170da21a843ce81e1044e24ec1a98214910706640a184770eee1dbc3b684050ca6100c0228107103e1efc043898e8f7f1db43b78a7901d61dcc12b86830d3e30645f68863167518de09085e521a118ce015876f0eda1dc455680eb080a194c3278649080618dc31985450a7a219c53c810700a2013c04d809900ee24ec442898f11720d4c1ce90d10242220a0a1c19905de03ac3b7876d0ec61014329864f0c82100c590847d17ee22dc0a186d10a8a14dc29e8867151a29e408384cf0a4d050e0cc8c1305de00ac3b7876d0ee22ab41ff83f91026206440a87db0f7e050c442805312760d4c10b81c5119f2ce4197831f13d1050e3cc8ab70ede1db43b88aad06aa169c0a142ef81d61dbc3b682ef05e224ec0288866833300ac3b7876d0ee22ab4075876314ca15042d18199110a178c6098b2117ee2ce4431845d0fc6202440b88b70da24034178893b009a219a45bc76f0eda194c32086a10a0214b454648638ede1db43278649081215b4441479d8ca6190420183f110c506663b7876d0ee22ab453285a301d6150401587730ec606e41aa81430f361e7440487db104a1f9438c845d0812066433d823111571dbc3b68771155a193c32483ff07f20cbc2bc84ff93d21bc454941998ede1db43b88aad0ec60d5453285a3005606e40a1879b101203ac2a0879d0fb61f9422d880b102e1014329864107e22c844558639033213fc4778a8d0362149c29680710baa1a8425186cb0cfa41ba0cccb210ede1db432986410c2618240cc8a8d154a2dc42ea8526915703ac3b7876d14ca15040158771155a168c0dc835502861e743ed87e508ba10243b1879b1012209438c864f0c9215ac44148a798322e5418f8b3a8eef00643bb48838af22a4a431c52d05b6220a3bbc02701d61dbc3b68771155a1ddc532865b0ca619044538b2117ee218c600852709f22a32453c7770bc5220e3b7876d151a03ac4e586a7114d218e3b6876f0ca6100c202810910ce03ac3b88aad0eee299432d800116422b5448280e9083e133c57f47778ee61dbc3b686530c82220c433877709de10d429380192146220c3b987710ca6193c20183ff07e2121423f867303da08d416988631156416c45acad101d22bea455c001000a09dc26780a890c7416c58e47778eda1dbc44188670ee6100c1f88a8d10c600943bb88a78ede1db4546877313961b0405b8b249127205c447c8090f11220e2028653080640c2431c76f0eda03ac20183f10d421a9c4e5802505b5210e3b98771080a194c2018109007600e433d483785e2151407b482d8372050a414c591000e288409a481f8112001a3f7c5dd21091f4603183708f9720b449d47c78ede1db420286530c9e100c2438a4714ca219c482802302111f0e25e84ed14f11eee1a983551276014c44247b5a1d606423d3ca7314c91e861308b928f2b164409a43218ee61dbc19081668eff)))) (q (q (ReplayFast.packedGroup 6 0x26407688850af202340938a93032a22e409289e9065e002c21b40ed81da049e0258099002e01fc035803f1686001c00588aa81db00fc3b7876d080a193c32483f90af202340764099807e1dbc3b68771155a1014329864f0c92100c1fc808d0216219c0dd912d110a0d542d3809910421e5c0a0857901db065419240998eda1dbc3298403080a02340858867007e291c32c80eb0a8a0bc40dd804b01621d8c32786490f0a204407c8837224600bc016867d14ca24ec276847f14f206640118a0b03a6049a03fc04b003e01fc076901700950236076804b00c240643b7876d0c9e00fc3248579152603b40258061080a194c1ff814b110a023445c8121000e2cbc560802308fe2cd42268a64811b0ffc3b6876f0c9e00fc324857915261dc455681430de227a4202814b110a1b4c076804b00c201dc329800700461f1c23f8a6513f602344c7886701321efa0a1c76d0ede10141ff864f0296221401f86490af22a4c076804b07f22d0c09088b90322007c87540ed807e002400786d280ff00fc3b7876d08060fe40a1807f00160a3c455898f17322c1412f8bc680ff1924329803f00fe1394025806d2032050a03fc04b0286005c3b7876d080a192420183f914f2435c14a898f064203b403f800b117243740c9441998220a9c5d741438ede1db43b984050ca6100c1fc810b10ce050c0cc8697052906663b6876f14f2263c03e83208287194c2018405021600fc025876f0ee6193c32483f907e21394276806d0286008c28a80df21da0b5421f8487220203ba0a1c76d0ede194c3cd803f809602c43b7876d01d61dcc3b88763080a194c327864908060ffc1fc803f0cb2116c0cc814300c201a4035806d032622e40db84ff0216219c17885450e8219f4891881710121e2407c883700f629e420c814b110a00bc0908a65217e2a4a3a0c6530c92100c1fc829509d20c8a27fc4770ce110660258199028601845718b430ede1db4324806907f210140c988b900d600fc22d8771155a194c327840307fe042c0a58ac110ce2214016802f00f601e449d8a6514f2263c85f908b09fd06663b7876d0ee22ab420286530c9e192420183ff07f200340088013032a042c197814b1172219c4f48885023e2d0c56086f1005e2a4c20c8a6482874084025403f8ede1db43b88aad01d6194c3278143033200fc32d865d14ca24ec0b6d10f090900fe01f81990286012c329864f02da004c21082ef800e005c242403f8332012c01f816d0026408201fc19902861dbc3b68771155a03ac329864f0cb61974532893b090a106401f80068333050c02580b10ede1db43b88aad01d61014329864f0c920fe4030806900d6064c45c81b70e82196c32e8a6512761214028802b05de014c43388850a8a0d542d380f90f0e20543cc81450242047c0cc8a9313d210540e883228e831dbc3b68649009601841fc84050e81050e025876f0eda1dc455680eb080a19241fc80230286299432d877720d2001c3a0c06903261d0445c4777801a004c3bb478b85820952192ca93024222e20a1c46507fe100c3b6876f0ee22ab4075878b0cba24ec02580230eee004c20286530c9e19241fc9069000e042c034806b032622e40a58325110a048408f8a93028627a23c5cc130ede1db41ff83f916720ca45ed831913d11dde3b7876d0ee22ab4075840307fe08ec49d865d02d9116e3b98771208d022e14784e50d3d012e045804b08b61ddc23684630da51dfe03280068da71dbc3b684050c9e19241ff83f9065e052c455857913d222143698b428eef116c045804b0ede1db43b88aad01d6193c324840307fe0fe4197816d13d2197449d823b08ca014c1928579110a1b4e0918a928c670c5c4f4445b81161dbc3b68771155a03ac532865b0bc605b66098b930ede1db41ff83f9119d050e20a911f0645049e03b876f0eda194c324867d0da613b445c807b14f1022e0e2804b0eee1dbc3b68771155a03ac20286530806022c4338109020e002c0a18a650cb62584093881f083d050e3b7876d0ee22ab4075846508da0144093893b0cba304a045c04b0ede1db43b88aad01d61014327864907f2022c0058143032a22e40b6846508da15e40938a9318262d0c58281250cba01e44f4893b03a2263a0b6c76f0eda0fe432484050116002c0a18195117200ac075854501ce012c21287770ee22ab43b18a6500b2196c2d182310e82116c3f18007101205b440b9122828700ac075854505e206ec02584250ede1db43b88aad00ee03ec3c587db0fca050c532865b0b46116a0a1c04b0eee1dbc3b68771155a03ac232846d024e304c32e893b00a620a2093c76f0eda1dc4556864f0c9215e454983ff07f2050a045c04b0ede1db43b88aad0c9e19241ff83f9011601dc007808d14ca049c5a1832508c615e454981438de20ca44f441278ede1db403b808d14ca10141ff864f02962214073804b0eee1dc455680eb0c92050c45c8121152615e423186330f9502363b6876f080a0ffc327814b110a1dc455680eb005e1dfc56d88631581022e3b6876f080a0ffc327814b110a0714075864907f2065404688b90242047c54989e90af2022c03c807b131e29e40e88415127644243d3408b88121dbc3b68771155a03ac1ff83f1157a1dfc0168a6512761054846832080971ddc3b7876d080a194c32786490806) (q (ReplayFast.packedGroup 6 0x794101820703d2007c4d7800681e7192432085d70ca626dc29281e113d243e41f883ff0686100c49a80f31552292c14d82db03ca23b4035801f0406081c27b8007134e0cec5ec4a4b936e07841f883ff068643e432486410bae24d455486530a4a27a412a806b13de2a7c47f8a4a95532f7c19d8c1e954b01ac0724a9f8c9219042eb86530a4a2e145948c0d11fe0abc2e289b2953b2fec5ff8bf7150e2a5e3a780ea952b06948784a9380d6094a50ec41708fd26de3b687730d7613bc8098771136e2eac82c8a1c94cb065c05f4a1d8eda1dcc35e82c9202626dc5d58a1d0ca61aec320852700e613bc5d785d5094610b4228844b158a29945d44a91889610324dbc76d0ee61aec27789b720b62a424dbc9b715232f4c0878b34936f0fe43248a910ca61db43b986bb0c821af4164852700e628742ea84a3049226dc0bc4a918ca61db43b986bb0c821af41648527143a17543b9876f0d321db435e829b20262a445498c1520c20792549c3f107fe0d0c3b8876f152600f437e8a010e4a2822549c93b06761c0c5348be283930c5c0e44a65a09e41ba50eca1d0eda1dcc35e82c920260fc41ff8343080a4324548857b14c92a463b687730d7613bc2184195832a04ca546cbbd1782112c5dd49c58ee21db454689c500792a3637e870313f1295e3b8876f14c21c9452b4a8797f61b1c5fc485b9266240c3b8876f10b5247632e891c90b7216c493865d0e4e2472525c7710eda40ac21848d98e1e1c2242dc8d9016a216a48bc773122e292c330865d1491292e3b987711506197c5254a81840e079a533c5d5094926de051832e91f31dcc3b888f9136e19744da4a5581d62a2c32e8928944f006c00349099266240c35189089417194c327841708f923f63b888fc922f1dcc3b88916924f1dc45058906921324cc3b8876f124e1c9c484865d144d24061fc83f1071523fe5338a5517f523f647e890111fe196c47a47ab8f560a941578bc48f571eac5cf4a7f880a193c1ff80010016247e0a5813492331dc448f891894e709841224a698e6e00fa533c4fb0a022fd2532c137220604ea496c4b10921247e3b8891f152a24b252ac4f9180926fe09a89bf01b5280e04982989233247c52a865d123126560d2899501b924c63b8876d01d62a8c32e8930926b24d4490876f007a24d43938a02945b1dcc3b780eb153a1c9c5164a4d8ee61dbc07587251509249e493865f1499297e81f8bf094a7243c20f4a4784921a6202fc7730eda017a476c76f0d6222dc49088ec94731d3c3994a3383f619ea514c4a70d2d288e5b88c011443171424949bfa28a10143298403137d06568a284050c920fe40ca4a1d96ce2f4a47ec7730ee223f2505c65d1429279e00f89e693d30fc41ff834317f62ffc5d589e917a527ee1f883ff068600f43a7906293ef04445be49f3951626dc3528a82923f1dcc48f49ab89de24e614d86c09267240c3b9877112561c9c4838a350cc2284a495c7730ee21dbc499491f92562a5452949038ee21db4075891f1272197c53149018cba197c4d548fb8ede1db448189010e4a23ea47ec9c311fa19844d449ef87e20ffc1a18b25161e2ca458b89e98e9e43324f3c1a50275271e35387730eda28943528a2a937f010408549bd86fe091a4d7c9a706762e2c0058acc934f2e6c0058adc932f00348254995880a193c1ff81330082052a4c7c76f0eda26ec4dc89258e4a124a48bc923124a196c48b49398ee21db448f89388f131dc43b68788930f1dcc3b889b7136a196c4d347898f12261c37f86fd1329261e3b687710f1200f438089be92e3007c0d280e492cf095c34c496187fe0fc41a180f3007924b632d892c928715ec2184933954e24cc3308a5c92772ec460d833b17b924d63b7803d13de1c944f849218e561ca401f4913916e2a04476c72714fd233e60b84f717f122e62538490916f1dbc3b68a2314561c9451448ab8ede059c50f87251435227e2588b609107250c3518940909f2bb41318bb08f971db44bf865309121924274877312e225ec4a086a510511d06392896a82fb122432483f9080a064c3a0865309d21dcc3b7864107e20e2c2eb88ab11061f2c134884f113e28740be8a1e84d312242e282688f971dcc3b787ca910722ac32984890c9213a43b7823f11061c9c4d748ab8912192432085d70ede22ac13485c50d5122ae24486490c82175c32984e9103d220e244837f04d1218e225840e90bb2c0c1318c1690532c0c25b8c16903f2594409c72b12e51f2e51688a1146205f4428426984d22dd2354c9670e4e261a353c6a90d4e03aa3e3c5c516f91f0e1bf8b7c8f7f2ecc10e8ad88f7702d405b88c68f6b059c3b9876f14ce1a8c4b8868114d11e9e26f869680bf269c52786a51491017602f800100b91e760db812106a205123cdc3b1065d1e5e17e81068f13265c81689bc8f0f1ab432e87068907156418281088903120432684828f0b0ed43a547778a8e42d2369c54f0bde195a368c76b0da113fe2ab8106886f17dc3a4432f837e0652192c00d10b90c862d5861f0a92195a0d1c40b0a76130a0ccc01f01b5050e31c911d0345049e0db839702b20612076c59b028102660dd807b0bd20622046c1b7073a01e40c4407f862e0c7c71f404b86aa169c31c9119028100fe1fc83ff0c92193c202876d0ede012c01f807f00d6) (ReplayFast.packedGroup 6 0x70c083418f837e063a0c9c1bf03251ba63b986e88dcf1dcc37346e58ee61b92371c7730dc5052e0e0814a8e471dc439147218ee21c8238fc7710e3d1c763b8871c836306f40d847618eda1d823afc76d0ebd1d763b6875c8eb71db43ad474b8ede1d2a3a4c76f0e911d1e3b787468e8b1dbc3a2493580ca27da241c1c309051f4e03984a48f73011c5de4215842a0f9c3e988210f71247e27786be8fb30f9c31c909d0fb1242613082428f9f1f3c1f348b587ce1f6c3ec487f834a0372413c5bf152919e6290852f8046110a294c06101fa02a2202c20303cd0b76034897085af14bc31f852882db0b5c1f682dc81e712c4207404781e626dc3b9876f0eda101432986410806011c43f852d02da2c745fd8bff0e9e00fc41388b702122ff439b8bf90d2e413c26f88ff116a217a0b6c6410ca626dc43f852d008e03cc1fc83f102da01cc533838904aa19e40f591088cf303cc023816d00e6190432989b710fe14b42508403220228ac1fc83f114ce0e241298299099e028412a86791332001a33cc0f30ee61dc4329864f0cf207dc00d847e916f209c4eb416d808e190432989b710fe14b44848935121a247c1fc83f102da158c0378389116d247e01280f3080a193c32083ff07e2209c0b6806f0362247a49ac6410ca626dc2968b2511fe26dc0799101172e30145ef86490c820ffc1fc816d064e307403783170bae1f1c4ed416d804a001c07991010ee61dc420183f90ce219cc41389d702da07ac00890d7149924264db887f008e00940fb80f3044e24242bd8935121a1dcc3b88671088a10a249ac87f136e2c9447f84309213101432783ff029604e243fc04701e601ac0108007134e0b040358909026221fa023c9b713d226dc329864108060fe41f8893500e6011c29682db14ce26c2023c93500e627142528563126a01cc4e28a6707f20fc41c4825307fe0d0c0798403003e442409c8007008e074c11a49c587e20ffc1a1893500e60fe44e285d50712095406b80d90ac604ea4e2c93500e603cc3b98771143924d64db893513de23fc82d80f2932b2aa45d949358ca626dc32085250c920ffc1f8806b068624d44ca85d68f9320c43e4493587e20ffc1a1806b0ca626dc3208525132a194c4db86410a4a24d44e283f107f20e2453789fb0676293c5d64a6f981a293e27b88b6938b0fc41ff834317ca2f6427b89c5086124d61f883ff068601ac32989b70c8214941fc8bb3155224d41c48995803e26540034a4d8532094243fc7730ee21014329840304a20664049887f021528ae3b987710ca6193c2668671104e11fa50ec4a3003e4424003867102db194c327910f143903ce0b680f3163a190432989b70a5a2fec5fb864f17fe2a743a79049171e28ac47f80730942129426685bf08fa240c0fd873303960dac525c25704a528ae5fb87710eda2a2c3878bfc81e703cc0b68bab00420b040fa81fb00d6094412b89b7153a41240e58b8e944b01ac160802101c91e2e035878a937f01cc12a4929894a05bc0724909858209541fc83f1137e0e2242dc47d049b0034242416d936e1db420286530c9e19041fc83f110b605b4039824d144a0e2412a8253058214b40d884a5094224a423e80250ac604ec0f5890917b630545b88b210e9e0df42808a2a9253194c32784cd121e001c00d84850ac21082483c7710eda03ac545865b149d093607986530c9e100c1ff8baf176e1d3c07586c71762412411b8903209e11f20b6c6490c8224a432989b70a4a216c0798907049a243445b85d700de16fc0b6849318010936035824c925303cc42d8653136e1904292890707f20fc41c489f9121a250c4db885b01e6194c3208525120e0fe41f8838913f224340378025000e05b46008c150e9e24a4505c5bf092524a63b68771151600fc1ff83f90aca40dc1938c130dde278a0b6c7730ede05b43a78c0d0926123c52684a70d8e41420b6c7710eda194c32780eb1516197432d892902da293a4fbc27f04a5243647f84f7163d241e3b8876d175e2edc5d6874f09ee2a2c3878bb490b703cc4db86530c820fe41f88bb3182227dc0398a2507120954160852d094a158c07989b7176630444fb807307f20fc4512838904aa0b0412986410ca614b4250890d080a06c45928bdf16fa0df4012813b000e07ac50589071266245c32f885a944b01cc4db86530c82100c1ff8a670a5a0b0401089a7137e09440fa80070262074c51249f7936e2f7c4fb89b7180a194c320852500de27e459288ff1286307c24985bf11ba2f7c3b883ff07f2159460e90370e1e2e5c193831713bd289611d8a018086036a126c4050ca6100c160802101be09340fa80070126010c08549bf858200840d289bf000d27e603782c112e1269e160802103f1244e32f890691db080c0e448b7916e2484476419581d61dcc3b7819491db1dbc3b68912832b28943938a8481e703cc03781e1136e194c32083ff07e20d0c4768a670baa14b400f81a5000e06540ba48ed8ca626dc320852503c227a407988ed134e305460684f7085a415c4d7c4a7091d269e0f083f107fe0d0c3b8876d0e9e258401e833b17c62f64387910a91db194c4db86410a4a07841f883ff06861dc43b78c11183e3074554870f007a27e450488ff0e4a27bc500856313cd03ce87c81e1136e0fc420180f300e6095414d82db14de))) (q (ReplayFast.packedGroup 6 0x103c5f7405f8ee61db402f86a713521a8c4d648f791ee2dc65f78bfb10c6304247bc21d03f6011c47b8bc1175e10640f248f7843a07ec47b86a71337011c1218bbb1016103a48dd04f008e1dcc3b8876f0ca6193c20183f90ce21a6434b867308fe1354118828e91eb097c0e54115a09e23d43208653229614b403680470ee61dbc20183f90d321a5c26a828f03a6045400348f791ee1ee4401824291ef10b4415844b03ca2ea208ac021022923d68e586410ca6452c296806d09de011c327847d23a207d44cd906712362f0420c88f711ea2dc4482491b8c9e194c23e877311fa240c41586a51235419e5f78bfb207e30424cdc0470c82194c8a5852d23a2435c8e5899b00da2dc626a87730ede100c1fc90670d31266e02381f50c9e194c23e806d22961dcc3b789050d321a5c87b80db034a266c2078ba89337473c89d890117822dc420c837f1335474632986412296007c296513b91fa081c89d51cf95b230441038bb2a39b1dcc3b7869f08060fc487684a104960b628e5c4a721ad0f960dd88010ffe445c8aa80f907ca05128e4c6450c7a16d42d790aea38f004c20f51c587620a528e1c2f90dcd470601481f887b70f6c0d851bf80a60d940a54b1b8d8e1a2a58ccb191636195a8dec70f0cc946ee2228674a373039406e91b785ee042a8dac70d0e112ca614d8b28a36716bc0a551b18d8e198c37e86aaa2c3458412151af854a462a8d6c263048946ae19d81e6a353044476951a7821e37ea8d2c4230ace1bea80cc2572031468e8cf8f4ca3430fd41fd8328a33f044474e519d85f60a528cdcf53021e38828ccc3ab05e6101a8cbc21d03b546562bd8704a3271c3c33451918e1e1bda8c7d02303b5462e811918aa2d7004c8b58303083e46362a890b8a317076c8c4c2570485461e25b84b11a55461625b84b11a25460e0ee81db06ae0eac194518185fe1b9a8bfc31103b945f66b8844d186145ee6d7844d186945e619881e6a2ef095c122517589f2123a8b9c44d18dd45c62a5843ea2df087c0fa516d88aa03ca8b5c0130dd60c0c17f81daa02f003c80b51698ada40528b3c26301054596118846d0ce9458e222857b0881458624786830d5d457e23b908895bf2b7c24940af815e000c055515d8b2242d28acc1eb15cd454e1ae8720a2a3142c233843ea29b13e4537ca6f0859452678c9147821e38428a0c10f19a944fe788810f1c1144de14d81e8a26b3bd4896c10f1c0144a62b38412a24b118c20f51238962123c890c4ef13d144762c88440968711145a1511986ce1c82885c2330e41440e22e87e11001310e62190db185d43e6008841ea1e308940fa50e1844a0cfc0fb50d389ee123a867c5510dcd43362a586e6a1931b1c33350c1857a088611081f4a17f1c3433950bb804a07d285ac02920b1428e22f843ea13b118c21f50938a9a1492846c2010395422e1558242a113003421050878022108a842c4f7086141f627b8428a0f31c3c33150758f660f9a839c4ef05b941be84d8832a0c7018c8255061854a07a219ec33d066e1f6282cc4630881415e2d68720a0a30c5c0e7503d840e079281bc4450ace1082818c20103c940b61528242a0571144217500f8026095c807901983f6076a807c4a70d06107c2228666a01b115463541d7843a075a5dec70f0df12ee60348b9f834a06625ccc5ff076a0cba5c9c2bd043207d25c2c4dd08452df625b8b6781d2020a5b0c26116692d6e1308ac496a711342174b398a962ce25a2c74d0d852d0e54e843e96730c0c85c4b358422072a594c33103f12c5e0fd81f4961b0b3c0fa4b09887e2ba6222840e95cf07e4571c29b04852b7e277843e95b70a6c36286be95ab06c409d4ad18962123a562c1cb048607ec560c29b03e92af6031903c8d930e9414a425b8d92096c3454aab8026108a554c263096e1a3254fc027149d2a76277848e951b004c0ef4a6f891e1114253841e94cf12dc2474a4f801e43aa526c74d0e0928ae01390ea943b13e42184a078d9e24a64fe880082fb08f40be490d836e421a0c1c1b7030520c60388928809706e4025482b808e403a410c6a1121918de2d086368427179410948158ed24492405c047151920260388a668f3b16843ce40ed837203b20d1c5e1034520163b48a069007011c89f47db8ed6450238cc7690e311c5e3b48716830f06dc0c34185836e06120c4c1b7031103d60dd80f481f706ec07d40f7837603da365c76b0d9505160dc8144827f06e409f414183720502367c76b0d9d1e4e3ed87928f531f6c3d447f990121fe23f1c8090fc51ece40487b28fd320543f4479190421e423fbc8210fed1fc641087f08fbf20843ef478f90561e3a3f3c82b0fcd044e41881128ffb20c43fe4639901618e2400c8050c711ffe40186388faf200431c47d58ffe18e21f3c7d707cd1e363ea83e682271e34089478f8f1e044a3c8c79102251e4e3c981128f371d3c358419d836a06720cfc1b5033d06860da81a081f306ec07c409d813a1e6a3bbc6190eed10de3b784368f0b1dbc3c2479783861e5a27fc1c309fd27ee0098420906f06ec41b41278bbe049a4fbc76b224527be005909293d3009c87049db8b6242fa4ebc1bd21a527162a790ba936f003c83a49b186be42224b8c6a720e5042e0e1810a820b070c08241038386040a084c1c3021106460df8190820f) (q (ReplayFast.packedGroup 6 0x193c324864109aa25fc58c82ab177609e40e58b8c91f70c5c187403d8f1226740b887730ede1a6434b81152296194c32786490c820fe41f8803d22722ea413f82af09ca2c640398515004609544188388807b1dbc3b98697022a116c266899302e21e2435384a70ee20ffc1f88343007a1a944d888fb17b22eb4600833b0e1e281247dc1710ede1dcc47d8696807b0ffc1f883430d4e258401e8027134226c62478c0c93431c3c382857b0882111433481e3091e2eb24c9c76f0ee61a5c4ce8bf1099a301c0b888fb8f121a9c4d746cd88060ffc4fd86cd08411e263b787730d2e23ec26681150f1200a48a586530c9219042c889e9088214ac20a8417221a42ba47dc99d02e223ec3a78bf291f704543c4802903ea26743b9876f0d321dc43b6803f13922fc437789b113251e261ff83f1068604542c88115004e26743b787730d2e452c32986490c82100c1ff84430f1211045f98bb708ca105c266845b15ba08e42958c15040e44342eb88fa933b045401389a0902b26743b9876d102a26924d0c76f0ee61a5c2538115130f1644574844092ff01b428a80df222210fa47cc51513d122d63a78bc8915b074c0059109090d220e2728881814244c240ac6a31341200e24b80068f4f1d3c60a4171a296436208ad14b0ee61dc40b8867303f604543d38bb3132a079a3f1c8ff20b51e9e023877302e21dbc20183f922021e9c077411582e21dcc08a86532296190429280470ede100c1fc87e3102a200c880828f0d3e203c25390d30f722e3c12f8afa900705c43b987710ce21f8c33981fb088a2204216914b02e21dcc3b8867303f61f8c08a88810ca61904292880291031a9c27b81e51755216627d84f71639208615582a7161d200e401898e902b1dc43b981710ce619c408a86532296190429280470f4e2084118902f10b241c440a82a890b305c43b987710ce219cc3d388210ca6452c32081150a4a40bc023840307fe0fe41f88b9d161e0aac4e148218ee61dbc329864f08060ffc23f823509be0a2c34f47a78ee605c43b787a7116d1f8e1fc8047022a05c43f1840321fa0a3c5fa87710ee619c42228653229619042928815175a22dc4158821085920ae0109068902b1dc43b9867308060ffc0f0905b046a40bc410480f8ee61db444147e3808e2efc3b887730ce607ec8808bad0f7f0a9c0f24171822a194c8a586410a4a011c3b9876f08060fe40b88bbf180a1efc34c8257051e1f8c0ca8bad0fcf0a9c12147e397ea3004329864f15a61214228805e8f7f20ac3b9876f0f4d05c68a581711822011c41586530c82045429287e3000600144078b2511fe1f9c40a8abd0f7e26a43d588f88f7f452c01580470f7d206612f8ac48f7f2f143b9876f08060fe434c828f235e1efa40ac7730ede1e9c03a480f901e1f8a408c4a70d3d203e8a5817100d240ca3f1c1710fc6007c000914b182220ac3298641022a14940238b2511fe1f9c00d87ab130e424447c47e7964a30445fd86530c9e100c2428ad90212107c22884df10b203a458147e3a29605c4608882b0ca6190408a85250c9e100c1ff87e3164a23fc003800d0026121411d89168fc7452c41586530c820454292864f0fc640bc00884df090a107a3f1c6532296190408a852501be100c829810a82e305c435384f70553270c3dc4195843a26a20b8c19502e20a7e21687b882e305c4329914b0c82045429289710c9e065402f848510561dc43b6829f135210644928a54853f0aac14f82a90ca6452c32081150a4a25c401584090cfa1db40288053124a03ac42f87e30a8a01dc26f80f902ce1e0c2f387e709851f8e3b8876d0ec619241fc80eb1516217c44081bb0a8a03e41aa888f07ce0e8419788ac82e320ac329864f2296190408a8525032a017c242800d008e1f8c47c90910ede26e43b689bb07f20fc43938725133a26cc1c58171000d1f8e02387e2832b0454329914b0c821494023844516e213dc0ca89870fc7270c5e0419596e213dc41584090ca6452c32081150a4a011c5ff8bc108320aac590802103ea06540238bc1053e0aa455b89710cfa1dc43b687630c9e0ffc2a086a50fb62a2c40b8819101e20442d187e321e6426c22e88150056278c88f814b12fe22041cf8355116906561fc83f1070e06525ffc6532296190408a852512e22dc427b8445120f24944834b71888a194c8a58641022a14945fb8b71120e1d3c5ff4b718f721a9c4e1c7730ede419a4a3c6a70ee61dc43b689c30d462722415c64f0ca611f48a58641022a14944a3805f101624143b9876f16e240bc415906792ce090a415c64f0ca611f48a58641022a14944a3805f10161924155882b1632112c5904b718ca604543b9876f0c9223f627286969057193c329847d2296190408a8525128e2fdc47e805f1016241402382ab10562c7410e902f0115251e08a914b17de30145fd8c110896251c5cb840f0ee61dbc25384b30d3e0a2c5814947a296251c3b9876f12ce072a045c7730ede194c324840307f2022a4a3c203042207ec5d989a915b1220e4d68883128d26b635387730eda25ec352897e91ef019c26a84a0822b246c08a864f0ca6413c23e914b0ee61dbc34c869704ae129c26a88f716e2017c48289a91056266a4d4c01b03e923f647e86a7122d23de1fc804708060a3c12b864f0ca611f447b890500be) (ReplayFast.packedGroup 6 0x178a408c20303c91a7e22287710ede24ac32f865b126d178e0458445007a43b4154cb19087d03be01e829b0552178c023890b21da10340458445123603bc893842709ee112c2288bef15b2296c26f800d007a100c1f88047121643b416c8021011611143b9876f07f21a64147821d0d3e016c097891881df00f414d87730ede20442f1890b008e103404584450ee61dbc20183f910162f0452d84df08a22b1c48b821d01dd242e48d88ad8ca61904292912f0a4d178e023803d08060fc449882d4881b022c22285e2811700f43b987710ede100c1fc83f10116103422d8671008e1a6434b84df082e0a3c88082d505a643b406b80d3000d1e2618f81cc881b00f43b9876f115a10341258698881b103448d8c010f12242c498d0ed125f435c488c4ef135d242e456803d08060fc416c80d313d11e262068bc1123630044b38788915b246c2068c01115a011c4b38789178122b6045803d115a43b458c843f1262001a456c40d21ae129c277891b091e300221ac25f21b5022e01e86530c9e242c488899b21ca22b449784ef21da110c21f8435090e001c01e840307e20b6448d80610182022c10e869f025e01524cdc40d122224bc4b3c91b09de43b4893492f881a242c4888bc112361e246004911921600f420183f1122222dc16a90ed21ae13bc253840f20b62f9a488d0d7094e1dc43b98673007a242c45681eb21ca1dbc2078bbb12ce2b9a485c91b0ee61dbc329864921fa1a5c13f84e491fb4124023891b007a194c320840307fe08dc11d9013058207b423288fc90b7194c327885a91fb14ac21f48119022123a206c9c308190f8e48583e2915b00f43b9876d08060fc416a82d30a421aea21ac91b21ce22b2206c40d123600f43b9876f0ca6192421a8047122224d487e824b125e23f4498c41721ad24be852800721da2c621f1c3e3124224c2488c03d0ee61dbc523490b8ee61dc43b7890b12421c9451b8a3b0cba2442485c76f145a266c32e892f0e4e242a4cdc7710ede249e5508727145d10d62068bc9086a2f1a45cc7710eda2a8c4908a3c886b1dcc3b684350e9e2f1435d84ef12362efc3b9876f1452123a21ac70f007a1dcc3b6840307e21c1c334833103f61a7c35d84ef086a0b4c290829e886b1db43b986bb123600f43298641059e07dc21a85268d3f100c1f882d905aa00840fb440d942222e448d803d0ee61dc43b7876d124e10345f48c0d177e1c3c5308a630e4e28541248a8b0d3d10364938a11117219643b8876d081a2eec5f990490e1e298c3a78bef0cd2404c8138ba8881b249c50888b908060ffc1fc83f1081a2f24387899a881b22e401e87730ee21dbc3b683ff07f24124528870f14c2298c3938a1504921a7c19384a713aa1bcc2064a518ee61dbc20784a709661a7c13f8b06924f249c01e823d21ca10fc2778789142222e448d8be9181a1c3c5288b369423249c01e87730ede284487284410d32296c26f840307f20a3c2af89fa94b71dcc3b7840307f21a7c8e3841f00220a3a52cc4a70835284601e87730ede296401e87730ede1a641248a110ac2158c2108001088122e648d8c07156e2f1c52d88b921ad296e01e87730ede296652389ea916b22d45e249eb92421dbc3b689ea94231dbc3b68a1114b61c9c52c49eb94321c9450b4927808e00f43b8876f0eda0fe41f889eb16562f243878a6114c61c9c1c38926965727ac48d803d05361dcc3b8876f0eda2adc606870f14c2298c3938967048127ae48d89eb156e301a4f5c047178d249e14d87730ee21db420183ff07f20fc450a8a1914261bfc49381e913d607ac5ce49c3807a0a6c4e14ab7807a0a6c3b9876f0486091c12b892111721a7a4cdca511655261e3b9876d08060fc416a82d30a361aea48dd04f130e246c01e829b0ee61dbc34b8699094e095c4cd4987a09e00f414d87730ede261c55b90490d3246245dd4ab7a09e261c55b8b8d0ee61dbc34c825721b62cba81ac70f0e0940ce1978174930f1dcc3b78697094e00f45b88b19130d2e0622185630fa52dc63b9876d0a261aea55bc03d16e22adc2898c1d09de0a6c3cd8c20956f413c5f8891b17fa304c2258ab721ad2dc601e90ed1702001458c84a1094e2dc25c0d0ed209e2fc401e840307e22e0416c91cd008e129c5844bff84ae072a5c0d04f17e201b425084a716122dc68278bf112362ff44318c129633100c1f8802300520b6a562cb030e9e2c1a55bd04f17e22a2e253840e94ab16fc2ea8a3906fe2e02502c2af03c927ce13f806504a1278e259848e9393091c35384929023090c12b8810937701a44d9c1a501b526c60288108915b1dcc3b786530c9e1924272808b115a1a7a022c0450215268603481730122036a4cec4a7238d264e8b1866892ff251c3b987710eda27ca441c73b0fb11e263b9876f091e124c253892122ee1a7a0b8c70f0e9e1c1a08ac921048900f60b881151106116c3b787730d2e133401e802903ea1a648a586530c82100c1ff827904761194006843f04da14aa0b8c1710f121dbc3b986971106133435384a712fe264c2478bd893271a9c2478bbf05562c7c034903492ff1dbc3b9869711061a6401e811500520fe426f8403051e258600980069107045401e80290ee61dbc34c86970ca619244418115007a00a40fa81fb0f1226740b887730ede1a6412b86970ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x303a48ccc1b04c22e6a48ac07304a6128c1b589138b7e1cc23a0c03d0ede100c1fc83f1094601c4033807307160a5435489210e81216e60a86c70d1120a6075867f007d2056075803f0d8e2b3a3dac1fb053626a23b1c01721b91cfe03885d509451c4e39288d48d9b01cc12946a7807a0dfc5ba82611691197645a8a69178d178e4e38814881b283c3518a1885df019c26784a082df1a0c3408a1e822b1dcc3b6816f0d76103408a89250cb2194c32084ef0a4e26bc03080110ca6193c177841e881b05bc08a8939124a011c87684ef091e12dc577803d11fa403c45c416f82de24e4492808b007a194c32486410a4a178c274840d10b612dc57d440d808e100c1fc803d052a19643b986530c9e197427b87b5081a1c4c242465d88060fe401e82950ede2c0c4148bc504c61cdc4bb45e38ca61904292816f022a249449c808b0cb21dcc3b8876f0c9e178c242865d081a1a9c39b8a608d4f1c3c60f465d807a1dcc3b78a870e6e29722f1c047007a1dcc20183f10d4e19743dc8a8717f6178c58e82d909f61b3232ec02b0e2619742164713896a12ac01e87730ee21dbc3b1840307f21b1c27b80eb15062a1438987110d0a1bbc39f897b13ba0a440e88923216241f417083c9122a183455a87d890b700f43b9876f150e1cdc53846a78d4e2fec24784fb0bc62c72353c02b21a6123c32ec4f90d4d05be492816f0cb2194c327865d090a216c4928047178e2ff408a89390ee61dbc32084a7096e2c144898525183a1b1c27b8a850d0a24548584913808e2ff4350914d164e018407e80a904ae246232ec115124a24e40b784a7096e107c0088b0482df05bc5fe440d8d8e13dc524416f8ee61db424784ef09ee1aec60e4115924a24e40458659007a1dcc329864f0c92138c23e811517e212c452086c71226307208ac6530c9200f4271864f0cb211f4023840d096219745dd811502dd19763b9876f1261103601e87730ee21dbc20183f914822914521892f0dde19744b7840d13a524e601e8bdd021e2cea49bd0e30ef124ce258892e92631a0c3428a5c925f1dcc3b78a410d02291248ac03d08060fe414d89ad05220a540ca902f104110362068914924b022c49284ef181a00f460187730eda1aec60286c70cc61c3c603492581162492495cc050e9e3032492c42d17e9246e0148440920f09dc00781da91e71eac59248b9a20a22e45c3826315d522e6130826715dd114e00d84528d9b0aac4da46a7964a2b642f1c01720d1114e005821d00b5066e005919682df12c412184930bc61a9c5f7408b811603ac0b786cd0e4a1cdc0cd8491180d066e0b786cd0e6e022c0758725088a00f43b98771094e1a142298a9b1312294c3b987710ac2066c54748618e9e3072229c16f0cb2111404584a70d9a1a14330886108a5227e44f8b6c90c300f43b9841f121e03bc479445382de1b3439b8452909743ec0cf46cd8ede1dc43b9808b154e1114495816f0cb21a1c25380ef14ee1c3c229cc0709622fc20d1c07d10c105be3b787710ee6022c0b78aa7007a306c3878c1882df00f4601808b01d61c9c39281a3178605bc330869f05d7305c154c74f183505be023803d01d61dcc3b886490c820ffc1f88a9b146a175c0b78c1b0e9e305c80980270b220d0c09d41a38e4a1c9c01e87730eda249427789c9048e24e460b408b8116111432f865b0346212c01e891b17862ae42a087630552129c2f386cd182e23f417586cf102e22e45fc890717da11542298ad7100e00742e18ade920f00f48e3841f0022441245cc445007a112c2288bed20aa2b5a366c03d0ca6190435086cd119e149448346cd8d420fe41f886cd124a124c2df838711710aa601e848f0fd613bc60b82a9119d246e36386810e6e24665e388fd1839212e42586c70cfe011c4898c1f1232009c21f49198ca61904277852b091a008c39291950881244e54e90ec9097011c01e86530c821a7c60b82a90a56008c220857b18361d3c38242a9855225fa366c4ef0552251a34fc03d2296404c14d81e51761068e045865b0cbe111432c803d0ee21dbc32986490d3e212c0d186c70d0629d427186cd0ace1bd460e87eb178e452c809829b03ca2ed23f5c7730eda123c24884ef124241b436041a3807a306c32c84450cb6022c34f891300ee212c17587710ede1db45568541007a194c324874f0d9e205c0d18a7509c61b342b3891883471fac01e81a312331bd460c4913807a1dc43b786530c9213a45808a75096603bc5f6484b8ee21dbc3b68aad0cb200f420183f9131a244c48c8a7518361d3c60b884b05322c048e384b317d924663b78771131a1db4556803d0ca6192425384e91096305c351848e909700f442588fd1785244e32c86c70d1a129c25884b7122603be077841e92271dbc3b8898d17de2be44258bbb11fb04542f1484b88060ffc13b9013046d178e3b9876d048626ac249440d83a20a42045c65b007a1dc43b786530c92178c5f484e3011629d4205840c811700f40458c028bc700f4601808b0cb6111432c869f0d9a159c206c6f5180d03be20183ff1095022e39b8c06807b1dcc3b786530c9200f448d808b088a10340778c010bc61a5c34c827f0492139447e89030d3e24cc3938912922f0cec0f445e38ee61dbc2f1869892170dec12345e384ae246c0778bbf15c600f2077c0ef125e) (q (ReplayFast.packedGroup 6 0x19cc3388779046a00ac23b84e30a52270c45c893f107e059c4ba82e50d4a1514368889301f11f8e3d0804707f2100c01e8291022a1dcc3b687e309de1b0489347e380be045401e8c0f008e2f040f085210ee61db43f184198d7a10623f1c945091d1e8602f81e1022a011c290840307e20b543f1880f17821e8447e480f807a1dcc3b8867320b607ec5fc87b913362e3a3f1c05f03c2100c02383f114220b523d5c4ef0d751de63b9877108060ffc339867100a208d20c9c05f008e148432986410a4e43b40c987790f561ee43f18b108f57011c0f0840307e20b4c01e87730ede208482d89b912322fe23bcc52110b223fc5924193808e194c3208527022a148489388ce82fb01a43e587730ee2194c32786730ce208c44b0847e80bf1eac3b987710ef219c433986530c82017c2938525008e1f2c01e840307f205f488088b7059e27741489069137600f4329864909d214843b7864107f20fc41c585d703260c8c40f82690d5105f63b987710ef219c433986530c82017c29380470f96148401e864f08060ffc1fc83f1173a203c11889dd08fe41a40098007052a034c034817c8f571de4329864100be149c02387cb0a4200f420183ff07f20fc43d58b9d109e405c40747ab808e00f488088b720d222e23bcc05f022a22b45d742df807a303c3e58521096212dc4bf8bea80bf045416f8baf0f56017c3bc48cf982200f46078bc108060fc459082d9055623ca3bcc03d022a303c2908ad117d5017e3d5805f007a045460780470a421dcc3b7840307f21de4148897d12f619fc24747ab822a2fdc29087730eda449c27c86c1059e2c823bcc0470f9600f420183f907e2004c3bc9197032a0a5483487aa8ef3004c08a8bf70f96148401e86530c9e1924242841f094e13a483491751641017e01e8115181e011c5e087cb08060fc412b87a104c62bfc00791970ef241a402f87aba1da0b623bcc6530c9e121401e8115181e148432484e317d6241449942df85be2eac01e8bb107e2100c0238521119e0b4c587877909f21eac47948cf85be148401e8bb1119e12dc57687710ee619cc40782310ca619c4327847f0f9641a2467c2df1756148424784f721da2eca407c03d17621dcc3b88671088a19cc20183ff046a11dc0798ba885bf43b402383f9080600f488082910ee61dc433884450ce61f2c290893705be233c4b8894704c24564407497185be00f429088cf0ee61dc43388445220224dc33981fb12e10b7e3b987710ce211148808937007a19cc0fd82df182e25c64cd8b9685bf14843b987710ce2111449b803d05be10b45fc42df916e10242478493096e12ac4908247048a0b7c4b88261212d24de29080470f722f14495c4f708591f2e013801f0f961ee402387710ee624ac33986530c82149c4cc8b110ef21f8a495c7cb004e011c08a8bc08f97009c00f87ca91e71dcc3b7891913711f2e47987cb04ae08f420183f105a61de441082429233123c33f89b491e708f41fc8403007a1f2c14885210ca6193c014801b0042440408a8bf7090a2c8460784f9091e129c25891c717d5017e08a8bf70a422c8427c86530c9e121432085270ef2304402f89af238e24123e5c0250f95210e01e89188f9724ac3e587730ee2009c08a8843155e1e82410c23d104223ca495c00122b6077a421c7730ee2100c1ff87a1046a19ca3e5c01f004e08f449b86530c82149c08a8001000a148401e840307e226b416c8b25182223fc42187cb135e02a2290c92b0a420454600910117221dcc3b8867303f600f46018047177e266e13081ca9257301c4958c05007a300c4cd8c010d8e022c331870f1819266e22d8be90a4244045c887730ee219c4222867303f600f4601876f0396073420784110d061a1455386f1180d24ae3b9876d0d7a14848098bbf125630346008bbf007a300c3b8876f07f20fc46038bd9070e1c3c39b837b147524ae01e8c030a4200a43b987710ce644040f58b9104c22b9a290ca1513a6008c495829b007a300c3b98771133619c421f8c0109de14848588c04933724ac20183f114520b5401e8c03180a285414d8bad0ee61dc40f281fb0ce6300481486c7040e241c5698afd08ca002c5f481db097a266a514ca1513a614848764a159256100c1f8804717ea045416a8c0120b6284627790ec90ff01a443f492b975a1dcc3b6892b1422011c5df82a70d7a3012508cbad0ee61dc4508867303f645e45d689d3142a24ac60282a7177e1dc43b98a110ce607ec338844508da2b4c0358023006e00d409e80e701be10cc09c4a1193a628546028c011422303250ac7730eda44aa508c03d1806283e3638a9693bb194c3278051222241a423f492b93ba301401e8c03141e3004363892b01d5283e5d687730ee2408c33949dd93a61dcc3b686c10a4213bc5fa811520b630024e9cbad163e274c5df8bd913ab0dec83549d397b2011c5d687730eda194c32089e9181a14ac19d91370d7922ce51881511165240e20183ff0012439c11d8902939343ac5ba49c78b8a12424e1c40307fe0fe41f889c3096e2bd425889c3807a2fb42598b00935b194c320840307e214ac16c880e8a53002429449ab8dde07324cdc2570d152626035825092ff41a457f496fa1361ffa4b3cb5b1775251e5c884f7171d24c68908492924b00a40fb492384ae1a323d0c03d0f42) (ReplayFast.packedGroup 6 0xe1636387a681d714845ef40a187f20fc40238387011e1dcc3b7840307fe28dc050910105aa0d0c4d189f10d4a2652050c3f907e2011c1c3808f116a00f43b78403052225ac13088430e9e2e5a047c385007e011c01e87710eda0ffc1fc83f1070e023c5e18bdd18322aec1bd9101147a0c9c37789d0811f0fe41f88047070e1dcc3b886710ce600fc075805f007a1db4329864f0806064c34087370cba441c6108c1d12da29541488295011e02842528231099e429423f4385807a0e14607881518210e161fc83f1008e0e1c01e87710eda0e145e18bdd1832306c1bd870f14790e1601f80eb0d8e1cdc60e404780be011c1c2851500462e021c2c417008e0e1402f807308060fe41f882db04a209541c4873f01422cb220bc05f00e6011c014800700be01cc20b825507e20fe41c4825101421cfa20bc0470052017c03980070582193c32483f907e2138c12983890baa164439f84410aca105c2bc45218e9e2f92271c05f00e6001c05084a30e7e00f4320840307f20fc40d8856314fe04d48a28298895322cc474445b8ca6100c4d8441982a62292050c03d121e194c32480a109d90f8e4d189a50e4a267a1c5c1fb03950e165b8805e864713bc216431b899e0c92154c8a911b6054450d4269910e23140ac88c082e302d42474167906e045688b87a4811707ec334405f80be00f432986490116116c271811502e209a4154816684d300f402f808b08b605c43b987710ce607ec29087cb0c9219044e182690bae0c6c87542698a42017c045845b138600f40b887730ee219cc0fd87cb04d21714191831b801e2e5445381cc84d300f404581710ee61dc408a867303f609a48808b95183600f43b8876d0e9e00fc55189ab183109a601e8171022a306c3a78aba82e304543298649007a017c045845b09c6064c3a78170832720a40b3417180be022c22d87730ee219c42228a77081e2fca08ac7710ee6022c33984030ce2017c23683ff02e208d408a845b0f9609a45f78b8d2026259a0b8c11500be022c22d87730ee219c42228521220205c418d8193011614843b987710ce2111407941938ee21dcc045867303f619c402f845b0ede1db45f88ba90e6e00fc0f2829b03ce1b0438186ff03250c6e045805f08b62fcc134c52101161dcc3b88671088a03cc08a417181e62fba0b7c9fd10450456290808b00be116c01e87730ee219c42368c17022a2f0c60d8bed1572194c32484e3088a19cc0fd86590f961dbc47e82570fd6104425489c302de44045ca825904ba073460c86f30de20c6c01f8aa70ea641fa0b7c40307fe19241fc8235001e1f048758190822b022c3b987710ce607ec34f408b807a05bc1348bc30116305c809914b17620a6c49d81e88117017c01e8269183605bc5e18115011614843b8876d0ca61924201874f070a13a458081671832270c38781710efa0cc40858ad710ca03a43348b23040e269c5d843858f960194003800f120509a61348c2104d205bc08a8a0f070a2f1c809914b05362ed448b8be2870b09a460e42df8026076a134c16f022a00f404587710ede100c1fc873704d22f243878a610cd246440fd831105be07640ee90e705290b7e01e87710ede100c1fc8291170e071c4c642698e6e00fc02f8115011614843e587730ede194c201826905be1b1c3a78a5d10b6095c34384a7096e29dc3be8ac520d2042403290e701510b7e08a8c1f23222f7c18c8b4084d3022c02f85210ee61db41ff83f12026452c14d86bb09de0d0c1348bb7091e07942538a77040e1df456e4269807e1dc43b7870f14122984381819388662a620b7c1150a4209a411e85bf12421714045805f0f96100c1ff82df048e091414d825702de00440c983e313d607ec2328667047608e40ef81f906220cc418783230d0643243f58bde864700f44e4416f84d200f4329864909d2017c3be83850806042c11e83f9052a05bc197832282df08f41fc803d0ca61924274892107e21c941c3803d0ee61dbc42a8a3700fa05bc5804385847a0fe449085bf07e20e1c45542df84d2148411e803d0ee61dbc329864908060fe427182df13860a540b3872512ee29c424786a30fd6217216fc6530c9200f4271823d04d216fc49085210b8a1f2c16f800f032622ac875889f16e90b7e3298649007a138c11e811504d2248429085c501161dbc20183ff07f20a4412282df03f608ec3338009032627ac0b7805121d1064e3e5819285bf08f408a82690b7e022c3e587730ede0fe41f883e30716018c00390e71206295c392891d14b909a6290893100bd064e1fc83f1070905f62778492822b045427789e900bd045601e8c0f0a421f2c2478a23096212dc5f58abd15fd017e3b9876d008e045402f81e102fa2f040c9829b0831064e08a817d008e017c0f085210ca6190420183f10326149416a9127131d064e2908115008e05f45e0819305be1faa0bec05f03c2011c3b9876d08060fc40be82d50f5609a20bec641032614a40be80471202194c33f86a10a4a15cc2f1467f8c9219040c9852902fa175c02389010ee6148401e876f0eda09a427786c10f8e305c5e287c3145a28c433f849084d314840c9852902fa1dcc3b886710ca6193c339823108fe1f2c01e848f092641a41344529808e0fe4201803d0522017c0f081150a421dcc3b886530c920ffc05887a10fc6))) (q (ReplayFast.packedGroup 6 0x2c00d916f03ba066c4cac1f707aa0d5c01e44538036002c229836103b9114e02a84ff08a5263e243844092eb25d44c4c98909f614047de49899f9a13e47e1475d87b21d724c3c54d021525fe00081d503e925c6137897091ff092c15a824911fd25f6129825504ea09bc4bdc2bf048125d66dc8db109ee36ca125c21f000600140ed824b22dd20fe10f836306ba20fc0ee497184ea087c124916f03e600041e681dd06ae090247fc21f04a2094c42181d9057e0d5c47f494784ee251a4b5c54b0d4e094413782792171259e13c869a928f094412983ff116d251617b80cd020d24fe30d875e92770f741e989be92730f541e689be918b004c03988ad03be076c12983a311891ff61d482528b8f1f543fe85c6926f18942b949338c4a24be1e9875e924301cc48784ea923b1aec36182f92171246630b82730b5616a44fd49138642187c4fd85a904e5243e00984230946471c2d886190bda15241394907887e110c3f1c6170fc52416259840e920709e434e49018c460f6a45bc00f04ee241c45388b703bd23fe1d1824091fb1cdc37d48f380de094a467c29b04a122e6002800104a609440ed81df115a0e8c45c48b7874622da462c6cd04a222e61e788b785ea090245ac5fd065d22ce2fc832e915b077c1af81da9157002c11681da9153115420748a784ee003c483835f03bd227e0748034910f01b42508699098e1ba2432c5550dd12186005821d109d217601082cf03f1216e7df844d1f6521662fa8272909f076c1d581dc9087087c0ed883f800207da414c02908851a9613a83f507d2093c129800300d6077c0ed82db075e087c35244eb80e61282273c4eb0c8e139a0ebc00b03ad208e312876090431134207481f86ca04ca3e3c06b058200843e3878a902b09541d28250901f0ad418182ff101707d4002825090070b0c12847eb844e26a23f1c5ab06591f2e27d849282d300a40b447c38bde13920b4c1f50f860952055c27f126a02ac1d3816903211f1e0fa87c384a20f341ac87a08f8309543d082508f730b5c014862705ae14ac2a4813108811e9e16187ab0f4e0f444eb8251004a07e40fa833f0f411e9e16187ab0cfe09541eb87a68f57189c31486c28f4f01bc0d847a185f60e9412047798b8a1cca3b9c56d08211dc610f86768ea700843a9476f8386070400d800b043a01523b6c1c3037a1d4e16080da8e83111402e470380260ebc347843708451b8e34c869b075e1b4e2fd87488d531a9c2a586e90a4a0b5c182862701b51a9e2a586b705f21ba2352c69d0d3f1a64340c5510dd119fe1618255000a07e232ec6bd0d862ce40fa4657800210bc01b81e70af604f419881388ca70bf4501464f885e1c040f3464987620642320c10b020a0bdc4c4426b8bd6420484c818706fe09aa2f1c6210ae70f643af4529899a1282290c5bb06d2052a271c30502151386103866888b716ac2dc8138882f27fc0a044078b761c8a201c4df21f10ffe0328251079e094a1fcc6d507e20f7435d43f18daa1afa1c7c0ad014e0bf4084438d89c20e1636a869a807b00f48cc432d807a1b4a190c03d06410cae01e90b685d700f4861429f807a429a139c03d0cad090601e840683270dec1bf8dee81df0e341f4838e81d70cb41f9832a811f1ba437182f900bf09cc1284047807a09440fa81f904e60d64203403f8e061ac201ec047007a2f2402f808f16e200f43dc90ed008e24e4075892109de1dc43b78bc70ae61cdc2ea803f15421bf4218403d8326011c1fc8403007a017c3b9876d011e1af44c380ef22020a44876851b0ee219c4339845b16e222dc07586a7117201c426780110151064e3b9876d011e2b8c35e40ef81d60dec49c805f008e1dcc3b6808f0d7a261c14d90ed09de2dc45ed8bd3085a090c228825704c22b340cd8b8a81d703bc07580470ee61dbc1fc83f1070e28dc39b8193178d03ae3b9877101d619c4222876d011e1af414d824700be023c87684ef16e20a7a075c0eb00be023c87684ef16e2011c01e819317822e1c3dc842d088a202c32f8451158e003420f84cf1172072a0c9c7730eda023c83686bc81df1dcc3b6808f0d7a0a6c023803d01dd03ae02387730eda023c35e829b007a03ac077c247178503ae02f80470ee61db404786bd130e44045b886530c9e03ac12b86810d0603bc23e82eb125e066c48240ef80be011c3b9876d011e1af44c3910121da2dc4329864f0026076c8cb81ed090a200c07740eb81d6011c02f803d0ede100c1fc83f104820e140c985bf0e82133c14a838712d50e1602f82eb12261d02175c64f0ca6017c02387730eda023c35e898722022dc423e803d0ede19241fc83f109da0bac4828387142d0bae007801b232e087404d8058848303ac02f80470ee61db404786bd130e440439287370326017c0478b7121da13bc5fe8a5f1825064e02f80130326108c2b087408327017c04790ed0a362dc4023803d0ede100c1fc83f10eee133c14a83870d5103ae02f80470ee61db404786bd130e440401e840307f20fc401f81930d0203ac2678295070e25b2075c64f0ca6017c0478b7108fa1dcc3b686bd0536011c1fc83f1070e2864120880a8143129c27784a0811f00f404780eb01420baa075c861184102860478047116a03ac1bd83f907e20e1c3b987710ede1cdc51d8a3701420e1460f870f1821) (q (ReplayFast.packedGroup 6 0x463a303c1bd037e05dc05883c916d2190c1f7875f02e2192c27784fb16f21aec36a86068c9706f40df817701620f242498b68879306f40df817703c20fbc0b8819d16a210043e989bf0d9a13bc14d82db04f2144c5a383c916c5181e4088b6e861b0c340f443c9838607040f281fb040210b43a08ac2833b06f40df817710ae06743ca81710ca2190c1fe83f70c960fbc3a48b7f17061d7c390874b16de1c3c4938aa2833b0fdc32587490c860fbc1e4875f03390f263ca88570c860fbc3af86a1079206f40df817716fe05c4559865107fa259430387230e971b5435e460785c606f40d981c10e960dd41b78729110a23bc55686090166181c0d0474b85c606f40d981c111aa21f451f8a3d0c1202cc1e381a10e76181e1aa9074879306f40df817716fe19441fe874d0e56181c39283e311a60f2405981a10f6620d484187210e951e5642b864307ee192c1f78761033a1d2443d81bd037e05dc5bc8b830e9e1e544b2c3e30e52272a3cac1bd037e05dc5bc86430386195415582a716162d34070897700421e54292487b837a06fc0bb8b7917061d3c4e08afb0556124c585897716d1219e28d84a48e9706f40df817716f22acc0b8867d0366070451888a510f628ec2ef870f0b4e2dbc3a586d5146d215e0de81bf02ee2d5c42ac37b20d921460748ac28f030bc4367474b85e2151450343278e9e1c2a148c06709aa128a0cec1c307ee192c0ce8749083106760de81bf02ee06720b8c1c307ee192c0b8874b05220c9c20cc4190e521c9442b441990aa1cac43343278c860fbc3af4291883206f40df817702e20c9c5a8819d838621441bd8b5682e310640de81bf02ee0c9c5a88afd16e605c40ce8b690522019c0368ae51616098c4b24291894e128a0cec4a716e62d440e181bf091212c45768b5d015e004412b80a700c227320b8c1bd037e05dc20c8b73064e2d4457e81c302e2095c1308263168e2b9400789b7014905c620c81bd037e05dc57e8b730caa192c148897316d213a403b849102e2182434588370f0243ec0ce49cd92ca2c2a4b9c1bd037e05dc20c832716a225cc585824312ef01b40e181bd0536038406d851b00422de41538b4c92e710640de81bf02ee0c9c5a88afd12cb02cc1214291883206f40df8177064e2bf41fb840105220a544b9896507ee192c3a5872912ed0a460e181bf07ee1004057829114aa26de0308067161605c45b446338c6629b43958a78911b0d444464633939a1c943938a1a864f06f40df817708322c045778b730c860ff40e183f70caa192c1f7874b0ebe2dfc39b8a1f14f213a44db8b4716ae0c9c3194a1f837a06fc0bb841916e61cdc5808aef0caa192c581872b1496287a581c1bd037e05dc20c8b730e6e2c0457786550c9629b4525c4e9146a01945254b0180e6128c25386cd04ae06f40df817708322dcc51a8b7e95df2da45b981c3037e129c57684b1015e26dc5778b5c95ff13ec24748eb86aa169c86547138e261ca439388ea8e271c4c4684afd837a06fc0bb841916e62bf40de864b07ee1d2c32183ef11d2234c395875f11dd2bee14d81c3037a13bc57d4afd8e6e2dfa57dc0e1016e2c2a516d143111e1694516417f8ca20ff4390402d86a20bb401683e7111a223c0bf4af98ca2454a516c02f0a8605140bfc17f01f5223601682ed145a05120adc15b1119106632183ef0ebe1062473c7ff0fee160a458c8b102a2239a2f5c1510bd623a2438c1bd037e0704438815110d525be3b483550b4e25bc38b4af58cda42e220cc1bd037e0f1432583f70e962bd420c81bd11a206fc0a788a095eb06f40df872b0e4e12a220cc1bd037e1c9420c88d295df070c0df83f708020a4414c80650022029a576cb6915ca12dc5b94aeb804a07da571c9d304e52b7e17982988be717cc3244add9c660434759498f956e263a56cc1b70376020256bc36115a716d40a54acf858207d2566c2ab0d5d2b1e2cb860b0c712b1617e810a957713342514ab98592095255bc4410a92110a147c3b305e60a3a55ac4a30a8e1292557c4c70e7d2a9e006841c9543152c3744a9b8516038c26f8a998d361c0c34e4a97800643ba547c6290ebd2a1e2f789fb0a9e2462542c00b04d92a0e16282b7048129fe0088b8494ef133c24f4a7586d6094a538c575084129a62c4856494c3002480d4a5f8a5218642514a5d8bf61d1252dc4630ce9295e13381ca94ab070c0df800f014d294e14d879a94a30b0c35f4a49803e0372523c44503f619da522c737148715b4520c31f0df51e560de81c10f2928d639b868c945b45548a743cb8c2a0f2c0d04a2984ae073a511c4170311286620881230399285e0908410942b0d6c0fb49458a9a2512508c35f06ae07da507c3ab075e1a72504c4550821038e007828b03bd0386070800501c5280e236801d087d0a5e02a805b0aae1e5a149c29307ea0a5a4ffc35703b927ae02d80550b56155c13949dd8a0240fa368c2f10a8a1b424ebc35905ea07ac11c49d38b6216a422049d18b1a110a4e4c63b0c8e14aa4e1c28905060902140c281050e09024ddc06d0a2a12824dcc86522e21ba2375c6eb22e242e24dac021161926c628d84a0935b00941a081f89357040c5c9821905fa00040ed49a58036002c10e819b032a2e4c0ee82cd08a600f24d1c54d0c3214b24cfc00f09aa0a2c0544999843a) (ReplayFast.packedGroup 6 0x72c4638810954707e41ac81f4951f1d7c32e40a581fa029253cc21d13690de61bc8244847707d40fc8359047529de78a82071de929d6101878894db0b044f948978422225a52fc475154d29562268772949718ec3238524949311342164a3f8896072c43186830ccd28f616181f8947715ec4144a37888a15ec48d4a3181ee199a516cd51021a35a24b9c44b12e527465168db68c930eb41d5864907ea0eb41d581090149273e0fd81cc91970eac1d186cc91931cdc398489584ae28d2444c1c70ded192605685530149134e1e682408993132426943c98a2227420afc6490151054e0a9815f11120564465415f82be0f220a9c895139e054c4644a2f85362c5c0e64a2d822235e250fc44d01e5286e25890d2903f009419f881f03ed285e31d863d0af1281e323864d0af127fe00d81f68447088c0fb49f79aea35ec27b8d72939b006c3e849cb821e36c24e0c8d70af126de0878d5c93570bdc0844927924e359418a8dba934b161c234891a93430e94057499f92ca36124ccc33103e525ee0878dba92ef17c43a2428d85862052142c28d050a09024b9c44d187925be0878c2e92cb043c6a8492984ae0dac3664927862e0c7c6ab490f839a104433086f8920f0b0c0fa48ef8a26129448384a091d7080401b48e9822236ca472c591115d238e1bf901091c3113420848df804e236e234858b8b16110246bc5ed0bea128a46ac0670a0e13242504893912636d2469c29b13e52346004904a919b080484681e5118f095c46748bb803a11b422048b784ae22c653a830e915f009c22048a1822235a244bc1cd0de219a2446c88d1b69224e0888d76911b043c6af488b86620c3a442c427092521f6225841090f70dec539487186f60912269c4d304e509c613882b904a1181e3b58606811b06e40464857837223aa428c1bb111920e600089a08fdf06e44b747c78a6a2b1a229c21d08a51eee4d587b38ede2692055c06501551e9e1e788b682d305a48e04795921e1282025c769009503de17880f68f1b0d644ff4785899a297a3c0c00920c51db615f81f48c832b1432047538a661fba02bc5a700ad1d060108ace8e2711cc53846cf84f222e2359c06714ed1a56033899e8cab1f1c42e465180d61db2327c2630485192e0de87a68c8701ac3a9463385861b0a0abc3d302ad17ae0358ab88a070f7c54744e38ede2662203c369080d13062ac84e289530f4c49f44198b7246fa200c02521c102762fc809c878b17fc3c2439788960e2e327866886ef07dc0fc821b043225ea1a3c1db0006094a174c07309450aa636a867281ef151407b88930f0109ae2d1865b0e2d09a62f8874883870d8419441b387521d220c0c00f0516076a0bfcdcf1bc213dc6eb417185ea0f540f582d282af186c3b0405786aa1c5a016c057005a0584016805702ae015c01681bd037e0574445415ba23620b2046c5a706aa455a016c1bf005a228402b81bd02b500b602b8633011a05c41bb802c82e3070c0de80570c66054441c8171037e1dac3b384a911d21a3c34888db015e01ec558408d838606f402b863302a220e432183ef05c60bc446384a9011a1ad43b0408d838606f402b863302a220e417884a902e206fc17482690d221c4c20c402d80ae18cc438802d0b4e05fc1c5402d837a015c319815110e200b41a38355119a2be41c5402d838606f402b863302a220e41cb887102e219f432881b3037e19543c690b307ce1fa44fe9081228628b446b826b005a192c04687d90bd617a40c085e505520514470868f0056105425484870cb21302046c0570c6605440de88bb11ae070c41c81710cfa1954200862b078a1b3c254866f0dd2023420c87130d661ad43dd88de811b070c0de80570c66054441c887102e219f40df86910d1e09a446d8079011a285c26143c5816206f402b863302a2190c0df865507de1a8428188df0a5a10cc471860d0ec20f12325c1b30c660e5c859826b0f1a27f488b81c3037a015c0a8883902e219f432181bf07de03dc03c807b04d20aa434a8693083212a43c087130d421d82135c1c3037a015c319815110720e5c0b8867d037e14fc2a282a909521a3c349841904d201e4135463380ae06f40a788d089830bc42a284c08c0f151449489f6895306f40df88af02a223921c5c057071628ba20cc057037a06fc25443e384f2093a1e4c151112d0e2e0de81bf116108de03384a2833b097c0e7417d8f66067a02bc1bd037e05dc02b817d1699015e0de81bf02ee05c40ce8b5100ae0a6c127825504ae09e40028b47071607d202bc171037a06fc0bb819d16a21e2c32183ef0ebe24d457283fd0386195420081c1046e0b0c3a586c3137e093c12a86bd0a4e2da413c8003000a1a4434981f507c618cc11d84b300ae2d7211bc1bd037e05dc585819d16a22de411b81bd037e05dc3cd8b82846f13bc27d87d316d105f60de81bf02ee06745a881c302fa2c2c035823709de292211bc1bd037e05dc0ce8b5100d62e0c55c8b7914a609520bec1bd037e05dc32183ef0ebe05c40ce8b5102fa08dc5c1891716ad08de05881e1126a2b941fe81c30802070414d82af049e09545bc8279000600143a586bd046e1a4414b8851083105f60de81bf02ee02c41e48b690c860fbc3af860705360abc5bc817d0d85181e0de81bf02ee05c40ce8b510c0e2d1c13c82530006)))) (q (q (ReplayFast.packedGroup 6 0x3e2865c2c30ca2192c12a825103ea26b440f87a0a187043c734504f826a04ec2da904ea16f007c0d28134a0b7007c82d50b39c46043c7aa50a782ea0e9c1c343b187020ec284cc6c70d5917fe2ff83b50321321684b8c7d190a0c646245097a12e32a418f8c4ea12f0c5c18a8c5ca123151c83ec46f083d021e00e8009113a08c4043907588da007402c403d892615ec2df8564805b00b401e4bad805a2eb242cc02d10b130360168c0c97bb00b45ee4bef805a2fba2f6c02d0bd9134e01684d2983700b460d4be7805a2f9a571c02d15c50a060168280932b00b44ca4169805a05a258fc02d163d251e0168946960b00b458244c9805a1322142c02d05090dde016837692fb00b44be49c3805a270a367c02d0d9d27ae01689ea950700b454147e3805a1f8a543c02d150d25c6016897091ff00b447f47c1805a1f023d0c02d0f4124660168918917300b445c47a7805a1e9a489c02d1225231601688c4924300b44904795805a1e52023c02d008d0cb6016832c864300b4190432b805a0caa838c02d21a90a7e016829e84e700b41394241805a090222fc4c508be419e00184a088bf117c262841e91df00b426684230836000c000846308c2117c3c288ef157609cc2f886970d3a0bfc432486780da219a04dc09b1589418e00981db238e1a4c33a4b5185060c0c0ed4acd8a020aac56682430d8a2d425fdc06d0f0906ae03481ab23711e5e083879717f5416e0d289e720a704d4827c35b02954126232911ca05313342948003083d409e0068162a03b13dc510489d8016227280dc1b30d3126c603689b0a02712f41338a348e071c0c546414f86d628e2040c0bb029e02026f0c4ef1011308613c81da87fb0abc3cd43f784ae09421f7c2010399070600690f4837f098434641bd858642ea016c1bd037e0fdc1f781c1005a37841c4806f02e907061fe81bd07de070461083430ac604da610c1bd038230826f0c3f707de0e1c0164dd7899a107a6cec4630841365e25b8263146935d6155879a9a13087c0f944e18e1e1382610c0250ac604d260fc2a503c9058e00b8162983b1d3c3554c1b80262fc43d081de983316cc3904c178b6e454a60ac3cf135911f623e8485001a108a609c301021530466cc8d9d09ee365a607c37f06f63a22606c5a90bee09ca603c3d7027130161d787489807006409944e78a8e139427385fb0d313006323832e8e33445438c4bfd87aa0f3412a4bfb85ee0942182c559060921be037904a845309bc11481da90d70bec8e24725875a0cba095c12b000d06e60dc81b710d621b4392886e89a70d5c2694bf9859a26b25d6c2c717592fde40786bc97eb001412a4bf385ae1ee431383db23812b8e571852c97e3004c0ee4bef80e625f25f6c54b0d6e470a24ac5ef092a175a5f5c00304a12fa6039825097cf009c4774be59d261cdc74b43b180de0ec40b94bdf86c204ca405c21910150e4e1c98bde97c700840f84bdf86961f3a182c305020d202e13782b5101528661008a19006d2f761ea82f904812f6e2db871c97b3029c2a680c7071d2f4e36a8bc98d361a5c5e3c3b3086d17b62f685a90c2e09ca5e2c4b309212f0e5e18f3c90b3108420f85a910b12f0e0878e169783133c20f4bbf854a0abc7c54bbb854e07a25bac09f11692c7e0318b1e8edb006c3b64281801e0a02303c1bb0c0d065600d819488a70fec2294a87950e2aaa111c019044509c603282708cab01bc5ba46518caa00843284bb7801203f400b8058976b01c40398e9897670a6c05e4bb1817e16fc1b5819702f52ebe4b586bc975b0ae412046eb86061baa58cc0290ca201ac58c4bab8bc619725d4ce090016314a5cec20303952e6e2aa918093ff089c4ff494780ca251a5cbc231001607725cac07304f2094c34d869909a206ca297c5150a5d2e465ab8b68971f1b543384b8d84fe1a725b4c42d16d20792556c44b15591dbe39a82570d391db6430876f043a066c137876c971711145c3c70d0ced2e1610f81f6850307740ef821b05012e0e3b287670e5d1db63b68240970319dc18186e696ff146c1f84b798e9e1cb25bac27d0702094a5b9c30102112dc6310875a96df1b5433a4b6d87521a625b4c1fb23752d8e1ac834287bf0f7c3b04b5d84fe135434d4b578d8a1aba5a8c2570d352d3619d9040969312cc68b4b47843e076a5a1c27910052d062598d08871b09fc1c64b3b8be21a5a59cc64906512cde1558246965f07ec0c045cd89a217341744b2d8dc6077a595c4bd081d2c9e1bf906a964b13bc52947f98ff21c5a0cac76f032905a6161816896470a9c8c54b2184ee077a233c4670dcd2c7e26482730b9a127a0cac861032a08740cd81f703ba0bcc1ea8a11048126568b7821f03ba26540ed403d942200f258ec5fb09d92c661608168962f11145454b1186323caa411c3dd0d72208a111c33f04452c3e1d18328961b08445584b0b89622c0a583c7a90fe52c1628f850d04e52c0e5a1840e9603147422148c78406231a57ecdd30d8e373a57dc4ef01c91f2611389b485671f24159490f8ada243a57ccacf1c552bbe277894295db098c80e4ae5863e3f72567c26721b50ec61d88252958f0b3c32e48318bd60b2428d883095870c546744ab9897a218a559c317062a38e2412cf4704ce343a3fcc7f910492ac618a81cc955b10b40508862918f) (q (ReplayFast.packedGroup 6 0x1d145fd815b0a6614f44a889590186148c354415b91e20d443008891036e056a01dc04f04e60ebc1d9849f10e601dc29f802b0076014407e88f106a21f441d983af07220ed444883a912960fa43e781870f3e1e8c87d91550f3a22fc31189550b3620b23cec60107660ea41d7894b0c2f0efc0cf453f809e0fd4084801f04e641a423f858d0a7e11fa0a9c6011296188c30b88bf02a618c61df81a08a7f147c221449f87e616e4318404f876a0ecc1d788910752252c1f9839107ea19142fd85f70e8617c44a7895702b21eb43d187a52102455488b804f0a7e18c44a5889112ae05644a9894f10e61e74085810900c202b400881791be211fc6fc84b11bea145424f479d805601443ce88f08a7f22444a7804f1296255c0ac8953036e02bc41d807b0a7e1f1c4398cd315c216843eb85c30e7e33823e3c7c702951fde2c885648f8f00ac02980fb05da23c2027c11f02961064015804f11e220ec03d853f05da03ea3d6c187030a01ec08f883b0c63013c0a541218c5a0ecc1d78537028625441d4894b077e0ed44488151036e0e443d69081030e06148b18631129a1ebc13985fb0bee253c4a9807b024220ea3d7c5b10b72047a318c3910c5a0ecc1d483af12960ed444881510f5a42040c380770c1e14dc0a189510ed206dc1fa85a30c72150c29d85411076253c4ac81070bf61a3c373851b09d118b61d983af0a6e050c4a883a912960efc1da889102a20fd42ec86310bca17a42ef8953129e255c30c82730b6a16c4439894d06aa067c3d79155105a00ac017883b0216042404a808913e914de1d983a9075e252c1df83b5112205441f4863f0c9a14dc2f485df129e255c19685530aa2151c4a6883b12b2254432d80b503421ec44fe85a58da21a84351876112bd14de29883b307520ebc4a583b5112205443b481b716be43ec3ea85a3129a153c2d2894e82fb1da40db89530b3e45c20a1c3b307520ebc4a583bf076a22440a88769036e0e441fa853712aa05f40a1879f210243ec0d080b1016a20ec084802b0c5a254c2cf82130fae21cc29a804f129918b61d983a9075e252c2f68c0d12ae1884395895e82fb0ebc1d9853712aa0ed444885e502fa16a44a94143875e0ecc1d4894b077e0ed444881510ed206dc1c881850c5a254c2cf8b5f0242050c41d462d875e0ecc29b89550b1e30322c2c68f0dcd14de1d983a9075e252c1df83b5112205443b481b707220fd42cc819f0f5a43ec30790810b0a061c3e387d500ee253429c85370a6620ec4ac894f02163e5c34785fb0c5916161d783b3076a22441d4894b02a20efc0cf87af0fee16641f485e512a605f431e85b1129a109c2c286fd106b1d7c4af417d87660ebc1da88910bbe255c2ec827307660ea41d7894b077e0ed444881510c2e186c4aa895f0b321bf48c5875702fa20d28c5c3b307520ebc1da88910ed206dc1fa86a10d462564373868f129e17a429991718faa43ec5af51638c4a456e30c915992be422639589568b4b0ecc1d483af12960efc0cf87ad210243ec29883b5112206dc1c885e9030e01ec41d85590aae25644a6876b0faa168c2d2895b06d221ca3e7c15102b222fc4ab81258c3a06c2090c3910f5a42040c380770c1e43ec1d983af024a159c08f83f307ea1f3c0a5804f008225342ce90d50c721dac4ac8559060a443409085fb0d1e422427650d587660ebc1fa85310a7615044a789591f2f17ec347918d22be13b23e7c64d0b7616e42d7810b12b625344aa804d0ed223c43e3835312a21f3c4a282e112792d7e4a583bf02a2067a43ac53b0fae42040c3807700f6041c41d4121823e04944a787ad21f642040c380770216013c553894d0a76102c2ce8b5f0fa9047e08f88730242254a08fc125023e21d269fc8c319da3a1c1318e92816702cc17180f8828706d429c80b50285347e0a5827306b6187c09d41438c26050a600c0911802052c322864d065e0fd40854c0187f60fcc600810a952f2a5c886409b8aa6026a4d0c3a713410da62dd83690e4115162a290d49a0b341469f8f9704ce347a682cf271a0a098c7844d3f84c2097c69f50898ace111484450ad8a8e42b28abc3a3079e09028a5c2c304aa28f41e68046a28b004c01481f5124a2fc40ed802d87aa00b28a1c06f02d144ee36a86baa27300a48a889a504e6163458051318a522aec1958dd6a25f15d4139512b901609041c18beea24f098c554911f8e52091288ec5490909446e2678794a22b1534609511182220434702510980d606b40d280d904aa2f9e40a838895c72ad42c8802717ce1454288856511ae2b8a883c733048e1d34882c29b0d8544062db854904e53df67be83171ead43f62d6813894ef29dc10082111ea543e670082071c1943de644810f189543ce64e844b193d43be1018c4aa1db216c64e8c9f0896328a42dc85b21d3114422a8fae8a17142c13950e78b7e05e21aec35d068503de15282a701ed301e60381b0a1cb043c70750e39c1e098c66a50e1863e336a402cdfd062a3b2238cc719062a0c7c7eb47199cea0c5c721434f869e2014377871895cb438418a8ae4a1c3391418b8e7a9a2f097c68b50d98222386286bcfb509663f2a3bac37f06f633ca1f3c3e70eea06124a0c1a502e5230e461826704be3ad2461ccfb04c233c245ec8c30196033445e48c3918603244a050d585e2) (ReplayFast.packedGroup 6 0xebc1d983b511220fcc01d85e512a6013c60c895a809f0ecc1d483af009e257c1da88910076177c4ab85e512a617b42f4894f0c6a18ac2ec839107ea0fa431688bf0c3a09cc2d885b510e60324059895881930d544a689550dfa252c1e0865b04d6215c40d82f105ca20bc41d893d2106032435082d911e606c2059c68f12ed013e1d983af076a224401d85df12ae0fa449f403b87660ebc05983b3075e03c44ac804f007625340a9827301da16cc4ad865b024103b6027815304e6164c1d983af0076253407889590a8203b41da889107520e441fa812b12b6196c093867d027e18344aa85af10e61d443aa805702de1b2a09fc67d036e0fd41f4880702fa181c40b883b0d961f6c35086a3127a254445e8945126a0b62095c593036e16b42dd895510e6047c30687ff121a455403b813f005600bc085883a824f0ecc1d7804f0752252c093814504e5049e322874482430ecc1d7803b129a03c44ac8541009e17dc606827312aa16d430686fd0fde21ca078c3b3075e03c4059c95f009e02ca078c3b3075e03c44ad804f0752252c1fa83c102a609cc0a0894f0d1e42e437386590d42048460685b512aa21cc30686fd210641bc02b412187ea0ecc1d78141129e1a3c37386a121721964027815304e60ea44a583c100762534078895b0b4603b41da8891036e04844aa85bd0c1a1bf486290830a6a150c41989511076426c38b834906a62524478804d222a04240308095025504861d983af12a61a3c1d4894b07820ed444883910b5e21cc08f81270dfe252409888bf02a218540908213034200ac01780b1090620ea093c3c100ae206c40e882f21021d5c093818912a2255c03b90ac8283013c0a9827307660ebc078895b007625341da8891094e050430a860d117e255460685af12a6047c205813112921bfc20d8e5882830ecc1d7803b129a14ec02783a912960f04078895b0b4603b41da8891036e1f5441781410d42420c37e86ff12aa2524606817d026222fa0a0c3b507660ebc44881b7009e03b401d894d01e2256c2d1853b0faa20bc253815304e60ea44a583c107ea1b9c374867d0cb2050c84186fd0281050e1d983a9075e252c1da8891036e013c076803b129a168c29d88010fd21ffc3ef872b094e1d3c3f7814310e625542da89530816115c44284be82a70ecc1d483af129605162f8908882870ecc1d7803b129a253c29d85af10e61d543f7414192aa30342d789530836047c2058e5481e30fcc078871e825b444c0a040f187660ebc02780b312be19b447880ed007625341d983a9075e252c1e083b5112206dc1f9839120ae1c841b489550b2616cc439811f0c1a254c019835110a218dc0a2883b00ee455426090d50ffd03b61d783b30eca257c059c3e90ebd013e1d983af007625341da88910752252c1c883f50c7618f4232804f129e03c4059876512be18a4838861b12a2255c0bb848b093a2daa059c53b08ca18040db88750c7202c4307812c809f0ebc1d983a912960ed444884650c7a180431d803b129a06dc027883b01da22fc05980f1028618e429a815a82870ebc1d983a912960ed444884650c7a18ec4a6876512be41c430d862112a205dc4aa842708762d92078c63d07660ebc1f980b58b461c844ad40b387220fd43d4860f030e18c403b80b1020d013e1da83b3075e22441d4894b007625341f9804f0a8618041fa80ed117e2d7c05987b10242445c4ad854501f22564176868f15ea23c2059c5430c7a180431d81b7016a2d7c4a890fb20e2187c4af89550eca165c3ea404f8c7a012e015802f029621ca01dc3b507660ebc44883a912960fcc1c8804f007620ec025827308ca054c0c2818700f6253c059802b0296047c20a8a1681670e441d783b30752252c1da8891009e00ec41d804b04e611940a9818700f6253c078860107ea050c4af862920e222fc4a883bf034214e43d891170a8a02cc4ac893d0d6a16120a1c391075e0ecc1d4894b076a22440db804f007620ec025827308ca054c0c3807b129e03c43008765082e187430c87e3117e25444aa83cb028614e43d890fb12b61f5488b859b0a8a21cc4ac866b080d105e1d783b3075242244a540f184e603c413980b502b72544838915a82a7252c448827308ca18043cf90fb01da185c45f412d8c6203c645f80ed8c3a18a48ac404b875e0ecc01d883b009e0ed444883a912960e441fa83e90b2616dc2dc87af12b621cc1aa80ed0162012c868814500ee01ec3cc894f222e15144ac868f217211cc27640ed811a105c0c2408d829a1f3a025c3af076616e443985b712b60d542d58955076a22443d7863d0752252c1c8808d00f603c44a780ed030a049c0a689570096182c24a8950811b16e443985b712b60d543d78593144500ee1da83b3075e22441d4894b07220fd41f4849f10e600ec2c985b70b561ebc4ad895506aa0234015810b00ee0624076c7a322aa03b2046c3550ed204b4868814d02a201dc3e788bf02160324028893d11e20ef4170808c80770ebc1d9849f10e6013c1da889107520e441fa8273007613fc08580b100560144478835102a6056c08f415392962244232812d030a166c3cf895521f6054a232c15102b222fc30e895682b70ecc1d783f50076042c028802b09fe005c0278273093e21cc1da83f30af210541928465129e1c8c4ad87690b4e))) (q (q (ReplayFast.packedGroup 6 0x26bc211453f8c9a425202cc22700b114f603687148a7316e42da864d0c8a1084272439d8bca01e41ce890c89a70e8c26945378faa1fd42c045318c32151c13945238eb6186c310856488cf16dc39041218cee119c33940c18c3e2162044c00d1176457c3be8a030b5217d430f909104e501664d4801b08ee003419280590aa6289c0608089024113fe26f8324897f12f4131868c893f13e4216449593e62d7435388f68917175426784c5099601c42ba827308b21196313880888b305ec0ba83a71169115e25e8820819b03344d5443b84be090a0f7c4fb13c500b60f7802c882f0c04081440780de0bd613c8c2104a609440ef88ad05ea455a1f2c33b15010f76101835186a2079a1e5ca0f03bd0f061ed813a877f04446fc43b583324454072435386a6112c8b94353a01a3b621a8c30903990d2625e841285e31b1433242ed84be21c2172c3171cc50b8e18b8e6c851f13e481f426b84be09120bec06f04a609441c1838102f909362588862846b12c48ba421389de40fa0d0c42d0142103a0c4c10f1cb5061e0878e0682fb0ad4120417784ce073a0b7c10f1c9d059e08781111be1056e1618bab1479056617e8102816f079405b803482a700043bb842282a312dc51a4145803244f20a1c3a3079a0e220a0c3eb07d20cbc0c88781029504fe2d58433223904ae1b2823482530fa41fa82d882430bdc083411f8c3214aa07ac38901de0f3c12840ed8e8e0ecc3fe40b387ba1d7a03dc577083611142b28aab0c8e191431d84ef086629fc211807b0006000400686590946292c29386a1016202cc07680f505360b2435b86b9019a03641688127023e2a5c54a818d070d047e0778121023d049e34b828f0d3504861498d3f024204a40938eeb1d46245c762412992da20f446083cb101a1b42093c127096e204c4bc41278eea33c2090c98512d21cac4c540f58c8e10cc31d8a4b0a4e03d4260810b0d7a0fb43af40f589de036c0d2850322121d2c07880f5023f3a3c7608eb110f63b8207ac0f519da33ec679887b19e103d6533810f1d8903c66fe8df51bf2334c6cb8dec816715ec05940eda1822174167810b02620662059c42f0165032608880b5821a3862059c11114423ef204cc201235502366ce904714b600041b3905720b101ee211824d083501361e687a080970ea4120403b860619bc432402f87660ebc1da83f3112206dc01d85310c9a02d44a985e5019200bc41d85590aae15342a98959129a25444a7876b0816012c08f814b016600ac026880111e21f8432f845c80970ecc1d7803b005e20ec2ab894d016a254c2a9894f081615644ac876b07e60ed444880c90bca14c40db804b0ffe1fc42b7404b87660ebc01d802f107615344a8863f01d900be05a803b075e0ecc1da88910752252c1f9839107d203c4017862f009625342a785490aaa253c4a8895900f60264308860b05e21e944af8955222e415c41b85e312b602c44a48349011a0eec0c1404b87d20e441f983b5075e0ecc1d4894b007602d4078802f112203244a985e5009602340c287a30fe203d44a88547129e102c2b740f5807618fc1d783b301db0fa4308883480970fa41c883f3076a0ebc1d983a9129600ec05a80f1005e18bc31f85310c8e22440db80b100962544308860b0c0a257c4aa895720ae178c3b0895b12921a841a483bb01da25642a886b5129e26c449e807b0bae0b8c0a6818281db0bc432d907e8097151c2a5894f12b201ec0b38098805f224406489530bca1934076814b10e6012c3b58abf12b200bc2aa894c8097193429881b7121a18e403d87a9129e06142a7808d129a02c402583e481db22444a985e50a6206dc01580f512b21dac4008639222e1ea42a280ed030903d60738953112215542a8894d154e253c057840b00f63372078c0e707d20e441f9894b112203244a985e50c9a14c40db811f029600ac07a89590aaa152c2a8894d154e25444a780af081602cc03d8af701e218e207ac11f07e619340a5802b07d20e444a580c912a6179429881b70ed603d403d894f0a9e151c4a6895101661f5487d87f516be22fc0948955084e1602059c60b0c2602cc4aa40f585e21dac4a985e50c7e14c432381b701e203ec31c87832102061c0a68151011a22fc0948955215e182c28489508193254c2cf859512b6415c4aa40b5807619341d983af07e603244ac8555129a02d41da83b3075e224401d80c912b215444a785e90ab220ec03d854b12a215544a6864d0a620ea44a583f307220fa402580f10fda03d43f2840908b21d4c21389570aba255207aca07007503c63d487cd030e03d4076c0b1011903261d983af0ac2255c01d80ed0a8e2544302854f129a154c41d83b51122177c3b5863f0a6206dc1f480c912b6168c32d8807102e1692076c3b307520ebc4a583b5112215844ab81590bbe00ec2988391129e03b430186050c1225544a888bf0a9a152441d894d00f60bc40c387a5222e04a407d802f10e503b61d983af129e0ea44a583b5112215844ab81590bbe1dac01d8531036e0e44064895b0a6e22fc078883b00f603b40c3909f12a903c61d783b30752252c1da8891007614c43b5856112ae05642ef81b70aae15344a689510b46122c2e340ed8ed606dc03d818721021f5c09485a710e5032601d864d07e61c82059c129117d013e3628bc88077) (ReplayFast.packedGroup 6 0x2dd624e88798a0e21e25b5c54b0aaa40a2190c321083502b600880ac96bf411455d8b5f0d3522f628488bc96cb1a6c34b8b5f876609a2230c461055e0aac7a144619b320a9c6d1445f88c2117a550caa120521b920d7c58f003e06bc8274b5d8022019c8984b518b9201ec24e4b1189d60cac1744a5f8aea297a4fac4a10946141c41946c9804e413c31389e888c315d4230841a88bf117c36488330a2227d2587d05302751ebe39b8fca882b17bc2a7841508c21ebc2b245f58bea44ba43fc01f10fd17be2f785f50ac9154e0068762812b0c042a980950086042a57bc57510652bd657a8f8306fa3aba57ac37f06f63afa576d1a107560a5250bca170ac92b860068a2695b7000482c4acd951a22b45874ac38aea159255fc4cf00e2116202dc01900b51636734826719c114163e08251102a0fb414c44338b0e163431686c90b1a161c3168505086602a420d46c988be20cc24e42fb85f61b22553c01120752a66007903a95133fec39b8ffe94ff29f4139441d802215dc20e4a7d8aee29fa53dc46310a118b6265862c94e31d3c7db4a379f22288e1bd8b368af302742bc4a1581d202ea2f6c8ef099a117c2f68abb093a000c2198dd68c2301b430849fd85361faa4fac07b04e511c620d84230a92419a17bc4d708e2415206ecb0703090116886806905ba037417b8044935f26bc66b49df89ae41f24ecc56d0df526be0878d109357140421646eb8cde1baa4ced03d15b6260a289c51313d120ce2e78832932713442638272931b26341bf837b1d7926368478eac931715b4209434d869a425a4c2cf811b5e0a947a64983840e199a3f7cc91186a0a9464447a58f4a330c3f78d829303086410d824092f307ec3a0496da32628dc46c49698e420da487e495f92be27644ef86ed13c1257e4b4895f14f525a637886f31511257e3778a7c92b718943af495999ea171469d49578e9e426240ec331103918be2b6862e912f115444b8a0892ab080c60f49538afe1f6202fc05f048125460f484ef05360b724a7c10f19c925362f189370885252e01190dc929315a422484108ed31d9c3b486f48f6b23d43da843a927f0a6c21d493d801240ea025c3cf0095246600f80e492270d840a545378c16109c2cb8536922301a407241578d7e055a486c3f112220e12479c455113d23c63878706918312dc57648bf956a128c2688272917b1464139489186fe2cda2c5c4610b1500be0178746910b133c4d848798a2e09ca43ac87510f22604379898c90f31bc4377898290eb25744ad86ed12a521ce1b28a1490af3f8418f8e4689bb04a411d441d89ba1072428cb810ce120de1fd83f3053220d607a825290671724139482fa3560cec0fd87070e1a19ea416c317102d2076387899311b10e2e22882070715206e10f8924902f08440e645a1803e0ed2091c5a10245204e87490f2835718fc0d5480d800a2f62403ca9915191ffe146914a8f6729e43d9471586be1c522ffc0190bfd1ff60098b50856b0ad45fb47f580222f02114c00b045106560058194809b0d6402645318bde14c2314c5f103650f7e31483de8c97194432547f38806137c145818100761a6a3f8c2b500bd01462ab805116e504162ab810487ff05b417b83ff05b51e963d2825f04c233323f7c25f04ce369a3f6c1111bf91f8e07484bd22cd1f8630f86210d751f7e273869a8fb70444669457997321a722acc5590af11f460888d6c8f4339541538e2c80ff0b947e2807f1e2119ae0888dfa86ab1e8433590e11a05015e1aa80568f9f37646e284b319991f1e871825f04c233923bdc3f503210b963bd831505c91dee5888e088e2b0bec85446b98d721c5487c45a785fe1ba202bc0570b4e1dea3d8c5011ae91ebe2e882728f5b248426284cb1232244c3e947a9804e2ada3d3c00920491e9665f82631b191e8e26690bd1bad1e863358319062e33523cfc4b716351e7636386868f33019c007818110f21a523c1c9350f4e27ca3bec4510859026e164806b04a2026c06f4777805207d23b2c5d30d651d8601289948eaf08c423b9062811b118c33885b30119030623180c08eab13345664753888a26723a8c72b0d611c8e66d871d821a33ca38bc26716f91c5610082111c410d3610887188247048c1a68571025a1fca368cecb0d97043c6ff46b998ae43bc62446b5980e04d2354cef71dfa112c77c46a3800a04e2347d1a103b119b618b86f68cd734345618d368cb734846a082611a0d18de1d68b748c6b004c4ca46318b5616b45c7462f863e2ef2316c4c504e518ae22587728c472f6c538871c86070c0c11d461d8002000c30c861d01c917ce08480cd060242ea22fc50508bd02a62c6857704e5029e05385f30151185e6488615821e3132309c5010861184628484a08183110421f90910181183e00e90488c0f15ec302442b889a10ac249857b0b7e1044302c5670ac9180603388d08bff16240a481388bd32a5c2fc85d7952e2a54197c3a7065d171e0fd8bf08b77019c88d45a9803e41a2285c51d0a1516962fa8272819b153406645a3899e471a2cfcc6d096231c22cdc1f703ba07d401681da87af0b2c4d64173879a0f5c0b943d9859a19741ec81f88b0b13e415591608b0302bc34e90c70bfd15e62a9869a890723dc26a828b0d2a146c241869a8adf0b7457789e68a8b08ac0ed454389f2)) (q (ReplayFast.packedGroup 6 0x124a19cc39706720db4750439f8e4e0c3a1b6ce851d363a9c18b890f1bd50ce61cb8df51d0a23ec19c836d1d3e0e7c75184b1104245d46318d6b00d629845fe883706850e7e1988b631d4a1d3c27b8ea71d362ba4358436d9d0a0cc41cf8ea306da3a6a1cfc33116c63a947538e9b062e27a459290fc86730e5c74288fb06723a8c6f58a451d4d0db66fa84b10b0e3a9c18b88b714690ce632c8df5169e2d2c7538e9b062e0f6c74f81cf04ae0854187836b152624d46b58cef066b12cc8ba4215862e073c0e682e7066a0ce44418215073e0db433686ff0e5d220e19c8335062e073c0e682e712922d4c4708a490afe1c042b584f1110619b24f8c2570b3f2dbc58b838487b727a483289f10c4e0f6c854439791f6426c1988df51ff2167c5818397066210146374b039bea2c0c1988397a1de0e5a581c331004e2c0a2cfcdf51ff20cc4840859f217e31cc0f4829b213e12c42598cfb1d8a019487450bf8662420463981e9053627cc84f84b319e633fc18b90fca13f45d488990e098e73afc0878df295d30c5c14d90fc8b3f0cc48408df518e6164445d88af0b3e2ba2639c33121022d8c4f4859109de22ec4f18c73184e234c3cd509b91f6426c6fa8ff9213e42fc637820303ce0cec8918ec498df3b0c771833b210231bc00e8b0aa13f427c1cb833b21df0f740f4829b21fa0c546fb509fa13e37d2581cb0303ce07a42598203053627cc67c509f93d241944f884ef0c4e0f6c84f89e313e6101467c509b91f63fe484d90ef1be942fe88d90f9217d446e10091ab1d7e287c76248d180ca234288bcc7118ea291462350efa17e43bc87cd0f9067607a414d9113a1fa0c5c40250fd861e073c1b58257049d43e675f8c6709f200644f18cf306e301941b850ef840246ac75f842b89f210aa85fd0bf21c243bc879c10f1a9d43be19d806b226e43a6128825721c7073c8288804a1c33b246b78c6714c233cc6f790d58966262a85fc201119a46ac0358d6ea15b0c1402e509b9bea426c2c88027115e22ec09c8b0b088a04f44758c70a13737d484d80b1213e07a414d90a993d241942c885030c4e1ea43a5852aa13f0cec4f4906509de189c4f183db13e633ca84dc9f11ade35f418b83ef186242462c888ba93e327a4884906491f737d447d89f11d0a3a848688e9f089621f4431849f096612bc6b58cef14c2318c69fc897102e0844091803693e33fe44f890d1072e2eee19d837b213d0e5e7618ebf04060e5a4f8ceab067642424f6c4b310c523ee6fa89ed11f63a1474c90d51bea2d8c7528b0913e23a7a5b1d07107aa2d8c60b4b09a1a237d247dc8fb06622c245dd90a721512eee1988b091d6a448c69f4b099d0e3a4c258906115a224b46b484ef224e33b46308023161123ee1988bbb2136434447d509b866242b475781e7213607ec75b874f09ee1aac38386c5217d42b675585911d7222ec18b83ef18c92eee1988e8717763a54838829b181e091a4f6cdf513da3a1474c90ad21ab3a8c43d8e9aa15b3a648688e9f13e23a9474d8be586f6242c52ec2450536095c48649f18f6213dc6b589e3149233bc5308c6293db37d486890ad01de42f44f689f1067621ec85449f19d8a435476449ed9d263a245f28c0f09620cec4f88a5d13d931867468e931ad212c4530882118c142b685690bd21c223ee47d909b83d2079c14d81fb0e960aa43a6870d0e0d23ee47d8af506f6426a870c33b1d7e426476386d521c20a6c0f18bff1219438621d8b69206233cc27c8c6714c235ba856ce871d12303c19d890b048a2eec14d90aca1ab12c41308a34a1a327a42c884ef115e124c22285bf218f1044862c5670fed23ee12382a71d8e23ec77650bd9d1e3aaa856c257121a3a52854cc0d213e3b1269fceaf1d6a079c25881fb0402103c8ba8c65088a35b433a8bb70d8a34fc34550a789620984496911f0d19427e18781e7038e091284dcec721330a9c27b879aa12b019467a5091880a3aca2c3c005161511068da8586887f008c21f8440a11f3af40878df0a11335bc6338a6119e5420e18b9042a0df07ec83750818402079a0a1c3e30006050c0ef5075858641c63a5893707e141be2228b6e920304cc4808138a0cf270c3718a8ca0c70a6c4845053844e11b45b74a3b8e6a1cba492c777124a0a6c198879b064e13bc51d4c1796de305c154478783f61ddc492829b06621e1a061ca350e6e129c8d24087801608c4501808722ca41d4061830489cb17ec2724ec18a0228ba523c0251709161e2178a4703cd11e623c86db0cf510fe2c3843e9beb37d47604a2f945e1e6a6fac10f1be929365c7913b0e1a29327fec4fb15a12676277899c9ff33a247fbc10f1bd12c762518ab5163916962a385a482ff05fc7fb8ffd09f23fe27fbc50109f63fda824cf57021e3892814cf071c07043c701500d999e097c6d44f978c7a052a770c4f713c53ac6853817a960b0e8c1c345878b0e2c12747c10f1bd937660a481349b1b098412f8d329b0716241394d41821a3902686c37f032633c618f8ec8999b3aac65fc10d1c5531b68888e88981b30341bd837d1d6930367c4837f1d891d4e58d87532191301e295811f142d2fde145838497b709e44034bd98b22009c5874bc182960d6c8324bab84ae0b7a56dcadb22492e661fa82da86430c842b24b818022029a5bec067014d) (ReplayFast.packedGroup 6 0x16406087868a971e1c01e805b1bea152c40e8ecb1d7e3b0c40f8d6f09f2127c8ba877d088a129c82a8c66903f011c3288ec7170e13dc60e481d8a9600f47448ec90c1e3b0c633821111f5152e02d803d0f0e152c6fa881d1d123b2c75f8d6f09f200946f78ec9063e28bc84f8ec68cff0b0c83883f10e9624cc33f481d80b600f43c38e891bea1944010854b1d963afc76384f7145e33c46f7454b80b2030601490b501824274008854b0e82269c2868c130262190a3e4c741134e0b04035833f06821f022a5c029011a42d4060909d0a96000c30f81690a551e1e3a8805b004a37d401e90bd1ff21e1c3e48b4a8f0f3b2401287870f930c5c1bd890b16520c3a3c3cdef1d7e10d467980110b5245346b74751807a016c6fa86eb804a164430789e90b162adc58784ef0c4e09cc2bb86d194161fda302c04b08db1b5434c43979bde20b462343538e1e0844334422180420aec110434f844e1fac2368a0317da19d2181c14b120108960108ac6807b00f4368412385562cdc3e584fb0ea100f6091805b1bea00f41128e8b1da20c0c7668ebd072e00941a78ed30c9619444838bf90586207c6b881fb0f82417452b806512b10c0e7678e8b1da2016c75e8397095e3b4c3a787870f9108966fa803d0246016c1818b0906a6181401286eb049a089475f46eb9d8a3b6c225849f1af21d040fd8ab11bf118165b1824d0896218c762849f096635e467d8a6118dd0d4e7618ed91dc612c4207917506a635dc7728a61062e22da257c02902b6241c51e82c312361bac1edc94d0d790c0e7488e9322463a3411a8ab918c233b201ec12300b637d41ed83031d9e12bc7668ebd0c0a3b5402383171ae22ef427c8a1d0ace00f2302cebd004a26347568247053623840fa44af9d7a16444f484ef1daa124c38783170b7e181437c43039bea016c09183db16120c0c6fa847f095e009402382250896127c6be862b1a9d089611290a91dbd011e01282c100d626b440a8046895f3afc2258863093e12cc6b78a6d19e511fe53a8ec2860737d402d847f004a12bc181870f062e19b40e781cd0e6a095c0fd869d03ee129c198886315ea0c3a181c0251dbe3ae4225886310320dec485849f094e33fc122829b1afa095c85d8a6106061a6a257c0251d563afc40c844b10fa218c24f84af1a7e422223fcec31d66242c14d90bb03f62ac46fb43db9d163a4423f8e8d07b6112c40e8e8705821e2c03589ad17cd2076744890b053642ec0fd91931d2d11fe014847f1d0e2c646b48cf91d2a241c51e8e9703f6207223fce8912160a6c8e090bb066207ec4b68e9687b73a44746828f1ad1048e1ed8ff900b637d40918ed71d9a11fc7688397004a100475e834f1da60b0c5fc890703f61f0452b909491c307ec3e4cab11be111fe76b847f1daa3af418b80251d4e3b4c2ccc4f7145d11fe756898d14ba3b5c75e8ed3069f13dc0128ed5042b0c5c517412387b63fe402d86d11bea048c10a834f08fe12c4410840f22ea166416186510fd645f22ccd117044e1fac3a0829b13ee1e6c6bd447f88fe3b9c16186510fd635e42158c7088ff13dc3cd8a4905361fac638434f9db600942008225058619444838bf90fd635cc3e08c6b0e2e019467b42159bea009432c81e11d4e08941a78ec716ee2dec7768317042a0c3c87e836b058224d46bd833519f90d3e27b879b13c6292414d87eb13e6309a112cebf1dba3b7c18b8a2f09f607344bc8d72824737d4112834f16c600945ad8ec5181a242c14d87eb03f207d4638833103f61134470830f081e00dc2f0831702450d3e7578eb5096220848ba8c7318ca35b43e48eb6844b37d4012867d19ea0d3c112908f1649089633e8cf5069e07dc4ff81f915ce089414d82570b321b541c289690ce2153c22d847e8b33242c763434f8cb21d3c775829b03f207d419881fb064e1c1c0e681cb0b3208fc51c872f0b820d3a775c90b0f3613dc75f4cf59d5e3aac6398eb71d720c5c0e681fb182e07da639c4f70f36292414d87eb18c90f6e02d8ff918e63b5c1ed8eeb161637d21edc0291de23b2c18b89cf07b63aea4e7c37b111600a44e781f698e7016c0148ff9161231cc7688ed51d7a0c5c43d8ead217e3b4c0b4890700ca07ec52b8cf4a0eb0c5c27d8a2e98e7016c76a8ebd20ea31cc76950bf939e2492585c029161542a618b909f939e241a1edcea7163226942c889e907b622ec3dc8bd8a137129c1c2508f982e07ac8385075924a0c5c4e7504783f6167a753d075147933e627d879b03de0a6c4f98cec98e744e43a1c02921821b542008bf90b2209042f787430d2d31be774882d18e12e1e76286c71d8d2d8e7578edb10f63afa5a7c06b20412d2e0878dfc9433113450c4a5d94ba091a592d1a71d8d2c5e18b81cc960713dc81f405b80b62ba674d890f821e37aa02dc05b0da10ce623188e480b73fe419c805b121e0cec0f3820314eb043c6fb490f9d863b2453a8dee80b7016c23b890e80b7243c006915f0ace2ba419d81e703f619dc1b4805a95d33b246f7831f0f121be40fd8b86921f243c6338a5b821e311a487c201121e420419d88fa921f08048d58ec8811b296c823808d223123ee3c48dee916f3b8c0bb8cf89107159c5de46ff88a2464a2c3cb6f22162e3a19cc339211d0e5e756898d14e50ce619c86d086db13dc15382470ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206c6ba88df13d216443d4851d0a163d8c2f787b890371224204881b139d26967aa81111d45206e244809d010e16444f488df0a1617bc85987b98daa2f4c34b85f10fed021e00e821f103600a40fa89a5080227a45ec87210f721adc339401d803a002c0438006813b196404e4045803e011229bc5350a6d2c46588841e95c713345e446c98b221b2255fc4cd16bd0c8657189e880f701ec1904471898a11c2054c57501512a864328aa08e07175455f41418bf20502348c6910e052036000880c9617133434e4add89962d42241c79909050f9e0208c00836f06dc1f340af891202bc04e8b0b180e164486f88af02ca072456e4c07813a466a585cb0b091216446cd8c071051366e585809d015e3d146cd8f611eee13ec57f84b3096234547ba89f305361e6c7bc4b0b813a02bc2c8919b067229ee76d8f868673009c58088af2286241c15a80530d69027619c809c8cdf023453d90cd07f61c8228ed05920ee2b6c000851d0bea367204ec4891aea164486f84ef11be02bc04e850b0cde3cf47a68f5913c634441c68e1922d23d52337c59111be437c28585ef09120444087803d0b961fdc70d856717a64054711409da2ba122404e846887b700a41618907147a19bc1ed409d89122c2c014806f000e450c2c890df0f521004295811f02fa06a40ba809d0fed2c2e0b58489139f164460390de8be7099c0a8418d8b8a0dfc51c40af891202bc5858ed70b2220a4277891b047a12240b2818d139e05ac78f8ee5091e1e045a0416b8b221ea441488bb0be605aa4e7c4890b22246c4148165180d105659b8f20831b06344e74165804e1644307858b082a2f643138164939f1c644e74ee58b2220a427780270da3263c4e986d09dc71644603c7a9180d06362c888290f52009c11e848903192c2e05784891dae009c0578b0b1dfa0dec8688f61157a09ac68a4b0b804e164424488df20b227a42778d750a16172c2f787f717a62c2c77b8ad11dfd2c2e0878b0a9aeb16443d489e9004e41646034b0b8b2227a446f850b0b9617bc3fb8bd310f6388a4d0cbd30ac91d0e18b89ce8d771afc05986ba831b22ec2f9818c815f12240578469807a116e4f4829f89de2882057c591015e0a7c41484ef08b63f646ba8db488b71a8424485911052009c55b852b035218f445d8bd8853f364c27d82ab0f363d6a057c59113d213bc23480af0f0222ec3078d3113c63eca057c8e50b22009c55b89e9091217cc3a18fd516022fe4057841502cb0a7c2e5807a815f16444f484ef11ca009c4c78fb308b6274c2dc8b0b13c6123c19f87f7026a3f4c69884a702ca0a140574743804e164411e8489031b4164603816b880216440139059134a43042858bf90b961d0c2f782410fee03ac5ec818d0bee268400a8293000e05ac1db49a180c626840bc446993d213bc4728591004e3d4c7ab846920b2142c7a685cb0bde123c3fb84b117a63d524c1c4fb1ae90d3e829834e88ab16e482d4035840e11548b6903d006a260a76fc50d21453b6e0878e329db3043c7334ed7822200f276acd2b14c23272769c5531c793b4668e8a6119253b3e66d90691c793b36086803c9d7304347234eb39a5a298464f4eaf94c232ba753c33b1cdd3a5e6988a6119453a561b482a8972313dc5c84e918b5217a2746ce31021e3e12745c20106a1363e198856e808b06940224d898af635ce19889e6861b0c34123482786d6209a6b4ce4f021e3ec269fc1111a8133fe69784351f9d33ee36e82988edf129c3b74b0780464162044cc2f0112356a2edc10f1c6116760878e2e8627097c2598bc5039e0214209840f0bb60c5c18981850b3a2c1c2b84cf9a12e073a67bc4f90daa0a945b44cf5a1b6355a678c171182d28ce3868a3298e7043c6ad4c71821e3552637c1e3017d31ae0868e3e98cb080c8c9415d854a02fc0ae8492807f0abc27c8a1d007e41024f8c1fb13e1318652b80651a5d309e2808c13855e2e425f3c4730fe92e1e006913c96f7005c04d409fa21a027c54b4b77881e104c22285670b7911ae75f85131d8d026e00f851b013626c2196c46b06592d8e25486bc965336242898d8e964b3c242898f0c9613098c8164ac78dbe14b2536c3eb03611dee1c7877b021103de52a8c90806b03dc01a4a5d821a390a518c10d19b528be0868e3c9407099c66c49f784c240b24d3c44d034125e60868c4e816f0804524844d016d25a6088810d1aad25660a486b4929b004426782ef046e0cac20f4933801a44c247dc2031335055e0ab86c091c30a9c81848b783f623d240fc57716e9207603582c904a1203e27b84928f8b0c5c0ce478785362f8a3a8c45112551b2e03287c48a9708442288b61006a24ac47a849f146111fe00690208183097c3f3405b84ae200a01ec78700b600f4060800d1bea152c3a887c9021e37cc1cbd14d1a9d0ad601282c317f208ec40782b512b62942060c0c10a963fdc087847f072e2d2a0e4c0290b1627a43078bd90c962fca060c54b0d96152c40f881d018200f402d87871bea009420088b705862fe475389070f8207ec001806511c245346be8cbd1af2099c0e448e19dbe3b6c67b8177862e05da45bc05b004a152c40f881d018237d408788b711c213e46fe82151bf523866be8d7b13ee085245bcedd1dbe41d46b9481f9fee152a40ec05b0f921e1a060c03d00b6) (q (ReplayFast.packedGroup 6 0x9c87a89d51d0d228601390f5227a3bcc4488e848fa3118408f87d11142009c87a903b1b520bb466748a19142126c088802721ea275475b48a18222126c75247d188c2047c45080270fa110e62ea873f094e104c2b38565087220223e8d0f5227a40ec4e2813d0fa127166c88d6b198226e612f83c29143118408f849b114125b62bd85649143009c87a8007144622840888b4d1d7522860888bb48937009c89e4461823e118424d8d851e3200a4435d0f5227a3c1c6078b368937126c01490f520763e2c40c8d348fbf119c339449b805243d489e903b000e126c66288191b3d126e3ef849b131a2cda3efc49b1f011186014811f08c21f7c408d13d11411f7e230811f005243d489e903b022235b440c8cbc88c3047c2308029227a001c24d91a888c3047c01490f5227a001c230849b91ca27a4222849b218d11864c68111166e3ab208fc11f011a11847898d8b1df6009c00389d511d63c2a230c11f011a21ac3ef811f011a11846cc8ddb1996009c060800711d6368a230c08d023e11847b88027000e27544758f9c88c3023423082af169a20446ba900088c30234013800711d611823efc11f011a1f7c435cf511f9a36cc1578fd122421e6a230cf711e86118448547df94563b5a08fc08d023e1f7c789802911d6001a3efc11f011a21ac014800711d634bc7e68fd1124a07ec52b81cb1f96095c47289e900761f7a475c06f1dad047e046886b023e3ccc7898d8b14463c2a08fc029011a23a42c8891b10522adc222811f0aca159c2088dc1146e3fa2474cd2f10323e12435c02921d600f40038065011a23a40888fcd11223e120e4cab70392263a36dc3191e051b4670083171c4d04ae09586d082cb288401e413d86f6404204ec10f1ab102360b28489025602342c889e9115e13742778445013a4344249848f1b9637246e185bf094e1c3c3fb804f0cc50236244812b013a02344f490d109de36bc510810f10d504ae2c88027160204aa04ec489013a04f2368c60f004e16443d489e90256162c4e486271a3e04d204ec8eb011a027424489b90b22009c3d488e513d21374580812b0b8e43447d98f810da246bc103800b1939171e4b686db0d6a1a9c2dc85c700a6121a4dcc8eb011a12242c8802713d22c04277812b21a23ed42478493230e171454f8ebc91d7023404e84890222043c86888eb0b22009c26e8b01025637c44f4896d13aa38b24b6c06f12d61b6a475c10f02220234435c489004e1644580812b1be212240138591160204ac4f484ef153e394c3a1ca6719b91b6e13c878309ce259a2e3c27917d63082295c3110b8d14760ee886b03bd048637181d8811b1474046809d03c212240908591004e1ea447289e9023e14ac4e487f70c4e419409a835b06860fa41f6874913721a5c34c88811389048628e8121013a12242c88027160204ac36d90d11e1d1b6e4b682030da3239422290d11f76464c7dc41218a3a02742448591004e2c0409581208a3b02342448d7509bb27a446f85910daa142c2f7838517a61a5c1d982690fed02360468165891204f62c887a913d2047c295863d0c4e2f643078a16811b023404e84890b22009c47289e916021114277812b024214748688f0f1f6631947dc412b93d2239401385910c1e162c0b286b5178229b40a54121a1a2043c72883dd1c0d0236046809d03c212242c8802711be1ea44f488bb0a56189c832813522a60d6c1a183ed02560482046c4dd013a1b441988591004e239409c88bb011a111409e90d11e1e23ac64e46d18da21644868808d1e1d1b462c888bb011a42048688c9c8a3b3f7c5688fba89bb027426e833b0da2027426e833b0a3a027426e833113d24194277819718de0d42368cde70b222394046844501e6372a26ec4dd0b22043c04690d11c0d147679c859113d202342778ad11e45137604e9081021e164404688bb21a2314219cc7091466079a046c08d0db61472195c3f509b902be0868e1a813b0ce4014809d09121d0c2c888e513d202bc19586d1026a16e45ec860f032a00f408690d11c791b465f9862717f206c2195c9e909de23942c880290912059419581950da10cae24489e911ca059419590d11f750cae4f484ef21a2124c7878e3d1f7216fc18f88830fed02be19c8743013a1224057832b12db43447d9474386720274244811111ca27a44b687430656059401e474391ca1644088802909121d0c01e8195131e18f4498c5b90d691d0e2c880290e8606544c789d30fee16fc4984743891227a47719143021e30047418e3b0e863852600c10f21a2395c7168b5f90aa1b224b6c33913d213bc4728591021e00a404e8489015e0654195898f0c7a16e435a8a9f19c6278c72846c9805207e40fa833103f625b205ac0b51d350ce619c848911ca27a427790d109263d342e281651d350ce62448339021e044447289e902ca37aa352c6e303f61b148de45fb9b26043c6a944af8f12386219cc10f21a2386a0a1c143095d0cae0ca89e911ca1644014858b002645140b2832b04361fdc0a586c90d69072631e852a82d327a42c887a9067214ac08f8a1713d223940b281c88287202c014814304f226e434c869b0bf606cc3528748828700a413c8169058628f48a181428f733d343078c88813b122404e80870f7223942318b519e9a206e0878e1a8f73448c244809d010e) (ReplayFast.packedGroup 6 0x3062c8891b1052007401180d101a604d4029877681531374244801d0046164433c80a90182004c4a5800700d60f2425783db1e7912be088890e8793164400e80231052162c0688bd8818302a426e8489003a164433c80c11eca3da47a68f6707923d8446f89e909de416c5108e9c87931d3c478833113ce3a741be83c88183164400e80231052139446f916f01b22f62054c489003a1644054850b01822c1c0b2803d02221ee453b8f59095e3bd20b2c06b216e279c1ad8bfd0685030600e8591091202a428584dd1e9a322c2888f6111be27a4277905b02c902a626e80c1003a164433c84890152237c82d803d0a3e3edc7dd818d1f01147e244801d0b22416c76b40c1803a1374244851f0b521bac4d780c10f7229dc79e88f51de903062c8801d0b5226bc33c80c10b723c140ce8f4a8b73171c2dc81cf04be3d122e3cef31e0206341bd8e851ae60c3a2dcc1cf102e097c643451f89ca3d847a68c8b0a233bdc4168f6689cb164400e80231052246c4c7851f0c8a274c2dc90b7215d137600e860f0056137400581951296467c3dc44dd8c1e00ac26e84e50a172c6400e44e590361ee226ec4dd0c1e164400e87a70cf23d347db8fbb1e1e34ac7c088b712491376307801d0f4e137479f8d131dee1f147b344dd8b2220a400e84ef0f4e122424985bf0fee17a476b449b9e6e3cbc78983e518fd125e888803c86b30d6402e4487a30a2d22235cd971ca5118e123849305362bea230c00f1641117e1f880b3227510fe13187e686431c1c377830e8153007401188db0151030636883150db502a6060846320b24274054841b064210fa21ecf591a22386421a8ef487b73d5c7ad8e9b031a3d421e4c74f0ef10c8626d866e8393049c3698698809f013c355411f84c61e7a060c0231dbd023625989c6810f15b41a4401d810e144c0468321023e00740608d771afe35ac6b78d7b0e9e0cec4788d7c818302344b4401d810e0c8401385910182007446f84610f5223941e488330d6a1fdc56b841903b9047e043832107b6009c2c881c90181023604383db010e02340398027023d10e60398be90d9a0f3c5cc80f4865b10f42e7832c82d71e6c7f790b11fe102360b5808d010e144c06084250b220c8421c8ecb1d3611ac7558bbf004e41840f2879b0fce0cc40fd84ef04ae04e421e905f03b216e44894439810e0c84289843913aa3aec5a68eb688733a645118ea486431754038832082d702340888cbf010e144c21c88911ead023604380c1005216440b584610f5227a447281950e7e02320e4c4610f5227a44728195011b265424385111261021e043808d025726dc6d940878256021a0a1c10d1be9021e0468143039213740608087128e125c46f89e911ca142c222849b022237d420885cb2189021e043808d09ca3e1422f89e9054a0cc42778a6520c913964ea85da89bb02346b44497928e1b54367827912ce4544219c4e50d3107266ba8142810f02340608143010e110a0a1c143011a07220a1c4330182023424b81431f62164401389e9115e1ea45808947088a171c24dcd2f16563f2a0a1c08d0866030424b814309360cec0f4829b0b2227a44578445022210446fa856700de1fdc4b58b6304a9126e046816e892f02340a184970936164445784451f9e1dcc720449b8286023419d90610bb5125e7d889d51f21117e8308f848867050c060808d0866117c7e68fc9055e28144ab81fb040e3f2c610800b1941117e0a1808d169a126a219c08d028603042198fcd1f923e143df908b03f6081c12b905f194110ce19d89d520823e720a1c08d028607262198fd08287072404681431ebe02347b98591115e111424b4143818202340a1845f1f623f247e78f850e1e1b242c889e9115e0a6c35384450486198c20782570d06129c34d8fca88bf03040a1808d0bb63b641bd88a11021072606085910392117a24bc7731c3d117e04684439ea2043c70f41c9832a00a40e488288867043c73740c181820f6c09580c087b7117c219816b804e110c23088e5092e42920b4c1111ea1030604680c10a260f6c7d88f1302d23d447e78e41063e29148218fcb09ba3f220b4c08d0182144c1ed8f1300523f440b491431f0a1644457816b088a3f3c7e491930422328440c89cd1a5d0d3e67f8e4082d30234060851307b63f44014803d0b2222bc58086b51f9e16e443981691f0a0dfc4508fc9069e052a450d06d0d9105a62c888af0a2605a21edc0c10a2602341ed87d1821e382a1edc10f0182144c04683db1cda0c5c70f87d107de31523e8c5911176387c73690831ccd0f6e3e880c10a2602348a1810f02d639bc8a1810f07b6144c4088b5f1ccd21ae1768ce09023043c73643db8a2638c20b4c3db02d11f4606085131dad126e0878e6a818303044e784618002000c08fc5910f5223944f485110642175449888328183109408f8461093603046dc8f57004e44f487a846b1f1610e65df89bc8183126c230811f087236146c98027207643d466280c11b3d10e624d811f0872009c43544398936118408f87d110220abc45081e50402080c4e284392279271663390911d8522864718027021a43d47154811804e40ec87a8d2b01823e023e8c027227a43d474d88911e79126e230811f084a1f4424d8b291e02009c87a89d51649126e24d80271021126e45081110936))) (q (ReplayFast.packedGroup 6 0xb042d084f7091210944728a61144200f44fc81a51496190c2eb81010c3a1492472c03f091201142048425002a024431745a18b4223947894929902a1d960d683888b4323943e844d989b241f2022c765008a171a24bc01f058216840fa4091834a443451286430a9a024429285d1152d0116244803f008a125c4a5899f12523c741ed8ef4929701bc27b8ae1004a2af44a58655115e25940878c7d12cf1df478a496598921d44706494b924a043c78b8a671a0524a60878e01169a3852492ce0f14ce3352022c489092e13dc01f80451237250c0b24045807e122402247658eca00fc212807311ca243e46f862e91cb027c317451580e62aec3c284cd0a2a17241f2857508e6106a3bfc0110efd237e2ea88090e7e2ad429684650c3e1c0c50b4045804210942f48abd0089236e03788bb8caa22ba45bc9a718f91f0614d87c0915f1fc442048a18a5a21fe31e861f0c4f189c58743ff852209fc26a89f307fe02aa3e0c40100e626b43e090ba9083100401148298872206e56f83ed853226fc1f683888f7301bc57047a98a521e143bbcabf16d614b2364c07307d20fd416d88148d6b23244948a34808b01bc160804513f206940cc861d212500fe01f9148882b06942df8462807f00fc814409f813e1dda1e4c781007900fe01f86b5079210543d4899f0c5e1e0436481ef1a051ea627b84150d92292463e44159e1e361c1bd84148b97294c3f543c98d6a0f24237c4890f710f263d485cb0d6a206c1e4836d1de90f263fa8069034a298405884f7091210941e48b71105211bc3a78493096616fc2eb8459149629aa414c2a7122d206e35a87f78dd616fc40747f5821e38523d4c6b5007e1ea23f3d0e51e2d1ea624487a90f73407401e47a989ee282c3aad10d0eaa00523d3c01f152a2a5c1d3838707d60fb41a083cf215607da375ca95152e0e9c60a83868d6b1ad478987d10d6b1ad437547799c2a043c78e46b58d6a1804317877780da17540d284590e7d1ad635a87658fa23c4a3aac1a500c22a5454b83a701220e1c1e781988d6b00fc35a86eb8d921baa35ac6b5003e01b400a80068ddf175431746eb9b0a1ec478e46db804a005489e46d1889a26aa35ac09f0c5f44447fc409f8baa027a2e5c03f0b8f061c787409f813e1cfa237cd8114c2340209ec4a7104100fe01f8f19228e00fe01f846f1e0d00fe09e849708de04f4789803f0aa6048c6c2403f827a125c317846f027a171c2378ef5027a3c742e5803f1b09171e63e8025157a340c35a85c71b091ad627b82ab0cf303a405e462f88de04f478945e980424372237ce03027a11bc2f4810f024635422f4ced70b9716a42e3c4f7084a282c022446f827a1f42022c5e9034a01a422c85d70836191c5258044827b452409e842508de171c783803b00da1d546c245c788de133439f813d0b8e133439f8425007601b43aa8a2c807713342948abb0f0a2afc5b588330a5a2bdc010841b08e600ec35381f488df172c872862f0b9604f433c80590da2019c26780110d6a29f43fa846f071e1cfc3bd815e8da30dec08787c7048919e631785cb027a19e435a86c99446259235ac011226519e631785cb021e383470987c70cdf1b1c28c462f9c06172e09e85911c0a3c5c7838d0304c604348d68e8921160dac6c285d51529146639b8688827b452489a90290b9604f470285191e2e18bc0868e888c5f133439f4519854e238c3278e891a062f9c3fa844508de26ac2168d8509de14622e5c425091212bc81485cb228d183e08781111bd1172e2128489095e04f489645c782223a1a2dcc73704c603a44204519963e14643b24591804a2a9a2c5c451135514f603789968a23144449a405f975a017a297c4d51719147e4c989f48a2b01cc55f8b6b011d12be78884af1e25128622884a08a231354148827f0a1718a434e44dd80da4082257cef50a163c54787844b095e13746c244af9e2a40fc27788091d122c9c2578f068a17142c636450d94be27d2285c5d510121cfc277848b09cb25b421844dd80da0682257c073155912864ce842c88d301cc825445b894e28d222ad1b710fd10ce038899687cb01b445e899309410f6e28083fc865b0e0481942bf8daa10cc1c241698f9613ec1558bb1166d042e0d285a0815314dc19e83268047090415f89ac803b164400e852f004602a40b48df48047008c2c8801d216e042c22a891a82d302a469f40c184720762024cf9d1e6621ec8014023815200742c880490792008c6fa801d009202a42c8867900460304542816902223f344718f84818302a42c888bb0046183c6b481111fa23c4c7e78fc90c5e3902011c591003a008c28a853d065a26ea054d0d101520784244801d00460f6c08580c107ca12bc003801308d1030605481e107b6042c22d80a903c20f6c08580c0895f007406889e887cb164400e8023026a47245ec410b803a008c2c881a500d2443485b89e706b60d0c1f683d5079a03940cc88390a1a042a060c3db0152007401185910cf203040b38b070026001c035811107ca3aec09e8eee87cb296c1f28a7487b700743078591015207841e483db08b7116c75e43db803a164405481e10792183c0b343c9834a01a488690b713ce051c020834307aa0662060c4891dad02a686880a88093164448d8829003a008c0608007221e01243bb80d90269) (q (ReplayFast.packedGroup 6 0x1afa02ac0550092011c2448043029e00f40858a61044240747c54221891200f42378161937234d2085c161203a042a0a7c0490086011c0a7855314c21fdc7ea8d3513da3eda0a7c0490086011c0a781619f1632443a88f86829f011c021804900aa1fdc085cfd50a96329a02ac049008e12240218f1d1e2a011442e89b505c60cc40fd803d0b8a3c6c24988d9084e464a024c047008600740248f111f060154167885d20e21fac7e08261048a0dac57a85e9034a20e406d4055803a3e0c0108fc300aa00ac40c8eb280ab00747e38f83031a3afc034822100aa10041eb86eb048216fc0a7405580aa24fc6964049808e1224021802100920b3c42e90710fd6042c0b0803d0b8a118c030849309de039428186c288c7171420a8f892072346a20ac37f1b1a09120b0c04910ba0b3c01090f104420584023410b8086011c2448f1718fa287c787882b0216340c01e82eb8b8a40e2024c0470912010c024803d0b8a203c75c414f8316053c4a040498dd616fc110840107ae09040d28069008a010c02380210926203c2778f8b05ba118c14d836b087625040c58d348087012432880470912010a024c2eb136a07ec024841515660732175c2eb0b3200742ce4599808e0bac24487550b323b5a3aac01d0f4d1666024801d06f60bb408787550f1629842cc478b803a337a3aac01d1056337a175c2eb008e012424484151dae1fdc7d1878b1f2a27b46928a610ea91e2e2a98755992e2c3471b4415808e122476b8047004201a41bd84150dd50bae00e82eb0b3a011c2448ed705d600743aa878b0f4f043c730478b86f60074087890b05361fac2ccce650b3228e2175c04700921e2c01082ea8f17011c2448ed7009200843c5837b021e242c73f829b062e222c0fc478b808e203c2df890b05361fac3d347559056016442a80548b3316fc3aa4301821e38d2175c10f156638dc2cc8e3a8093012402384890c860b3c42e907105d50a7e2e2829e8093011c24489e9008e122400e8049133a0bae76b82e3936a0b3c01080690bd20c040d28a008093011c2448ed7003a011c024885d00420b3c878822102c301a40d282eb01c901260228f291e4e3cb45018f2a808f01240b082e31e261e2c0238f848f1700841fb801d1f7a298441587879942176e7208fb114aa3f3a1fbc8191a5d0b8e024816107ee26d40fd87d1021e0b8c0e643f78092011c00e804902c227241fb85db062e00840e681fb10aa07d21fbc049102205863c3816100da007401083f70f92027c3d7878b1f8e3e3c7dd8ecb134e0dfc655893d04d634e23c5cccd0042007404a83f7131e3f0c57a88190f1628e24c7c02113660c7c6f7837f04d6263c49e8cda936701b401080b1039e073412f81fb03ea0a6c4de8ebd134e42224c7c31f00da425c4d38ece8f5f05843c3809f0f921eba413c10f022237ca3d7c3170042043c08881cd03f607d414d890b1bd91e2e2df82911a591e1e0b0806d003a00841fb87c9013e1e1c7dc8ec91f8a3e344d3837f195209ac49e8d368f0f027c0888b4a87ef0254036801d0075058600e8095133901264e78161009219444da81fb07ee26cc78943f7962e1f42024c9cf02c200744e480491fa23f343d7874f0e5e0dac3c589cf02c200744e480491f963e14130898e80930c5c1fb804921850fde03582c107ee073a024c04910f63e8408887370e9e37d45bc88270e5d058604a87c9003a00843c38a0b02c23f047c4809f181a09ac699893d105632947228a551f69058604a87870f9228ac7c78f8b0e6e1d3c5bc872f013e05847554a2b803a02543c38a0b04c2436c04f8def144b09841e14a0b808a3c423c3c0950f9200745058a250f0e044404f8eb48f0f0c5c0e681fb013e303418783310f0e091a512c317039e098404f8a0d821e04446f64a0b808a3ca47938f2d14073c244fcc74f06f61cdc39749cf939e401479a8fcf10f63e7c4f4c651008700740218ed6939f02543e4801d139e27a47ee8f8d04c20f0c04f8ec893d3274c04f81111dd1274e087887b1c71273e0228f2a9393011479249c58d8a19d24ddcd41007926ce7e5899b1f0926b63898a7e933b01144728f28932b13dc53342eb89de282c175498fa1b639021a6c1cb069a073a2d3cb0b0b4e41124b6c10d1c8924465388fba853f0a7c8834095812a44ca22ac64708a9036e1678055834a01a4010891101b644540fa400981fa002402a4301936a0b3c034802104760c044d9410b936a0b3c034882b0aa6042a4b2ce2f021e3e0a3efc7df0ce91f1e3e38a031c690256036851b059e02544d8494b86aa073248dc44b089a32e204ac02101be02540fa490f93861a6a175c17b05d605d21f0c34105960f82472c6a10c850bce00d893c83930bcc0e4474181b21162321c0450c3f007489f449780de007446f432d80de0cb40bd445588aa0b72048c06b1419010e2f4806f01220694321849700861d02022c045229114962ea829082032df41744045808a00fc08085250c3e36140f78d030fea234463e47f589ee292230fc525008a00fc30f88e513e60a6c27b879b0fe9239650d90e48c3f13dc24784b3228114962928425007e3c4c080807311be31b230ec4a70a5a187c2d0d1290ac9149601f852500e623aa292c1010fa2109448741018b42040401f84f70912288448d803c820300fc0358021000e) (ReplayFast.packedGroup 6 0x94626882d031631340248abd09f203ac71b8e3319b243040748a67020638d42478493108a1b5425385bf179201ea36dc18b009208ec3258317021e1adc27c806f004a432c36d8c5b1492395236dc06f004a432c3bf8c5b19ce20b438b8e73117639e235bc4f9101e421424785bf0af6129c2b281cf039a127c2b3825703f6111437c86fb0e1a198439a86850cee1a7480480251d81192e0c5823b0092043c3258e39060239fa325c64b18ba1b4472b464ba10a15ec40785bf09f245345618c5d000200445878ce9032e285211dc18b00920134408823b1446043c62a887b1cd639a41768025105a33847338abd0daa393c4858a490536247a11dc04d021e38c40c58049009a043c4088c5500de08ec2c8c9331cd508ee2808317039a08ec216430180de24ca11dc1fb00622ecc85d40a38a0213e4803404d8092062c18085d500e2013436d8291021e028c43d89a718b1028e2ea829110f6394a026c425021e0134051823a809b043c026823b9c5a04f4626404d8baa10943ff82e90caa1b4c03887f10caa175455a87d3004a22bc026808f047614b434c8465049205ea09ec13d0e7d0c0602482e501d6062c21280710102222c2c8830110f60bb44a7430186020c5c4458293021e1f1c017c02f0e6e25722c8c591021e39ea2c8c2e513a513ce0878e3885cb175424b82e90c961c0a082c10f18b9020604087a88093062c08282e51ade2d545ac8c671d92012475e8ecb044711342178a4914aa10442ca857f0f1e13cc2b587d680930b940828ec9007a01242c88cf3086a37ba0accfb7046a3f32082c969020a1ada093c2851f9104164b4804905ca062c21281270446043408280671c7a391447b829109aa18641bf8aad1c8645dc1c7410583160b94024812712f2088c3ae81050ef611340ac83c304ae097c69a8a8b070905664dc81591a6d1dee11e898d04d634aa082c23d01de3ed46c68d330526303422680e912c6041441e475d847a2cdc368898c871f1a6c1c28ac684470e3c0244127809208f4172810d071e164466d825f0eba422c7228e47004a133436a8223024e41c23aec04905ca164466d825f06990e3e086819314e5056669883531a7101260c582e50092319c755803d02b20e3c75e46d9804a01320acc2e51d92062c01e807318ce35bc212803b014e03b40758def1d8a33cc18f873701d2099c424815912b901264b480490d6f062c172810d050a39022d7d01d1c810d4e2288352806711147e48e41063e1e240fd80330cee148443b404980920b9465f4081a26214a455f80010db21b5435b823a80930b940c58979010201241c7818a8b032a2c34e438f80e6269a024c073084a00948658fbb1f6e14043cd87c1009102064bc8073084a029c01d810d004a336c72290cb01d2099c7238501010100ee039913100760004865415f8ef6057c1c742e59dae0b94088818b0b02043c1768c4719a6167603389a68b03043c6f8810f10f60bb46fc8b5d19a50b960888e8f004a0b92282c11114b50846228821121910b9608782e50222353a172c2e5219601cc76b42e58316085608781111bf614046ff82151bf90a1627c8a20844707e44808873029618f42d783c08317062c30f4221a0e207e20c5c01d05ca088c7c18db11c7e043475f8221139a327c28285811f7a2fe40128abd1f5e018c71f8fc50ada28247df8401218209040c590151f820a141c286d5094e1a6424883a921cd16062ea82911f8201fc13081ce8a0b018c7e187a721163ef41308504844300741728d2d05ca007411182211f0514162ea82911f81088e00e82e5044638fc7de8db1021a3afc037802521963f0c4c482d71f8e14143bf8faf1ffa1e6c4698fc08a0b01bc01290cb1f863f1c3a78db11a5a278c7d78997193e03a45338fc10fe2040c42f850316e21d7409d422385ca007471f810d1d7e028c111849685cb007463982e5003a043c2828111007a273472d85810b3a38ba2c0c9cd021e006c0378ae12196393473081ef19bd0b9600e85050b02044401e810f1c5e396c62980251cca260c73088d91cc60b941768cdf157a39345148897039a411c72e45818a0a043c00e85811cb524ce01290ca8b03043c088803d00de009473290cb05ae398427d879b053616043bf89f31c9a3ff472f458198a6337c0748a671cbe03ac17287f102062112028c0510b0101361618803147a241c02689be8a0b141400e8111021e37cc2ea80a30522236672f887b1c5d222e267873e8147019c05140a780ce004426782ef154e08dc39f815315ee153405340a391be1cfc2ea864b1006028c0ba48398e9e1ab23ffc0730baa2ad439f88df09da192c2fe81748a0b0074282810f0b3b0bb466f4505803a167400e8505044700941114505821e044424b8df2844701cc16189070ffe2a8c28240238446008a40bc07312651fde40c8cc48f5f1b5409347a782d23f0a3c5c25f21b638fa3aac02521d51bae6358ebe8b332fe4142838488df3edc7da82612115118e1138c1713fd0f5e0878cde85c712cc2588d0a80ab2394708404990b610b2023cd331fb63b847da40438f92010c00e8049008e3e0c7df80551d660074788822180fe067202ac01d1e2201fc40b40478092011c244804300aa0b3c42e82e3066200f40a78f8f1f0e288427786c30e9a23c47c6414f86fe0a7a085c6bd126e)))) (q (q (ReplayFast.packedGroup 6 0x73c12f865a8413003400d913d041108ee006801b00b70e0c02d41f3831600bc02c8425001a07cc17b82b504760d4c4e6810f07ee3e741768d4287ef288c718435383161094017800d00b207cc17b8ed7056b375c3d184cd0b4e11f42fb874915c60fd4550423b805e1ee40f988171dad07ce01781f3001a006c15a913d021e08ec71842b59dae006c0068209822240ec46190e283e700bc3dc802f001a006c02dd0f51dad013600d8b86809301c4898402f809205340c5804d005e2c545898c3500b607cc8bd8daf1b762924217841114aa13d427887930b2a15ac31c41f3856a01340178c35031608246dd8dbd06a636d433f8d9f03e63314195c01109be2f4c21141f391ea10ec0fd829b182e07ca104c04d005e36dc0c5804d005e30d415a86a100b60cac6cf8261162636ec51a85190a96266c53984ab041a08241b7837520fd0cae026802f00920ad4037880304ae33d46dd42b580b612240c5804d005e30d42128975056a29246d742b580b601340178db903161224212897505ae36ec15a867d1aae249c86d878904ae192a15acdb71b761cdc2168a67088a331420e892701d61d144f0405b831601340178c35009236cc02d8223027a36ba111c0710baa36ec1728abb0f4e367a02dc04900e2062c21288de805f01340c5802f00b6088c27c82b507ee292427c903f0656328a1fbc4f9193a1df47d9832b891e287424984a70af616fc4d042b58316088c27c805b005e013415a8a49009f3edc27c848f0926287425385bf0af624440278564856b327465384f919561ec43cd8ee119220a6c4f98c2a8447016c017818b009a012415a83f7065604f47e78bd717aa05341118fd086573ec42ea873f0522129c1958d2b1f0203a412f808287ef327465085d510121cfc2778517094e264c81f8ca30c62168215ac04900b600bc0c5804d056a0fdc09e86d11f990fde0c584251f623edc0388aaf0a0220247dd852d0efa1ec42328fb31f020ec445742b58092062c2128c9d19422abc2ea88090c3a1cfa0acc67f0569044e3c48e3c80b700bc0c5804d07ee13e42278159009200bc026818b07ee044c11a84f914ce34ac031814d1f721cdc5e68bcb09f23eec02d84b50956124c50e85bf0b8615ec2be86390aca1e4c2bcc5671481113e64e82351949044e27c8579022605665248fb4822713e4244814d046a05645e58bcd1f72184c24989ab0b82170c2cb844f0faa1adc18f81128af332746528a1b194d0fde1fb802f009a01240c585790d1a176a2ccc5991f611a36038873f094e04f402dcfb51f721cdc0df8a3500b63e022ccca551c8115e66548ca1194a01c439f84a70e6e1a340df8257100632421fbc02f009a01240c58579084a0fdc277880913110fde21283f700de292446f8fb08af3109465084b980e2237a237cca9194a291462743f7949211bc7c0438380de432a195c06f10060b0c34982550d7a29441c1895a805f00bc026818b00920fdc25c859906560e1e5fc84f90926123c8a68a1d0b7e129c001857b0aca3ac42bb8575179206a436b8272865700bc026818b00920fdc25c8599004a2af40c584f90926123c8a68a1d0b7e129c001857b0aca2f242bb8575209e15e40d481a702f209cc1c386df0655166603787f10caa24cc27c88410efa3f547eb87190d6d12e625c8c911952313c8a68011086a30aa25cc06f1952425c35b80252196329a1fbc18b009a00bc27c83f7097216643be804901d6009455e82930d624304081870301d2299c5728f891b1a20ea381cd1b06aa36340e74599809232940128abd14ce30aa25cc3f7060201221fbc02f009a062c02483f709f212e45338ae50d6e3f6a25cc3f7004a2af469a83550d6d0fde27c8fdd14ce00ce69b8011229900be024818b009a109401780330b3212e47c28025157a0fda25cc06f0fe21954499842513121df44208fc8806701240268033005e1c0c38b877b0f4e3f2c5b0804d009200cc01787030e2e1dec3d38fcb17aa1a8425c47a7911603ac1498d8d0b5b01c42ea84a50946145c24584cb0c5a15943a285ad10e91dee7e7875d80e2175425284a30a2e122c534862c8e2f3e347c28f8911161b6a381c025157a1c0c6c6908b10ae073a381cf8d1f121b6e57c8d1a806700bc024806f05ca24cc7e7818b084a26247e682d713561144019402f8092062c2128ca91942222c172859901d6425c1498c2b194a099c01746b19fa6299c698459980e2020225cc025157a34bc1308a73133628d428c836f06ea083410484b920fd00ce075803284770dec5118a731cf101ee087886a809b01ec0268049031608ec2cc8685862e07340fd837b12160c3c14d89988c9707ec27b9085101e434c216857b0b7e129c22285650ace1be437d870d0cc21cd433b869d1bbd166618b89b7021e073c6aa825700de200c6b1825709ee421440790d30af616fc25385650ace094437d829b0e6a1a14358869d0e9e379a11dc10f1ac901ee0c5823b00f6166418b810f10f613e42478493143a129c2df857b039e073424f856504ae07ec22285670df21bec38686610e6a19dc34e8e708b33062c11d807b021e192c27c8c5d1cae152c11a86d11cea123c4f18e7b1cfe1004253859919d1192e0248025157a0bb4674407b831608ec27c810f0db601ec6268a491c5901ee0c5823b0c960c5c08786db0d6e) (q (ReplayFast.packedGroup 6 0x13c0ad838308c60724474415b809e062c017804d008e008c02d8127139a10944ba82d9139a40fc7e48d311dc23f52027c047005e056c2318023031600bc026804700b6049c0278fb082b7008c0c5802f009a011c02d81271f6213e44e68d2b00363ecc02783831f723e0412f8493048a2b9c395833111e23eea093c9cd0036109403885d510121cfc55784ef08b21194296838308c6049c81f8f87103234c2093cfb91a5638f421a8f8080b7008c023802f0316056c2318161007a049c01181610316016c01e810d207e13e472041c989f240fc4f18d3082c3008c0ad802f05e6006c0db81611d56206467941618046056c01782f3003606dc0868cdb103238aa0adc18b02b600f4086802300b600bc0b0865904b505862128975207e0be20adc05b0046011c017818b05e6089c0ad89ff0fd60f540e4415b82c227740ad8f8682c33b1c0b08f8a844f0bcc03982150342277422282f9044e19d433b836921590be652e8ec2842b3ae4763419d850a3f320adc2151a61016e011804d0445008e023818b005e016c088810f007a27340118463033a056c27c903f13c6338a0adc05b021e044401e8023009a00bc00d8383139a056a0cec02f00360e0c4e68e3110323382011c05b022200f401789cd008e0b64011818b05f213e402d8111007a00bc4e6810f207e338c0f78e728047016c0178047009a044401e89cd033a01bc32a87f100450be60c5805b022200f401789cd021e011c0268e4f063a0b664ff87eb07aa236c0e4c12905b20be40e443538a0239aa18ece6b04272774733405b808e062c017805b063a044408782f308c6006c0db835304260bb467142138426206466943539bda38cc109c21310110c76017801b00b606dc026810f05e6056e71682ed19b9016e0c5802f00b6056c087831d05e6006c67388191c6d0c76280903f0a02288c71987eb05361e6c71d421584be422a0adc18b005e006c24b821480b7013402d810f1caa288c716405b809a044408784971be1011e017801b00b6011c0ad8f89063a206469989cd12da00f218ecf8900360bcc40c8d3282b7013402d802f0316056c1a98235063a34bc4e689ba86a73ec427c8a671a562734111415b808e013402d818b005e056c1b8801b04c20d4c1c990630fd50e4e17987b51a610d4e556807106a50dc67c682f30db50ad686d8e2a82b70bcc7c087b51a55011e026805b031600bc00d842502b63ed41b882b51f9613e481f8fd3044e241c02342b580360dc43ff896d1d89056e017801b009a0ad448382c3044e19740ad83d906e71d7c185c61b142d0ad6017804d00b6062c15a801b06e20c2c212897515a234bc18ed0131f9d0c2e7d8823b1a550ad600d8371084a01cc0db87ff04462ab412d810d148a3b2212dce471c96390c28085ca844728bc75e405b83160134017801b0446016c12d8111021e00f44e68e351032339212dc05b04b60444087803d139a08d471887b519c1096e02d825b1f26044401e89cd05da34f212dc05b022200f44e6825b09f2299c43d8d1c84b73e441768d3a80b7006c12d820f00b6043c1b88e791cd23b84672405b8036083c088810f06e200f4037805b0b220cd4673405b8a02286c4d5903f0b1a33842228e67097a089c02d425b84b60ad44e68166856b043c7278cdd047713e45334223805e088c11d810f05e638d41768ce4847700bc02682230476043c17987c710f6336427984bd146908ee11d825b821e394a11dc10f10f638b20cec10f1caa38b466e819d06162cda111c18b005e006c2128073036e237c00d81b70429083e1c18ed6836f01cc865405b938a1a2a026c18b005e016402d804d001a10940db82f70382083c01e89cd0f7233143da8d9e841f013402d81b71b7a00bc02c8db50316003417b8425038236cc6dd89c7094e108c4938882838308ec15a41b7805e016402d804d1b6a2c546db81c11b66088c01e89cd0f7233143d28d9f1b7612dc47a843b235a073c5548acf063a096c042820f077a1cf40db4223805e016c0268d57124e407c0e78cc504c21b2c6cf41c186e6016c0268223038235ba1b9c05b009a36dc0c5802f001a006c2128db906e636cc4ba8a67198a273480e8d6e86e744f487a8d6f144a367a159c2f31989082e3aa8cc483831a84026805b1b6e00bc02c8db516262c54006801b03c243d41798d9f198a1e944cd91ad039e082c1b983930566090a026c1c100b600bc006801b031601344e687b9229a23a2026c02f009a070602d802f0316070401e800d021a453472041c180b600bc02c800d0036062c21281c107ee0bdc11d43f780b600bc00d82f3001a43d41fb88c306a63aaa1fbc05b005e006c65f8d8d06a72d6c60682448383003421281c106a60bdc15a4353801a40ec1a988c31d8e422c7554353882a32fa02dc3f700b600bc00d835307062734087844f0d0a35521fbc3f70316016c0178353139a1ee420e867d089e0c5c0e781cd04ae192c806444f99a20bb46d5441d8f4a07ca1fbc05b005e003400d8353139a1ee489e8ccb1b461f146ee435380b6082608890f283e7249c0e7405b805e00340c5914d00b501ee006914c80b7062c0178059001a006c21281f304120bdc02d823b1dae2734087807b1c6108ee6eb87a3099a11f4419881e841307cc017823b0412044401e89cd0476043c7188e6d062e) (ReplayFast.packedGroup 6 0x5062da8140842f114c011420f8086008a0e4c1c5004507061bd8d0c808f011c4cf411d8e1e464408e86f4836f239479d41b58a2623bc2f684cd15c62b6c550803b07ea10da0c3c18b030d02b6008806509be24d413f8423015a1a742fc83a70e91062e28b86d505522dbc2db910113262cec45f41878fa6117c30d913a82a7079483781a0808f011c30f41278a2e1f4a023c045008e054c3ae862e8103133436a8bd3157e000c2114047808e02043e840a788a21382040c081008e054c27c810f1c1e453424784b700223352040c0470fa2054c0538047008a020400e81268103008c8968023229a00340878e150d7246aa023c15301023c4c02284f9229a28742478493001a15ec25385bf0aca2f4c0238c7c814f008c053912d13aa380a053c1530046029c040cf1309f20202053cef51e263c1c0228cf7014d054e0a9861e82b718fc2a4845e82b30fc43a5851712761d7a0a9c5c7004605640ad902902a61de40c38045031619640da91ab067607ec0f4829b055a0a843e88073137e2fa440a811106d6269c0d0830f088a111c1a586750cee085c36e870d0f6e1ef414c870921f6223c03b857f084e067c07d80ba836b3c4c78b8f1b00e622dc3008e05010e340a0c5c187003a12bc0c58f3109363cbc0888ab9007a1e04683418789f208d48ba849314920b8c2e28c830f023a4a0a9c02302b2056c81481530ef2011400e8187036a0cec0f381fb03d22dbc14d844506460fc20dac0451e2601cc4d381a118fa11145b7858703f645e42ff4187895e0cec0f4829b030e062e039810f155a38320c3c0451e6a061c797415382b240a4022801d02a6049e24486d522ea129c1c2869704fa049a0b0c6d5126a09fc1c6901a82a713e481f848902a6124c24785c5079205820c3d03f11e213bc5a2415b80463bd4011912c82b300744ce802302b2007477c89d51e2105660ac815b054a27547878f17205a091c1318c0f046a340c3c08063116e3c4a0adc1591dea3bdc77f837b235a08d46808efb00ce18044d38c7882b305640ad86d5030e0a944ea906b16d23c4c6f08c0e830f1b5477a837b1216091414d82570e961a643a68a3a82b7056400e84af13aa3c143548efd121610b414d84ef0d7e3c0c362907882b3056467b8be51de9056627c801d143a123c24986030bba127c354853b0b2e0a940f2902d20d607a405f834505ce0e541dd81b50fb227545c441318c9a14fc48e41278e9218ec32380598a4e117a027c48516d62f22026ccf120e100ee8228b6b0b4d008e011804d009e3c4c01d8d8503160a3c78a84f9008a10ac63e846315a23c5a027c04d0046062c01d804f1e0e049c02281311e2a118c3f58f170536193c02c4127809e062c011804d00763c1c0988f1518fa113402289a7000a019c681840f1656129c0938f168263011481f8aad10c613bc03884a7093a303c2df91068077008c0268d85031600ec7898f0f00f63c4c63e804709f201143178025157a340c0748a671e2e2ecc11040a7808e01ec63e40819e2e123c8a684b70022340a023c4f912cd00ee011804d1e1e013401180471e2e00ec783818b008a3c6c4a68d03052618bc07582630b59011e0c58023008a109402382f708c600340e0403b83161094053803a80b30bcc681404d809a008c4cf404d80460164040804d0316044401e81871c0604c44e6810f004602040c58159207e056c0b088550fd505865a08f2e82b7123c48589fd1e5d04c6087813102b313e4705413194923122093c7af04410206012818b0046020440484ef00b201340c3903f024e380c1bd8247021e0a6c3f58e0c824f062c01180810e7e129c0268059030e01c42ea812706f6062c01184a7024e01145fc8eb1048e0a6c0fc81310b41054e5248c80824f208463d40818046183a02cc023024e013e0c58023008a00940db404d804601340c5804f001a45343e8404d8316008c022804f003606dc006913d05e60164212802f0099013e0408011009e1d5476b4081809e062c0118153010201140ac810f1c160e1c0224153809e062c011810f0fa213e44924127804a062c107804481033b5c027c18b00460114212804f0022133c03388d505de08dc0038af702a5013e0c58023008a1d74011803b008e01360888e9319da3a1c60791ac808f062c0118045084a133404080030f46108c2bb856116e900ee0c58023008a109401d807305ca0b0c14683ed100500be17b81c08047008c02780471b3e062c01781271b66006c02681610079013680e837f053e36e2023c023009e062c017804d1b5e049c6d9801b008e00f44e68383198a3b846dc40478b8a2f140234127824e367c00d815b1ade05864e687f682b70dfc13582b2824f006c0db849700b725a46b7404f831600bc011805b02b6013402781c91dae27340a6801b021e05840938463044e0c4c3428cd0844f330c4f68da4824f056c017818b0046016c026804f1dae273409341c99dae27343d281cf03960c5c0fd89a90536090c6d541619b462064665404f9b423b5c4e6804e82b7062c017802300b6013404e801b022200f44e68383024f043c6ae8cbb1dc2358a02dc02f00b6008c179801b036e049a02dc023005e016c17981278036043c6aa88191975016e01184970411013e1768cc6808f1b2c6624023809a00bc00d818b008e008c02d89cd024e))) (q (ReplayFast.packedGroup 6 0x113c342805b205a41ac60682630ee90bee00984cd0f4611546eb804f08462f24002857707921b7c13988330abe189c24e40f183c234ac111809f130a36bc07480710baa129427780bc8093054c087811101e2004c2968a0d07ae2b742ea807100920bea296c15301e2004c088810f089e14b48d786788d0b004c0388add0baa0bee17d8aed0e4a089c0bc4679821e32ec17b8d608a5b004c266804f0092201c6fd8d4f04ae422a227c01309b903c608781670a5a38b202cc15300b203c47c08e2b1f06004c0868eab221a0e4a078c10f141a38b47178e3100264434068d14d1aa90166078844f01a2124c02c8437235e33146cb8db689c33f046cb8d2c80b303c4068844f086e03c4068844f08c6043402c91af1add118e8d78d5680b303c4227815308c603442708387235e36e46de8059071636d202cc9df00b1138607880d1089e0c8a02cc617009a04dc02c4493a35e36ea068c153089e118c32780d301a24434235810d19b6365c722446b99e6365c76240d39c82043416c40d1a21a007c00386eb070e085406880d305f2043410384512326392a069cecb07163b0a068c01f0c2e034406980cf08be163c09a40d18daa007c068446383c23ebc69582231f723ec48868d97130a36bc7da84631f6e33dc25a444f82a607840098faf1a56088c7dc8fb11b2e3ed422789851b5e03a427c80bc889f3eec7d7844f21323eda227cfbb09263ecc42d84e081e3054c087811108d6119422780f1221a19fc34291af0cb732ec6cb8d60889f043c32d867f0a0a113c3468e6b19c2357415385010cf11a361c391af1ac51a164ea8d5c889f46bc6b380a71216357c14d844e8cff46bc6b2465b821e04443128111021e44346fa8df3003e0e1c0038dfb1bfe029c4858df70536185c36a80d18216130406881328c4b44346fe4465821e059c886846488d7043c0a9801302ce393c72b8cdd1c9a196c235862508c9196e3d0890a8c4b39640538e510927185c31243f987e20fe424983fb05a5193e724910d0c9704347644641821a3af231cc013009f13343d180811bae013c21140b38a36219c5bf913b0c3602ca312c00107ab069485b81330ac641c41ea83e08c2f14845c7841905510816199820503cd14b604f846593aa356222ac4cd0f290f5e8868dec857f11542eb4153857e054c1eb801d193d0f5e0a982bf003a043c62942bf82a60afc1eb801d1a590f5e00e83d6857f11940a9852d057e00747de85cb9c7e143e259898b1f890afe00e810f022237cc1bd91ad1cbe0afc8088e60857f1024732833b13aa242c5408d5b0536397416e8069034a143c0cc8ac5057d14b6296801d1c7e043475f873f1f8a129c4c5452d803a043c0888df3013e14164ea8d5a88cb054c00e896483571194627415382a606ac28286170a5a313c65084b3131632a2296c10f18aa12cc4318c5706f60c341b691ad091e13bc62d829b07e231620d5c1ab0a5a172c391861d821e1f6a2e5c639021e292418689d509de0a6c16e8cba8a5b18740d5c153035614b43128e41011a37ba296c10f08ae10240888df51bf212cc43190d3091e37dc6fd84ef0daa0fe489d875f0c361f8450b41ab88ae06ac0a9852d0b96189652a85f9889a24147e745cb9c823914259917510c6434c2478d571c86391c27783f92276140c3af85d107c114b6087844d14920c34277829b054a241416e8d5c8357054c0d585cb1c5506ae22b810f141a38c471a84b322ea218c869848f1aaa38cc71b84ef003e06aa0a9c62502a61416612810f1855054e2fc86250a0a313c0a98465821a319a0a9c42503c201c42ea809f186a1fbc5848ca5155e202439f8aad08b2328c23281530a591416282810f013e2754617463999b6295469b46258bf2189409e89a7000601b48d7805a8c4b2924186810f022213bc4d382a5101201b46a7461d99b2295469345f98c2e04f42f6ca0d1999176e0868eaa8b9729547c641ab8356117a2e3c951149116de86690cf09d516b608881e7235e0cec6bf45a79fb63f3450f8ca68b4b17544334581889a1602260c6c30d7e140c26080e08b430dec2c841378b1e06a409b43f790121cfc1fb84968b230cec0f390190489163625988208ad713e427d8fe48a9b1b8c37486810c8e3014481454b80d624640cc854d0c81120e14580e30daa1b8a063c483153223dc06386948a8b46bc449451d9d2e36d227ad10d1ba5119e5b78467055113ce64e84b5a07a3eca24dc33b1fe5120e24188f70d2a268c148449393861514169448786222e5a23ecddd235e3e7a231c0e9054a13ec05e445389be0a2c0c088ad0d361ff411c426f84de1fca227c3f107da277c293443786963e12137c4df17ed08ae137822b0d1d107635e86c30aa2149a20ac67706d201721fbc5170b490fb61f886250e950f860348eb0879300ec43283f50e910e5608887811be90e4e6cf914d1f090e3614d856e870f13dc5374371a29a367a1a5d1af1b650c8e8d78db0863b46bc6db429f946a0a7c58d8fd686273f0c4718ebe85f7077c5f8851d05f605e217bc37b23590b96136809a85b344346fa42b39f8a3f5c7f1838b19510ab60ee81db06220a8612b80c2853f3f347f082939242231439b84a7124500be00e802e84b700444d642378812121a113c0131599088e0b38222835b06b41f042218f76008a004c0170011) (q (ReplayFast.packedGroup 6 0x14600781810516137c02884028013003c1188b97109e070c0044037806e0c7406983950239034e00e80d302f600dc18e800f08fa46bc6e08d5d187629546e640d381a600dc18e800f02220b62069c03701a60c720bdc11d006e0c7409b800f235e26da09bc5a90639047601b831d001e10dc069c00f01a5029603080a480733f147d78e3f22d23f0201bc037063a003c08e813701c6060414581fb045a0ca41d6803914c216b209bc11d006e0c74007813702f61e048d781111ae235f46bc91691a9d05ee18e8a61006d04de00791af0b521e04104411d806e007418e800f023a04dc0718181051608b41188329075a00e4530832302f615148d7844b1aae1dcc6dd417b9b5e26348354039a1d600e48504137823a003c8d78a61025b36bc6ab8dbb22d236da08ec00f235e2a6c27a802b001e01dc530851d0926355c6db8737023a36f202ccdf1221a356201bc31d03c200dc071818123420d7c11c832909060fa416a812d01c606041af8329075e07848d08239090607ec137828b003a003c08787bf022246bc62d8e550b020162096c18101c60d7c0f091a10472120c0fd801d001e04b43df8e46825b46bc08687bf03ce3b1c7e18d8f1b71015e64f836d194d00de18e8037025a043c02b800f003a2c8c8d78111089e01dc0f0837b121609145c1829d0546095c17d81df03b622b410291a1065208e41c883ad07460ebc0c188a5026e287c39b8e56826f003c352910d1bf1015e087800f00ee0784088837b121616441228b83053a0a8c12b822703be076c456831123420ca4187823907220eb4389814b00ae0ccc0c1405790d2015c39088a2825b007418e800f026e04b42d48462826f007418e800f026e46bc0a0836302f6287c103ca551fb905ee6d7910d044505066528ca922d2327209bc037063a003c8d7800f040e136412d85a900b6163c0d480630ba21594758817b02ea0f340a08136840f16a46da4037803a0c740078077056600dc09691af0222113c81e80350f421284726412d9c8a38fc6278a1f1c7900de00e800f066e044409691af06ea00dc2d48504806f114481580370c1610b2096c6250cfd00de1028451040e19a48158711014e160c3fd812d006d0dd62d48c2e866f38fc62783870942391a159c337021e007415983639f823f148b48fae85670074409865906ea0acc1c5877319390cde0878659003a0c741b1833707160acc30e8ca486c7007400785a906450cde18e800f235e16a46de431d863a054c7c28d1b1c563e34024800b066e3e1c1b190d51f010cde00e8f83021a3aac315876307263e0218ec31d02a6012400580d3086d0c7600e8049063a002c591431d82a6012419b831d08d7390c0788e46863b0c740a9804900161a5419b857f235e11ac259898b0c9e36ea2bfc00b06c646bc6da876305f10cde18e86950092054c19b800b235e15fc71f89ed1c7915fe2bf8fc50c2b43547d7457f93da11ae32087631b5d0dd67f1862b1f750cde204800b066e118c76986151bdd0cde00586cb08d60cdc3278492866f1c3c08e86970ece1cec39c8257048a090c56c83750e4e1ca414e88f10e0a124419b857f0afa12b43ec446b80160c8c30a846a8d97002c0868ecb235e44346de46958092002c0a98d2d1a6e1a5469880f1164634d234accdb001646bc662862b0ec634ac30a8cf288d71d8c75f431d863a054c270837108d638ac7c68f89010e3e02270cd2f1c823ec47e780871f9511ae1b8846b0966189c2098fdd0ada3912235c6271f690dc666d8d371a6634ac8c3898a863b0c74024801d0026054c7c28f831a363e241b882eb0aa63aaa18ec04906c6054c18e434b9f7a13847e2431d80260c742a980d30c9e1a54235810d05d6391218ec013235e33141a584931b2e0c7234acd311a5e34cc67989c7201e0f0a2acc8270dd5031e3cc80c68a732b5c0a585390845031e00780c70d2a060414590250ab22dca35bcaad134e315a358c4cd0076108c5e388068d4b35842418d628cff004c33f4697951a1a9482f4621a276117c28186210c7a2c3a346c8b3116a108a33cc4d71386201a313c4b7224e124230ec737023918562e28491094e0f0c12b88068b4339fc2b5cee11cd9114e12b81d884df003c13784528a5b0184007902082ff10bc218817f089640ac61b856b195913d644e83250032220217dc111021e356c8868df282a700740a982fb141911d6211842108ea18b21b1c757113a2bb45cb42fb86c60bec1b181530092002c27a810f1c5e034471844f58092154c1b1c04906c61196005814486c7054c024800b0ec6043c7178cd91c6235548ba84b31c59031603480c485f701c417d415382a6043c088837b0092002c2c88dfe82a7054c024855313aa043c024800b0b42359a0a9c01d02a60124005810f0c3a44344ea8cba82a7012400584650092002c0a98111021e0124005837b06c613d42c880191cde44f46ff44f58966218c6fb910d13aa357a1b1c37b009245dc44e41538222043c6f9801921ba1412078c00b046222745cb884f15da0ca41b182a8809301240788153193a004c6278c91021a319c88691af1869113e623910d185d0bee22a868481e3012430a8153009203c4009810f0222311c88691af185d03c60878c5080930074024405989ea3b72024c15300b2012407882fb07ae38ac34285da87af) (ReplayFast.packedGroup 6 0x31646728e5f169e358408884f901d2150c6fc80bb0aee15840cb832c8187009c06181c39cb6054466f40c38026009c0e18e6f235614ac06141c38026009c004914d02a22d3c65d419398aa054461241839ce2029c73e417b969e357a043ce411c8a054466d40278012251c00e8087004d03461b281d8804f03440878009004e01cc7e289a7021a32a42328ec8818309e43668be900e603040a2817b106a25ac5b6414580e6054c24b40c184f201cc093851f0182191440486550e9225ac34c40d1821e009c0048fb90f5a2484069864a810f034404380090456009c13c8be903c21b341e7811705b601cc22a81450ada054c41a83a91206129c20941538baa1cfc3a08808828b027c11141178daa2e52043c0d1010e045a08ecb7b1061021e2b68087021e3f041a48d2c810f043c00480270ada01cc0a280870826129c39f811c828b34cc4d388fd090e30aa08bc009004e045c0878009004e01cc0a986410baa1cfc0a28ab511ae13b20a9c7ad1242231425380d304ae28d408e40d181a2009c0a98183021e3efc004807305ea002c4d38ca2830715b40878d3106923f4a0a9c009004e01cc0a98455021e3eca0a9c009004e043c7d982931fa50346013800902a603420bdc7d304f22fa436684390c520adc44340d18012009c08b80d1021e0024013807302f6115413c82f517d2002c14d903d193905ee350817b0c82248446284a704ae043458d8ec482f701cc24b85d50e7e2024542845909de035489e801302c7204c21640d181a2009c00481538c56043c2b68d2d02a60d247e0415380e60bd40058a09193d0306039827905ea2fa441a800b05720fcc46580c0828b043475e85d5101204de5778564824f173c09340d18012009c0688117821e01cc7d78921118a11542538257146a3f02068c02701a2043c004807309123edc49088c508aa129c12b829f1fb5034608780d081a71754245856481a30024013807301a6002c4cb80d081a701cc069845504f232745f4829b0969034e04d80d3022e128464e4117924223142538257022e2d9c51a8ca4822f28d46db40d39a560a4c69940c580160bd2013c10f0012251c004802701a6192c7e78d371f7212cc00e8fc500de031413c82511dc245d47f082c91b7503167e78d371f7200747e28fdd15a217e427c8141018a36ea069c02701a6045c7d88143003a3ef40048407001629546504117804e045c38e90d50445045e013801d022e185469641178012034c13c806f04a2101c0058655004e045c09b8145094e12cc4818fb704d21d2427b85f709c905164c590d31f6d04de14d82c9026e129c259838509e504de4c591751b5d045e69580ff94aa30aa069c145022e009c00e837101fe12dc09b8371096e0024069848f150a13dc2d38fb6828b009c2704117822e009c08e91690445045e013801d06e203fc25b8117026f262c7d741178012009c1b880ff096e034c24782c920e503fe86b898b1f69034e1b884b7091e13e40964027804e3f3c0868ec9003a3f14009910d229a36ea050c227152501660098b4e809334d461587511a61009e0048013004e09e4610822703f60f8c01bc29b03c9009e0048013003a009c7de8d2d1f8240e40a885c504ae3afc45c90fe804f004c01385670842108c222854f085e13a42bd85ee804f004c0138fcb229a04346db910d1d89009e004801311fa0c44546825704ea1a343a3801311fa1cdc51a8311022e04642538bf110da106420f4009803a002401380371c5638bc0a985bb1c5a38e40638e3500ce269c626804900b213bc81f842d1c66102c44a889c80b320242528ded0b7e0df44644049934e313447e8311172e38cc81f80a11521009e08780091f060024013800b006e05142ed4027806e00240248c9100ce16ec4d38f808013009c01b8009018e01240a9800b02c6118a013c0370012031c0a980fe801300dc00480d302a6016400791af153213740138d5a80b300dc069815300120164033800f022246bc4d38601089d01660698153001200dc0078111235e16ec02c40d3801239140698137003a38fa09bc037026e003c8d78a99003e355a09bce3d0092336c25e843f10c611aa069c0130012391401b85bb235e355c0248cdb0ec6064c8d64009821e0022052c0d32099002600e80ff001e029401b80091f823f1439b898b13b2129c8d783111b6207744d881fb0f7e3f0a004c03701fe019c0078077014a46bc0868009134e04dc0a29088826f329c6548ca50f7e15b40fd917f11f9002601b8067001e10244d38aad034204dc0a28d6f00123b0a09bcc670b4a45ea08ec10d1d8903fe01b8049001646bc0868163028a35ba052c037014a003c07f91af09ba36ba07fc5bb006d034e2ba888b15ba133c45e86b315ee03fc5be40a5806e012400580a501a3051411140a587ae00de01b8e8d01a200dc18e801d014a38b471780d301c6060414581fb06be0ca41d7852d1aaa13e45028e370d321b5481f8e3281a738d42588a1f189a45d45308d54814b043c01b80d11f020c7400e8f83014a367c27c842d1492112c6488f870462060406940a5806e00747c18f8d1c5603447c0831d001e034c071818105160d7c19483ad014a03da069c0371f1a38ac0688f810ada40547c440d1806e3a3400e831d001e00dc09b80d3021e034471740d3863a00dc00783931f05))))) (q (q (q (ReplayFast.packedGroup 6 0xdc41aa836d2086073c0e68d35023327c428e411589f2057207cc009008a011c01381e11e3603e424489b1095e129c0598f17146a098c08a8d0281f3009c07c811580123c6c7028a55021a31f43c08e8881f3002478980271e36340c25984130ada3812041c25f11ea278c2598083010a2f14135908d039e07f427880f902aa177c1cc81150309044e12f84b3010a04640e74027847a00240f08113008e009c6d78985030627dc7da823d205a091c12f898d0a4a34aa0c1c113004e36bc00480471f5e3ec44fb8fb512aa3ecc67b8182804f08ac0048113008e009c4aa8fbf054a24248168fc104be34b427f9031193d08ae11580090226011c01389f7045a133439f80090456044c023802713ee08b45ae84cd12aa0be419281e6845b39140868ec5111610cc0f3422b8226009c1158009008e08c4152823d03c203ac116816d05ae25d44c84231854a40b40e381e4845b2554816825f045a0044195914d1f9108b66978cf71a6108ae004804713ee3f2c816914d00223632013c113004e355c0048047045636dc266873f00b508ae13090db1b75009e0898db11b66009c6db8009008e355c6dd836d1b7210d43c48cc504060804195851c804f002402382610c4e266c6628201004e310a114c4cf00ce14320dcc201210206e40f2422785a20f440cc413d80da0f942e488be8227002409e8f0f1f72089c76a82010225089e0048f0f086a38f209ec13d204e089c0f380a580220292113c00914161bbc433413d801204f4113855314c200f44dc8a30844f04f42d481e783ce097c8468cf883cf0024615835507dd04f60048f1d00123c444ce8e05047a079c63e838b1e2a16a409e86171d9a007c1ea41e7801238140e1c5531d9906e6198838c83270c7c47e41839f623ebc1b68fb6827b002468180091e26189c78b40f585721812072ca8301c9029e225903f125613e46b140878b8e36245a940278f02016a004c01d004e0024032800f2096009c0048065001e118445383290a5a1922013c027014e021c00481e101ea397c13c80c117d2045c0a2855881eb002401380a719be398c04382931c9a12f451a825703ce12f40138e63081e11140048a3504ae2fa435a85bf1c7e0d242b3867d18a6156445488091cba15947328bed0af60cec19c40a7810e029c07a80271cae33a40048087027a39ec22b812d18b904f60138e490012078413c80c117d2045c0a287ec81eb021c00480f5025b002c23440f58012009c04380a7032604b40c18087014e00240398027027a09e408b8be90d9a051414d80f51196408c0ec413d9ca6316409e83be8307009c00481e10182060c62c4193810e029c01380090326070c0f38257001206e451a41e78452002c5f486cd1156455c0ef41c380e6336c71e84bd146a2ab412b889d1c85064e04380a70012009c09681930373129c27582e909de16fc39b88c906d610b421889bf0d9a165c396829b04ae18340f481e50d120cec19983070cbe160c3fc86f68327021c0048027014e04b433e807301da1cdc51a86b504ae16fc5f486cd122a1f4c55a868705360dac27684ef10461dac0f481e50e5e176432285fd085a10c419d81fb0c1a165c2a081d911ce244c0dc412d80e6313c4d38e3c814f002401380a71c9224843d680d30fd9030e26285f508e9029e004892100e611543d68027014e391406983be814f0a4c0044087825a009c0438e631cda029c0138e570012030c73d8279150a22746b2828f1ce9030e01380c31c9104b6043802719d231747318e6d1c9200240538e570b421134741833b01e62a0473d8e7504f21b3c11340a78026021c0138e631cda00248a68b4f1ac9021e043800b0012029c00c800700de1562053c0870016009c00480a7025a3904088886f1be904b609681930012002c0138111150a070c013800903ce308420381fb235637fa0f3ce53066a35820c9c12d01870024005802701862a1419d91ab03d207ec14d884f20be0774194831106c20c3c14b836b17e9030e72c8235018504b6013800919b638f4259812d1c8a09e4542889d1aae0a3c721412d801219f424784f9150a04b2053c087004e00240538e41022214f46fa40a7810e064c05341c399ca101c3ed41938016009c004914d02222a1429e8d4e81872a146b340a7810e002c0138009169e45346ab4087804e021c0e180a70186398472d8cdf1c9a12cc0f7848f0922356c2ac84ef0b7e0afa061c0270186064c7278c551cd604446fa86d11aba3a9c2e34193804e030c0c980270012079c2c681671caa01bc3a882511ca20a6c5c841e799ce1fd466e4193984a31447708c5a814f021c0138009014e38fc732833b0ab201bc46781e8814f002404388b90386009c0c981e71cd2315473780a71cce089e36a838509ce18820f3c009103a009c0f38227004e08ac11684f91492287482e848f0efa15ec2df84a713423942116c58d1ab108ae2c68e52844f314419a8c2e83cf309466e842b1975064e0e180270326002401381e70476299c277822708ae08146ac4227985e081616484c083cf309450f8cdc8387021c16f81fb044e002401b824e8187390466d8e471dc238f2043c00904f2009c0438257018639a47298c5919ca163472f40c38386030c0c9ce4f19c2115c62a40c38326287c0a88cdc810f004c004827904ae009c04380c31cd2) (q (ReplayFast.packedGroup 6 0x30f48c991bd088a25cc3628c3720ce1af435f8013083e27ec3ac85470be908b61168339041207ec37f80230412087c19c8d5f14aa370c0098bf9065908b60118209043e0ce40fd81950e2a1b8c36291bd1119082e011820904360b34105821f032a00740fd89c3151a0ce41168259237a464c38786c5121e1a6425387350dee204c18c8d5910c6356a105c0230412086c16689c313020b0c14d821f03f600740ca831103aa0ebc34c83390d8a082c11691bd04b3373c61e8dc314aa357a116cdd51ace378c3158dca84170ce444681411b7a242c6d64209804608b401182090026213c16c420995d6008c5fc818104120af4105800304b20fcc14481d922ae1b8c50786370dae1a9c02d817910121f0a12cc2d90045082e427878d048108260fa8001109e076c3c68283048105f610d825882270a2416c40f380261d8204ec17d01e60824089820b013a30da105c0090bf6044c244867d143e286c1ac8333037b087c0de40f3822600242fd801d1b7e30e425880f3202a22a424884450ace373c2df87710aca20fc82b417d822600746d88c35143e36ba089c1130012004c2fd805b05ee0ce4105873702a22aa412b8d9f115a05f217bc11305ee00242fd8013004a001c03782088227008c2fd804706c6044c61a4363808e008c2fd811312dd0d8649381cc85ef00746d88c3905ee008c02385fb04022ac46ad42f78026007417d8db0813b287c04e420986c208241b1836506da0bdc6658c23143e331a1b6c0090bf6003c3aa43659b4630cc50f8da086c731c410482f7021e32ec00980090eaa17ea1b0c96906720d8419b90f286c325a404e83611ada30c417b89a700ce32f21b0c73f00e2269c253898b185d0d76039806719850ab600982ac86b3007461c8c3d186e30fc1268c3a86ab35646af80a71ab90d3e22684511b85016e104805a836b06d43d44347843e202c13c834710860d1626981d8867325ec6b243378baa01c455d888b0d090cce6e38c41143e3792196c1dd03be0a244c0425b808e026c12d41b192023e5c0d84227844e0e22191c56109390c7616c828907950c4e2668785226227d4000858912620a42183c473079109262c4835d0b79055e12484eb0fa61a4c0ab40d1826604ec8d9836101a10b660128b9317f2090419f82d884630cfc11842d997f226040fb42d5821e3d3a168cd9501d2344a163c069053e0bf45cf42b78caa06e2159c36106ca0772154c35717bd0a7e16e8987173d0a3606985890c5909c603982c3051a0a7c4df893b0711042604f84968203026c46a8271099e00440848100854f0b348b783d884fb094c12a827d17590a8e12e8254853f083c40182c304aa25c45d78632853b251c1074217843a1db400581dd042e0d5c1608be28097202c0398b4304f22fa436688ff052e012c10d854d03b10a5e13c869f120509be13781490bfe16242ea89390aca0d0c2d8835884672fa4353869881eb2d94174405f80e6056402f8233030d017e163807300be09f407a86cc8527144c24a88f709aa09fc28b838e852313342ba841a84eb0034389862d064909be00c858912b109ae0fd841484d311e4419425d8e960f4c0db425b91ca3c0212cca1103b1014e0a4858700a63a5211ec21f045908ee10b83288473144c31c42318682270a116c2a9107e119a115c10d1c4500be00684cd064a00ba0f9d15f08ee2e3c2d9858683cf079c006914d021e28342a98d5483cf07040878e8b189907060048e02837311b43698384836f0fb43af874a830b145c03885d30949060e79e89bd1d35022e0458bf082db2eec02b415d87ba015a0aac9d500ad05065de9037232504660088b4f12990456133879e81fb01cc29487850a2a1dda07cce1d019b269c62540ab93e614bc26a829111ee17c405583ff01fa033206ec3f119f61afa02bc01d004d00d600481b6804f015c01a80dd01f234b401383130baa0a447e089f704c236c48468eb2804f015c01380dd1f8a002403f8e3f2086073c522898b1f7e095c84d8fc0806b015c7de80f900ae34b406e8027047a429c7e080351b620a94816895520d6079412b8fbf15ea07ec03181690b3e3f0a01ac05701ba009c8538fc11d6623848469031006a3f0c12b829b121a3efa07cc0571f8a1e2c06ec00900ae3c42041c37f1d8d018606e857080af03e4013805701060454130825700c2019c4d3811911ee13541488aad0c321cfc1c782f882331804652408380c2019c04189a714c206aa041c0670baa29844d3829108dd01860048061022a097c0414115a05a07ca041cd3719b60d543c4862b0ada1dcc37c81fb171634c2030c1e7005602c404f806104be09ac0e081ce80c3336c086908880af009c07c823d00120784075808300ae39047e78a450f121dcc52a862b063e3f2c0fd844519423f245b78bb712ea3f3416b816d054e264202bc02701f2020c03b8009023200f408a805b00c2298400f8057000e080422686568233009c07c8077023205043c08056828310ac089c92707dd015e01380f90812015c84b8c4f0226410c0a08cf71945046607c8077016229840dc8113804e03e42048057212e313c82181cf039a04640a04083869e020c152902d09f2417424f917520d6418460f843b04ba096405f85dd0c12112422383bb068a2bcc57887d881070554089808282ab079c01584090012) (ReplayFast.packedGroup 6 0x3042ea873f10120e4c25384ef009e02c4218857b0bde159443c85670b6a16cc5bb8f630326386a058c029003a03047b68e1d04fa3d72057c12d0097045c4a380c90052012c2fd809f15d1012e0258117005201cc05884970d92041c0698029003a04447a7804b015e00a4039810d019902be01481170162125c3648107015d034e0698e9c820f2b7417784cf0efe064440640d3803a041a025c029022e068c03980c1009e012c11580d28347222c080404b805201cc0d1801d03661cfc253804b16a106ce8d18a4521b2041a0d1c02904b5045e0148073003a0304064804f01a6045c6778deb020e3a6c5678e9d06323a1446280130541045e03980290182032402780d30baa1cfc4048459094e13bc0cb8a3504ae094414d8153017e17ea069c01d1eda323c75189a710123d8c277894301a5032601480c8820f3a7c4d38c6281f334447aa8f4f08ae322207ac073024e13244fa40c181ea041c00e80c10052414402740c1818200a40238297103a146c0ab85ea81eb03e407a801d005201cc7a78aad1ea503d60838029009e03e406081b3039607ec0c390db01ea1b140d182e90b7e071c1b58116838f00a44df829b038d068e083802900e603e40e784a70d26104c129836b034503d607a84a72376103a119c4c70dbe2d9455a418780e6061a0d9c01d0912011c14b80b3095d041e12b8145005201cc08384d104a2094c1e7829b03661a6423686c50dc20b6c0e381110466027c75242338d5e1ab4277874f10123aa20e3cf5b10723d5a0d1c04f062e1bcc7be8f5b0e9e1cba083c02900760304039804f01f2095c0a284a70826103c2688253003a023c0d986a90d32041c3628317038e1bc43328f52828b0514174408f80e6094c268808f2035041e12b807304a60dac5c182510a222074093851f057219143268593020e06cc119869d0fa6202425385bf0ac2158c41a840f0826262c39883f311960e9c376871f12be211c44c89e50c1614d41ce414580e6142c12941179c5228e471240f9805200ec70d8029018b043c7a640c1805201cc13c8455018e03141288253003a013c0608117028a20d41d48903094e468c025c98b01f100a6107804b00e61b64107880b0b6e00a4138836d070100a6014820f053a085c405838f0f9216dc0398103074603b419c8893077637446648afd0e6e1a240d18686877727444b48cbd1af630c422b86c708a235c433383b383f60ab21c7c20f01620e8c1c7437790160b0414f40298052083a1b6c21b06d90a361f98025051900a60148381071d00a601483f3051b0cfc1bb4185830a0a321d6c0130d61039603580e4863b0c74107429f80d20a7a1d1c01d09710ace1598c1081fb007407e435d80da0d7216cc2d9041d0e660048442872b015c21e4165841e0592186c30d00ad0e06895838117dd0e4e023886713390af68c28f6283a30c6415e402d83a207dc01681f4838300240e08f06871f09c41c78223003a0e460398559155a0d1617c811114e909c64058073068e087c13885b70722210c1a286cc8723087c3398971107e25f21c7c0730026237213ec73713b20c647a7422d84f21b5423681b9045a0fcc1d4800304f90b4e1f583fb05a606da1c6cbd313b62e3c5b783671831009e00480271e0d0e2e7df8d2d1f5e3ef44098904870f08643474385821e335a1bec21f21750dd634e86990aa21f0a1b8c00906e2004c0058e1b143e312a1b8c38506ea00241be8c4b0032386c11a85fb21ba0dc21c2c0091c310df60048a1f1c360dd6004914d022217ec8868dea86e304446f5436d907e19ca1b2c01322990d8e00e8f4f002638641708013221a043474d435980ae32fa1a7c20f1c310cce02b8f848507090c1e1879105050c8e02b8f4e811f15440474313a21a0b82183ce171a1e3bcc7a38acf009d0bde037825104a60e045d642e5a0d2335a069c0d30e7d0b868a685fa8523180422141b5a21a17ea027ce27021e3d6201dcadd099a06d432c804f00761d241fa83b315421a6a027c4cd0e7e00bc00e804f1362000c18941b585c21334017801d052206d4001800508462b8c1918b6b11410a462668add00da18445fd8abf04e60c1c14842e1899a1cfc0408e21021a3a82161c82504c2345a061c127001a0b940618b108117159c4fd844506221bc404542bd8ada23f2159c2b31ed613ec7b742b38a0213e47b84297808a3be2141c3bd05c2453a12cc64d04131c843b840518672008c028821d13de21840c0823a80a3082c104802305060144405829700960acc12c80130d2208b212cc25914aa0d52159c7831882308c61d84f7091e129c2598bdb186d014614182b3187a0824620820b084a0094622874f0e1e23c438283310af604ec09c80510a060da42408c3712e6298a159c2830416082415e80510af640ac44640518046014400986b1004a001c03a81a704620b7c40382190d022cb20d3c013004a04ec09c81a7056614e419642bd84160a0c1a7842d09de0af4404805a857b082c141834f085a10941048975021e0d52141c20900460d1c094c023043e009409442599b8e30dc6e087511b8504a685d8401170a04a45ee87de845b09e4596420b803a082a104c01d0412082e4e58d5a8413082c0118209043e07ec0ca822d1bc6311422886670d8a247c216422d8046082410f83390416086c0fd8195045a))) (q (ReplayFast.packedGroup 6 0x34192826d094e358c8ba8e6b06360462050c00900aa08048d58e46811300a4004805501120034001801d119a032462f80290012313c088833b188e0c9c2bd816481130284014801d015a045c015826d064a129c0448119805200240f084970d9203f44144089823202248698d5c82332bfc73783db1cb5045e0148009022e0152062c0c51849045e014801d169e03241008a0506c1032662f8c5307b630ba062cc5d18b217cc62a40ad805202440048055015a01ac23f88cd18ad02b6048801d1cba357c8a68e67092e0d12050c8d100520284157800900aa004408c9031003a314c8a68c54814300a40048055012202b4008817b01420ce46b0892712d223f42b381cd22be080422740a180222d3a048c029001201541018405012207341848def00de231a048c0290012015410181e50536072c12b8be9039a10140a68309042a00742d78e3e80f7156401e810d022216bc723404b8b1e04e2014c0c90142045c00e807b021e0444062804b005202447288df11c9a393c1c18a4f042e39543a88c508123032400e807b021e0444062804b0052004c003809100de15641cb8df48143012c0128191018a012c1a380a0822f012c062812d068e092c0c8819301430284062804b043e0d1c40587df022e1b9a050c0a102f9064e00088dc832303140de804a825b007403d810f0222012c014812d0ca20c040bac3450ab237d41478d4e825b007403d810f022203140258029025a008480b81750ab237d46698ee11bf505d602580c50042405c5428376825b012c062812d00ca003c46e412d803a01ec0878029020e04b40b18e5b1ab613ec73041638812029c1a98354825b40fc72d89e319bd041e7338e5d19c63b8473940e78aaa1b9a03dc107018a012c0148e411f9e007401280e7021a3ef46fa807b00de2582083c0c5128e012c06280e71016041c32882c101220a7c1be8013068a085400e881312561562083c04b018a0a340258025018a041c1a3821f06fa1f7c48391c3022f19342aa8208820f039c0258025020e001c037834500b600742ac914d09f2058a083c0e70096009406280290006004c865801d12ea0e2c876842c81cf03140ca804a81c33ef44ba8ca10efa3f22069c63f21710326012804a818b083c02540c18142087c3ef8b9b04b24602057c64d0e4102861b6883f17361dc204bc09d1b6d01ee2cc8ca08097012c02cc01d05aa3872025c04b014201ec027809700b217ec40e827901823d8a02cc07b00b20284014844309f202bc3be8f60818300a4221825704ee054468940af8052110c27c809700f602840258947045a0af42474097809e01ec02c802b0142012c00e802908863bdc04b80af0bf6417450e85bf0af63d342b283170ace0e3447e8f62815f013c03d80a11dee012c40e825720a23d3204bc05900f6028477b804f1ec220b47a6407b8052110c02c8031009620742f583a5059201ac03d84ef0d860f4c254850307122a940ba80e10002025c346407b8052110c510842d0862111403d85bf0ac22964246407b8af615940148e91169e004c01e4031805617ec27c905d143a45342df857b0002004c008842d0aca011c8278197017603a4018894a80b300a4221805921ee01ec05780a11c3502be01484430142016487b80c500f701ec2fd4059814202bc5428059191502be0578c4b015e013c63c804b103a02c612b90da815f012c40e825700d6028423f8e1b015e3bda050c04b014217ec2f5881d074a0b2401484430162013c06480c118962a1453080dd19ae13bc4f140c184ae00a4221856d21b6104c25980c0819302c4025804f014217ec16480290886292450f8a5509de0fc471140b1814217ec025881d04ae00a422180b1005611342078905069a0302058c0a10bf6012c40e8029088602c4530827f191a093464740b1814217ec025881d04ae00a422180b10896218c48280c119ae073c18a8d108163012c05085fb103a095c05840c18052110c25880c11a0209e411b40c184ee09fc77f40b1991a2a147108efd015f436c02740a18052110c11a84f91492012c247905d143a40fc25384b30b7e15ec1428565014242cc5e98c8d0f023452050c34517a63a8a025c04f0052110c82484f7003a028414b80b100ee2344842880f0af6180c2df85c1085a15942cb856701820c5c02586f90df61d3c05740c18ed2123c216853b1742322470c880114920c7c3f488fd098502c600e80a10052110c82484f7210a203c247857b0c0616fc25385dd085a159422285970a76159c2e28769007a01bc0b285fb05ae02c48a689970aee15d4000904f032e06a405d827301ce06ec2ad88e70d8a3072058c5fb16a207bc4d740af8e021ca419040a18052110c057894701623d9400982e100263464014844300d6028417a825702a23dea058c0af016201645a840b18162251c0578029088617ec1b28029088617ec27b8ba7174a322c7b48d1305a2288427b90850f36417424786030afa0ac42e084ad0faa212c05d40b1928e02bc00e80290886002c54282b30162344c2478a21096e3a742038f6281632a142fd800b0052453422140af8052110c4a389af0966262c8698e248097043c71440298052012c064810915d1012e058804b018602bc01480c1019b013c4d280cd21b237aa066d1a303a2291477a40b18096030c0578029003a) (q (ReplayFast.packedGroup 6 0x4cc08e40fd827a03ac07e811d02863fac7f383170e6e46447f64143805200240878e6d1cce0444416803d0a7a315209ec10901d603f40148ffb040639a43c4900481fb047408490c3023a03ac07e856710220c5c47e40fd81d6047401480fd22be3fac7278acf11a234ea08ec0eb02123f2c014811d1f92080c63088c6823b03ac0848fcb005204747d88e411f9e0c7c3c488fd0402159c8af8ca0823b03ac0848fcb1f9e404c697806511a202b4650411780d60062084c02901d60024084810f022e41440888257007a01bc128829b122e39ba08bc811021303ac0848fcf1c82290c86d876f1315042601480eb02123f3c7d88e4102861e240378201132e3282084c16f026603ac0768ed903e600a407ec10f06a2080462a40ed87ba00a2075c02900123c4c00487d081cb002447540cb819600740c48fbc8197032c04740d79d1600a2065c0290012007404d80470162202439f85d50a0e061406580d71f823ebc7e28a451c7d035e0148073003a233408780d711a2314a06bc01d021e397c66f81771cc5032e01480090136011c039801d119a049c149851f0f2e231c065805f0c620e342b240cb8052078400e826f196d02c600e8558813700a4004881d0bd60b2408e851b01360e940ab902f103502ae00e8db08153095c15b4019803202ac01480a90162126c7db40b180520154047810f1f9a233465388d11a6a12cc4c58fe08153006401480ab00aa043c0f4829b1fc202c41284019803a02ac09980cb0032023c7de802900aa3f1c466850f1d6625d41fe8db0803302ac06581330052023c02a800901ae03ac4688fd10e9e050c00c83db1b6605940d2857b07621c2c218833109de02a407240eb8052023c02a8a191941035e05580cb026600a402a84f7160629244f180d70a3a0f6c7ec40d7805213dc52489e301d6035c08b833881d710b4222831f0ada436c37c878904ae1c340fd82510cf60a6c5ab40d7821232a206acd3111a2328a065c133011e3ec400e8faf09ee00a40048fbb210a1e6c2bd82af203a05f46d740ab80520024321408f8052002432180ed01fa00a402a817b0266078405580730012023c2e688090e7e17540a98459117a2fa406580d5118e095c87a90db039600540c98fd6811f03b407e802900e601540bd81e101560024075825717d2051441a829b058a0fcc1a1813d09a21f4c45e80d7128a43d4047801503ca064e23d826a827b173c09e802900122d3c2ff801482f700740bd802900aa04cc0868497042a016c1ed8eca83233f84613833881db0244076801d02f7125c2ac4133821e0152076c0910052015400480ed11ca043c78c40ed91f2043c0768fc1193e409c7d78a451f8903b603980ad919a00a2048c0ad012200a4004804500e6015408788cd01da03ac099817b1daa051c5228a61194905ee08682671d89051e6958a451a6504ce7ee8ca904ce04265308d3681db01540148009008a078421c825701d7073c86d810d100902b6048802900120114039849710121cfc2ea84ef0a12129c4638431085a23342bd84450aca17bc2b389c10b6613b420988511d5d02a60148009169e007c0998147002902460148009008a015404880a1021e04340848ec8814301cc014810f159e2334054409180520024075807301da01540228091063e043c0e788cd04ae0284054c99719490286366873711fa245408d84cf09960cbc44d409180aa043c0868d3711163b22044d1090a95015602a8e7f00aa00747318029015a02240548055014202447368e7718be045c7708d6714c233aa08cc57b2109022602a8e7f0152022400e8029001204647268e3d1c9e2d34842811102f505f60b2803c82330154054811900aa028462e812d91a233a208cc01d0ad6398a054c05501523922056c0550112395a054c0550112395c02a80730152068408c80ad021219aa08cc01d02120e42056c02900aa02a40568111025902b6222874f067620bc19386c5084e1aaa054c01d1cc501560508089005200740048055015a398472680a91cb638fc08881091be502a600e8c531c7e0074599802916620c5c82881cd05ce234466f84b3178a278c4828265082617042e185350ad202a473240ad805200240448091015a394472a81191c9e421480e811702f715ec01e81651ab104660448e3d011204440848df0815b00a40048055015a414412b811917d2044414d8917025b04246ff41198052002402a80ad062e073482882e71292024408c812d1ce62cfc59e8e6b19ce24145e289e304ca111c2e085c3084e3a0419e8440825b414412b8029062e00240968111007a39bc037833b116104b601480091dc2421427b8ce30af6288408b803d02ca32ea08cc029001201540568317039a07ec050809111a2316c62b8c550222421427b803d0af610b42228117185e42dc2908676822f13dc60940ad8142391c62780ad1c823b84064c8d119b502b60488e430052002402a80a1189e391c03981a1088a02b466d90131c8a08cc6138d57002e032425187d309a222f488485891bb1032601481e10ac220cc2ff814912720922056c0a111a2313a050c0890052002402a80a1015a00a4100801d20620a6c84681cd04ae0c5c5f48e411c7a1fd471f40ad8052002402a802904020d447244089805202240568c5b0143028474040ad8112007473080911ce6) (ReplayFast.packedGroup 6 0x2f41e3819e802f00e45a7801700ba010420481168083007c03582c90bd601cc40a805f09de44240cc8041128604d202ecb4f00ba01ac40e82c90bd609ec0498bb9044d0176099805c80e70b240448204802f005c02e801900cb043c72b401780ba01ac23f85a9021e015440e82c90bd6005c494854a80bb017400c8e4880bb00a400480370912043401e805d0bd601ac1648815103a095c00a8019169e2ee4329825d173a3f5a02ec029001200dc244810d007a00647f08029007200dc004811902c9006601480370912002400c803d021a00a400480370912006401e806500720174035807280bb00a400480370912006401e806500720174039c2851aad017601b80290012122400c803d003a1224014800900f60b242f58a21102a01ca00cc015010210240378065007200dc02e89e30966241480989ed09de109c2098445003215b47258e45149a390a02ec01500de0204056806500ba15b40648c4e80bb00540378081015a10240328039006e21f480a84110826035422284a700ba00645b786d517a62e3c1b38b6520ae159202ec10100b902060378065002a00a401c8037001202044cb80ad189e023c86d816504ae15ec40e9085194d023e6278ac9159632ac61a878920ba287424f91750406180c2e0857d0a76440a040c065002a01bc0148e3d0f12436c101820104ae3ecc64e88d11a562b3c7da865503720062032c015005200e401b848900ca043c06b808120a2095c07682510536023c48b8c5e811f00a40f4833b03ca07ec02a8e591cee23448288ceb04ae278c0bb881d0b3e13e46f340658266005406b810f0222005418b8029006e122400481e1007a14f40328011039a073c06280a90d71019601c8037229a113a01cc065003a398c01c8029002a019400e803709124144040825704a20a6c48b8e6481030394014407f806e12240724065821e00e60148015003a00e47df82031c7e1e247e24039802a00dc00e803900fe3ebc03285cb1a5901fe0148fc50912002471f87890402327c0f9853d00f500e600e8029006e12240048fc100fe159c01c803d0b8a0bac4e3892d1a5a129c8438fae8073005400e803700de02b464f89970071019603288d1015a327a03fcfc5001201fc47e405d9a6e051c66d4015805201740048047008a17ac03582c9102a0054039c4ef00bf0b743b28918802b0174218857b00520054004804700ba011440e82c9169e183c5dc90b70126010416340178b520b1a00ac01500520024023805d008a17ac164806b006e3c3c23f8c7d002e10b42288f1504ba3c5c53385a91a05005e0148009008e011416484ef05ba18ba00ac0290012011c02e8045059217ac00a825d13e600dc00b8d0313da3c5200bc0290012011c02e8045059217ac00a825d13e600dc0878cd513da383200ac0290012011c00a8a6100be00a4004805d006e287c3f34015805200240238409002e00545a7401780520024023805d008a207403582c9102a0a6417e803705c6005c54e80de80bf31240878c7c80bb00a4004861e806f00a400480cb01ba00dc023809b008900de06e807300ba017c0938037011e024413a8081015a32946548c4f159e30aa048c02900e602b44638ca31c863f5c698802f0141023e445808e806f017406e8073005200dc04888c71f65024601b80dd019600740758390806f017406e8073015a017c04d8029018607a41988091193a17fc01b83f70baa03d2048c0dd00e6017405680cb01d606ac06e80cb01d600de0148037018607a419880dd00be02440fd8073001217fc46889c1106e03d43908268818700a406580dd00ba017c0938037012207fc0fe8073015a002414d8be9137e205412b892f0d861af427786c50dba10c421682990b2e030c0758447039e0e241dc80fd0203234465240fda0f61a24345839b0bce1cdc5f089531fc5030e7dc85191f69024601481e505362ffc5f4403780be03740148091030e05640fd80368123017406e80730052032c4638fb301d60d12047c2290201017e04780dc80bb037402e808f0186037402e808f034603b40148009011e01cc056810f190a315c61281cf0102099c62c405d8122017406e80730052032c07e805f01da02b46168cb5186e32bc18b811106a2073c63481fb04ce20246588c27031632ca02fc0dd00ba03f404780ed021e395c7288cdd062e017c0e782671ca503f603980ad021e234462840918122037202ec0dd00ba024604d808e80bb032c06e801d01d60e4401480cb01ba0244075835103f6044403989a70342111433b86750e1a0da4182805d18ea31dc18b866d06760e7c38340f581ba032c09b87d281d7202439f85d509de129c21886070825024606e851100e6032c4d3810f01d6024407a80fd11a2317207ec0cb01ba01cc01481a1088a043c18b9051039a095c08881fb17d219dc14d871b122e0bdc6ff40eb819603740878073155a39d406580dd021e00a40398aad20a2095c5f4829b122e39da06ec0eb0212047407e80dd01da2a247ff8a431ccd037607580fd023a042406580dd089a043c09e88d118a904f67348e6d02ee338206ec0fd00520474065842f0822103c216860b0b2a14cc2f080dd0676302460588e681bb03f401484110ace032c217857b0aca10b4277800903d20a6c09e86c30952186c12a824f0ebe01941f480dc827b)))) (q (q (ReplayFast.packedGroup 6 0x2402e8cd709f2005401b800300d20154002801d14ce42cc1fc86d505a603c429f887f0a4e1c840ad867080bb13e408780310072000c019806300aa00143b087b300ba315c6718a4901d239442a180bb0abe017e0cb904e80bb13e481f84f9229a1df46284055806600e40348003006e00c4004810f002a015470b8e311aaa1d8471980a7229a38b202ac033007201a400180370062043c02a805d073239ac09587610425017602a8033007201a40188009021e01742fd80511ac6286c6b0405d80aa00cc01c806900c6000c0188009021e13e402e8761014e288c739405d93c6335a02ac033007201a4001803700620024087805507320b8470d4055806600e40348037021e01547358a2302550156019803900d2000c031810f00aa0dec02e8b371ab101768a6833900a2196a02ace55229a358a01cc037006600c408780390b7e017402a805f004a2584727880f1ca9017e00483991c36389400987cb036901560878031006e017401c85bf001201541cc880f1c4901560878031006600dc02e8055007216fc012805f1cde39ac3a7837b0e65017e08780310066293c02f84b3101e339a02fc0310066293c01b810f003a218c083885522dd015600480151c2e38c40128a4f000e25840058e2d00aa2084626405d806600e42df803700620024087801500ba385c7188025149e258402a849080bb043c0198039006e00c42df800900ca01ac027837b119242cc02f805c80d701942048033007200dc01885d1004a2fe43af837b00d6242c14d916f0cb901ae0128a4f05b216fc0354065821e00cc01c8037006216fc032802505b2293c4b08e5706f62324729806b85120dd439a873080cb002408783991c36004c886905d0bf500e601b803300620024087803907320dc4859805f00ba386c009831280bf003c29687810302038c1af8b3880bb002400a839919ae12cc4318e2121a6389407888211895015671684b319b100e60188025000e002c4b08033149e00dc00e803900aa0afc52585d680ab00c40058033004a293c0878037002a0074094835502fe15ec2b28a07209e065c02a8e31144639aa02ac4f922ea02fc253829b217608640e986e90d360154258874280ab394c2598ce4807300c40128007001625840198a4f021e00dc00a8bf91d62065c0d28503007235740288041813a358201cc03918aa314419a8c24807300e40748ce10856337201cc0bb017213bc8824037821e00cc2ea809f006211940388009003a00dc6298d5b1c3a00945278cdf01d2128c404845909de065c05d4037821e00cc2ea803108ca005419b807101d600247168e1b18a20dec1238025053645bc2528e5109de1df2019c039006e00c4004810f022237ac0128033068a1d8427186350006311c4d38166806704440878031001237ac0128039006e01040b3844b0cb200246f581950d6e37f46ff80030065010601b86590222043c01c8031001237ac0128a9919a600546f6801315ba13746fe80ef031e37fc3118d4f0e1e0dec3d888a3048a37ec03c822110a500e601b80310012043c0888df51bd637fc01c8df70082088c0098dfd229a016c2968cd300aa434c6fd89b514f207ec37f844e80ab004c0048deb094e12dc8e38df9088a0c744958dfa808337dc6fa801d10c605d4259852d19a500e601b81111bea043c01880091bd600943b0821f09c62e1431a800f188e059c6698a1f1dc237e460b8dfa806f043c088801d1be500c60888031007a043c00a862f1bda083c6f5837b02ba29cc1a28df902aa404402d80b31bf500c6087801d006200dc704820f1cca05b470e40378062043c00a801d1c5d00c61078031002e00c400a8039021e0d441008037189a38b421981e71c6100de075803906a208040188015006e0a6c0878c4d1c621e0466c84b313c645d427782dd1aa900e6018820f021e005470b4031821e083c01b829b0072380402085fb055600c4712873f030a03ac70d4031806e083c01c829b021e3804020844300aa17ec0878c4b085600c470d4055841e00e40878e0105da1e0401c820f0709010608782dd003e13bc17682e51c3629246258a6119ad00e601b829b041e00e403482dd17724434277856f086215ec85b835b07ce05cc1a14039854a011c19c8351062e078c0e7823f061d00de01b810f002a00e40f4833b1c7500e61868037806e083c08780151c02385c0878c4b021e1e0421d8cd6806f00dc107810f002a242c70b40379d16083c48580168067464c0fd859a8053015c77a4019802a00741918f82802f00540e08ef2802b005c01b8039008213e400c8033002a01944f1810f0259005600b80370072010427c8019002a292408240158032005400b8033005232d404c8ff48067017c00b80370072010427c803300320054076810f00aa39d473d89970656317467480e900b9017e014807f002f00dc00c802909120024724801700de3b3200bc017003200544cb80ad1951017605e829b0545005e00c8fb9002e00dc01c804109f200cc00c903f13c63f7469b81611fad005e01b8039008213e400b8019005240fc0c88fd68083005c00c83388067005c00c8339003200e401b84f90082123c56884b700663ee2020c039002a00dc27c802901ae417450e848f15a2180c25b84ab093e165c088835101da07f422e87dd0fca43ec3e680fb0176) (q (ReplayFast.packedGroup 6 0x110c01ec0eb016900be008801d002a009c01d800d1e9a3bd401785fb0102002c01e402f8022007400a802700763d6c0068f4d005e1ec427c905d143a45d47ab903f0b7e15ec25389a11ea500f653087631a22023474d403b807a01040a68215009a010401d802f041e0654006823d0226012c001807f029e1e1a025c20f03b62cb40fd86c5029e012c04a805100a634c4651844d113d014e2258666809b083c01b8051030207ec007828b168e031c020803b005e00f40ca8b2d0d8a06740a7804b9236199c7e44041841e010401b8051001e0a2c45680e3018e00ec0ca804b00c62ce2025cc67085637d2020c20f007606540208c671d9229546f740418076083c01e81950082329c69a844d120a03ac7e64041841e065411e80db0076083c0ca800d00a203ac3c3842b0066328a01ec20f032a00f401d820f005e010465084f721a628842598c67185600dc031816900a10106017803d0076083c65587b100a20084036809f18ce26f414d916f00fd00f601d802f089a103c52486d1082214cc27b84fd00a2159c2f0842f0af616542b285bf007a2f545eb8fcf1fa228e43eb8a5506fe1e3a01ec06d134d00ee006803d041e00bc01d80690662083c10f8fb71f762444383870d217619cc14d86c50d5900ee0068fb9041e00747d98fbb007607ec10e80a6807700347d9803d1f6e3ee4107802f002a00747dd89110f621c3c81a88f100a215ec19880210076279c5f1813b013a216c077898d07be0364240840d0cc500f6107800d003a06547dc8fbb193a08f47d9885b0e1e464c33181fb05b21b1414481208077028464e402f802a00bc01d8f84805f00540068f81002200740138f3d1e0e00bc00a80111e0e00740138f3d09de13dc27c8f8b00a226d442e82cf1f1a087c19886c31f1e3e1c3a688f0805f292481f8c9109c63e1a008c0110062015c00a802f1f1600347c0803d0666407477084f71d56346c5248781192100f6008803100ae005401dc00d1f0203ac666402f8062003400a801100ae3e047c68f8f005e3e1c101844b232500be018801100ae00540068f81005e3aac0758333007601346cf80b7093e324422285ff0b0d00ee00a80310022015c0178eab001a3e040d28093010e0f8454a8c91079a014c601402f802a00c41ac801180220714107800d003a00c47a6802f088600ec2fd81c501220e5201dc20f050a45d42158e9b096632243c08d10805f00340e2820f002200c47a6802f002a3d6c01d85fb0f6203ac7ab8e9b03060f0c14d8257036e0fa40dc403b838a083c03689a7191229841ca402f801a07141078031011100460e2820f002a2f0a006c015009600ec5e1804b00760104008802f088601e400681c5006245342fd8a610aa634444dc803c8077026403c8011001a00bc02081c5002a00c41998e2b229a070c6cf40118062026c0258041038a005400c807b00763cf42fd8443229a00441ca409b80960054020803100f632240278ba317423cf42d48d1104be23d486d8245041a0dbc141407b80ae38ac6488f8d04021e2203cc0bb00970104021c1c500860722020c0b90136083c00987610096010419f83410462201c1c3868120cd010604d820f00261d8405e802512c2012c54d8015018603bc03a80410436086403c807a8187026c061820f0062004c3b080bd00962a6c00e85e9034e25d44a1404b80261d8405e802512c22a6c00e82d9063a2fe41f9884f09ae136c19685390096275c06281350f56140c2fa841d21ba42ba062c5e30b1e216409f86c280971a8c0258d82818700c405c809b003a3c447e28013004a1d847df80bd1f7a3f1c38780c31f860b645fc83f3109e419c0fd82f08187007400a8f830246063410590dd1d7d02f611c83ac8173026c04e820e813702e404d40bb8062006205cc01d0076133400480471362267204dc09b0167110c01880ad86c63bd204dc015003a026a04ec21d0302002c51389ef10c208ec005809c81533f1c7df8fc50716204c5979192814f204c8c940a18016006c003809d843a010204dc031004d026601880568127174436a845f0ac62d9485b85310292185a048ca610101023e00a8cbe8113013c7a68e190c563d4a040c04f1e9a38647a78a55191101fe4d38ca9194618ac6274041803e076c42781dd046207c402080cf055101ee4fd852310ca06b483340798aee15d40d7875b04e606b433c40738f123552037cb0f209e191431e90ae80d73e542c58c9280d33424421829b23110196033800f002a0cdc2678add238e057c2ab854917021aca02ec4850c7e152435d40558b561592020c2bb0596090201cc0c1168d00de0109016806740fc431824d09f201443e74031803a043c01c8031001238740208025038a2ea40098e4d006e396c0198a4f19be12cc4548e5d22de0a6c00a890b1c5d0106087801d0072005471782fb0082288c7304041803a043c01c803100123874019802521ba39943b08e5d05f6293c66f80151c5e0b645fc82210f66398c1f9884f18a61c3c38f81fb06f603a447988531c9a2c1460d4039806e00cc018810f0072000c031805500820e6473682d90ec21ecc4278e671cde31540fd86fe80830154019803900d2018c0188009021e01742fd80510f66010202ec0310072000c004810f09f201740328e21207e453470d4065821e00cc01c80630062) (ReplayFast.packedGroup 6 0xc401a800d003a3f047d78d2d1f863efc13184bd1635010e0188035003100ee0188035003a00547c14035801a00ec02180350092016c018804b0092008c0ca801d00be014c070802512c2014400e89fb155611c424c80550909017e009800d229a025a02dc05b1b5e0ce46e289f91b95016e155850102d5014e02580490046004c01a8043004a1d5454c8df5022222446d94051809601240118065006a010c0128051001a005402d86850255014615585010c2602fc2bd805e8093012c029882b041e004c89985e9006a010c03680310096083c0298a8d06220b7c0fd882b00ca003400991330bd200d4021806b0092098c7e9805102823f72024c0491a5d01ae006801500d501b6006801504ae2bb45f881fb10e201ae1228c0d0eea1d4c4ca8fc880cb003400a819b15da27ba029c03b001a014c0188fb480a7012c1078037006a010c01d801500623ecc69591ad023e263404f8fb0809700ec02580311e9a01940188053038a012c034c013015a137422140658062014c025803b006a010c2fd850105560034357842d211611147aa858504c61b1c2218f610b463452029c031006a0034029804b008a005403282c321b63d4c3378e2280cb00d4029804b008601840228a6100d209840324069801a3d52032d0db1c422cd46254061808a17ec01882ab001a24247aa4053809e012e04c8042806b010c029804b2016013c0ae8034809700340258053008600540308065007e00247bb8e2500d63dfc441806880d70c64031406993f611141d9919280cb0034021805300c2098486d8e251ce623b402b40619ef6015c0878e7880a7014c025820f0026010c006801500623f6c8d680611b7245347e68337010501860068fdb002617a48998ec71f9a230472340538096083c02980311a69014e009882b006236e48a68fcd05e60192025c03b00623eda021c00d002a012c021803f00260024029806100d23eac6d68f4b1f4e00dc8998d29132a3e82034c01500a6010c01f804b001a0184009800900d23e947a38da70bd244cc75a901d1f3501a600a8053008600fc0258061002600240348f491b5200dc2f491331a4a3adc1758f9c80d3004c00a86c700d201b4331806b0e1e13dc7cf9133067101b63638015088a11448e384a71636095c16f819b03f646f464c406ba36210a2034c6c70012013c1d991bc80c30024006801500d23d1c7a480611e9501a6006801500d23eac7d68fa70a021df464d821d055901a6006801500d23e94280877d032a3252034c01500c23ea438787372322022c37a40618a0226ac30986c70d56111437e91c70cca129c0fd8bab1635012e00a8043007e0024029803b001a3e4c7ca8f3f0d8e012c6d0850100d61abc00d821d1581012e00a8f95002a002479f80371a3a00347c989951f2244cc0058e2d19261144086842d1bc23ab2021c03b00a6010c025800d002a01a4030806d0bf63d1c36380710e6e26ac33088890d1101c600a87891c2d01b600a8203140a01ca034cf4904061e2471b4061801a00540308f931e7e080c1088a571da1018600680150b5201a40368f47022a110c813806080db080c00680150f12295c71a40699a1e080c3c48cd880c30844643403b80760184029c01514f500ee018806100ae3d4c107803b00c2003c01290eb05f100ee03080531a9200ec00a8d231a62352c4fc8d4c80c300ec0298409001a005400e844b00c201a410781950902093443184a700da01c403c86830d8e34d46a183790e7e33f203cc0150cc601e439f877501de284a03ccd470e1e3512038c6e505fe0e1a036cd25185234844d5835d134d01a600a8069135e002447d804480d300c468d406380ae3d5a030c03b002a018c0368009009e00dc19c823500c23e7c11a80a300d2401a036c045041e01b402740638076018c022824d041e01b4030844280db080c51f4069855642c2031c03b00c614b40128a990c5601a2031c52d001217ec11a839900c3019c556403b801a01840298063007600340188d331fb600dc4ee8db680d3058c81f403b801200ea031c00d041e42cc0068015013200ba030c0311fa5014e029820f00a600c4020802b001a3f4c7628fdb00c201c40ca89a7194901865818fca80a70104018800d1eaa00c4020800d002a015c7c44051801a3f7a020c01104c612f451a8040809b015c74d40118082005480981c100210106020804b802a00c47c64041897a098c0428349005612fc1d084bd081e112408d85e500c100ee00690b2802300c400680151e7a3e24008820e80570234015837f235a00ac1bf814d002a03bc03b8409001a007401880571f963d541078025048e091414d825722de3f4c225886300fa2ab40cd806d090207d420b884c805f00c47c4402b8062023a008c4bd002a002479e88631f0e115c2718c90801b004405d820f002a004400e8965005600ec0188011001a007400780c705162734017402b8062004400e802b013a327a015c04b00a200c4008801d007600347d78015005601047de873f094e22a47df823d0251012e00e800d002200c47d78fc51f8e00ec5e88bcf004200dc2f48d2d0016327c71f856d14123efc1be823d170a0a6c7e183310f36262c2088327097614da020cfc70912260c1c5823d1f8500ee00880b0805f2d1c0544011806200440068015003a009c01d8f4d005e))) (q (q (ReplayFast.packedGroup 6 0x540068f811f6a3ee46958263048a28d40a8898d094e1cfc7d84007800203cc1074003841e0014000821f136a00340038031001634cc66282351a5e1d8400189a680171134204800d008200ac762840f01d6435a003c20f0002138c018800d185601046524001841e06540078001041e001416c884f0016162401183f3004a001c00a814b0036002c2c78023004a000489e801303d62402007c00517f2083c013828080170004005820f0aca00942cd800f03d604e400282d907e62b4a007c005041e2e4c006800e80470014107802517260034167800f807a034c007400b804a158c0058001041e00140068015000e008c0168075059e29e403785030cb9008e2b1800b000243ac1078037000a0b645fc8287024a04d48e4802703ae2c3a00dc02d00e9002e000820f0b9e17240058023003608744f5812f03ed008e005820f0aba2a1c2bd85d500620074240801501de001404a8001041e43b40128b932076040c2178af50156327c69680e91099002e2e7800b00270094007c20f000a00341538a8e8017083c0ca8001001e275c0f6800a801f083c01381dc801717542e78005012a0f02000c20f000a0034000800b004600cc04a82a7001e173c2ea856315a9003e107800b00460034001800f0026001458e802700020a9c01981f71302074c2518ab509da17f41db836b03f20a6c0188247007500ce002820f001a000401182a7012a009c0098015006a197414d817103b2095c1078013006500d62f183728047083c0078001000600140068023136a0b3c1da85030449008e107800d002600140008b93001e000c00e8103006a07e40fb82cd0436074c4c0803107161e1c011874512ee0f141d4864502f20c0a01ac20f000200145c9800f0206009c0068013003a00c41c58787006a07d40e980230e8a1d1c31d864707d21d7c85c85270d8100d600a829b02e2114c019402d841e293c00287b30bd2083c527802d001a005400e803500620d2c7c14035804e083c5f881fb0062017c7e48ca11fa21bfc7e7402d841e00340028b93005a00d485c825700660a6c01ec00503f2003435f89370cb900d600a820f149e00340028b93005a0a541f4863f0ebe095c32e829b006700c4121803a805b083c0ef8027841e0014006801d006a21740ca802517f22e140fc802d142207dc06881d50a0606c489e8033029604e42af802722d601744fd4027841e001401a802503ee075442e819517f207e4508802d01a206c489e875505b20ebc5c2802680670014006801d0261008e006801d00460e2c0198db5046a3f4a01dc015003a3e1c7c18e2b1f0218ac7c640278062083c0028195006a217400e8027071500d6107835706520eac0128005001a065401a863505be45ac4eb810a806b00141078195004a003401a87610b36275c32e85730bc60c2a01ac20f000a06541ab8329075e0eac0068015003a003c4bf82cf006a00c401ccc9f1a5a3ebc0558f830fc63f0201ac031004f0014110820f032a008c013804119b603fc69b4027801a32941038e448047003400a8f81193a3ed46958fb90b7236ba002c03d004e00d4011803b0062003400a800513fe3d547ab8043007e227412b80391e9a01046888a6100a9010e01d80230062009c01a800513fe00347aa803d04c200e47a680411a2229842fd8235052100e6192845b009d001601e8027007600c400680391eaa0014022802184c2013c86d8e18800b00ec0188027001a0084002803908863d541b18a1f1e9900e601a80488043009c01a80230062010c6444005804e00ec018800d003a0084002859d01f1001601d80350046083c5c28005134d008601e8027006a008c01880391e9a3edc1078b851086008412b908b1b5d00e6011800d0096083c0098038809700f4013803b0062003400a8f551eae013c39b8f5b0e9e1ec439785fb06fe02940268685072900f60138035004600c400a80431e79009e01d803100ae009c02580151f02016c1998067007a269c648403d8062015c013804b002a3e0402d86010665009e00e802300620054013800d00ae014c7c44035804600ec018800d002a0144022803d006a015c7c48f8100a73e3403d8e2b0e6e15e48af40358076014402280350062005479e804f00a6344421a834e80a700ec01e80350062005479e8f5700a23d342d48060807b00ec01a8031001a014c7aa80411a2200f422184b1046a17ec4108a61191100f601d803100a600d401e4053802a00c402d80530665016e204803b0062015c0258015001a3e2425882351b3e20845308c9080a7102401d803100ae012c0288045002a0cc43009081192101460118053045e00d4028834307d2016c19481de80b7002401880151e7a018c0068257233a14b402ad08b0bf5014e01a918300a300ec0188009001a3d5400780131a2201047a6404b807600c4008c00d002a3e247c080111a3500ee01d80bb0093008c021ca47041d00ee05d803580460034107821f01820e1c0ec83570fbe00d405786e6806b1f7c07386768047003401a801d004600c47e04023803a00d401180311f85008e01a80bb003a00d4011803b00623efa01dc0310d8e00747e2820f0e6e1464807879c804700d4006801d006200ec021804900ee3f047df804b1e22008c5b08eb2809700747e1803701560aac006801d1f82255c7e340498076) (ReplayFast.packedGroup 4 0x38740878322801f00140238009000202cc0028047001a00542dd8685000a011c00080090b76001c00780110002002400689a48023000400280470012001c8d689ae801f0dec1bf8e9a800f0024006801500023d1c70b8007000a17ec00e8f41088608d41b28f3e800f0034004801500023d1c0868e99066e3cf479f81d1009d0016003800f000200140048016800f001c00780150bd9001e0028015000e154c018807a800f004c018800f000e0042009c015001e00740068007000a00246828f9921b638ba007c099000b00040278015001a001c00780051dfe0b0c86d8e22800b001c00a8001000a00340078306800b003c0038013000a00046808d97009d0016003800f0002004c6808263009e0014221845b1361004e000804f000a004c22189b10e6e129c0df4013800e0004027887b1b2e3442007c031038a000403480011e9a000400680071eaa002e0008d1100820062003c00b14c200040038443001e00c400985a91e99004e000800d1eaa287c644400f80020164003c5a914c2001a005c01f000a22145308007000a219c2ea8a99001a221400080cc800f00c402b8001002a00647c68e2b01ee3e02001c001001a015c01480211ea90006002820f0002087c27189b50006003c0038031001a005400e80388007003c00180070062)) (q (ReplayFast.packedGroup 2 0x1400a807a800f003400a8003005d000600080151786000e00281c50062000a002c00f000a011c000800916a2001402380090002002c22180070bf6003401882351ea9002e0188001001e003400280470012004400e8f55001618040404011800200140238009001e2d42003c005008e001c000801d0012) (ReplayFast.packedGroup 1 0x40018005002a00c415a8f8c800300c400a8003199a001c00282670062000c00a80010f02346a000c0310002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44042 : (runProg 6 (evenMask 217) (s44042,get4 s44042 0) p44042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h61 h74 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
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
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s44042 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7806 u123 123),(R u65 Z19 65)⟩,⟨Z992,Z5699,Z992,Z992⟩,⟨(R u96 Z1655 96),Z6608,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2401,(R Z7202 u74 74),Z2401,Z2401⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5035,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1133,Z5831,Z1133,Z1133⟩,⟨Z1867,Z6800,Z1867,Z1867⟩,⟨Z2749,(R (R Z7288 u74 74) u123 123),Z2749,Z2749⟩⟩,⟨⟨Z386,Z5338,Z386,Z386⟩,⟨(R u96 Z1244 96),Z6084,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1996,Z6946,Z1996,Z1996⟩,⟨Z3009,Z7497,Z3009,Z3009⟩⟩,⟨⟨Z678,Z5491,Z678,Z678⟩,⟨Z1500,(R Z6340 u122 122),Z1500,Z1500⟩,⟨(R (R Z2211 u11 11) u41 41),Z7082,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3392,(R Z7633 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1022,Z5724,Z1022,Z1022⟩,⟨(R (R Z1762 u97 97) u114 114),(R (R Z6704 u122 122) u123 123),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2433 112),(R Z7221 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z292,Z5143,Z292,Z292⟩,⟨Z1154,Z5866,Z1154,Z1154⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6831 u89 89),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2787,Z7417,Z2787,Z2787⟩⟩,⟨⟨Z472,Z5389,Z472,Z472⟩,⟨Z1329,Z6148,Z1329,Z1329⟩,⟨Z2022,Z6974,Z2022,Z2022⟩,⟨(R (R Z3101 u122 122) u123 123),Z7527,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z748,Z5538,Z748,Z748⟩,⟨(R u32 Z1535 32),(R Z6405 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z7108,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R Z7665 u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z178,Z4811,Z178,Z178⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5757,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R (R Z1815 u97 97) u115 115),Z6744,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2475 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z329,Z5211,Z329,Z329⟩,⟨Z1186,(R Z5964 u74 74),Z1186,Z1186⟩,⟨Z1946,Z6888,Z1946,Z1946⟩,⟨(R Z2838 u115 115),(R Z7436 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z588 u11 11),Z5423,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u75 Z1403 75),(R Z6220 u74 74),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2047 48),Z7011,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3184,Z7569,Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5580,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z6472,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u61 Z2303 61),Z7129,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3527,(R Z7700 u89 89),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4899,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z5786,Z1102,Z1102⟩,⟨Z1846,Z6779,Z1846,Z1846⟩,⟨Z2648,(R Z7261 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z350,Z5293,Z350,Z350⟩,⟨(R u32 Z1206 32),(R Z6035 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1970,(R Z6909 u74 74),Z1970,Z1970⟩,⟨Z2879,Z7463,Z2879,Z2879⟩⟩,⟨⟨(R u9 Z637 9),Z5453,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1451 96),Z6312,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u121 (R u105 Z2115 105) 121),(R Z7048 u74 74),(R u121 (R u105 Z2115 105) 121),(R u121 (R u105 Z2115 105) 121)⟩,⟨(R Z3261 u125 125),Z7591,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z936,Z5630,Z936,Z936⟩,⟨Z1624,(R (R Z6521 u89 89) u122 122),Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z7159,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3656,(R (R Z7727 u89 89) u122 122),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7835 u123 123),(R u65 Z62 65)⟩,⟨Z1001,Z5705,Z1001,Z1001⟩,⟨Z1712,(R Z6621 u123 123),Z1712,Z1712⟩,⟨(R u48 Z2405 48),(R Z7206 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z277,Z5060,Z277,Z277⟩,⟨Z1139,Z5835,Z1139,Z1139⟩,⟨Z1871,(R Z6807 u89 89),Z1871,Z1871⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7400 u89 89),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z404,Z5365,Z404,Z404⟩,⟨(R u9 Z1257 9),(R Z6104 u74 74),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2007,Z6953,Z2007,Z2007⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7503,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z697,Z5503,Z697,Z697⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z6359 u89 89),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z7086,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨Z3397,(R Z7638 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5730,Z1027,Z1027⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z6719,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2437 112),(R (R Z7225 u74 74) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z296,Z5160,Z296,Z296⟩,⟨Z1163,Z5870,Z1163,Z1163⟩,⟨Z1925,(R (R Z6836 u89 89) u122 122),Z1925,Z1925⟩,⟨Z2807,(R Z7421 u123 123),Z2807,Z2807⟩⟩,⟨⟨(R u75 Z545 75),Z5396,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R Z6164 u123 123),(R (R (R Z1356 u74 74) u89 89) u122 122),(R (R (R Z1356 u74 74) u89 89) u122 122)⟩,⟨Z2026,(R Z6980 u123 123),Z2026,Z2026⟩,⟨(R u61 Z3115 61),Z7535,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨(R u75 Z763 75),Z5547,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1549 96),Z6412,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z7114,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3458,(R Z7682 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z182,Z4836,Z182,Z182⟩,⟨Z1070,Z5764,Z1070,Z1070⟩,⟨Z1820,(R Z6750 u74 74),Z1820,Z1820⟩,⟨(R u112 Z2479 112),(R (R (R Z7245 u74 74) u89 89) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z334,Z5236,Z334,Z334⟩,⟨Z1190,(R Z5985 u89 89),Z1190,Z1190⟩,⟨Z1954,Z6892,Z1954,Z1954⟩,⟨Z2853,(R (R Z7441 u89 89) u122 122),Z2853,Z2853⟩⟩,⟨⟨(R u75 Z600 75),Z5431,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1420 32),Z6296,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2061 112),Z7023,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3207 u122 122) u125 125),Z7574,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5585,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1581 32),(R Z6488 u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u105 Z2326 105),(R Z7134 u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3536,(R Z7706 u89 89),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4910,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1116,Z5794,Z1116,Z1116⟩,⟨Z1852,Z6783,Z1852,Z1852⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7267 u74 74),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z354,Z5305,Z354,Z354⟩,⟨(R u32 Z1215 32),Z6046,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1974,(R (R Z6914 u74 74) u122 122),Z1974,Z1974⟩,⟨Z2891,(R Z7480 u122 122),Z2891,Z2891⟩⟩,⟨⟨Z654,Z5460,Z654,Z654⟩,⟨(R u96 Z1458 96),Z6318,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2150,Z7068,Z2150,Z2150⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7595 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5652,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1643 96),Z6540,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2363 48),(R Z7188 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3675,Z7744,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,Z5712,Z1005,Z1005⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6660,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2409 48),(R Z7211 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z284,Z5089,Z284,Z284⟩,⟨Z1143,Z5849,Z1143,Z1143⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6818 u89 89),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2775,Z7405,Z2775,Z2775⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5371,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1307,Z6124,Z1307,Z1307⟩,⟨Z2014,(R Z6960 u89 89),Z2014,Z2014⟩,⟨Z3066,(R Z7513 u89 89),Z3066,Z3066⟩⟩,⟨⟨(R Z720 u74 74),Z5513,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1519,Z6372,Z1519,Z1519⟩,⟨(R u105 (R u75 Z2230 75) 105),Z7095,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3405,Z7644,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨Z1031,Z5745,Z1031,Z1031⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6733,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),(R Z7230 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z300,Z5184,Z300,Z300⟩,⟨Z1168,Z5879,Z1168,Z1168⟩,⟨Z1930,Z6843,Z1930,Z1930⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7426,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z557 75),Z5411,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1360,(R Z6197 u74 74),Z1360,Z1360⟩,⟨Z2030,(R Z6986 u89 89),Z2030,Z2030⟩,⟨(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),Z7541,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z774,Z5558,Z774,Z774⟩,⟨(R u96 Z1559 96),Z6432,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R Z7119 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3464,(R Z7689 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z186,Z4854,Z186,Z186⟩,⟨(R (R Z1091 u81 81) u117 117),Z5771,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1828,(R Z6754 u74 74),Z1828,Z1828⟩,⟨(R u112 Z2483 112),(R Z7251 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z341,Z5263,Z341,Z341⟩,⟨Z1194,Z5996,Z1194,Z1194⟩,⟨Z1958,(R Z6898 u122 122),Z1958,Z1958⟩,⟨Z2865,Z7448,Z2865,Z2865⟩⟩,⟨⟨Z621,Z5435,Z621,Z621⟩,⟨(R u32 Z1430 32),Z6302,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2070 112),(R Z7039 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u61 Z3223 61),(R Z7580 u89 89),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨Z920,Z5607,Z920,Z920⟩,⟨(R u96 Z1601 96),(R Z6499 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u105 Z2334 105),Z7140,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3615,(R (R Z7710 u89 89) u123 123),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4932,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1124,Z5812,Z1124,Z1124⟩,⟨Z1857,Z6788,Z1857,Z1857⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7278 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z366,Z5314,Z366,Z366⟩,⟨(R u32 Z1221 32),(R Z6057 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1978,Z6934,Z1978,Z1978⟩,⟨Z2962,(R (R Z7486 u122 122) u123 123),Z2962,Z2962⟩⟩,⟨⟨Z664,Z5473,Z664,Z664⟩,⟨(R u61 Z1479 61),Z6328,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨(R Z2159 u41 41),Z7072,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7608,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z983 u81 81),Z5661,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1647 96),(R Z6560 u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2377 112),(R Z7192 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3710,(R Z7761 u123 123),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3832,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1016,Z5716,Z1016,Z1016⟩,⟨Z1753,(R Z6680 u122 122),Z1753,Z1753⟩,⟨(R u112 Z2429 112),(R (R Z7216 u74 74) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z288,Z5124,Z288,Z288⟩,⟨Z1147,Z5860,Z1147,Z1147⟩,⟨Z1906,(R Z6826 u122 122),Z1906,Z1906⟩,⟨(R (R Z2782 u114 114) u117 117),Z7411,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z465 9),Z5376,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1317,Z6130,Z1317,Z1317⟩,⟨Z2018,Z6967,Z2018,Z2018⟩,⟨Z3078,(R Z7518 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z739,Z5531,Z739,Z739⟩,⟨(R u32 Z1531 32),(R Z6392 u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z7099,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3436,(R Z7657 u122 122),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z173,Z4779,Z173,Z173⟩,⟨Z1040,Z5749,Z1040,Z1040⟩,⟨Z1809,Z6739,Z1809,Z1809⟩,⟨(R u48 Z2471 48),(R (R Z7235 u74 74) u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5192,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1178,Z5934,Z1178,Z1178⟩,⟨Z1940,Z6857,Z1940,Z1940⟩,⟨Z2833,(R Z7431 u122 122),Z2833,Z2833⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5416,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1373,(R Z6212 u74 74),Z1373,Z1373⟩,⟨(R u48 Z2039 48),(R (R Z6990 u89 89) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u61 Z3164 61),(R Z7559 u123 123),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5564,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,(R Z6452 u89 89),Z1572,Z1572⟩,⟨(R u112 Z2286 112),(R Z7124 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3510,(R (R Z7694 u89 89) u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z190,Z4860,Z190,Z190⟩,⟨Z1096,Z5781,Z1096,Z1096⟩,⟨Z1840,(R Z6759 u74 74),Z1840,Z1840⟩,⟨Z2628,(R (R Z7255 u74 74) u123 123),Z2628,Z2628⟩⟩,⟨⟨Z346,Z5274,Z346,Z346⟩,⟨Z1198,Z6016,Z1198,Z1198⟩,⟨Z1963,(R Z6905 u74 74),Z1963,Z1963⟩,⟨Z2870,Z7455,Z2870,Z2870⟩⟩,⟨⟨Z628,Z5439,Z628,Z628⟩,⟨(R u96 Z1444 96),(R Z6307 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2076 112),(R Z7043 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3257,(R (R Z7585 u89 89) u122 122),Z3257,Z3257⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5625,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1605 96),(R Z6504 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z7147,Z2348,Z2348⟩,⟨Z3619,(R (R Z7721 u89 89) u123 123),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z5001,Z261,Z261⟩,⟨Z1128,Z5816,Z1128,Z1128⟩,⟨Z1863,Z6793,Z1863,Z1863⟩,⟨(R Z2679 u115 115),(R Z7283 u74 74),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z378,Z5332,Z378,Z378⟩,⟨(R u96 Z1236 96),Z6064,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,Z6940,Z1990,Z1990⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7492,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z669 u73 73),Z5480,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1483,Z6334,Z1483,Z1483⟩,⟨(R (R Z2188 u74 74) u122 122),Z7077,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3335,(R Z7621 u123 123),Z3335,Z3335⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5684,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1651 96),Z6584,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),(R Z7197 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3722,Z7783,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7808,(R u65 Z20 65)⟩,⟨Z993,Z5700,Z993,Z993⟩,⟨(R u96 Z1656 96),Z6612,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2402 48),(R Z7203 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5053,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1134,Z5832,Z1134,Z1134⟩,⟨Z1868,Z6801,Z1868,Z1868⟩,⟨Z2750,(R (R (R Z7290 u74 74) u122 122) u123 123),Z2750,Z2750⟩⟩,⟨⟨Z400,Z5339,Z400,Z400⟩,⟨(R u96 Z1245 96),Z6088,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1997,(R Z6948 u89 89),Z1997,Z1997⟩,⟨Z3018,(R Z7498 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z692,Z5492,Z692,Z692⟩,⟨Z1506,(R Z6342 u123 123),Z1506,Z1506⟩,⟨(R (R Z2212 u11 11) u41 41),Z7083,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3393,(R Z7634 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,Z5727,Z1023,Z1023⟩,⟨(R (R Z1763 u97 97) u114 114),Z6713,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2434 112),(R Z7222 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z293,Z5145,Z293,Z293⟩,⟨Z1159,Z5867,Z1159,Z1159⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6833 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2795,Z7418,Z2795,Z2795⟩⟩,⟨⟨Z475,Z5393,Z475,Z475⟩,⟨Z1333,Z6152,Z1333,Z1333⟩,⟨Z2023,Z6976,Z2023,Z2023⟩,⟨(R Z3103 u123 123),(R Z7529 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z749 u11 11),Z5540,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1546 96),(R Z6407 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z7110,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3454,Z7674,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z179,Z4812,Z179,Z179⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5758,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6745 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),(R (R Z7242 u74 74) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z330,Z5214,Z330,Z330⟩,⟨Z1187,Z5970,Z1187,Z1187⟩,⟨Z1950,Z6889,Z1950,Z1950⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7438 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R Z590 u11 11),Z5427,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R Z1408 u89 89) u123 123),(R (R Z6224 u74 74) u122 122),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2048 48),Z7012,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3204,Z7570,Z3204,Z3204⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5581,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1577 32),Z6476,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u61 Z2309 61),Z7131,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3528,(R Z7701 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4900,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1105,Z5787,Z1105,Z1105⟩,⟨Z1847,Z6780,Z1847,Z1847⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7262 u74 74) u122 122),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z351,Z5298,Z351,Z351⟩,⟨(R u32 Z1209 32),(R Z6036 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,(R Z6911 u74 74),Z1971,Z1971⟩,⟨Z2887,Z7474,Z2887,Z2887⟩⟩,⟨⟨Z647,Z5454,Z647,Z647⟩,⟨(R u96 Z1452 96),Z6314,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u121 (R u105 Z2121 105) 121),(R Z7049 u74 74),(R u121 (R u105 Z2121 105) 121),(R u121 (R u105 Z2121 105) 121)⟩,⟨Z3264,Z7592,Z3264,Z3264⟩⟩,⟨⟨Z941,Z5631,Z941,Z941⟩,⟨(R u32 Z1629 32),(R (R Z6524 u89 89) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2360 48),(R Z7161 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3658,(R (R (R Z7730 u89 89) u122 122) u123 123),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R Z7837 u122 122),(R u65 Z64 65)⟩,⟨Z1002,Z5706,Z1002,Z1002⟩,⟨Z1723,(R Z6623 u123 123),Z1723,Z1723⟩,⟨(R u48 Z2406 48),(R Z7207 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z281,Z5062,Z281,Z281⟩,⟨Z1140,Z5836,Z1140,Z1140⟩,⟨Z1873,Z6808,Z1873,Z1873⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7401,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z405,Z5368,Z405,Z405⟩,⟨(R u9 Z1260 9),Z6110,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2009,Z6954,Z2009,Z2009⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7504,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z705,Z5505,Z705,Z705⟩,⟨(R Z1516 u125 125),(R Z6360 u89 89),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u75 Z2224 75),Z7087,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3399,(R Z7639 u89 89),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1028,Z5731,Z1028,Z1028⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6720 u89 89),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2456 48),(R (R Z7227 u74 74) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z297,Z5164,Z297,Z297⟩,⟨Z1164,Z5871,Z1164,Z1164⟩,⟨Z1927,(R (R Z6837 u89 89) u123 123),Z1927,Z1927⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7423 u89 89),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z546 75),Z5404,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R Z6186 u74 74),(R (R (R Z1357 u74 74) u89 89) u122 122),(R (R (R Z1357 u74 74) u89 89) u122 122)⟩,⟨Z2027,(R Z6982 u89 89),Z2027,Z2027⟩,⟨(R u61 Z3121 61),(R Z7536 u122 122),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z765,Z5548,Z765,Z765⟩,⟨(R u96 Z1556 96),Z6416,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),(R Z7115 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3460,(R Z7683 u123 123),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z183,Z4848,Z183,Z183⟩,⟨Z1071,Z5765,Z1071,Z1071⟩,⟨Z1821,(R Z6751 u74 74),Z1821,Z1821⟩,⟨(R u112 Z2480 112),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z335,Z5242,Z335,Z335⟩,⟨Z1191,(R Z5987 u89 89),Z1191,Z1191⟩,⟨Z1955,Z6893,Z1955,Z1955⟩,⟨Z2861,(R (R Z7442 u89 89) u123 123),Z2861,Z2861⟩⟩,⟨⟨(R Z617 u74 74),Z5432,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1424 32),Z6297,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2064 112),(R Z7024 u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3208 u125 125),(R Z7576 u123 123),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5586,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1582 32),(R Z6493 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2328 105),(R Z7135 u123 123),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3564,(R Z7707 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4916,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1119,Z5795,Z1119,Z1119⟩,⟨Z1853,Z6784,Z1853,Z1853⟩,⟨Z2671,(R Z7268 u74 74),Z2671,Z2671⟩⟩,⟨⟨Z356,Z5306,Z356,Z356⟩,⟨(R u32 Z1216 32),Z6048,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1975,(R (R Z6915 u74 74) u123 123),Z1975,Z1975⟩,⟨Z2892,(R Z7481 u123 123),Z2892,Z2892⟩⟩,⟨⟨Z658,Z5462,Z658,Z658⟩,⟨Z1466,Z6319,Z1466,Z1466⟩,⟨Z2153,Z7069,Z2153,Z2153⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7597,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z5653,Z967,Z967⟩,⟨(R u96 Z1644 96),Z6548,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2364 48),(R Z7189 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3677,(R Z7745 u122 122),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1010,Z5713,Z1010,Z1010⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6664 u122 122),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2410 48),(R (R Z7212 u74 74) u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z285,Z5101,Z285,Z285⟩,⟨Z1144,Z5852,Z1144,Z1144⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6819,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2776,Z7406,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u41 41),Z5372,(R (R (R u9 Z429 9) u11 11) u41 41),(R (R (R u9 Z429 9) u11 11) u41 41)⟩,⟨Z1312,(R Z6125 u89 89),Z1312,Z1312⟩,⟨Z2015,Z6961,Z2015,Z2015⟩,⟨Z3067,(R Z7514 u89 89),Z3067,Z3067⟩⟩,⟨⟨Z721,Z5520,Z721,Z721⟩,⟨(R u32 Z1520 32),Z6380,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,(R Z7096 u89 89),Z2242,Z2242⟩,⟨Z3410,Z7647,Z3410,Z3410⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1035,Z5746,Z1035,Z1035⟩,⟨Z1796,Z6736,Z1796,Z1796⟩,⟨(R u48 Z2462 48),(R Z7232 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z308,Z5185,Z308,Z308⟩,⟨Z1173,Z5895,Z1173,Z1173⟩,⟨Z1931,Z6844,Z1931,Z1931⟩,⟨Z2821,Z7428,Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5413,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1362,(R Z6199 u74 74),Z1362,Z1362⟩,⟨(R u48 Z2032 48),(R Z6987 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),Z7542,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z777,Z5561,Z777,Z777⟩,⟨(R u96 Z1560 96),Z6436,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R Z7120 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3465,(R Z7691 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z187,Z4856,Z187,Z187⟩,⟨(R (R Z1093 u81 81) u117 117),Z5775,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1832,(R Z6755 u74 74),Z1832,Z1832⟩,⟨(R u112 Z2484 112),(R Z7252 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z342,Z5266,Z342,Z342⟩,⟨Z1195,Z6000,Z1195,Z1195⟩,⟨Z1959,(R Z6902 u74 74),Z1959,Z1959⟩,⟨Z2866,Z7449,Z2866,Z2866⟩⟩,⟨⟨Z622,Z5436,Z622,Z622⟩,⟨(R u32 Z1431 32),Z6304,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2071 112),(R Z7040 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u61 Z3224 61),(R Z7582 u89 89),(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨Z921,Z5608,Z921,Z921⟩,⟨(R u96 Z1602 96),(R Z6500 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2336,Z7141,Z2336,Z2336⟩,⟨Z3616,(R Z7718 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4953,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1125,Z5813,Z1125,Z1125⟩,⟨Z1858,Z6789,Z1858,Z1858⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7279 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z374,Z5323,Z374,Z374⟩,⟨(R u96 Z1229 96),(R Z6059 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1984,(R Z6935 u89 89),Z1984,Z1984⟩,⟨Z2965,Z7489,Z2965,Z2965⟩⟩,⟨⟨(R Z665 u73 73),Z5476,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1480,Z6330,Z1480,Z1480⟩,⟨Z2162,Z7073,Z2162,Z2162⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7609 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5662,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1648 96),(R Z6564 u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2378 112),(R Z7193 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3715,(R Z7764 u123 123),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1017,Z5720,Z1017,Z1017⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6684 u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2430 112),(R Z7217 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z289,Z5125,Z289,Z289⟩,⟨Z1148,Z5863,Z1148,Z1148⟩,⟨Z1912,(R Z6827 u123 123),Z1912,Z1912⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7412 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z466 9),Z5378,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1322,Z6132,Z1322,Z1322⟩,⟨Z2019,(R Z6971 u89 89),Z2019,Z2019⟩,⟨Z3098,(R (R Z7519 u89 89) u122 122),Z3098,Z3098⟩⟩,⟨⟨(R Z745 u11 11),Z5532,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1532 32),(R Z6396 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z7101,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3437,Z7662,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z174,Z4800,Z174,Z174⟩,⟨Z1041,Z5750,Z1041,Z1041⟩,⟨(R (R Z1812 u97 97) u115 115),Z6740,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2472 112),(R (R Z7236 u74 74) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5203,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1180,(R Z5942 u122 122),Z1180,Z1180⟩,⟨Z1942,(R Z6884 u74 74),Z1942,Z1942⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7432 u123 123),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5417,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1375,(R Z6216 u74 74),Z1375,Z1375⟩,⟨(R u48 Z2041 48),Z6993,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u61 Z3165 61),(R Z7561 u122 122),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5565,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z6456,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),(R (R Z7125 u89 89) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3512,(R (R Z7695 u89 89) u123 123),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z191,Z4865,Z191,Z191⟩,⟨Z1099,Z5782,Z1099,Z1099⟩,⟨Z1843,(R Z6760 u74 74),Z1843,Z1843⟩,⟨Z2645,(R Z7257 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z347,Z5280,Z347,Z347⟩,⟨Z1199,(R Z6020 u122 122),Z1199,Z1199⟩,⟨Z1967,(R (R Z6906 u74 74) u89 89),Z1967,Z1967⟩,⟨Z2872,Z7456,Z2872,Z2872⟩⟩,⟨⟨(R u9 Z630 9),Z5440,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1445 96),(R Z6308 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2079,(R Z7044 u74 74),Z2079,Z2079⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7586 u89 89) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5627,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1606 96),(R Z6512 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z7148,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3620,(R Z7723 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z262,Z5010,Z262,Z262⟩,⟨Z1129,Z5820,Z1129,Z1129⟩,⟨Z1864,Z6794,Z1864,Z1864⟩,⟨(R Z2680 u114 114),(R (R Z7284 u74 74) u122 122),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z379,Z5335,Z379,Z379⟩,⟨(R u96 Z1238 96),Z6068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z6941,Z1993,Z1993⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7493,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z670 u73 73),Z5484,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u61 Z1484 61),Z6335,(R u61 Z1484 61),(R u61 Z1484 61)⟩,⟨Z2189,Z7078,Z2189,Z2189⟩,⟨Z3337,Z7623,Z3337,Z3337⟩⟩,⟨⟨Z989,Z5686,Z989,Z989⟩,⟨(R u96 Z1652 96),Z6588,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2388 112),(R Z7198 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3724,Z7803,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R Z7809 u122 122),(R u65 Z24 65)⟩,⟨Z997,Z5702,Z997,Z997⟩,⟨(R u96 Z1657 96),Z6616,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2403 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5056,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1137,Z5833,Z1137,Z1137⟩,⟨Z1869,(R Z6803 u122 122),Z1869,Z1869⟩,⟨Z2754,Z7398,Z2754,Z2754⟩⟩,⟨⟨Z401,Z5362,Z401,Z401⟩,⟨(R u96 Z1247 96),(R Z6092 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2004,Z6950,Z2004,Z2004⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7499 u123 123),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z694,Z5499,Z694,Z694⟩,⟨(R Z1513 u89 89),(R Z6344 u123 123),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R Z2214 u11 11),(R Z7084 u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3394,(R Z7635 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3863,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1024,Z5728,Z1024,Z1024⟩,⟨Z1765,(R Z6714 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z7223 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z294,Z5146,Z294,Z294⟩,⟨Z1160,Z5868,Z1160,Z1160⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6834 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2796,Z7419,Z2796,Z2796⟩⟩,⟨⟨Z478,Z5394,Z478,Z478⟩,⟨(R (R Z1354 u74 74) u89 89),Z6156,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2024,Z6978,Z2024,Z2024⟩,⟨(R u61 Z3108 61),Z7531,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨(R u75 Z761 75),Z5541,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1547 96),Z6409,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z7112,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3455,Z7678,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z180,Z4830,Z180,Z180⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5759,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,(R Z6746 u123 123),Z1818,Z1818⟩,⟨(R u112 Z2477 112),(R (R Z7243 u74 74) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z332,Z5217,Z332,Z332⟩,⟨Z1188,Z5980,Z1188,Z1188⟩,⟨Z1951,(R Z6890 u89 89),Z1951,Z1951⟩,⟨Z2840,(R Z7439 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z591,Z5429,Z591,Z591⟩,⟨(R u32 Z1418 32),(R (R Z6228 u74 74) u123 123),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2050 48),(R Z7013 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3205 u122 122) u125 125),Z7572,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z883,Z5582,Z883,Z883⟩,⟨(R u32 Z1578 32),Z6480,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u61 Z2315 61),Z7132,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3531,(R (R Z7702 u89 89) u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4902,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,Z5788,Z1112,Z1112⟩,⟨Z1848,Z6781,Z1848,Z1848⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z7263 u74 74) u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z352,Z5303,Z352,Z352⟩,⟨(R u32 Z1210 32),Z6042,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,(R Z6912 u74 74),Z1972,Z1972⟩,⟨Z2888,(R Z7476 u122 122),Z2888,Z2888⟩⟩,⟨⟨Z648,Z5455,Z648,Z648⟩,⟨(R u96 Z1456 96),Z6315,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R (R Z7050 u74 74) u122 122),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7593,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5640,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1636 32),(R (R Z6528 u89 89) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2361 48),Z7163,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3660,Z7737,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z5707,Z1003,Z1003⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6624 u123 123),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2407 48),(R Z7209 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z282,Z5068,Z282,Z282⟩,⟨Z1141,Z5837,Z1141,Z1141⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6812,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7402,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5369,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u9 Z1266 9),Z6112,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2010,(R Z6956 u122 122),Z2010,Z2010⟩,⟨Z3052,Z7508,Z3052,Z3052⟩⟩,⟨⟨Z707,Z5506,Z707,Z707⟩,⟨(R (R Z1517 u89 89) u125 125),Z6364,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨(R u105 Z2226 105),Z7090,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3401,(R (R Z7640 u89 89) u122 122),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,⟨Z1029,Z5743,Z1029,Z1029⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z6721,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),(R Z7228 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z298,Z5171,Z298,Z298⟩,⟨Z1165,Z5872,Z1165,Z1165⟩,⟨Z1928,Z6840,Z1928,Z1928⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7424,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z547 75),Z5405,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R Z6188 u74 74),(R (R (R Z1358 u74 74) u89 89) u122 122),(R (R (R Z1358 u74 74) u89 89) u122 122)⟩,⟨Z2028,(R Z6983 u89 89),Z2028,Z2028⟩,⟨(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R Z7537 u123 123),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R u75 Z767 75),Z5550,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1557 96),Z6420,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z7116 u123 123),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3462,(R (R Z7685 u122 122) u123 123),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z184,Z4849,Z184,Z184⟩,⟨(R Z1089 u81 81),Z5766,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1822,(R Z6752 u74 74),Z1822,Z1822⟩,⟨(R u112 Z2481 112),(R Z7248 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z336,Z5253,Z336,Z336⟩,⟨Z1192,(R Z5988 u89 89),Z1192,Z1192⟩,⟨Z1956,Z6896,Z1956,Z1956⟩,⟨Z2862,Z7444,Z2862,Z2862⟩⟩,⟨⟨Z618,Z5433,Z618,Z618⟩,⟨(R u32 Z1425 32),Z6298,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2065 112),(R Z7025 u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3211,(R Z7578 u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5597,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1599 96),(R Z6495 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2330,Z7137,Z2330,Z2330⟩,⟨Z3566,(R Z7708 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4919,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,Z5809,Z1121,Z1121⟩,⟨Z1854,Z6785,Z1854,Z1854⟩,⟨Z2672,(R (R Z7269 u74 74) u122 122),Z2672,Z2672⟩⟩,⟨⟨Z357,Z5309,Z357,Z357⟩,⟨(R u32 Z1218 32),Z6052,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1976,Z6932,Z1976,Z1976⟩,⟨Z2958,(R Z7483 u122 122),Z2958,Z2958⟩⟩,⟨⟨Z659,Z5463,Z659,Z659⟩,⟨(R u61 Z1473 61),Z6320,(R u61 Z1473 61),(R u61 Z1473 61)⟩,⟨Z2156,Z7070,Z2156,Z2156⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7600,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z968,Z5654,Z968,Z968⟩,⟨(R u96 Z1645 96),Z6552,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2375 112),(R Z7190 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3679,(R Z7746 u123 123),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3830,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1014,Z5714,Z1014,Z1014⟩,⟨Z1749,(R Z6668 u123 123),Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R (R Z7213 u74 74) u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z286,Z5116,Z286,Z286⟩,⟨Z1145,Z5857,Z1145,Z1145⟩,⟨Z1899,Z6824,Z1899,Z1899⟩,⟨Z2780,Z7407,Z2780,Z2780⟩⟩,⟨⟨(R u9 Z460 9),Z5373,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1315,(R Z6127 u89 89),Z1315,Z1315⟩,⟨Z2016,Z6965,Z2016,Z2016⟩,⟨Z3075,(R Z7516 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R Z723 u74 74),Z5526,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1521 32),Z6384,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z7097,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3433,Z7648,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3885,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1036,Z5747,Z1036,Z1036⟩,⟨Z1798,(R Z6737 u89 89),Z1798,Z1798⟩,⟨(R u48 Z2463 48),(R Z7233 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z309,Z5186,Z309,Z309⟩,⟨Z1175,Z5906,Z1175,Z1175⟩,⟨Z1932,(R Z6845 u122 122),Z1932,Z1932⟩,⟨Z2822,Z7429,Z2822,Z2822⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5414,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1364,(R Z6200 u74 74),Z1364,Z1364⟩,⟨(R u48 Z2035 48),(R Z6988 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3158,(R Z7543 u122 122),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5562,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1561 96),(R Z6440 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z7122 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3467,(R Z7692 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z188,Z4857,Z188,Z188⟩,⟨(R (R Z1094 u81 81) u117 117),Z5776,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1834,(R Z6756 u74 74),Z1834,Z1834⟩,⟨(R u112 Z2485 112),(R Z7253 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z344,Z5267,Z344,Z344⟩,⟨Z1196,Z6008,Z1196,Z1196⟩,⟨Z1960,(R Z6903 u74 74),Z1960,Z1960⟩,⟨Z2867,(R Z7450 u122 122),Z2867,Z2867⟩⟩,⟨⟨(R u9 Z624 9),Z5437,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1432 32),(R Z6305 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2073 112),(R Z7041 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u61 Z3225 61),(R Z7583 u89 89),(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨Z923,Z5614,Z923,Z923⟩,⟨(R u96 Z1603 96),(R Z6501 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u105 Z2339 105),(R Z7143 u123 123),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3617,(R Z7719 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z244,Z4959,Z244,Z244⟩,⟨Z1126,Z5814,Z1126,Z1126⟩,⟨Z1859,(R Z6790 u122 122),Z1859,Z1859⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z7280 u74 74) u122 122),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z375,Z5330,Z375,Z375⟩,⟨(R u96 Z1232 96),Z6062,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,Z6936,Z1988,Z1988⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7490 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z666 u73 73),Z5477,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u61 Z1481 61),Z6332,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u105 Z2164 105),Z7074,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3331,Z7618,Z3331,Z3331⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5671,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),Z6572,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2385 112),(R Z7194 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3716,(R (R Z7766 u122 122) u123 123),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5721,Z1018,Z1018⟩,⟨(R Z1760 u97 97),(R Z6692 u122 122),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2431 112),(R Z7218 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z290,Z5137,Z290,Z290⟩,⟨Z1149,Z5864,Z1149,Z1149⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6829 u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),Z7413,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z469 9),Z5380,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1325,Z6136,Z1325,Z1325⟩,⟨Z2020,Z6972,Z2020,Z2020⟩,⟨(R (R Z3099 u122 122) u123 123),(R (R Z7520 u89 89) u123 123),(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R Z746 u11 11),Z5534,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1533 32),Z6402,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z7103,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3439,Z7663,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z175,Z4802,Z175,Z175⟩,⟨Z1042,Z5751,Z1042,Z1042⟩,⟨(R Z1813 u97 97),Z6742,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2473 112),(R (R Z7238 u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5208,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1181,Z5956,Z1181,Z1181⟩,⟨Z1943,Z6886,Z1943,Z1943⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7434 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z565,Z5418,Z565,Z565⟩,⟨Z1378,(R Z6217 u74 74),Z1378,Z1378⟩,⟨(R u48 Z2044 48),Z6996,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3175,(R Z7567 u89 89),Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5574,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),Z6460,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,(R (R Z7126 u89 89) u123 123),Z2292,Z2292⟩,⟨Z3514,(R Z7697 u89 89),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z192,Z4875,Z192,Z192⟩,⟨Z1100,Z5784,Z1100,Z1100⟩,⟨Z1844,(R (R Z6761 u74 74) u122 122),Z1844,Z1844⟩,⟨Z2646,(R Z7259 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z348,Z5284,Z348,Z348⟩,⟨Z1200,(R Z6024 u123 123),Z1200,Z1200⟩,⟨Z1968,(R Z6907 u74 74),Z1968,Z1968⟩,⟨Z2873,Z7457,Z2873,Z2873⟩⟩,⟨⟨(R u9 Z631 9),Z5441,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1446 96),Z6310,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2110 105),(R Z7045 u74 74),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7588,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5628,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1607 96),(R Z6516 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),(R Z7149 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3652,(R (R Z7724 u89 89) u122 122),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z263,Z5011,Z263,Z263⟩,⟨Z1130,Z5821,Z1130,Z1130⟩,⟨Z1865,(R Z6795 u89 89),Z1865,Z1865⟩,⟨Z2734,(R (R Z7285 u74 74) u123 123),Z2734,Z2734⟩⟩,⟨⟨Z380,Z5336,Z380,Z380⟩,⟨(R u96 Z1241 96),Z6072,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1994,Z6942,Z1994,Z1994⟩,⟨Z3005,Z7495,Z3005,Z3005⟩⟩,⟨⟨Z671,Z5486,Z671,Z671⟩,⟨(R u61 Z1485 61),Z6336,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨Z2197,(R Z7079 u122 122),Z2197,Z2197⟩,⟨Z3339,(R Z7627 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z990,Z5692,Z990,Z990⟩,⟨(R u96 Z1653 96),(R Z6592 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2389 112),(R (R Z7199 u74 74) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3733,Z7804,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3762,(R Z7812 u122 122),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z999,Z5704,Z999,Z999⟩,⟨(R u96 Z1658 96),(R Z6620 u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),(R Z7205 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z276,Z5058,Z276,Z276⟩,⟨Z1138,Z5834,Z1138,Z1138⟩,⟨Z1870,Z6806,Z1870,Z1870⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z7399,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z403,Z5363,Z403,Z403⟩,⟨Z1255,(R Z6096 u123 123),Z1255,Z1255⟩,⟨Z2006,Z6951,Z2006,Z2006⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7501 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z695,Z5501,Z695,Z695⟩,⟨(R (R Z1514 u89 89) u125 125),Z6356,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u105 Z2217 105),Z7085,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3395,(R Z7637 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3864,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1025,Z5729,Z1025,Z1025⟩,⟨Z1770,Z6716,Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R (R Z7224 u74 74) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z295,Z5147,Z295,Z295⟩,⟨Z1161,Z5869,Z1161,Z1161⟩,⟨Z1924,(R Z6835 u89 89),Z1924,Z1924⟩,⟨Z2797,(R Z7420 u122 122),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z544 75),Z5395,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1355 u89 89) u122 122),(R Z6160 u122 122),(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2025,(R Z6979 u122 122),Z2025,Z2025⟩,⟨(R u61 Z3109 61),Z7534,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨(R u75 Z762 75),Z5543,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1548 96),Z6411,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z7113,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3456,(R Z7680 u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z181,Z4835,Z181,Z181⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5760,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1819,(R Z6749 u74 74),Z1819,Z1819⟩,⟨(R u112 Z2478 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z333,Z5230,Z333,Z333⟩,⟨Z1189,Z5984,Z1189,Z1189⟩,⟨Z1953,Z6891,Z1953,Z1953⟩,⟨Z2841,(R Z7440 u89 89),Z2841,Z2841⟩⟩,⟨⟨(R u75 Z599 75),Z5430,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1419 32),Z6294,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2058 112),(R Z7014 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3206 u122 122) u125 125),Z7573,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z894,Z5583,Z894,Z894⟩,⟨(R u32 Z1580 32),(R Z6484 u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2317 u41 41),Z7133,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3533,(R (R Z7703 u89 89) u123 123),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4903,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,Z5792,Z1114,Z1114⟩,⟨Z1850,(R Z6782 u89 89),Z1850,Z1850⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7266 u74 74),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z353,Z5304,Z353,Z353⟩,⟨(R u32 Z1212 32),Z6044,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1973,(R Z6913 u74 74),Z1973,Z1973⟩,⟨Z2890,Z7479,Z2890,Z2890⟩⟩,⟨⟨Z652,Z5459,Z652,Z652⟩,⟨(R u96 Z1457 96),Z6316,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2136,(R (R Z7051 u74 74) u123 123),Z2136,Z2136⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7594 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5649,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1642 32),Z6536,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),(R Z7165 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3672,Z7742,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,Z5709,Z1004,Z1004⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6656,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2408 48),(R Z7210 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z283,Z5072,Z283,Z283⟩,⟨Z1142,Z5847,Z1142,Z1142⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6813,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2774,Z7403,Z2774,Z2774⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5370,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R (R (R Z1276 u17 17) u57 57) u153 153),Z6120,(R (R (R Z1276 u17 17) u57 57) u153 153),(R (R (R Z1276 u17 17) u57 57) u153 153)⟩,⟨Z2013,Z6959,Z2013,Z2013⟩,⟨Z3054,(R Z7512 u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z719 u74 74),Z5508,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R Z1518 u89 89) u125 125),Z6368,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z7091,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3403,(R (R Z7641 u89 89) u123 123),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1030,Z5744,Z1030,Z1030⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6731 u74 74),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2459 48),(R Z7229 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z299,Z5183,Z299,Z299⟩,⟨Z1167,Z5874,Z1167,Z1167⟩,⟨Z1929,Z6842,Z1929,Z1929⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7425,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z548 75),Z5410,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6196 u74 74),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2029,(R Z6984 u89 89),Z2029,Z2029⟩,⟨(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),Z7540,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R u75 Z768 75),Z5557,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1558 96),Z6428,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z7118 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3463,(R Z7688 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z185,Z4850,Z185,Z185⟩,⟨(R (R Z1090 u81 81) u117 117),Z5767,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1825,(R (R Z6753 u74 74) u89 89),Z1825,Z1825⟩,⟨(R u112 Z2482 112),(R Z7249 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z340,Z5257,Z340,Z340⟩,⟨Z1193,Z5992,Z1193,Z1193⟩,⟨Z1957,Z6897,Z1957,Z1957⟩,⟨Z2864,Z7447,Z2864,Z2864⟩⟩,⟨⟨(R u9 Z619 9),Z5434,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1426 32),Z6299,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2067 112),(R Z7038 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u61 Z3222 61),(R Z7579 u89 89),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5603,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1600 96),(R Z6497 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u105 Z2332 105),Z7139,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3614,(R (R Z7709 u89 89) u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4920,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,Z5810,Z1122,Z1122⟩,⟨Z1856,Z6787,Z1856,Z1856⟩,⟨Z2673,(R (R Z7270 u74 74) u123 123),Z2673,Z2673⟩⟩,⟨⟨Z359,Z5312,Z359,Z359⟩,⟨(R u32 Z1219 32),Z6056,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1977,Z6933,Z1977,Z1977⟩,⟨Z2959,(R Z7484 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z660,Z5464,Z660,Z660⟩,⟨(R u61 Z1475 61),Z6326,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R Z2158 u41 41),(R Z7071 u89 89),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7601,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z979,Z5658,Z979,Z979⟩,⟨(R u96 Z1646 96),Z6556,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2376 112),(R (R Z7191 u74 74) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3708,(R Z7757 u123 123),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1015,Z5715,Z1015,Z1015⟩,⟨Z1751,Z6676,Z1751,Z1751⟩,⟨(R u112 Z2428 112),(R Z7215 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z287,Z5122,Z287,Z287⟩,⟨Z1146,Z5859,Z1146,Z1146⟩,⟨Z1901,Z6825,Z1901,Z1901⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7408 u122 122),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z462 9),Z5374,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨Z1316,(R Z6128 u89 89),Z1316,Z1316⟩,⟨Z2017,Z6966,Z2017,Z2017⟩,⟨Z3077,(R Z7517 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z724,Z5529,Z724,Z724⟩,⟨(R u32 Z1522 32),Z6388,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z7098,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3434,Z7655,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4767,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1037,Z5748,Z1037,Z1037⟩,⟨Z1800,Z6738,Z1800,Z1800⟩,⟨(R u48 Z2465 48),(R Z7234 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z310,Z5189,Z310,Z310⟩,⟨Z1177,Z5930,Z1177,Z1177⟩,⟨Z1934,Z6850,Z1934,Z1934⟩,⟨Z2823,Z7430,Z2823,Z2823⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5415,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1369,(R Z6204 u74 74),Z1369,Z1369⟩,⟨(R u48 Z2038 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u61 Z3163 61),(R Z7544 u123 123),(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5563,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1570,(R Z6444 u123 123),Z1570,Z1570⟩,⟨(R u112 Z2285 112),(R Z7123 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3508,(R Z7693 u89 89),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z189,Z4858,Z189,Z189⟩,⟨Z1095,Z5780,Z1095,Z1095⟩,⟨Z1839,(R Z6758 u74 74),Z1839,Z1839⟩,⟨(R u112 Z2487 112),(R (R Z7254 u74 74) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z345,Z5272,Z345,Z345⟩,⟨Z1197,Z6012,Z1197,Z1197⟩,⟨Z1962,(R Z6904 u74 74),Z1962,Z1962⟩,⟨Z2869,(R Z7451 u123 123),Z2869,Z2869⟩⟩,⟨⟨(R u9 Z625 9),Z5438,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1440 96),(R Z6306 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2074 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3236,(R Z7584 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R Z930 u81 81),Z5624,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1604 96),(R Z6503 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2345 u125 125),Z7146,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3618,(R (R Z7720 u89 89) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z4983,Z247,Z247⟩,⟨Z1127,Z5815,Z1127,Z1127⟩,⟨Z1860,(R Z6791 u123 123),Z1860,Z1860⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7281 u74 74) u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z377,Z5331,Z377,Z377⟩,⟨(R u96 Z1235 96),Z6063,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1989,Z6937,Z1989,Z1989⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7491,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R Z667 u73 73),Z5479,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u61 Z1482 61),Z6333,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u105 Z2167 105),Z7076,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3333,Z7619,Z3333,Z3333⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5679,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z6580,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2386 112),(R Z7196 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3719,Z7770,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3860,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1019,Z5723,Z1019,Z1019⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z6696 u123 123),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2432 112),(R Z7219 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z291,Z5139,Z291,Z291⟩,⟨Z1152,Z5865,Z1152,Z1152⟩,⟨(R Z1919 u97 97),(R Z6830 u89 89),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2786 u114 114),Z7414,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z471,Z5381,Z471,Z471⟩,⟨Z1327,Z6140,Z1327,Z1327⟩,⟨Z2021,Z6973,Z2021,Z2021⟩,⟨(R (R Z3100 u122 122) u123 123),Z7525,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R Z747 u11 11),Z5537,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1534 32),Z6404,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R Z7107 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,(R Z7664 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z177,Z4804,Z177,Z177⟩,⟨Z1044,Z5752,Z1044,Z1044⟩,⟨(R (R Z1814 u97 97) u115 115),Z6743,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5209,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1185,(R Z5963 u74 74),Z1185,Z1185⟩,⟨Z1945,Z6887,Z1945,Z1945⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7435 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z587 u11 11),Z5422,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u75 Z1394 75),(R Z6219 u74 74),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2045 48),Z7004,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3176,Z7568,Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5576,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),Z6464,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z7128,Z2295,Z2295⟩,⟨Z3515,(R Z7699 u89 89),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z193,Z4882,Z193,Z193⟩,⟨Z1101,Z5785,Z1101,Z1101⟩,⟨Z1845,(R (R Z6762 u74 74) u123 123),Z1845,Z1845⟩,⟨Z2647,(R Z7260 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z349,Z5287,Z349,Z349⟩,⟨(R u32 Z1203 32),Z6032,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1969,(R Z6908 u74 74),Z1969,Z1969⟩,⟨Z2878,(R Z7458 u122 122),Z2878,Z2878⟩⟩,⟨⟨Z634,Z5442,Z634,Z634⟩,⟨(R u96 Z1450 96),Z6311,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u121 (R u105 Z2112 105) 121),(R Z7047 u74 74),(R u121 (R u105 Z2112 105) 121),(R u121 (R u105 Z2112 105) 121)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7589,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5629,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1608 96),(R Z6520 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z7158,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3654,(R (R Z7725 u89 89) u123 123),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z267,Z5028,Z267,Z267⟩,⟨Z1131,Z5830,Z1131,Z1131⟩,⟨Z1866,Z6798,Z1866,Z1866⟩,⟨Z2748,(R (R Z7287 u74 74) u122 122),Z2748,Z2748⟩⟩,⟨⟨Z383,Z5337,Z383,Z383⟩,⟨(R u96 Z1242 96),Z6080,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1995,(R Z6943 u122 122),Z1995,Z1995⟩,⟨Z3006,Z7496,Z3006,Z3006⟩⟩,⟨⟨Z676,Z5487,Z676,Z676⟩,⟨(R u61 Z1486 61),(R Z6338 u122 122),(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨Z2206,(R Z7080 u123 123),Z2206,Z2206⟩,⟨Z3341,(R Z7628 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z991,Z5697,Z991,Z991⟩,⟨(R u96 Z1654 96),(R Z6596 u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2390 112),(R (R Z7200 u74 74) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3758,(R Z7805 u122 122),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44042 ok44042)
