import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s41086 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3211535) (lf 7305658328797149446158) (lf 1106053)) (node (lf 125906229502117) (lf 9371846788543219826704) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548473) (lf 7527172396562072010796) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 747687708901818404) (lf 14832738461) (lf 14832738461))) (node (node (lf 11476885643) (lf 3473729) (lf 7453376403172240179226) (lf 11476885643)) (node (lf 103915460059301) (lf 9371729699350954491928) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 8855337975369133785142) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892519) (lf 891820483057057825) (lf 1892519) (lf 1892519))) (node (node (lf 26939175854089) (lf 3408241) (lf 7453376409769309945894) (lf 26939175854089)) (node (lf 11363716799950966136868) (lf 8043744272225569259548) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14966972619) (lf 9150566961834990714964) (lf 14966972619) (lf 14966972619)) (node (lf 13724936103172250681396) (lf 6272586614173472079880) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107144219) (lf 6346364587667236257808) (lf 9224471026222716846154) (lf 6107144219)) (node (lf 16845889723) (lf 9150395800859894513704) (lf 16845889723) (lf 16845889723)) (node (lf 1777753) (lf 891801246301208588) (lf 1777753) (lf 1777753)) (node (lf 140204713140411) (lf 9224065668171392303116) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 9002893891570336563214) (lf 13221798021)) (node (lf 819750800968704134) (lf 7379400274593406222360) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1459212463857270853) (lf 9372080991117006307372) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 90168611192868) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293049483) (lf 3457353) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 25841409253391) (lf 7600959361861928157208) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410416455883) (lf 9371900854828492554298) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175112397) (lf 108862456348742) (lf 16175112397) (lf 16175112397))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7453367404769078444074) (lf 7674638256168252850316)) (node (lf 1396180759832100919) (lf 7379481342685233922078) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 7583965201) (lf 9372081016405773746266) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 7305658325498614562824) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 837756402579759242) (lf 7379400270195359711248) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107757) (lf 8855337967672552390696) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 1157515273717448718) (lf 14564368537) (lf 14564368537)) (node (lf 16980599005) (lf 9076545758776975998988) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1188972293469110281) (lf 3227943) (lf 9224470993237368012814) (lf 1188972293469110281)) (node (lf 828759099802173604) (lf 7895918115857467949080) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1468220762757857351) (lf 7822320302841473335342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056857) (lf 1157533967026012198) (lf 1056857) (lf 1056857))) (node (node (lf 7527046286980976582788) (lf 3227987) (lf 882795692421578788) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 9372062965723380514840) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 9371900862525073948744) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114734799) (lf 135247849734177) (lf 17114734799) (lf 17114734799))) (node (node (lf 116560313417880) (lf 3441023) (lf 1125993373518938154) (lf 116560313417880)) (node (lf 8120639543) (lf 8043708244528061857822) (lf 8120639543) (lf 8120639543)) (node (lf 7718215763) (lf 738678858701897736) (lf 7718215763) (lf 7718215763)) (node (lf 2039929) (lf 9076680864566774104072) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 6420223621556246741008) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 9150539916047970631720) (lf 4228309039) (lf 4228309039)) (node (lf 104575551798932480008470554) (lf 141296774299662) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17114783935) (lf 9076689873965052117004) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 110511187435657) (lf 3457327) (lf 9002758790178584969242) (lf 110511187435657)) (node (lf 837765199746654346) (lf 6420241640352802766872) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933166964805) (lf 7822320306140008218676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 891806195512819754) (lf 1712289) (lf 1712289))) (node (node (lf 96217938911371) (lf 3473761) (lf 9076897052742051069988) (lf 96217938911371)) (node (lf 16174686381) (lf 7527046286976412385308) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139655) (lf 9371909871923351961676) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986913395) (lf 9002641686692668473352) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959230598) (lf 1144021519950659638) (lf 9224471022924181962820) (lf 117659959230598)) (node (lf 16711622809) (lf 8043555127638289121320) (lf 16711622809) (lf 16711622809)) (node (lf 14832804037) (lf 74772293885960) (lf 14832804037) (lf 14832804037)) (node (lf 68727732068443) (lf 6124958620587021942796) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 270353) (lf 7895990169053459496976) (lf 270353) (lf 270353)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 1157533966220705818) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 7453178238191565750286) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 9076545759876487626766) (lf 1597575)) (node (lf 1026919682362613892) (lf 8043708236831480463376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1515697) (lf 7600977387255553949740) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 882795691481792545) (lf 6376087631) (lf 6376087631))) (node (node (lf 1155085) (lf 3178821) (lf 9224263834251578359834) (lf 1155085)) (node (lf 12684992683) (lf 7822230218754297856024) (lf 12684992683) (lf 12684992683)) (node (lf 972888033719779464) (lf 9371900852629469298742) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121098313) (lf 909834887673495620) (lf 8121098313) (lf 8121098313))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 9224263840848648126502) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 9298140883638609985564) (lf 12685058213) (lf 12685058213)) (node (lf 13893165199) (lf 9298276022413756923988) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028021) (lf 693629114908885000) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 7379382255796850196496) (lf 1126035154961088594) (lf 50031738740763)) (node (lf 16845856939) (lf 8855256902879259574312) (lf 16845856939) (lf 16845856939)) (node (lf 5973385289) (lf 88520081948684) (lf 5973385289) (lf 5973385289)) (node (lf 139654890217658) (lf 7305649320498383061004) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 891790797048430606) (lf 13355786375)) (node (lf 1384489) (lf 8043483061248158040088) (lf 1384489) (lf 1384489)) (node (lf 178126521466949) (lf 7822230230848925761582) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 1125990074983677985) (lf 17114587343) (lf 17114587343))) (node (node (lf 95117487743109) (lf 3260747) (lf 9002758795676143108132) (lf 95117487743109)) (node (lf 11879702699) (lf 7896125281440327368728) (lf 11879702699) (lf 11879702699)) (node (lf 981897982156300482) (lf 9371927876426256826426) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16980418765) (lf 1157560357452955718) (lf 16980418765) (lf 16980418765))) (node (node (lf 18388500506) (lf 3244411) (lf 9224254835848416624682) (lf 18388500506)) (node (lf 16577405111) (lf 7379517371482252951582) (lf 16577405111) (lf 16577405111)) (node (lf 14027448465) (lf 9372081032898448162936) (lf 14027448465) (lf 14027448465)) (node (lf 13798732086666477846614) (lf 9076545756577952743432) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 981886983952621706) (lf 6198817656675055681552) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107357) (lf 7600977385056530694184) (lf 12685107357) (lf 12685107357)) (node (lf 9150562459341049888920) (lf 765700456868823054) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980353213) (lf 765688907970199564) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 9740205152083657228297) (lf 3424553) (lf 7231862351899992031258) (lf 9740205152083657228297)) (node (lf 828759099802157192) (lf 9297870665461944008728) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 118211393167559) (lf 7822338317239982850094) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 91264968343585) (lf 1827033) (lf 1827033))) (node (node (lf 43433863553039) (lf 3391829) (lf 7453376408669798318116) (lf 43433863553039)) (node (lf 3288703017) (lf 6862900449926877265948) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 9298122893429356281928) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114652847) (lf 141304022384722) (lf 17114652847) (lf 17114652847))) (node (node (lf 12282224793) (lf 900827137522073616) (lf 7453376426261984362564) (lf 12282224793)) (node (lf 3825541145) (lf 9150566932148176764958) (lf 3825541145) (lf 3825541145)) (node (lf 12470512453668972429395) (lf 1157516372826439688) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121131065) (lf 9076689871766028861448) (lf 8121131065) (lf 8121131065))) (node (node (lf 10551960982613844549646) (lf 8043537100045640073232) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341871) (lf 8855401018067335692328) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 1157562552718147598) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056893) (lf 9224281840953506480140) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7379382255801213173892) (lf 3506485) (lf 7305676349792728727578) (lf 7379382255801213173892)) (node (lf 102266259726474) (lf 7527046284777389129752) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436416069) (lf 8043699249423435006004) (lf 5436416069) (lf 5436416069)) (node (lf 1892581) (lf 1157536166317735978) (lf 1892581) (lf 1892581))) (node (node (lf 113811198697607) (lf 3162467) (lf 7305676356389798494246) (lf 113811198697607)) (node (lf 8855234388183685070992) (lf 7600842270470639566876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 43435743043599) (lf 9372062994310682837068) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 6051171642093026263048) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573028833030774792) (lf 1080973874818842696) (lf 9076707920249398837318) (lf 10330573028833030774792)) (node (lf 34638576050203) (lf 7527055300772736909352) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106587207) (lf 1125988426656464904) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727731871803) (lf 639588118403596300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 7379517363785671557136) (lf 1319057) (lf 1319057)) (node (lf 499745) (lf 7600842279266732589100) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 1157536165243994138) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9224065669270903930894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1122437) (lf 3391763) (lf 7453250295785603809294) (lf 1122437)) (node (lf 1324087980348211239) (lf 9372026932528314974224) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2105521) (lf 7822347323339725979692) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 891802890870751265) (lf 8523604055) (lf 8523604055))) (node (node (lf 42334217805837) (lf 3293509) (lf 9224281848650087874586) (lf 42334217805837)) (node (lf 11879686285) (lf 7600878297068635340824) (lf 11879686285) (lf 11879686285)) (node (lf 50033081294923) (lf 8855337977568157040698) (lf 50033081294923) (lf 50033081294923)) (node (lf 197920146980936) (lf 1157559257807093828) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 97316511015053) (lf 3309941) (lf 9224281855247157641254) (lf 97316511015053)) (node (lf 16443154597) (lf 9372080982320913285148) (lf 16443154597) (lf 16443154597)) (node (lf 5436465225) (lf 9372026971011221946454) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 7231862342004387381256) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407194837147) (lf 7895891089861657165840) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 8043618178033072422952) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 1157559254048997388) (lf 5973286937) (lf 5973286937)) (node (lf 139654822838458) (lf 9076536751577721241612) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 1368199) (lf 3178789) (lf 909805195557945358) (lf 1368199)) (node (lf 2751782921) (lf 6346391613663047041048) (lf 2751782921) (lf 2751782921)) (node (lf 125908377247941) (lf 7822257252446690033710) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 765703198936973345) (lf 778329) (lf 778329))) (node (node (lf 112711552868493) (lf 3457357) (lf 7305676355290286866468) (lf 112711552868493)) (node (lf 11745452199) (lf 9371873814539030609944) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 9372062984415078187066) (lf 1679437) (lf 1679437)) (node (lf 138554573095116) (lf 111059332120650) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 12147957893) (lf 3391869) (lf 9076689890457726533674) (lf 12147957893)) (node (lf 1499303) (lf 9150422816960100646942) (lf 1499303) (lf 1499303)) (node (lf 16174948553) (lf 725156514947497992) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672215) (lf 7453250292487068925960) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958028) (lf 6862900443329807499280) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 9150503887250951602216) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 891801246435426318) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093889002893577470046) (lf 7453367388276404027404) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 92919001325703) (lf 3244331) (lf 9002749782979330211866) (lf 92919001325703)) (node (lf 1342104577880981547) (lf 6641584554839210524696) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127008023109831) (lf 9371900848231422787630) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810649) (lf 1157559255793827878) (lf 1810649) (lf 1810649))) (node (node (lf 1216014783430656015) (lf 3424599) (lf 9224263839749136498724) (lf 1216014783430656015)) (node (lf 7583703081) (lf 6346436651858344083484) (lf 7583703081) (lf 7583703081)) (node (lf 14027432133) (lf 9298239987019668127816) (lf 14027432133) (lf 14027432133)) (node (lf 139654084739246) (lf 5682227753418909384712) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14429905049) (lf 878296495538143256) (lf 909834882371895364) (lf 14429905049)) (node (lf 12416639145) (lf 9372062969021915398174) (lf 12416639145) (lf 12416639145)) (node (lf 64327135158341) (lf 882780298318979080) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812229816) (lf 9224281838754483224584) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 122606218076303) (lf 7527046280379342618640) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325087) (lf 9150566937645734903848) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051466) (lf 747686059164614682) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105597) (lf 9076897039547911536652) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7379454317793767399556) (lf 3522871) (lf 9076563780872066908186) (lf 7379454317793767399556)) (node (lf 33538124898317) (lf 9371720692151699734552) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416009) (lf 9371873829932193398836) (lf 5436416009) (lf 5436416009)) (node (lf 2007269) (lf 141298653347882) (lf 2007269) (lf 2007269))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 9076563787469136674854) (lf 7600842263877932630150)) (node (lf 1491124) (lf 7527109337371195686940) (lf 1491124) (lf 1491124)) (node (lf 12322848423588720623630) (lf 9298140911126400680014) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 66528306159669) (lf 7305550239107557474312) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1777817) (lf 981897981551394894) (lf 1126008766681727046) (lf 1777817)) (node (lf 11585104751533025091610) (lf 8855220874082240544808) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907527) (lf 1157515273583230988) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827243630651) (lf 6051225687487578062860) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1315079681447624741) (lf 8043618164838932889616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 401441) (lf 7379508371979579588652) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 141297579606042) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 7305649321597894688782) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 11074117765) (lf 3473689) (lf 9224137726864941989902) (lf 11074117765)) (node (lf 100617059377319) (lf 6198808653873847435288) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 9371900847131911159852) (lf 1630403) (lf 1630403)) (node (lf 8523603999) (lf 909817295487451172) (lf 8523603999) (lf 8523603999))) (node (node (lf 1207006484530167821) (lf 3227975) (lf 9076897047244492931098) (lf 1207006484530167821)) (node (lf 12684992653) (lf 8855274908481676066840) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360290627659) (lf 8043708259921224646714) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8255266891) (lf 909835981346619425) (lf 8255266891) (lf 8255266891))) (node (node (lf 114910844559501) (lf 3252619) (lf 9076897053841562697766) (lf 114910844559501)) (node (lf 16443154597) (lf 6420241643651337650206) (lf 16443154597) (lf 16443154597)) (node (lf 7583965261) (lf 9298239996915272777818) (lf 7583965261) (lf 7583965261)) (node (lf 1117027413064843444) (lf 9076536749378697986056) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 102815008776331) (lf 9297843639466133225488) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074925) (lf 7600959370658021179432) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 725164211931660302) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 7305658327697637818380) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 1098956382189273102) (lf 22541666230281)) (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 9297996778346138517550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 882796797234806822) (lf 761937) (lf 761937))) (node (node (lf 7526974222789667537028) (lf 3490127) (lf 9076563786369625047076) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 9371909843336049639448) (lf 12819226791) (lf 12819226791)) (node (lf 51132458688525) (lf 9371873840927309676616) (lf 51132458688525) (lf 51132458688525)) (node (lf 138553767592108) (lf 1157560357721391178) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 14295670941) (lf 3506557) (lf 9076707904856236048426) (lf 14295670941)) (node (lf 1515577) (lf 8043681222930297585694) (lf 1515577) (lf 1515577)) (node (lf 63227757764691) (lf 1157503178686709768) (lf 63227757764691) (lf 63227757764691)) (node (lf 1144050661371723958) (lf 9224137723566407106568) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 103914386186381) (lf 7895918111459421437968) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228341815) (lf 9150512894450206359592) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694859) (lf 1157536164438687758) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114816759) (lf 9224254819355742208012) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 92918464454789) (lf 3391789) (lf 7231871359099246788634) (lf 92918464454789)) (node (lf 102816082665643) (lf 7600815246673852039192) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 7600896326860307644468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777873) (lf 882798990016725025) (lf 1777873) (lf 1777873))) (node (node (lf 113809185431691) (lf 3318163) (lf 9224281854147646013476) (lf 113809185431691)) (node (lf 11879702673) (lf 8043537106642709839900) (lf 11879702673) (lf 11879702673)) (node (lf 13758931085) (lf 9372081006510169096264) (lf 13758931085) (lf 13758931085)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385))) (node (node (lf 14429905031) (lf 900827138461597726) (lf 1098986069003223108) (lf 14429905031)) (node (lf 12416622745) (lf 7527046293573482151976) (lf 12416622745) (lf 12416622745)) (node (lf 12544308438262711230546) (lf 891801246032773128) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69827377979507) (lf 9224470989938833129480) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1318945) (lf 9371720687753653223440) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 9372026945722454507560) (lf 17114325175) (lf 17114325175)) (node (lf 1126020867820175514) (lf 1157518573057687578) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3219847) (lf 6125012664882062114830) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3350935) (lf 882790194863439898) (lf 13624254603)) (node (lf 11068316686594672459788) (lf 7379481339386699038744) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 110514274869385) (lf 9150666023434607001652) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1107978977626996778) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3309929) (lf 882796791933206566) (lf 1187857)) (node (lf 64325255864357) (lf 9371783744745506291740) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448519) (lf 9372081009808703979598) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867061) (lf 9076437670186895654920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080612379) (lf 1144052856904466556) (lf 1098989367538106442) (lf 2080612379)) (node (lf 103916399583387) (lf 7527082322370501181480) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038151) (lf 882782497342234636) (lf 14967038151) (lf 14967038151)) (node (lf 114248139091603013226938426) (lf 7305604284502109274124) (lf 114248139091603013226938426) (lf 114248139091603013226938426))) (node (node (lf 99517413531813) (lf 7600959357463881646096) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 9371756731943835041836) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1157560354500165658) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 9076536752677232869390) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 1138821) (lf 3244303) (lf 7453232281387094294542) (lf 1138821)) (node (lf 810742502202318980) (lf 7600977371862391160848) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1548465) (lf 7600959372857044434988) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 765702099425329185) (lf 16980353181) (lf 16980353181))) (node (node (lf 13624369291) (lf 3506497) (lf 891797394118197274) (lf 13624369291)) (node (lf 95119232770189) (lf 7379508360984463310872) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819716) (lf 9150485880549023481910) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577781959) (lf 891820489163980868) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3441009) (lf 891803991187963942) (lf 44531361898505)) (node (lf 12416622757) (lf 9371909845535072895004) (lf 12416622757) (lf 12416622757)) (node (lf 122609439694991) (lf 9150666041026793046100) (lf 122609439694991) (lf 122609439694991)) (node (lf 13724918087124272185396) (lf 7231817306008113594376) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 50031738724379) (lf 6420151563962208682000) (lf 9224480033421971603530) (lf 50031738724379)) (node (lf 105015911211163) (lf 7379517376979811090472) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401685) (lf 1157533965281181708) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 6125057699778824273932) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 9076680867865308987406) (lf 9597689991)) (node (lf 1035923583082487942) (lf 7526974227183351070744) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1459212463857270853) (lf 7379508373079091216430) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 141298250694692) (lf 14967038159) (lf 14967038159))) (node (node (lf 112710479093899) (lf 3162443) (lf 7305658340891777351716) (lf 112710479093899)) (node (lf 34637770711055) (lf 7822320290746845429784) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813212455051) (lf 8855401027962940342330) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980517069) (lf 108860308865094) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 882798990956462122) (lf 7674638256168252850312)) (node (lf 11437512784544570728486) (lf 7895990176750040891422) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14027448525) (lf 9298276037806919712880) (lf 14027448525) (lf 14027448525)) (node (lf 66528440148023) (lf 7453232278088559411208) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981871590655615114) (lf 7600761199080276983824) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107741) (lf 9150485872852442087464) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 747686058359308302) (lf 16711885001) (lf 16711885001)) (node (lf 16980598973) (lf 9224119711366920847372) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1188989885655154697) (lf 3260711) (lf 9224480000436622770190) (lf 1188989885655154697)) (node (lf 792726454291169416) (lf 8043492068447412797464) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 179225630408775) (lf 8855337970971087274030) (lf 179225630408775) (lf 179225630408775)) (node (lf 663585) (lf 909818389160312865) (lf 663585) (lf 663585))) (node (node (lf 1171471) (lf 3277139) (lf 9002893903664964468772) (lf 1171471)) (node (lf 3288719401) (lf 9372080980121890029592) (lf 3288719401) (lf 3288719401)) (node (lf 14027432139) (lf 8043744296414825070664) (lf 14027432139) (lf 14027432139)) (node (lf 17114734767) (lf 135248588226642) (lf 17114734767) (lf 17114734767))) (node (node (lf 116560313385092) (lf 3506559) (lf 9076897056040585953322) (lf 116560313385092)) (node (lf 3825639465) (lf 8043735266125826129950) (lf 3825639465) (lf 3825639465)) (node (lf 6107619411) (lf 1157515273314795528) (lf 6107619411) (lf 6107619411)) (node (lf 8121147509) (lf 9224254817156718952456) (lf 8121147509) (lf 8121147509))) (node (node (lf 34636696870927) (lf 7379454313390888255504) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 9298113868637915480104) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 1157559254183215118) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 9224263826554996965388) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261177481) (lf 3391797) (lf 9076545766473557393434) (lf 110512261177481)) (node (lf 102266259734699) (lf 6641602569237720039448) (lf 102266259734699) (lf 102266259734699)) (node (lf 4899528773) (lf 9371846808334429126708) (lf 4899528773) (lf 4899528773)) (node (lf 9445732885817342951584) (lf 1157533967294447658) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 3490145) (lf 9224471005331995918372) (lf 113810124955787)) (node (lf 11879653521) (lf 7822194192156302082076) (lf 11879653521) (lf 11879653521)) (node (lf 44535523139599) (lf 9298140910026889052236) (lf 44535523139599) (lf 44535523139599)) (node (lf 8255348851) (lf 9076428662987640897544) (lf 8255348851) (lf 8255348851))) (node (node (lf 117659959279750) (lf 1144021520219095098) (lf 9224480030123436720196) (lf 117659959279750)) (node (lf 9150418326558640242840) (lf 9150359772062875484200) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16443416773) (lf 88519813513224) (lf 16443416773) (lf 16443416773)) (node (lf 68727732068411) (lf 7231763265011608305676) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1319071) (lf 9297942718657935556624) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 6862972516317008347180) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 909811792090505242) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 693632413443768334) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 3457297) (lf 9224119712466432475150) (lf 1597579)) (node (lf 1026919682631049348) (lf 9371873810140984098832) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1515681) (lf 7822338316140471222316) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 882795697723179044) (lf 8523604059) (lf 8523604059))) (node (node (lf 24740957921293) (lf 3195205) (lf 909811792627712026) (lf 24740957921293)) (node (lf 11611234445) (lf 9371756720948718764056) (lf 11611234445) (lf 11611234445)) (node (lf 972891882211819656) (lf 9150666024534118629430) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098281) (lf 1157536168062566468) (lf 8121098281) (lf 8121098281))) (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 909818389697478694) (lf 82209907429036952849072136)) (node (lf 1548469) (lf 9371927859933582409756) (lf 1548469) (lf 1548469)) (node (lf 14966972559) (lf 9372062998708729348180) (lf 14966972559) (lf 14966972559)) (node (lf 136905641205941) (lf 9224065665972369047560) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107389979) (lf 7526956208386795044880) (lf 9224480056511715786868) (lf 6107389979)) (node (lf 16845856923) (lf 9150404808059149271080) (lf 16845856923) (lf 16845856923)) (node (lf 8120901717) (lf 76974471659532) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663316666) (lf 7453223273088327909388) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1171591) (lf 3359007) (lf 9002902898769591320590) (lf 1171591)) (node (lf 22542605918217) (lf 8855139800492854706200) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 9371756733043346669614) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 1125990077601628196) (lf 14966972575) (lf 14966972575))) (node (node (lf 112709673787525) (lf 3293515) (lf 9076545771971115532324) (lf 112709673787525)) (node (lf 11879702695) (lf 9371864807339775852568) (lf 11879702695) (lf 11879702695)) (node (lf 927853687049044106) (lf 9150666026733141884986) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16980418733) (lf 1157562556476244038) (lf 16980418733) (lf 16980418733))) (node (node (lf 10537345157) (lf 3277179) (lf 7453376411968333201450) (lf 10537345157)) (node (lf 12416639143) (lf 8043600158137004769310) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 88520082333708) (lf 14027432137) (lf 14027432137)) (node (lf 13798732086666477846582) (lf 9224119709167897591816) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 1286173) (lf 6346391609265000529936) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 7822338313941447966760) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1157518572252381198) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 9002776796880513089548) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 84122371432583) (lf 3457321) (lf 7305649328194964455450) (lf 84122371432583)) (node (lf 1400875) (lf 9371657641756916432920) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 7822347324439237607470) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 91270270304294) (lf 1827025) (lf 1827025))) (node (node (lf 43433863667727) (lf 3424597) (lf 891802891676336164) (lf 43433863667727)) (node (lf 3288702993) (lf 7600770212876601507868) (lf 3288702993) (lf 3288702993)) (node (lf 14832738507) (lf 9371909869724328706120) (lf 14832738507) (lf 14832738507)) (node (lf 15503843503) (lf 1157560360539963508) (lf 15503843503) (lf 15503843503))) (node (node (lf 14429708441) (lf 981891930814890000) (lf 891820483862380612) (lf 14429708441)) (node (lf 8120639529) (lf 9298140884738121613342) (lf 8120639529) (lf 8120639529)) (node (lf 1744981) (lf 765686706262515720) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 9224263824355973709832) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671579279) (lf 9150341744470226436112) (lf 10671579279) (lf 10671579279)) (node (lf 8523341855) (lf 9150548923247225389096) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 738675003700289562) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056889) (lf 1098955282677645324) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7453250302382673575962) (lf 7379454313395251101828)) (node (lf 1417261) (lf 7600833261072361553944) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 9371864822732938641460) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 93463991631905) (lf 1876163) (lf 1876163))) (node (node (lf 113811198828687) (lf 3195235) (lf 7453250308979743342630) (lf 113811198828687)) (node (lf 12550856885) (lf 7822203199355556839452) (lf 12550856885) (lf 12550856885)) (node (lf 52232104534031) (lf 9372081008709192351820) (lf 52232104534031) (lf 52232104534031)) (node (lf 8255332435) (lf 6124958618387998687240) (lf 8255332435) (lf 8255332435))) (node (node (lf 10330573028833030774792) (lf 1117002671837872200) (lf 9224281872839343685702) (lf 10330573028833030774792)) (node (lf 67624193450027) (lf 7600842277067709333544) (lf 67624193450027) (lf 67624193450027)) (node (lf 65426915254355) (lf 725157614727577612) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827243696219) (lf 9002650696090946486284) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1351717) (lf 9371765723749927010320) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 7822203208151649861676) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 84667898535962) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 6125057700878335901710) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 11074084997) (lf 3375385) (lf 765690007481827342) (lf 11074084997)) (node (lf 161631296618535) (lf 9372062961325334003728) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105505) (lf 8043708252224643252268) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 891802896977936420) (lf 6376054815) (lf 6376054815))) (node (node (lf 1206988891270283277) (lf 3342661) (lf 1098962979259039770) (lf 1206988891270283277)) (node (lf 103915460010125) (lf 7822239225953552613400) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829174317131) (lf 9150485882748046737466) (lf 58829174317131) (lf 58829174317131)) (node (lf 197920146980904) (lf 1107993268392067105) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 97316511015049) (lf 3342709) (lf 1098969576328806438) (lf 97316511015049)) (node (lf 2007221) (lf 6346436652957855711262) (lf 2007221) (lf 2007221)) (node (lf 7583965263) (lf 9372062999808240975958) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982748884) (lf 7305649318299359805448) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 102814874558603) (lf 8043465042451602014224) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094124077) (lf 8855274917277769089064) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 1107974028415385612) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 9224110704167666089996) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1630343) (lf 3195173) (lf 9002920913168100835342) (lf 1630343)) (node (lf 2751766537) (lf 6420178589958019465240) (lf 2751766537) (lf 2751766537)) (node (lf 125907840311429) (lf 8043618181331607306286) (lf 125907840311429) (lf 125907840311429)) (node (lf 778321) (lf 765703206922960934) (lf 778321) (lf 778321))) (node (node (lf 112711552835717) (lf 3490125) (lf 7453250307880231714852) (lf 112711552835717)) (node (lf 105015105904783) (lf 7896161310237346398232) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388921925) (lf 9372080998813587701818) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573095084) (lf 141300800831562) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14295670937) (lf 3416479) (lf 9224263843047671382058) (lf 14295670937)) (node (lf 16577388711) (lf 9297996769550045495326) (lf 16577388711) (lf 16577388711)) (node (lf 14027399313) (lf 630578723279699976) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672183) (lf 765686708946944008) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10537361549) (lf 7379409277394614468624) (lf 10537361549) (lf 10537361549)) (node (lf 12684992669) (lf 9371864816135868874792) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195859) (lf 1157533965415399438) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 882782498282045452) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110511187370119) (lf 3309867) (lf 9076536759274302636058) (lf 110511187370119)) (node (lf 1342130966160048171) (lf 6715371531134182948888) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 127007486173319) (lf 9150666020136072118318) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810641) (lf 1107976778603741222) (lf 1810641) (lf 1810641))) (node (node (lf 1216014783430770703) (lf 3490135) (lf 909817290185850916) (lf 1216014783430770703)) (node (lf 7583703057) (lf 7379454319987958022172) (lf 7583703057) (lf 7583703057)) (node (lf 14027432077) (lf 9372026963314640552008) (lf 14027432077) (lf 14027432077)) (node (lf 131956832059566) (lf 6051162634893771505672) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 12282224775) (lf 878297595049787416) (lf 9002920942854914785348) (lf 12282224775)) (node (lf 12416639129) (lf 9372080983420424912926) (lf 12416639129) (lf 12416639129)) (node (lf 64327403610181) (lf 882794046778015752) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153058410315055288) (lf 1098953083654389768) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819095695) (lf 7600833256674315042832) (lf 12819095695) (lf 12819095695)) (node (lf 17114325179) (lf 9298140890235679752232) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 1157516374034399258) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105593) (lf 9224470992137856385036) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9597722763) (lf 3359035) (lf 9224137733462011756570) (lf 9597722763)) (node (lf 26941055082509) (lf 6641611576436974796824) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135164195684672269221896) (lf 8043735278220454035508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876165) (lf 1098971775351734305) (lf 1876165) (lf 1876165))) (node (node (lf 7600842271574581174410) (lf 3342691) (lf 9224137740059081523238) (lf 7600842271574581174410)) (node (lf 1523892) (lf 7600896313666168111132) (lf 1523892) (lf 1523892)) (node (lf 12322848423588720590862) (lf 9371927887421373104206) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 68727329415253) (lf 7453124191697502322696) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416393353) (lf 1144034165206794330) (lf 9076897071433748742214) (lf 12416393353)) (node (lf 12685107371) (lf 9150368779262130241576) (lf 12685107371) (lf 12685107371)) (node (lf 12618104422856315822162) (lf 747686058225090572) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827243499579) (lf 6125012663782550487052) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 160531650773029) (lf 9297996761853464100880) (lf 160531650773029) (lf 160531650773029)) (node (lf 1056817) (lf 7527082324569524437036) (lf 1056817) (lf 1056817)) (node (lf 14832853197) (lf 1098966830100152346) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7453223274187839537166) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 13221601413) (lf 3490073) (lf 7305793436785970806798) (lf 13221601413)) (node (lf 96218610196615) (lf 6346382606463792283672) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 9371909854331165917228) (lf 1663171) (lf 1663171)) (node (lf 14967070935) (lf 1157536165915082788) (lf 14967070935) (lf 14967070935))) (node (node (lf 86321394720907) (lf 3260743) (lf 9224470999834437779482) (lf 86321394720907)) (node (lf 6936768500368374268044) (lf 9150422813661565763608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486246156383649867) (lf 8855364999165921312826) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 8255266859) (lf 909835987185123398) (lf 8255266859) (lf 8255266859))) (node (node (lf 114910844559497) (lf 3277175) (lf 9224471006431507546150) (lf 114910844559497)) (node (lf 1499191) (lf 6862963501421172195358) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 1135041811574325428) (lf 9224110701968642834440) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120407194820747) (lf 5829873768000938803216) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094074909) (lf 7822320299542938452008) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 1157509776159227918) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227422780) (lf 7453232280287582666764) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 1107963581578231822) (lf 40133852274697)) (node (lf 97318121808009) (lf 7526983234382605828120) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 9371783754641110941742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1056861) (lf 882796795087323174) (lf 1056861) (lf 1056861))) (node (node (lf 7527046280383705464964) (lf 3539279) (lf 9224137738959569895460) (lf 7527046280383705464964)) (node (lf 11745419407) (lf 9150566928849641881624) (lf 11745419407) (lf 11745419407)) (node (lf 51132458639373) (lf 7896161336625625464904) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734823) (lf 1126010965704917025) (lf 17114734823) (lf 17114734823))) (node (node (lf 14295670917) (lf 3539325) (lf 9224281857446180896810) (lf 14295670917)) (node (lf 3825655861) (lf 9150485867354883948574) (lf 3825655861) (lf 3825655861)) (node (lf 5839167571) (lf 725164211529007112) (lf 5839167571) (lf 5839167571)) (node (lf 1144050661371592886) (lf 7305793433487435923464) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12684861581) (lf 8043492064049366286352) (lf 12684861581) (lf 12684861581)) (node (lf 4228341807) (lf 9371873823335123632168) (lf 4228341807) (lf 4228341807)) (node (lf 50033349713947) (lf 78070828769294) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114816735) (lf 7453376395475658784780) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 110510650499205) (lf 3457325) (lf 7305658335394219212826) (lf 110510650499205)) (node (lf 96218878664843) (lf 7822176175558769311768) (lf 96218878664843) (lf 96218878664843)) (node (lf 8486466154191170060422) (lf 7822257255745224917044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105561) (lf 882798996258062378) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431687) (lf 3375457) (lf 1098968476817178660) (lf 113809185431687)) (node (lf 16174686383) (lf 9150341751067296202780) (lf 16174686383) (lf 16174686383)) (node (lf 14832738445) (lf 8043708269816829296716) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200477232) (lf 7305541231908302716936) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 100066162573446) (lf 981891931754414110) (lf 1107993268392181828) (lf 100066162573446)) (node (lf 16711622837) (lf 7600833269868454576168) (lf 16711622837) (lf 16711622837)) (node (lf 12544308438262711230532) (lf 1157533965012746248) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827377979499) (lf 9224479997138087886856) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 270367) (lf 6862972500923845558288) (lf 270367) (lf 270367)) (node (lf 12819226783) (lf 9298275998224501112872) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967331803290) (lf 882794047985975322) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3252619) (lf 6272586617472006963214) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403045515) (lf 3375425) (lf 9002893898167406329882) (lf 10403045515)) (node (lf 97318390292645) (lf 7527055291976643887128) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 9372026952319524274228) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 1157560355573907498) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3342697) (lf 9002893904764476096550) (lf 9346855575561)) (node (lf 64325524299813) (lf 7527172387765978988572) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439695047) (lf 9150548947436481200212) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528305913909) (lf 9224011622776840503304) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 32437673631771) (lf 5756068777307456864272) (lf 1107996566927065162) (lf 32437673631771)) (node (lf 138001394393243) (lf 7600869298665473605672) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577716439) (lf 882794047046451212) (lf 16577716439) (lf 16577716439)) (node (lf 114248065300118170422165562) (lf 693631313932140556) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 99517145063557) (lf 7822320286348798918672) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564849) (lf 7527109346167288709164) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 1125988427864424474) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 9224110705267177717774) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 1597573) (lf 3293455) (lf 747675608972312590) (lf 1597573)) (node (lf 1026919682631073957) (lf 7896125277042280857616) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548449) (lf 7822320301741961707564) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 765702107411333156) (lf 1826911) (lf 1826911))) (node (node (lf 13624500363) (lf 3522881) (lf 9002902905366661087258) (lf 13624500363)) (node (lf 11611234469) (lf 7527082313574408159256) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 9371846809433940754486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 891820487016497220) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 3457393) (lf 9002902911963730853926) (lf 44533509398537)) (node (lf 1515701) (lf 8855419025868775440412) (lf 1515701) (lf 1515701)) (node (lf 13893197967) (lf 9298239993616737894484) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781667380) (lf 7305604282303086018568) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3959676955) (lf 6641512492847125954576) (lf 1108019656671526994) (lf 3959676955)) (node (lf 138001528610971) (lf 7527091329569755938856) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 909815644810723340) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 6272631652368769122316) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1122439) (lf 3473693) (lf 9224254820455253835790) (lf 1122439)) (node (lf 1035927981128999046) (lf 7600761203478323494936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 178125984563269) (lf 7527082325669036064814) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 1157559255659610148) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552835723) (lf 3195211) (lf 7453232293481722200100) (lf 112711552835723)) (node (lf 11142112670088899641358) (lf 9371846792941266337816) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 120410282221707) (lf 9150566947541339553850) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980517037) (lf 141300532396102) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 9002893906963499352106) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 8043564129339985739806) (lf 12416639143) (lf 12416639143)) (node (lf 14027448521) (lf 9372063014101892137072) (lf 14027448521) (lf 14027448521)) (node (lf 65428660084791) (lf 747672310437429256) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 981886983952629915) (lf 7895909104260166680592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 9298059825442386935848) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 1157516373229092878) (lf 14564270233) (lf 14564270233)) (node (lf 16980549853) (lf 7231889365801174908940) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1188989886728896521) (lf 3309863) (lf 6125057707475405668378) (lf 1188989886728896521)) (node (lf 828755251310133384) (lf 8855148807692109463576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 179226167279687) (lf 9150485876150976970798) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 909818394999078950) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 25840603766799) (lf 3293523) (lf 9076680879959936892964) (lf 25840603766799)) (node (lf 3288719377) (lf 6198817663272125448220) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 8855401035659521736776) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174932143) (lf 141303753916498) (lf 16174932143) (lf 16174932143))) (node (node (lf 116560313417860) (lf 3539327) (lf 9224471008630530801706) (lf 116560313417860)) (node (lf 3825639449) (lf 8043744273325080887326) (lf 3825639449) (lf 3825639449)) (node (lf 7718232147) (lf 747672307484598280) (lf 7718232147) (lf 7718232147)) (node (lf 8121147481) (lf 891787498513547272) (lf 8121147481) (lf 8121147481))) (node (node (lf 10551960982613844549658) (lf 7527028265980833103888) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341879) (lf 9371900844932887904296) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 1107974028549603342) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 909804096046317580) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3424565) (lf 9224119719063502241818) (lf 110512261243017)) (node (lf 95669055742090) (lf 6862963498122637312024) (lf 95669055742090) (lf 95669055742090)) (node (lf 40136939708425) (lf 7600977391653600460852) (lf 40136939708425) (lf 40136939708425)) (node (lf 942187) (lf 909820588183601185) (lf 942187) (lf 942187))) (node (node (lf 113811198697611) (lf 3514795) (lf 9224480012531250675748) (lf 113811198697611)) (node (lf 16174686377) (lf 9371720694350722990108) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 9371927886321861476428) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679251) (lf 9224002615577585745928) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 927851487487967304) (lf 909835981883523142) (lf 1253401)) (node (lf 1531963) (lf 6715398561528040243240) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 1157559253780561928) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732002907) (lf 7305550241306580729868) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1319069) (lf 9371729694952907980816) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 7379481350381815316524) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 909815645750247450) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 9002704740385986658318) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 106661890015364) (lf 3490065) (lf 7231889366900686536718) (lf 106661890015364)) (node (lf 1368103) (lf 9298140877041540218896) (lf 1368103) (lf 1368103)) (node (lf 2105529) (lf 8043699245025388494892) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 882795695575695396) (lf 6376087583) (lf 6376087583))) (node (node (lf 42333143965709) (lf 3227973) (lf 9002920919765170602010) (lf 42333143965709)) (node (lf 97318390243469) (lf 7379517368183718068248) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211803272) (lf 9372026953419035902006) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7583899689) (lf 107762944720964) (lf 7583899689) (lf 7583899689))) (node (node (lf 82209907429036952849055752) (lf 3195253) (lf 9002920926362240368678) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 9372026939125384740892) (lf 16443220149) (lf 16443220149)) (node (lf 8191291231262545068174) (lf 9150566962934502342742) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641074869) (lf 6125057697579801018376) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 87421711769739) (lf 7600743184681767469072) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001260044443) (lf 9371765736944066543656) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973385241) (lf 141296640081932) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663316666) (lf 738667310205927436) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 9076689875064563744782) (lf 11208351879)) (node (lf 2751782949) (lf 9150287705672744402968) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 7379517380278345973806) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 1125990075454144548) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293082253) (lf 3342667) (lf 9224119724561060380708) (lf 95118293082253)) (node (lf 11879702671) (lf 7822347312344609701912) (lf 11879702671) (lf 11879702671)) (node (lf 981896882577490058) (lf 9372026955618059157562) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15369609389) (lf 111056177938465) (lf 15369609389) (lf 15369609389))) (node (node (lf 12147990681) (lf 3342715) (lf 891806190211219498) (lf 12147990681)) (node (lf 1564855) (lf 7600896314765679738910) (lf 1564855) (lf 1564855)) (node (lf 16174948557) (lf 88521021857818) (lf 16174948557) (lf 16174948557)) (node (lf 13798705064518622036022) (lf 7231889363602151653384) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10478164998020239958042) (lf 6420178585559972954128) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 7896125290236420390952) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978131) (lf 882794047180668942) (lf 67626206978131) (lf 67626206978131)) (node (lf 2089087) (lf 9224137725765430362124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454791) (lf 3162411) (lf 7453223280784909303834) (lf 92918464454791)) (node (lf 32438747504683) (lf 6346436649659320827928) (lf 32438747504683) (lf 32438747504683)) (node (lf 113812943986823) (lf 9371873826633658515502) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 91268122820646) (lf 2105567) (lf 2105567))) (node (node (lf 1215997190170869775) (lf 3490133) (lf 9002902910864219226148) (lf 1215997190170869775)) (node (lf 7583703085) (lf 8043492070646436053020) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 8855419050058031251528) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114456239) (lf 1157562559563251828) (lf 17114456239) (lf 17114456239))) (node (node (lf 12282175623) (lf 878287699444989976) (lf 9076689904751377694788) (lf 12282175623)) (node (lf 8120639513) (lf 9371927861033094037534) (lf 8120639513) (lf 8120639513)) (node (lf 64327403610195) (lf 765700456466169864) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315284696) (lf 909801897023062024) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12819095707) (lf 6420241635954756255760) (lf 12819095707) (lf 12819095707)) (node (lf 12819325111) (lf 9371909852132142661672) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 738678859909857306) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056881) (lf 1107962482066604044) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7379454317793297612932) (lf 3424567) (lf 765696604551594010) (lf 7379454317793297612932)) (node (lf 33538124898341) (lf 7822194189957278826520) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973286981) (lf 7822347327737772490804) (lf 5973286981) (lf 5973286981)) (node (lf 1892547) (lf 93469293559850) (lf 1892547) (lf 1892547))) (node (node (lf 6420178585566483398790) (lf 3228003) (lf 765703201621360678) (lf 6420178585566483398790)) (node (lf 12483739828) (lf 7895990175650529263644) (lf 12483739828) (lf 12483739828)) (node (lf 52232104501263) (lf 9371900865823608832078) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 6272532570977943535624) (lf 2007157) (lf 2007157))) (node (node (lf 1253513) (lf 1144024269602144328) (lf 1098987168514850886) (lf 1253513)) (node (lf 67624193450011) (lf 7822203205952626606120) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426915254343) (lf 725164211797442572) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827243696187) (lf 9076437672385918910476) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 29140078370853) (lf 7600896307069098344464) (lf 29140078370853) (lf 29140078370853)) (node (lf 466977) (lf 7895990184446622285868) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 88521021472794) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 6272631653468280750094) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 13221568645) (lf 3408153) (lf 9002776797980024717326) (lf 13221568645)) (node (lf 161631833489447) (lf 9372080975723843518480) (lf 161631833489447) (lf 161631833489447)) (node (lf 9445588753034933305504) (lf 9371873825534146887724) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 891802894830452772) (lf 8523604047) (lf 8523604047))) (node (node (lf 1207006483456327693) (lf 3162439) (lf 1107970178647998490) (lf 1207006483456327693)) (node (lf 12684992677) (lf 9371765728147973521432) (lf 12684992677) (lf 12684992677)) (node (lf 58829979623499) (lf 8043699252721969889338) (lf 58829979623499) (lf 58829979623499)) (node (lf 197919609782312) (lf 1157560357318737988) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 114910844559503) (lf 3162487) (lf 1107976775717765158) (lf 114910844559503)) (node (lf 12416622757) (lf 7379454321087469649950) (lf 12416622757) (lf 12416622757)) (node (lf 5436465169) (lf 9372081014206750490710) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982748852) (lf 7453223270889304653832) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 120407060603019) (lf 8855121781696298680336) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094124061) (lf 9150422822457658785832) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1157560353560641548) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084797) (lf 6272640659568023879692) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13356032135) (lf 3227941) (lf 9076707889463073259534) (lf 13356032135)) (node (lf 89462576903014139050622984) (lf 6641539518842936737816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8412670172896167502018) (lf 8855274920576303972398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778273) (lf 1157518573862993958) (lf 778273) (lf 778273))) (node (node (lf 112711552966797) (lf 3359055) (lf 765702102109732900) (lf 112711552966797)) (node (lf 12819226795) (lf 9371900836136794882072) (lf 12819226795) (lf 12819226795)) (node (lf 51132458688581) (lf 7822338331533634011208) (lf 51132458688581) (lf 51132458688581)) (node (lf 131956697825452) (lf 1157559258209747018) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 12147990661) (lf 3441021) (lf 909820588720734250) (lf 12147990661)) (node (lf 2023607) (lf 9371783745845017919518) (lf 2023607) (lf 2023607)) (node (lf 16174948497) (lf 1157502079175065608) (lf 16174948497) (lf 16174948497)) (node (lf 136905775308983) (lf 9002776794681489833992) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12684861595) (lf 7526983229984559317008) (lf 12684861595) (lf 12684861595)) (node (lf 16980091053) (lf 7822347321140702724136) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195851) (lf 909805195020738574) (lf 67626341195851) (lf 67626341195851)) (node (lf 14093889002893577273406) (lf 9002893890470824935436) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 110512261111943) (lf 3326251) (lf 9224110711864247484442) (lf 110512261111943)) (node (lf 1342130966965354539) (lf 7379454317788934766616) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 8486466157489772093634) (lf 9372080992216517935150) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105565) (lf 1157560355305472038) (lf 2105565) (lf 2105565))) (node (node (lf 87420906365067) (lf 3539287) (lf 9002920925262728740900) (lf 87420906365067)) (node (lf 11879702701) (lf 7527028272577902870556) (lf 11879702701) (lf 11879702701)) (node (lf 14832738501) (lf 9298276015816687157320) (lf 14832738501) (lf 14832738501)) (node (lf 139654084542638) (lf 6124949611188743929864) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 14429708423) (lf 878304192119652376) (lf 9076707919149887209540) (lf 14429708423)) (node (lf 16711622839) (lf 6420241649148895789096) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 882780302412906504) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410180837560) (lf 1107960283043348488) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14966579343) (lf 7822194185559232315408) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 9371927866530652176424) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051418) (lf 765696601867165722) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105585) (lf 9224479999337111142412) (lf 2105585) (lf 2105585)))) (node (node (node (lf 10403029131) (lf 3473723) (lf 7305793443383040573466) (lf 10403029131)) (node (lf 11068316686594672508964) (lf 6715398552731947221016) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912455614661) (lf 9371900851529957670964) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876133) (lf 1157559256062263338) (lf 1876133) (lf 1876133))) (node (node (lf 7600842271574581174406) (lf 3178857) (lf 7305793449980110340134) (lf 7600842271574581174406)) (node (lf 1523894) (lf 7896044218846057807900) (lf 1523894) (lf 1523894)) (node (lf 114912858300615) (lf 9372026966613175435342) (lf 114912858300615) (lf 114912858300615)) (node (lf 64329148440629) (lf 639585919380340744) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12416393353) (lf 1144046259834699888) (lf 9224471024023693590598) (lf 12416393353)) (node (lf 12685107355) (lf 9371729708147047514152) (lf 12685107355) (lf 12685107355)) (node (lf 14564384967) (lf 765688905285771276) (lf 14564384967) (lf 14564384967)) (node (lf 67627683373115) (lf 6272586616372495335436) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 160532187643941) (lf 9371783738148436525072) (lf 160532187643941) (lf 160532187643941)) (node (lf 96718788214909369626001440) (lf 7600869300864496861228) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1157559254988521498) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 738668409717555214) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1351813) (lf 3522841) (lf 7453367389375915655182) (lf 1351813)) (node (lf 127005875314855) (lf 6420169582758764707864) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 90165456699425) (lf 14967070927) (lf 14967070927))) (node (node (lf 95117487743115) (lf 3293511) (lf 9224480007033692536858) (lf 95117487743115)) (node (lf 1433647) (lf 9371783742546483036184) (lf 1433647) (lf 1433647)) (node (lf 1486246157188956235) (lf 9150512904345811009594) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7181262891) (lf 1157536168196784198) (lf 7181262891) (lf 7181262891))) (node (node (lf 6493974569610265067656) (lf 3309943) (lf 9224480013630762303526) (lf 6493974569610265067656)) (node (lf 65424767508519) (lf 7527046288075924013086) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965257) (lf 9298276025712291807322) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 6272640657369000624136) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 6198808649475800924176) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 738668406630522894) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025498824769596) (lf 747674509460684812) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 1125977980356149262) (lf 40134926016521)) (node (lf 101716168319113) (lf 7600770210677578252312) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 7527172397661583638574) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 1157532867514368038) (lf 761889) (lf 761889))) (node (node (lf 7527046286980976582794) (lf 3162451) (lf 7305793448880598712356) (lf 7527046286980976582794)) (node (lf 12819226767) (lf 9298140881439586730008) (lf 12819226767) (lf 12819226767)) (node (lf 12249052440094493458444) (lf 8855392028460266979400) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175128783) (lf 1157562556744679498) (lf 16175128783) (lf 16175128783))) (node (node (lf 98966516727940) (lf 3359103) (lf 1098971775352061994) (lf 98966516727940)) (node (lf 3825655849) (lf 7600977379558972555294) (lf 3825655849) (lf 3825655849)) (node (lf 63228026200147) (lf 1157509775756574728) (lf 63228026200147) (lf 63228026200147)) (node (lf 1117028512710705334) (lf 7453367386077380771848) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14832345229) (lf 9297870661063897497616) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 7896161319033439420456) (lf 4228341791) (lf 4228341791)) (node (lf 67626072694811) (lf 88520216166414) (lf 67626072694811) (lf 67626072694811)) (node (lf 17114816703) (lf 891789697536802828) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 110512261111941) (lf 3506477) (lf 7453232287984164061210) (lf 110512261111941)) (node (lf 102815948431499) (lf 7895963151853741735960) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486466157489704943750) (lf 7527172400960118521908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777825) (lf 1157532867782803498) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3408225) (lf 1107975676206137380) (lf 96217938927759)) (node (lf 11879686313) (lf 6420241642551826022428) (lf 11879686313) (lf 11879686313)) (node (lf 8117504253868195217548) (lf 9371900864724097204300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974481) (lf 7453115184498247565320) (lf 1974481) (lf 1974481))) (node (node (lf 117658348617862) (lf 900827139132686376) (lf 1126007667170099268) (lf 117658348617862)) (node (lf 12416524441) (lf 7822194198753371848744) (lf 12416524441) (lf 12416524441)) (node (lf 14564368581) (lf 909815644542287880) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979483) (lf 5682236762817187397644) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 7379481334988652527632) (lf 270365) (lf 270365)) (node (lf 17114325167) (lf 9372062974519473537064) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 1157532866709061658) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 7231817309306648477710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476787339) (lf 3408193) (lf 9076680874462378754074) (lf 11476787339)) (node (lf 97318390292621) (lf 7600842268271616311320) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 9372062981116543303732) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023655) (lf 1125993373518610465) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854093) (lf 3285391) (lf 9076680881059448520742) (lf 26939175854093)) (node (lf 1387141674337476644) (lf 8043699236229295472668) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 13893198023) (lf 9371909876321398472788) (lf 13893198023) (lf 13893198023)) (node (lf 68727329169461) (lf 6051225685288554807304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50029859676187) (lf 5829855753602429288464) (lf 1126010965704982602) (lf 50029859676187)) (node (lf 12819325099) (lf 7822230227550390878248) (lf 12819325099) (lf 12819325099)) (node (lf 16577650887) (lf 882782501436162060) (lf 16577650887) (lf 16577650887)) (node (lf 114248139087094465260372026) (lf 9002704739286475030540) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 125905424130181) (lf 8855337954478412857360) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564833) (lf 7600896322462261133356) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 1157562553523453978) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 6272640660667535507470) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 1138823) (lf 3326223) (lf 9002758783581515202574) (lf 1138823)) (node (lf 1026915284316102788) (lf 7896134284241535614992) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105533) (lf 9371846803936382615596) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 1157518573728776228) (lf 6376087639) (lf 6376087639))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 9076689881661633511450) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 7600869289869380583448) (lf 103915460059277) (lf 103915460059277)) (node (lf 936859236700815496) (lf 9150539923744552026166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 1157533969039278148) (lf 15503777959) (lf 15503777959))) (node (node (lf 82208726765350394861289480) (lf 3482023) (lf 9076689888258703278118) (lf 82208726765350394861289480)) (node (lf 16443187381) (lf 9150566931048665137180) (lf 16443187381) (lf 16443187381)) (node (lf 14966972615) (lf 9372026969911710318676) (lf 14966972615) (lf 14966972615)) (node (lf 139104933028053) (lf 7453178234893030866952) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107160603) (lf 6862873421732043227152) (lf 1126034055449444434) (lf 6107160603)) (node (lf 12550758555) (lf 7822239234749645635624) (lf 12550758555) (lf 12550758555)) (node (lf 5973401625) (lf 76971317141516) (lf 5973401625) (lf 5973401625)) (node (lf 139654890217690) (lf 7231862344203410636812) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 7453376396575170412558) (lf 11208302727)) (node (lf 1035927981531652230) (lf 7895909108658213191704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 178126521434181) (lf 7600869301964008489006) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 1157560355171254308) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321394720901) (lf 3244363) (lf 747687703600218148) (lf 86321394720901)) (node (lf 97318524510351) (lf 7600977376260437671960) (lf 97318524510351) (lf 97318524510351)) (node (lf 120410416439435) (lf 9298140900131284402234) (lf 120410416439435) (lf 120410416439435)) (node (lf 16174915757) (lf 1157559257941311558) (lf 16174915757) (lf 16174915757))) (node (node (lf 679963) (lf 3219847) (lf 9076680883258471776298) (lf 679963)) (node (lf 1515703) (lf 8043591150937750011934) (lf 1515703) (lf 1515703)) (node (lf 16174948559) (lf 9372081028500401651824) (lf 16174948559) (lf 16174948559)) (node (lf 69826975031351) (lf 9002758780282980319240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983818403978) (lf 9371648630159615164432) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107373) (lf 9371846801737359360040) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 765690004797399054) (lf 16711884953) (lf 16711884953)) (node (lf 16980549821) (lf 7305676342096147333132) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1188989886728962057) (lf 3326247) (lf 6272631660065350516762) (lf 1188989886728962057)) (node (lf 828759099802173576) (lf 9150296712871999160344) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 179226167328839) (lf 9371846805035894243374) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 1157536166049300518) (lf 1827037) (lf 1827037))) (node (node (lf 43432789811215) (lf 3342675) (lf 9224254832549881741348) (lf 43432789811215)) (node (lf 7583703087) (lf 6346391615862070296604) (lf 7583703087) (lf 7583703087)) (node (lf 13758980293) (lf 9150548940839411433544) (lf 13758980293) (lf 13758980293)) (node (lf 17114652879) (lf 137449758998610) (lf 17114652879) (lf 17114652879))) (node (node (lf 10671562887) (lf 878285499884830736) (lf 9224480015829785559082) (lf 10671562887)) (node (lf 8120639541) (lf 8855419026968287068190) (lf 8120639541) (lf 8120639541)) (node (lf 7718264915) (lf 747686057956655112) (lf 7718264915) (lf 7718264915)) (node (lf 8121147449) (lf 9002902895471056437256) (lf 8121147449) (lf 8121147449))) (node (node (lf 86441664369572614550798350) (lf 7600815242275805528080) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 8043744278822639026216) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139035) (lf 1157560353694859278) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 9076707888363561631756) (lf 1056895) (lf 1056895)))) (node (node (node (lf 6198790635083801870468) (lf 3473717) (lf 7231889373497756303386) (lf 6198790635083801870468)) (node (lf 102266125508746) (lf 7379472332187444281368) (lf 102266125508746) (lf 102266125508746)) (node (lf 4899528713) (lf 7822338320538517733428) (lf 4899528713) (lf 4899528713)) (node (lf 23757471850) (lf 909820594022334506) (lf 23757471850) (lf 23757471850))) (node (node (lf 113810124955783) (lf 3539297) (lf 7231889380094826070054) (lf 113810124955783)) (node (lf 16174686353) (lf 7527055294175667142684) (lf 16174686353) (lf 16174686353)) (node (lf 52232104534087) (lf 9372026965513663807564) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255365235) (lf 5682236760618164142088) (lf 8255365235) (lf 8255365235))) (node (node (lf 1261056277933719577) (lf 954873085252239432) (lf 9002920943954426413126) (lf 1261056277933719577)) (node (lf 67624059232299) (lf 7379481348182792060968) (lf 67624059232299) (lf 67624059232299)) (node (lf 1761367) (lf 1157560353292206088) (lf 1761367) (lf 1761367)) (node (lf 68727732002875) (lf 7453124193896525578252) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1319065) (lf 7379508356586416799760) (lf 1319065) (lf 1319065)) (node (lf 516129) (lf 7527055302971760164908) (lf 516129) (lf 516129)) (node (lf 8389369941) (lf 909811795781828634) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 9076491716680959082510) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9463472261) (lf 3522833) (lf 7305676343195658960910) (lf 9463472261)) (node (lf 30239724216359) (lf 9371927853336512643088) (lf 30239724216359) (lf 30239724216359)) (node (lf 1450145) (lf 9371864818334892130348) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 1157532867380150308) (lf 6376054863) (lf 6376054863))) (node (node (lf 42334217707533) (lf 3260741) (lf 9076707896060143026202) (lf 42334217707533)) (node (lf 11879686309) (lf 7527091320773662916632) (lf 11879686309) (lf 11879686309)) (node (lf 1663051) (lf 9372062982216054931510) (lf 1663051) (lf 1663051)) (node (lf 8120770601) (lf 141300398178372) (lf 8120770601) (lf 8120770601))) (node (node (lf 79724190736521) (lf 3277173) (lf 9076707902657212792870) (lf 79724190736521)) (node (lf 1482917) (lf 9372062967922403770396) (lf 1482917) (lf 1482917)) (node (lf 5436465229) (lf 9150666042126304673878) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461493) (lf 6272631650169745866760) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 102815008792731) (lf 7822104113566684741648) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150619963546) (lf 7379535391378320605224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901705) (lf 1098955282677243916) (lf 8120901705) (lf 8120901705)) (node (lf 138555311210682) (lf 9002749775282748817420) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 9224263827654508593166) (lf 13355835527)) (node (lf 3288670247) (lf 6198817661073102192664) (lf 3288670247) (lf 3288670247)) (node (lf 112713432342661) (lf 7600896323561772761134) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 1157562554194542628) (lf 778333) (lf 778333))) (node (node (lf 112710479126669) (lf 3391821) (lf 7231889378995314442276) (lf 112710479126669)) (node (lf 96218744414351) (lf 7896134288639582126104) (lf 96218744414351) (lf 96218744414351)) (node (lf 981897982089117834) (lf 9298276008120105762874) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980222125) (lf 111061479604298) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295474329) (lf 3375485) (lf 9002902914162754109482) (lf 14295474329)) (node (lf 16577454263) (lf 8043618172535514284062) (lf 16577454263) (lf 16577454263)) (node (lf 14027432081) (lf 141303619682337) (lf 14027432081) (lf 14027432081)) (node (lf 13798732086116386258998) (lf 7305676339897124077576) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663781805736280076) (lf 6641539514444890226704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 8043699242826365239336) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978123) (lf 1157532865903755278) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243728959) (lf 7305793435686459179020) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 110510650499207) (lf 3195179) (lf 738675006787321882) (lf 110510650499207)) (node (lf 58827831894059) (lf 6420223625954293252120) (lf 58827831894059) (lf 58827831894059)) (node (lf 127008023060679) (lf 8043735274921919152174) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 141298384912422) (lf 1826977) (lf 1826977))) (node (node (lf 1216014782356914191) (lf 3539285) (lf 9076689887159191650340) (lf 1216014782356914191)) (node (lf 3288670225) (lf 9371657643955939688476) (lf 3288670225) (lf 3288670225)) (node (lf 13758980237) (lf 9150566955237920948296) (lf 13758980237) (lf 13758980237)) (node (lf 139654084739278) (lf 1157562559697469558) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 14429659271) (lf 878288798956634136) (lf 9224263857341322543172) (lf 14429659271)) (node (lf 12416639157) (lf 9372026940224896368670) (lf 12416639157) (lf 12416639157)) (node (lf 64327672045651) (lf 1157518571849728008) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315284664) (lf 9076707886164538376200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966579355) (lf 7379472327789397770256) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 8855419032465845207080) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 1157515274522755098) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105599) (lf 1125976880844521484) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379454317793767399558) (lf 3506487) (lf 9002776804577094483994) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 7895981166252251250712) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 8043708256622689763380) (lf 4899512329) (lf 4899512329)) (node (lf 15436906690) (lf 93467146076202) (lf 15436906690) (lf 15436906690))) (node (node (lf 7600770206283894702214) (lf 3260771) (lf 9002776811174164250662) (lf 7600770206283894702214)) (node (lf 12483739828) (lf 8043600157037493141532) (lf 12483739828) (lf 12483739828)) (node (lf 12322848423588720623686) (lf 9150548944137946316878) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68727597867123) (lf 7231763262812585050120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1515673) (lf 981896882039767116) (lf 1107994367903809606) (lf 1515673)) (node (lf 67623924883483) (lf 7895990182247599030312) (lf 67623924883483) (lf 67623924883483)) (node (lf 65426781003847) (lf 738678858970333196) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243630683) (lf 9224011624975863758860) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1315079681447624741) (lf 7896044212248988041232) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1056825) (lf 9371729710346070769708) (lf 1056825) (lf 1056825)) (node (lf 8389369885) (lf 84671053053978) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 7231862345302922264590) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1155205) (lf 3424537) (lf 9076563774274997141518) (lf 1155205)) (node (lf 161631833538599) (lf 5829873772398985314328) (lf 161631833538599) (lf 161631833538599)) (node (lf 1614019) (lf 8043735273822407524396) (lf 1614019) (lf 1614019)) (node (lf 6375989279) (lf 1157533966891794468) (lf 6375989279) (lf 6375989279))) (node (node (lf 1207006484530069517) (lf 3211591) (lf 1125984577425915930) (lf 1207006484530069517)) (node (lf 11611185293) (lf 7600896311467144855576) (lf 11611185293) (lf 11611185293)) (node (lf 58829979639883) (lf 9371864826031473524794) (lf 58829979639883) (lf 58829979639883)) (node (lf 197920146653224) (lf 1157562556342026308) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 97316510998665) (lf 3211639) (lf 1125991174495682598) (lf 97316510998665)) (node (lf 12685058213) (lf 8043537107742221467678) (lf 12685058213) (lf 12685058213)) (node (lf 5436448841) (lf 9150666044325327929434) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 738665111182671880) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120409073885339) (lf 9150269686876188377104) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107771) (lf 7527172394363048755240) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1125988426924900364) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619420) (lf 7231871351402665394188) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1122313) (lf 3260709) (lf 9224281842053018107918) (lf 1122313)) (node (lf 101716168335525) (lf 6862900447727854010392) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 9150422825756193669166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761945) (lf 882796790993436705) (lf 761945) (lf 761945))) (node (node (lf 6346382602072256233604) (lf 3457359) (lf 9002776810074652622884) (lf 6346382602072256233604)) (node (lf 11745452175) (lf 9150548914451132366872) (lf 11745452175) (lf 11745452175)) (node (lf 42336231399437) (lf 9371864833728054919240) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554572898476) (lf 1107996569813041226) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14295474309) (lf 3473789) (lf 9002920928561263624234) (lf 14295474309)) (node (lf 16577388711) (lf 7600959365160463040542) (lf 16577388711) (lf 16577388711)) (node (lf 50033618231379) (lf 725157614459142152) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371723990) (lf 9076563770976462258184) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 14832345243) (lf 7822131135164449013776) (lf 14832345243) (lf 14832345243)) (node (lf 16980091037) (lf 7896134297435675148328) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195803) (lf 909815644944941070) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893308837950) (lf 9076680866765797359628) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 84122371432581) (lf 3375405) (lf 6272640667264605274138) (lf 84122371432581)) (node (lf 1342130966965370923) (lf 7527028270378879615000) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7896134315035445444742) (lf 7527109350565335220276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810593) (lf 1157562554328760358) (lf 1810593) (lf 1810593))) (node (node (lf 96216999387275) (lf 3539291) (lf 9076707901557701165092) (lf 96216999387275)) (node (lf 11879702697) (lf 7600815248872875294748) (lf 11879702697) (lf 11879702697)) (node (lf 121509793800333) (lf 9372062992111659581512) (lf 121509793800333) (lf 121509793800333)) (node (lf 139653413453998) (lf 6272523563778688778248) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 14429905055) (lf 981891931620196380) (lf 9224281871739832057924) (lf 14429905055)) (node (lf 12416622761) (lf 7379472340983537303592) (lf 12416622761) (lf 12416622761)) (node (lf 12544200349672429731908) (lf 1157532865501102088) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056315) (lf 1125974681821265928) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 7895981161854204739600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 9298239969427482083368) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 765700457674129434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 6051225688587089690638) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476770955) (lf 3506491) (lf 7453367395972985421850) (lf 11476770955)) (node (lf 11068316686594672508940) (lf 6862972505321892069400) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119310502125765) (lf 9371909858729212428340) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 1107978974740693025) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842271574514024582) (lf 3211625) (lf 7453367402570055188518) (lf 7600842271574514024582)) (node (lf 1482805) (lf 8043618171436002656284) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 9372062995410194464846) (lf 14027448523) (lf 14027448523)) (node (lf 68727597867093) (lf 9002650693891923230728) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 1144050657881211000) (lf 9224480031222948347974) (lf 1269787)) (node (lf 16845873339) (lf 7379508369780556333096) (lf 16845873339) (lf 16845873339)) (node (lf 16577667287) (lf 765700456734605324) (lf 16577667287) (lf 16577667287)) (node (lf 67627146502203) (lf 7231817308207136849932) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 160532187676709) (lf 7527172381168909221904) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564861) (lf 7822230229749414133804) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1107974029354909722) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 9002749776382260445198) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1613957) (lf 3375389) (lf 882783597793673230) (lf 1613957)) (node (lf 127004935774343) (lf 6862891440528599253016) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 9372062976718496792620) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 90170758676516) (lf 17114587355) (lf 17114587355))) (node (node (lf 112709673787531) (lf 3342663) (lf 6272640672762163413028) (lf 112709673787531)) (node (lf 34637770743847) (lf 7527172385566955733016) (lf 34637770743847) (lf 34637770743847)) (node (lf 1486246157188972619) (lf 9371873833230728282170) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980517093) (lf 108857154650145) (lf 16980517093) (lf 16980517093))) (node (node (lf 7674566190327676371080) (lf 3342711) (lf 7305793452179133595690) (lf 7674566190327676371080)) (node (lf 65425170161703) (lf 8043555122140730982430) (lf 65425170161703) (lf 65425170161703)) (node (lf 5436416017) (lf 9372063002007264231514) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511255) (lf 7231871349203642138632) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073868939) (lf 6420169578360718196752) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094009373) (lf 8043681228427855724584) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 738678859104550926) (lf 16711885013) (lf 16711885013)) (node (lf 16980599029) (lf 9002758782482003574796) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 9076897040647423164430) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 7822131139562495524888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 7600959373956556062766) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 891803996489564198) (lf 729169) (lf 729169))) (node (node (lf 7527046286980775231620) (lf 3195219) (lf 7453367401470543560740) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 9372026936926361485336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12249052440094493409292) (lf 9150539933640156676168) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175128751) (lf 141303619682386) (lf 16175128751) (lf 16175128751))) (node (node (lf 116558702772356) (lf 3383707) (lf 1107978974741020714) (lf 116558702772356)) (node (lf 3825655833) (lf 8043699237328807100446) (lf 3825655833) (lf 3825655833)) (node (lf 6107603027) (lf 738665108095639560) (lf 6107603027) (lf 6107603027)) (node (lf 1144050110474928310) (lf 882780299258789896) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8117414157133615939724) (lf 6346436645261274316816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 8043735271623384268840) (lf 8523341883) (lf 8523341883)) (node (lf 67626072629275) (lf 78073983287310) (lf 67626072629275) (lf 67626072629275)) (node (lf 17114783967) (lf 9002902897670079692812) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 92919001391241) (lf 3359023) (lf 747682206042079258) (lf 92919001391241)) (node (lf 102816082649227) (lf 9371702677753190219800) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646665) (lf 7600959377255090946100) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 891806189405683745) (lf 2105553) (lf 2105553))) (node (node (lf 113811198713999) (lf 3440993) (lf 1125990074984054820) (lf 113811198713999)) (node (lf 11879686289) (lf 7379472334386467536924) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 1974449) (lf 630578720125583368) (lf 1974449) (lf 1974449))) (node (node (lf 117659959279768) (lf 981891932828155950) (lf 9076897070334237114436) (lf 117659959279768)) (node (lf 16711622825) (lf 7895981175048344272936) (lf 16711622825) (lf 16711622825)) (node (lf 16443449557) (lf 1157536164036034568) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979451) (lf 6051171644292049518604) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 7527055287578597376016) (lf 270361) (lf 270361)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 891801247240732698) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7305604285601620901902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3440961) (lf 9224254827052323602458) (lf 13624270987)) (node (lf 11879686315) (lf 7822203197156533583896) (lf 11879686315) (lf 11879686315)) (node (lf 114912455598217) (lf 7822320307239519846454) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892551) (lf 1157562554597195818) (lf 1892551) (lf 1892551))) (node (node (lf 44531361898509) (lf 3375473) (lf 9224254833649393369126) (lf 44531361898509)) (node (lf 1387172460931514421) (lf 8043708243428550230044) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 113813078204559) (lf 8855419056655101018196) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681428) (lf 6125012661583527231496) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959660571) (lf 6198790635077291409424) (lf 9076897073632771997770) (lf 3959660571)) (node (lf 12819325083) (lf 7896017203845363302440) (lf 12819325083) (lf 12819325083)) (node (lf 1108007568621101254) (lf 1157532865769537548) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140443) (lf 9076491715581447454732) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 99517413499013) (lf 9150485859658302554128) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105535) (lf 7822257251347178405932) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 747687700647411745) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 7231871352502177021966) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e44b0c8d9112101563e787d5191a1f4c6478689190a1a2c5c689610f8a197c32d82f505e20154339848d006e018c03289eb152a0784169852124d70d342c9805d82d6205c3f189030db501563ea87d10822103435986b103f2092402a805d001a0974052926a903b1fa440e52d580f646f2969c9350fc6219417f52d1884a22263338889259f249447452cd87160bd2965c6e70ccd4b2633c91e4a58f01ec0d452c5866a1ce2961c67d0d9d4b063e887cf0f114afe1c581a0a57b19fc95152bb80ea00328efc4b723bd4ae632f865b0036003c24652b7808a4ad641e87ed924a1fb2910c84724421112959c41107fe00d401782bea56300cc95152af80f60032956c3890f114aae3ea87d10d614aa62fb8195037d4a9e1e8819903ad4a962f1860725094a8e20c845ca50b4a140d852a18f9e1b4294fcfa505423e5a94ec3ff0c9a075a94dc193001949f6322927d0ab54a6632287b7127a236a949c1e507520f3420a4b37882e149430e9293166e198c250859d08754a5e6bd8d7f08294a5621585f909b94a4e2f885f308754a3643e83f4a337199c8cd8252966f1494946866296432cdc06480c716412cde59b80c5187d4a4620b8438a51f07e4124528d88ee1432226c419089a0032945c075016d4a263f488e6a50f1f1c3e58bdca50b1914410893311b92d965c683c916c949fe2ef927ea50724cc42c527f8c0e49fa17ec3b905f94a060f28601016a06fa93fc5830a6e19142ab927d91ba49ee49988c891c71f9c4718644a4f3192428648b391ca22ca93bc33b0e4e0fd43db887b127b24fc49e52758942174a937d0df0b76436217ec39106760fd493782fca4e724cc431527186020fd4937c863126621f2936ce0f1c1610526b8ca490df2291a6b7cd711ade1052935c2dd075a07e414d4e2b9c5638bc20a526983620c04411892310c9499e1d682dd082938d67198e350829499601a800ca33f467c8d95263861e04f2930c49b23bb477412a525f89d2452a90ad215107d47ee33391fb042549764018898a4b719fc337524f8746493a92cc67d0cdd495e0698841100724644015255883612ba929c7b90cfa1cfa439c93f10e549461c4826888ab106422a47b78f8e1eda927c7c90bde0fd40d8887d249b24cc410524b87ea24144838880a49322bc923c9331201491648c8928a48701dc14180b6916b24fc45a52398cbe104c20880b102412e4e3e887cf24721d9c3b887771a412e3e3ea87d3172a2e3c3448b92a4731f443e7921ba43632a4915c7651965486e3b7875b194d1f6610687d50fa21f3c32a864d08220ffc3c3878907121f6436786d1057e14142e951e7a436110a6e7c8d91139343e18d81628fb31f443e7878907120d94334867d0cfe48ac6878dd91bf2479c3ec8229046208b469e8dcf002647941038df504d646cc8d4c8ed0fb71f6c8d451e79bf21f443e78789071237643ea87d30cbe196c3268411080e1a746f486b10d6648342678df10afe120c6ee829b0ade118c8f28cc70e8637d23ecc67d1a1e37e491587cf0faa37c42b791e7109e1f6441f8897042648e422351e79a1e1f443e791e71bd21e241c48dd906ca1f5491f8d9b0a0a1b54920c29d04ad48fe1508256a3cf343c3e887cf0f120e246ec866906ca1e1c2d587d523cd48f68d98df4a3cf479c91dc7d50f9e213c42987d90fba20fc4558213093e48e614e84df0da948de18782089a1f1f443e787870caa193468785d2a46b0bdc919c21303ea48c68f7883ca45f05b409f51f380e647ca916c4b10d61343e093922c90ab1f543e98d0e8fbf1f7c42a522d8fa21f3c91586690f120e241b287d51ce248b414e82a10daa14146e0522d9ce21f543e886b10d664834258826b1d1e09442318855084a1f7c449522b8cfe378433f81271d4948a624f91dd04ad489e8e48442a44b1f7c4235223908e111c910c7df113d20064938800a43f08a4118822d1ace389c90ec013040d486e44e88d91089486600e800c99171f543e9868d0d1e322a687c68d0d1e343a90bc0152369485649388bea3c7478c33352139232229a41dc7df1075484620d866ea41f19cc337520d8faa1f448fc520b8836006c264843aa41307dc903d1ef109948168e088bca3ff1f543e891fea407009400648c591b22312900c66711de230e47e88c2a3ff0a1435951fd8cce47ee41f892711d547e626386b0a3ef08b40fa51f588c6110a8f9c01b001947c600e8144a3df249441851ed924a1fd28ebd1d7093946668cc88a6a3d7043c01191e980e603c28f3c25504d61aca8f2c7d30fa20c4438a51e391e2476c24f51e191da46ca8efc49d2387470c21251dd90a6476e46c88aa9c3708b470d51d9845a383a8ebc8ab0cce1f7447851d5845a38928e9c7d9107e46fe8df82f4a3a301cc8e7c02f0019473624f91cb888e47268d588a4a38f12748e2c4292387228c8e0c925111146fe18d8216a37b00ac00651bb8fa61f448dcc3130e2946de03991b5804600328d9c6e10ccd46c68ca8256a35f199c22391ad91d646ae4938896a353214412a51a78cce466c12b51a5923221428cbd19704ad468e3ed91a191da199a8cfc7df11e54676333919b90a2466648c88eca32f085c8cac84f2327249c41f51918faa1f3c15886d0a31f049c7384c798faa1f4c347868d18f1381e1168e06a31b104420682190481) (ReplayFast.packedGroup 6 0x1f4c560865f0cb6104c208848519ae014c0928a130076356a029c7d30f9e25dc379801725d2152c09f405187c21f4c3e7897701ce1bcc2f3865f0caa104c3198b0f0746162c37e8c7d0262014400685c116a205b402984dd014a027c945807325391fae04184dc8b831f4c3e7865f0caa104c20885c1006e1fd426e80830fd6128c03f8d9b19ee04840638a128feb1f3c3e987d51a4a0224052809f0362307c5098825059a148408687d78fca202a2e0c7cf0fa61f5469287c50cbe196c32a864d090a335c2c4851d00a613740448073250a143430b8cf680a71f4c3e7865b0cbe121466b80830fd637746f084651a7901463e987cf161e1f5469287c50cbe196c0a38b5100a2121466b814f0b1214746898613250a02242e0865f0caa137400387d30f9e070402981a3094233da2e0c65f0caa137424787d30f9e051c5a8805319ee128468f817d0c1a37740d68551105217043f488d680a71f4c3e7865f0cb6104c2088051090a049466b8a13029e00ac0638d13087e36ca028c7cf0fa61f54692805300a2335c3468bdc8b171f4c3e786f301ce18cc58783a307c225dc2f3854b0f8a197c32a879d12721f9c41381b1035a022426e87d702621fac00693030b151fae0bb87d30f9e104c252807f1a3e4a740be8b508faf1f4c3e887cf0cbe196c38b8e911d4e051400884851aca119466b46338fa61f3c4bb865f0caa104c203812b264a04b463e86fd0b16003405184dd010606fa2c5cea71d22197c32d858b00a612122c5c7d30f9e118c66b43e18fa61f3c0ee81df161e2b04992812d1a5e1bf463e40e78de6152c3e987cf0cbe104c2088417003e19cc26c84390b16039c0ef81e11582284c030812481cf1f3c2c587d301ce1634560801f082e152c33984390cbe196c0b6848a874323fc1cbc93f1055039e3e987cf0b161f5469286f3098e007c20e84170bce1f1432f864d072e0e8407383e10c89039e3798417083a007c263858b0a9619cc21c84d90caa104c203863301ce06fc3eb40e78fa61f3c32f865b0c9a039c68f87eb16a2185c67b850d00f60034011848a8fd7066c0c8800d028e04fa073c7d30f9e197c32686090c1a33dc5a8850d01ce038c00647d78fa61f3c32a864d0fae174c68f47d78a961f4c3e787c524fe18346898b510aaf052c09f43e18a2614843cb8cf71426143406c800c8743179c3e987cf0f8a195432688db11ba237c3f587e10fc620ac41088c91262205c2ad85570f361bf43ab8c7d0ba2347c3b485bd0b7216cc65881ad1bd22c3c0c7812d16a22b040e283e302cd0e5e3e987cf0bce1f1420383e107460e5c1d08b0f1962307c9408177032e063c94d8d1f16a218343cb864511b61fac41581c48f2f1f3c3e987d51a4a197c32685130a4233dc50980db0a19162e33986f309b2131c20e84b10bce1f1437b858b0ab6232446587e10fc6237449a879d0f2e0fa41d183a123761f147538eb51b221a6499d849b11461f5c3fa8098a677138427386448de7152c3799339882e4cea379d33d0fa21f5435b930319ba1f3c32f865b0c9a10442068407255619ac33a84830de61bdc7538e91083e1a2c5d382410492009c00893390536003403c80731d6a370c28684e919714ce63e887d50d6e0a2c6c884b71d6a355e042800c8de7197c32d848304d61f4c3e887cf0822103420383ff2672335c7438e9124da1a3437986fd08ce07c45ee8d571062090400887d7004e23a40068667267e09743c48cb10ece3a5a99fc411080e0a6c72e80790d3a3a2a99ed30319ba152c3ea87d30f9e197c32d89751a4a1bdc99d8e91083e120c669533b8ce64be299cc7d30f9e197c32d841d083e120c66b4901859a0e843ce89310fc2240436d416b82d64c040d84917924e245a99ac413044e056c0709334a66f104c951815d01c64cd60c6929ca6670cc4178530386264c0a998c16d02c14bee20b92faa65f11bc6ad532d80f200324f5c9eb084d4cae3478bd8a65319e410453278d162e9a992c7d30fa204bc0968716a6471f443e787d31a521f54693865f0cb61234990c68919b14c7e3e9865b0cbe12143e78cd715822f7401f8d5aa63b1f543e987cf1a4a2f643478cd2a5f7158c97d531b866e1cea98cc03100194c5e9898424a62b10a4989c9eb03e94c460928121236b01f48da480f8fd2203a987c00f0019491e8d68666a353199c1b291a890b3491c42c526983ba49a2984c30124e620528ccc679063200741054ce98fa21f3c9564ce78cce466424d4cdd99ba19c49554cdd8fa21f3c3e98ce919d6196c32a8ce70dee337495586730ac9339e98787d10faa1adc3e787d319d2339c98482010d614c3e3e887d50f9e1f4c6748ceb19ce31ac98186f926124c3633a86b0a61700b400653098fa21f5435b826b1c4a4aac3398e910d121a2c983c425260b27ac0f953038fa61f443388714a6032084499881499cb1f944824c97992e1da46724d5b9ab6118c6ab48a1920e228297fc411081a090412392fd802646d297dc67725f3007c21d52f7802e4bd6019800ca5e7005c00652f1837e4bbe041800ca5db20243f192eb902e05a2974c0a300194b9e22292e5884e4b8e8e08894a5c3137435b52df8b7a4b762df8eb2873b0e743ce52db926624c296cd19d04a94b5e32f8413082202c40924c8f88523236449883b03ed2e36918821493d7)) (q (ReplayFast.packedGroup 6 0x8c006810708621faa080ccdd020201543f0893110421f443e787d51a4e0e8c2f781dd020a25d43e98d250f8a197c2098411080e1adc073879d053631ec37b8d0702760e740469311142104ce03e800c820f1f443ea86b2820307ac02a87e110c61f443e787d51a4e0e8c3e98d2502020c3c63d410380fe0032080c6f9068e0c0207fc3a30bde03f60ee81b080ab1f3c3ea81dd0fa6349440a8055157e164c1a6816680ab04143e787d50cbe104c2088055142205b409240558f9e1f4c3ea8d25020234442c288dd105a1f4469385ef03ba04143e280fd07c60d0402a814902da2d3c30986450392040c07f8d3481fb24843e787d501fa31ec3e98d25020234442c2810710fa1f4469383a303ba1f141fa81330e961c8c02a8149169e0ef41758cac820f1f543e782cf05962f6460e816d00a504063e787d501fa31ec43e87d11a4e0e8c0ee81050fa634943e2865f082610440a58151169e01541a083c307ea05b40928a11059e0b2c5ec8053183903f643e882d102a1f443e787d51a4e0e8c0ee81050fa634943e2865f082610441a38107157e087c31885851a22052c0a88b4f00aa0f0c1fa81c90186048450881010faa1f3c1f280fd0392052c5a741018f9e1f543e98d25043e163c66985851a2218c440a8107157e0d1c43e882d0fa2349c1d181dd020a1f140a58151169e01541e183f503920b3c0808bd900ca34d210fc7cf0fa61f546928815020e2afc46e87f50f9e1f4c3ea8d25068e1f4469386f905ee0e8c2f781dd035604143e2865f0caa19342098411081a05b40928a11011a33744358cd307c2147c124864503d60c0443287e3104624d40d6879902ee16dc10f486b8cbe196c246801f085605123fac7cf0fa61f5469283470fa2349c37c83a30bde0414208840d24d205b40f58d35049208cc5ec4107868e07742c98166820b1f443e787d51a4e1f4c6928089020a2afc0ef8593069a21ac3e787d5002e041c4ba87f5001921c63e987cf0d0a181a425c907109505ae0ef816a902f248c40b486b961a17bc1ce930102cd202643f83f4843f1d5c2ea8d1a820f041c015865f082610440128122820f0094083421b8faa4a82083c1070faa104420682470436087c950414f8f9e1b3a083c7cf0faa28440038001020a2afc0ef808917b200e41678025263a21ac3f18809021a041c28a80c319ea11340a7486b80721f3c3e987d51a4a0d342c981df25d520ae40b8923101120a6683813918f51f9e3f388cc829f1f3c3ea865f0822104c0918a110cb6193428a851f0a3633d46698cdd0a1a1324242410581121f443e787d51a4e1f4c69287c50cbe104c2088829028e00940a6814f0056202c5a780550e7634440918b0d03b60d041e185850c261c8c50885ef0746493c94281051acd20a604480170faa1f3c3e88d2712ea1f1400687f5161a07742f783a3073a209c3f389390f3a04ce3e887cf0faa349c3e98d250dee1be4683813318f51fa63f48870903724fc435480b8fa21f3c3ea8d270fa6349409793251a0e1bdc3e787d30faa34940a6814f00aa1cec68887231d951fd63e887d50146028435b47eb8faa1f3c32f86550826104420384dd094a01fc04184a31a3604840df929d19ea28445868b4f018e05f46cd47dd91ca206a379c4631d2a15bc747458b8caa162c981865b0f9e197c24280b50fa6335c4b687d50fa2104420683e10492091c00e86750de61ac435992d700a60a5c5008c6309ba1be46c880fb1b8601fc98546f38fa61f3c66b8d650df20c3c631458b8faa1f4c3e7865f0cb61934208840d082e007c339848b086e131c2c58d2519ae1a345ee82470d021e5c28686ce8b1719cc00f84170cbe196c2458437098e1934208840d0de614342c587978faa1f3c34082bb0da11bce32f84110cb6122c3ea87cf081a1b3c340858a8c0f0cdc39c439d874606c2073c6f9073902d69978d5b08ce3a1a028c7d30fa2152c37980e700a21bdc30387dd0f2e196c32f84850faa1f3c208840d1aca3a44753846519a602d43458249174d02d63e7896d003a19d405a800c8fbb181c02886f701ce1bcc258854b0f9e197c32d801109061f947488ea707c2118c4b6800d0fba389433a80b5861e197c32a8407028a082c05a87eb25011f763e787d519a608a400885e70a961f1421288910fba20e40fa81f305ee24040a1852100be2802303c0250c0d1f963e987d10f2f19c438946078cbe1044073865b090a014420680310b17091c1f0c7d50f9e0f84344932a87c31f543e7932719a5014e208840d251d014607386f30bce152c3ea87d30f9e34941f08051158216340298001027e1e5c2c58089099e02d405781b3183e284c16687f50fa61f3c3e2865f0c9a104c94e850d16a233dc30b80c70c8a04243eb88e08b171e5c00387d30f9e25dc3e2865f0caa104c208840709ba06fc0bb87f50b1604842578cf7142606440cb8b511962185c06383bd0c8a071c1cb88da8b171f3c3e987d51a4a1f142508d1f0b16284c16986db120a1f9447086450c0e1834689815516a11fd600387d30f9e25dc011802d25fe4c7a2c5c65f082610442c547978f9e1f4c3ea8d250cbe104c20885130a421e5c67b8a13099e162e06d812080a71bcc2c5801100a61f3c3e989770a96197c32a84dd0caa104c20392f1027d18ce32285c1902e248c46f458b8f9e) (q (ReplayFast.packedGroup 6 0x1fc46486690faa1f4446bc4a30d61233659089f891931f543e7841107fe1b5436780718d020afa037c071000201ba43fc2df024121f60ba814290d70cb417a83d102b5122629a82e70245121e24386590911219629585f30cc5218e2998120858f0b1c36d47118e2217ec3d54829882a0c0c14d482787461e6a411c673086d202e339843a8f8b107c28b84be8c7300ac07645c18b12107c23942d18b0e059a0d8c1e1011a17b40d8421f83ba0e7c04581b0820319142e0816680a7014c3e28023020201f43e887cf12f21e72080c0530056040400b805300e618e2080c1010022195432f82d1043e1374029807f0202008c31cc7d10f9e25e4006421f8fa21f5420884070c721ada080c7d10faa1044203821f020218e6986829a843f197c16880530caa137431c84ff043d18e63e787d10cbe0b4431c451fa4420852168c2d10fa21f3c4bc801f10160032168c51f00a6030c3e887cf0fa634a402a84130cbe196c32a840700e601ec0df8b1103ba1a243458cd917be122c031803705a2019450a8ac30a420d342c992ed021510e633984388a3f1f443e787d31a5201544119320855f0abc13444318862147a411c4790f8b103420887cf0fa21f4c69480550d162f7c12387c50feb0c3c99947c58fa21f3c3e98d2900aa10442068249104d18fe982842688bb0a6c970416b802e018603b800c80bb005c0a140538c7e1f443e787d31a5201543458bdf00aa014c208840d04921f3c3e88063142a0b4403080370fa634a40328ac30b260d343e281e100b9014e3e887cf0fa634a402a932100a61f443e7841110461f4c6948055081a091c413405380a6202c3e887cf12f20074006882900aa197c20884131046048c50a852103c205ac98187d31a521f1432683ff08ba112468a858510c6075c0c681990292066c5888cb30e7634841ca87f501f64a92431c80b0fa21f3c32f84110826208c0918a1526061f4c694805516a6058c19b87f5018a315410c882688bb05ac34380530f9e1f4432f84110826208c0918a1510164c0c3e98d2912f233e422e814b0afa2d4c06387f59b861d0c6e3405390161f443e78979003a0034414865f0822104c4118123142a05ac561803b007233645ef88630d0e4c8c43284490fea086499a805290cb4cdc029c13f027a10ac029810090c71f3c3e8865f0822104c4118123142a20a401c8bdf081a091a414c82302d64c0c6b287d10f9e1f4c694805508221034345874317be359c123857d2635208e3e887cf0fa634a402a863f1046018c413c68b17bd208e31f806105a200dc3e887cf0fa634a402a87c5142a07843458bdf00ca49ac56148218cea47fa406c25b0d6505ae32f816b0cb6122c31fc7cf0fa21f4c694932100a918e632d8485016a33621a5c4c900f202e20b5c7cf0fa201543e98d290d1233643458bdf00c6285403282d1006e015429087d10f9e1f4c6948ac30b260d340ef87c500b9018601b87d10f9e1f4c69480550826197c208863f0c72148428c8a1519d604840318061016202bc0448bdf15863084588834b073e05aa168c0550fa21f3c16882d317be018c50a480b80aa1f443e787d31a524c8432f865b004a00cc24547f58f9e1f5436a47eb92121f8e472880c82d3077c0b447e1804a02d23cec01100191e36098800c8e9701d497946f7803e0032309c419002a11e421b45b791ca209a1a3c47900d906261a38b0b15f206245674347868e2cd40be8ca88b170c4c179451f8fa21f3c3c644318fa21f3c32a864d0f12175a1f2c7d50fa20e7633886b2868f060c0bd8b4c860319dc33742cf86de095210fc7d50f9e04ee33f86ce826f04dc4d3809113b104de046808f15c9041623c806880ab4c0c09b8025080e041432a84130f9e1f5402a8b0d026e004416781bf0fa2349c4ba800d25364aa46568d1b0ed21e347664137859e041409b821f1b2104de09d81050f9e1f5402a8b0d0fa2349c4ba87d3026e0c0438b85630fd64bd42c543018f9e1f5402a8b0d02721f9209bc7d30fa204d409b8716843f04ec3e787d50cbe10442098105024a28441678655080e015458681bf12ea196c6b280fb1b8601ec10f8abf0076334c1808001003e137424284ff095e064407743018f9e1f5420981050caa101c02a8b0d037e01ec4ba91bc843f1f3c3ea8055161a25d410f413b8f9e1f5432f8411082604140928a11059e19542038055161a06fc4ba93031aca364407d8dc3027601ec5ec8039157e087e095880b001904ee08287cf0faa4c0c1678d910fa2349c09d8cd3043e162a167c7cf0faa015458687d11a4e1f4c69286f70df220a210fc7cf0faa197c2088413020a04945088655080e015458681bf12ea359401d80fb157e370c09581c980f6473a09dc7cf0faa197c2088413020a04945088101080e195402a8b0d260606fc3e88d2712ea1f4c692865b00a631ec37c8d651b2203ec6e1807b0b1600bc006801f0919041e00e91bc82031f543e886b680ab1f443e787d51a4e0e8c2f781dd0fa634943e2865b0caa01543f08821126204043ce879b0dda1bdc68381ad020e3074356813b241a159209dc1770eae1f543e786550c9a175c96f8d1a820f1f443e787d51a4e17bc0ee80550fc220843e287d31a4a24c40738c7b07461e741ce86f71a0e04ec080810512ea197c209841104d6022c5088121024a) (ReplayFast.packedGroup 6 0x1f543e98ac08edb00ac3b640578d02015a5e4c855179528463ea8a108fb3049c762405780ae1f3c3e8878907161f645c5cdd3024e393a5c4c3e10faa1f4c572875f171e32ac3478c9095cb1f543e987d115c928465e4885519890f863e987cf00aa0f84508868d19ad2dc6345868d18892b066298b710d1e310a3b6c1cb02c512be3758ec4849f0cd417a41ff86620bd202bc24f086219b432d864d0cfa19fc3b68dab0a0a12bc02b87d50a0a10c433684ab08220ffc20386690fa20e3c179802b001a1acc26781ff053523263b3877100a51db633f867d049e10c4336865b0c9a232428284af0eda015e560857f033a015a477c8ef0ccd015e218866d0826197c208802b02ba0034077801700ae0492448c7d50fa62e246458c810d16320a3b6c66d0862141434087d50f9e1b5414e84ab0cfa101c1ff838f05ea0c6c015800d0eda395c6e98e550d360dbc37391a68edb19fc2588217108a211c41f88d910f2249c44888f3109e2e2c34d876c9717004400f8e97016a1092588ce270026359a464c6810cfe19f46e48dc71b4a36cc464869b09be2c4418d88ff042a211446c889d088e15bc6e04b118cfe36cc33e8dc70dce1a046d287d30fa20bc417a836511fe07ec5ee8a1117121c845ed875d16212e263ea87d317122e2c3448b8297bb19fc218866d0cbe196c241848b17b3005490141fb8d0210c43368411081a090412381fb24052c368fe821491ff10c4336822d0462368469c88518026480a127c24f10a236ac73f8e690d3219a43e987d10822103420383ff0d0219f471a8e7b11fe0a74560802b03962c3418d82eb042e1c54423919f1ce923fe20883ff081a101c3408e350cfe398c33e8e7b086219b433487d50fa61f443e786d509be00ac0e5800d161a0c6c47f82eb0e2a39d48d988eb124e225c41f8443042a118c70380211cb923fe21888ff05e52c363368431001a0bc4098815a90a321441274a118fa61f3c1f08bdc91db00ac0e580f68edb1db412b48a7a446085a428c6810cfa2404453829d10a23af47238eb90d361b9c47649218d122f2a476cb0f23f52146453829d120219f434086690faa1f4434e8921161a095c4278851124e246441f88ed0d664b2c218866d1caa085c109831b045a08c41788e271ace07fc90149218d3a19f43408411081a101c1ff8e571d9e2f6450883651242095a5ecc6811cae19f4767869d0cd21044206840707fe16ac560836504ae214491d8919045a23b471591b323ca3b32560c4310cda2b025ebd1fd042d2e4e4798666914f19fc33e87d50f9e1b5426f88a71d7a3ae474e869b0dce2d3c8d74b5191d6199a5a7c56f1d652c4633386e711d623b44938919112e20fc4948447042a1c9c3be4b0f886219b470d823125fa357a586c4310cda0d94560c2f30056072c00688ff826a0682453c7d50f9e1b5426f867f0cfa1a7447f88a715812c2e2b3844695cb348c5eb868f19a12b3e218866d0cbe196c241921709152b0633487d50fa21ac435984b104d62032453c69d114e2afe3b9876900a5284621881cb0351229e24f88a7123223b434e86690faa1f4435886b3096209ac3b6880c92ef0064103476d8cce1d8e3b6876300a523fe33487d50fa223fc916849a91ff2294493889711fd22ae2318e96849f1954326840707fe0e3c2eb824f115639fc7348dd9172616fc33487d50fa219f473d86e70d6212c48eb48ab8caa19342eb840707fe0e3c33486810cfa22ac75e8de91c8e3ae45c9836f04ae213c4288927123220fc47682132366386c8f28eb4915719f433487d50fa21a7450886b10d6612c4135825310a6214446c8919115623b424e85bf12ed284e007920294231a7433e86810cd21f543e88411081a101c1ff8e571d9e1acc13582531243213c4288927123220fc4768213236608b44908ecc940712c424e4921a59238aa127c24f124127663368669003610da127c6690faa1f44480824f0d621acc05984310cda46f24bbd2cb1bf123fe7678eab088e235e2b78ec8849f0a743ea87cf0daa137c33487d10d621acc258826b049e280c406c69d24c1093e20884070cd21f543e8829d0f9e1b54359829b0d6212c426f867d049e47944ec88f111b222ac24d8ebd06de37a2218c4310186203433487d50fa2240446b88c8886323fc03f807b12ee10c4501cde9024e3aca47fc977086219a43ea87d111ae36e2218c4df101a123c480807300f619a43ea87d10d6619f440688ff0d3a123c33487d50fa21044203826b05361ac4258849b114e22ac48c88d911da214c12a8365086247944ecc9d906de3b3c8d98ecc93b348f46fc497792ee276403f807b1bd2203447f87d50f9e1954326840707fe1a0436a8e47053a1f641c785d71d7a2e4c1b7825723a6213a4ecc80d119126d6231842492ef19a43ea87d112ee1aca4d3c0a50d6125de135880d11fe1a7424786690faa1f443e789010daa01ec14e82530d62214c25888d9115612742d5878712ee16fc2dd8ec892ef37f42dc8df092eb277c50180cb1369203603e865f010a19a43ea87d10f9e193433f850d101a1b524b6c0c701922c92498c30f23e123fe3ea86690fa21ac447f84c7120201ec490d18f1bb1241633391ad0885240632f864d120123fe32f864d11fe01e40398901919219fc28648ff8cd21f543e8865f0caa23fc26e86b091ff)))) (q (q (ReplayFast.packedGroup 6 0x191494488849a2f049c1b8487b90f60fd2443c3f5110e221268ac1cb01dd344e33f8509005e4a8a688c073021e02ea683c22d042923b603d88ec99f31a642b785b9239933762a58426927f0bac09e485f927e217a66cc0230f39334e2218cd1a35620ca257c6e7095d333e1c3889c999b20c40f948e991d2199a157c07d055d332e040838704d1332600a848a998b0a2c1334cc3a5c61112654d1c9093d32461c382f49917118c63ed2e508852f3e2318426971f4b8c2124b8b8d1a2e3a588c21512030c6c17848f380ae1f4c3e792c49193015c337489d83964b1a42ac07d04cd07f600792ba83e307c447f81fc907f118c379c551084d0806231842083e3015c3e787d50da20adc8c881f10cbe1b3c326850d010a106c32f865b0c9a1044206857f107e10c4123848b10a907c632f87cf00ae1f54367864d0da20adc286808503fa0e1c133829d09be09ac20d80570cde0bd4179831b05ee08043798e17045a085c91881f08de70bd418d88a7112e19cc379489180ae1f4c3e787390e6e0c6c2b388a6900f21e44034847a4ae085a402c8d9100910c60089202882708b498a41fd80ae1f4c3e792c500ae46443e787d50d9e137c3688413056e4a74674865f0c9a1434042841b0caa17542568411081a07f47628e551d9e37e42de8847006e480c4808013162209041168430908f395432f865b08221034123848b1ace08c421841fd8cb619342bf889117160c6c32686550baa0a7402b8411081a085c422884711b221e444e88f3179e23243378c7d231a091c0fe920298fb1b9c3e987d118fa199c1f0875b0ede1c7c68e48918cbe196c208840d02c60094123848b11212f3e2238bce98fb197c32d842d0905311673184631cb93076008823e97bb1f4c3e88cd50eba333a5e5c4130cbe1044091800f02412f263a1872c973b08c410a4b73888e1cb444d891b91fa246a495c8fd1255015e33f805696e3004c560c0290019015e34080569373009c00649018cbe196c217848291af032406589b891933aac46b8ece907f307472a44318fa620fa02bc67d00ad07ee34d923e80af07ec218805690a3467491f405780ae395473d82a108220ffc06182bf0fa62f744288ac116e22dcc3448b66886307ec7628ce91d9e1bac72a87d30fa22f7442883e108620a745ce831b042e211c43c88f312022e2433388c90eb62e3c3458cae920333a47678ec50cd21f4c32a864d070e09642ea8df9243e24025cecce91d9e3b143e986550c9a248417a8e27070e08b42ea8df9120316f441fc7e1179510c66748ecf1d8a015c06184310cda1f543e987cf0826197c32a864d04ca09a436a83870a1a175494e8df9095a16f491c8bcb0fc21a2c34689fe8fc32f443448b9e83f71f8402b80c30cb619342bf890117ba07ec18d885110aa2f2460e82a1042e20fc493884f173a2b3c334836505d609441358204973b19a43ea87d1173a1aca60ece410ade393a5e4ce710ade398a428c4310cda1044206824110a2091a42ac7d310aa31f20fdcbdd05e207ec448c8911792322a5cec6690faa1f4420884070536133c35847e190421f82567c30f05e5248618782f08fc319a43ea87d10d66104420687e104821b2c32d864d0afe1f4c3e8825925822f744908acf173a39047558e1707c208b438f8b8f0ebe2f6a5cec411081a09043e9843f0ade3b247278e23171208b43448bb8959f1044206824110a9284641f8927106607da490c411081a09043e98921159e15bc7208a111c2d2b3e208840d04821f4c7278e2314230f841168c1c92431f543e98b9d19891f86218826504d249441c387e105d61f4433487d30e2a1034209805701864a7432686550baa196c2bf84310cda1f543e7865f0822101c12086d517ba14342569239250231149068acf002202d242ac7d3142221544904acf8fa627fc1f087430e3e2b3c7664c45886219b40068b3b829a04f24ffcb3b188a03144ff47e1886209a41c3865b0c9a15fc209805701864a743ea87cf0cbe1b5428687e1190300040b147e1886219b46488411081a09040068c8111221f846454bc98fa60f8439087271791322e3e98c8b07c1324632f865b1902120a645c7210e4e331a640c6692419015e340805698fb28445ceccc70d162e7263dc1f71063199c9678830978f00442464b4f85ee1c5202bc67f00ad1f663ec92dd1be11f662de85b91bd1015e02b87d10f9e4ab43ec48ff870e093a3ecc05711fe19f43ec4acf8fa21f3c6658cc30eba332244bd1e7042d1f6615b843104d20e1c326865b0afe1f543e786d5159e137c28287d91d563aa47528de11d3a1b9c2de869923c51f66336843125fe193432a85d518f6225c5a787d8912f19b421892ff0fa6225c7278dd3142216f4686868b178d2d3e3e98b4f0ade37c41f085bf0e3e2f2c667868d17a11f663ec8df898f73b240938dfc97a7464c4454b0f870e175a475c8890851225e2238897124e229447583e1161e1dac3b78666961f0f8458786670dce127c75c4b0f8fa21a643ad8b0f17a5314e34c85bf093d310e25b842891ff19f46d98dc11b8e15bc47f8da498431df4494d1a31251307e423887911f61a5a60ec71f174523fe3e98bdd11fe307428f831b05e207ec1f0872117453076218866d08c6119c6d78bd91a712f3e75281271bc12f2e3ea87d3199a345c3478bce9583) (q (ReplayFast.packedGroup 6 0x12329bcc69d19cd4dde5c681f2a6eb2d444738696a44f489c24d53739cfe39d43718904a6e309ac129536f85d6082a74ed1a106de3a729b6c4b10d6d4dae40b8168a52f067c0064eab8ce6105c4644e9da34a095a455ce9d08c63a2a3b5c3650f111d864558eaa80a71d843b5805288bb1f543e8865f0caa1044203845c9c2f1044206840707fe49b42318e169b071044206840707fe360c2319296a6d3118c983536780f2133c2555365883623229b1c02704454d860d5813ca6bf07c48d08667234a25841298e5d11b210929aec26f19994836339920c971f118c5c7535ba5c6110a5c7cb8f08854d5e33a866e9a9308cc1168d488437015c10d51d583d608a48ea8e51029e015c01a8223053a4d5c27e8eb4a6b3004420c800ca6af137c3ea87d109621adc13587cf1a4a39d434e825310a6476c24f85ab0f0e3b349aac5b91d7d4d4e1aa875287d7078446e88db0fae205c08583eb02d14d4600380030242047c171806ca69f06fc1d78142a69b17f41d481bea69700d411343db87b6075a9a4c59d0b2a11529a3c7430d254d164e88a6900722d629a1c0f701de4d0616c8124a67f1d0439642218662088299ec01304154cee22f845aa66f3e740399004a66b3dcc0398fd8a6630324085532f8c56075a995c4df088d4c9e3c282f4a64b01ec0d35323875a0b5420a53218cfe11626c6cd8d1b1210526f8cdf11bda105298fc7430d2d4c762a887048e031d0c380531b84d6466a184c30906ed36be8d086672426373c6d753119236210a985c16d02854c1636c8694a60309ac12a52ff89d2126a97ec56f08894be620b866ea5e30c4417852ed83560262975c45f0ace116a935d26b11594ba633484588183003c09040bd8182000c05e526189f24982972c00f00d94b861aa8750a5bf117c11493069b5f13a46d747db8fb620d26d7cdaf08851186230856d08894b7603992f2a5af12c469c52cf8f261bfa8dfc2a1237e48fa965c5670889370622f8dc0a59304448f452c5803610da960d1ef24ad4ab687c82a1203d4aa694f8f62a3e74684333921312c247ca953c53f08514a9608880b6a543117c22c529d8372068294ac12720914a3e3fd80989b430e2c6d05289824e412a942c4b124854a066e78444a4ff1eb43975277824e3c0a3fec7fd112549ae3ef8252a4d3005423c9290a4cf0d34442526188ea116292bc22b03e546fe1b291bea49f20bc1fa487789be23b21b8c371038a20bc43b431f8542085a18ec31f063a2212921c01f086d48f69238444a477049c82c523982da48b6008806ca44708c48fd521fa3420a848d28252a3ff118c22242ef86360bdc1b282eea3e710a429f849ca3e30a8412951e59ba61ed28e9c4670889473e1359198a39b11bc78251cb824e41d28ddc239040546ce3a18702a35f13a48e5849a870b072c31c437786ee0bca1bdc37b070936ce33d8db2870b0e1420a51ad8b4e050a18bc3170415468e3dd86cea33f03ec04b519185ee1c628c7c46508893a1e1898db89b83370422c4e639c12221272ac23303e5393e22f84249c8f481c0f94e41853a38ae36c86d29c4f470c24d4e2386624b3270dc0750036105c0064301882e0c02703c01b124537f63a18b51122e1cb26fcc31b12413786093905a9ba7238c4a14dc98cf610ea6e3c31b2599370e09390449b83137c24d4db987160bca6d9c021041536be24d8dab88be12c421b4da5a40a10a26d0c0750366069a491c4191245311623c802900d124ce12a890f86ca243a493d1a1234a095463d892586ca2462491c0332575246617b82f2921f0bcc485c2f703ed241e274844691fb06cc00b814491ef1b6c67288dc91eb0f1493b4829875a20a2472c1dd250910e620b843880a3014402948d983e23112163c7cd058d21f6008887c8b83145c2e04347802a0d1a168c1df05a11f162f287c4904f1f2441340e78f96039a469c35724cd06be0ee81ae835b07740d647b38f8e1eca3dac7c70f691ec63e387b0821b0784086410983c204220b3c1df02cd1e663e487988f371f243cd46db8f9a1b6a45cc8e511a521e647288b8905f239441747fd90f21ff23f9c8790fe51fee46c87fa8fe323643f848b7920e22da458c90711612186483886090b7241c42d48d192462342465c923119521b6491886c825324cc09448af926622ba478c8fd121d1fe648c87f891cf249c47b47ef924e1fba470c9251215237e49288f48ccf23c4333464591ce191246ec8e10c89236e46f864491072374322488191b619121fac88307e9204644083f482532044094414f8faa015c0a74d9b882e47ca0e2c1db0389071e0ed81c68217078408547118fa21c4243fc1e910fd218e0f488628697006c1a54823882e208a405c4171015364620b92f89acf07949544d6583c64a9a6adc52b252934f600c9242824b07a4092411f83d2047a08ec1e90239048e0f48122886f105c21b412183d204820dfc1e5037d12ae20d84aa8877105c21d4d398d3a127221ac4170869116e20c845a88af106422b445988321162254c41b095112b620d84ac8eab1f4c3aa47538fa61d4a3a8c7d30ea11d3e3e9874e8e9b1f4c3a641d783c6075a3e1c7cf0f851eae3e887aa998b01dc662448983d2122269ac3b3250134be04292549a4f07c47314d258d024642691c0252661212649188489a371e4c3c7488587ea) (ReplayFast.packedGroup 6 0x12c44d38e7f04b71a7412d49a784d6086c14e88211a4a38bc72b896b845a07cc464d231042521b60a784df10da014c76786e90fb2086c14e874310e239fc4108d251c5e395c11686970426224691288fa90e3086c14e87d50fa21a745c98ce70fbe4db2436c0530ec63b223f2c6710cdd1f6602880530ec63af23d8c31b0ed70bdc178476380a21f443e786550c9a1d863c484af8f0e0e2c2e9442d80a2197c32a864d272e3afc26e85d3033f0e346624053833e10b4029444da482086a216c69b0ce612bc10d829d0faa1f4498d86b284b749ac24d4053833e014c32d865f09061064125821b2566096c006869b00a20a7402b87d50f9e1d2403a86cf09be10b433884af0fb21134429825706de4c046f4444d80ae476c24f8eb51d164e54759442d8faa1f444d386b284bf086c02b87d50f9e10441ff82bf0a121b3a12dc05125724dea0cfc0530436197c32d819f03e2097c662842d04b611345e38673085e4aaa226c44d029d10b602887d50fa2197c32a86b70d6610b426e425f83e21064028821b0faa1f4432f865b0caa097c12c86b70d6610b424684dd064700a498742399a3a1d7c652419f9cf61b9c02b87d50f9e1b3c26f80511cd21a648d09213093e16e47384053864608e4371805104361f543e987d10f9e067c0298e8b1d7239a43a18cd519ae1d7c3ad8c930cce09644b093990d6d014e0cf832304721b8c34c80531cba3a54410874316a2239c34b8d2523b238f2029c19f064608e402984190eae014410d87d30f9e19543268761256639ec3a4874319ae2f743a585d68ec31a6411c86e30eae01443e987d10f9e195432687610e86335466b875f17ba2c3c64947618faa1f443338961084a12c425b86b7051636520cfc2390dc6014c10d805704961a6c959845909be4c040cf474980a21f543e8865f0caa1374986845c833f014c10d92b3064608e420c875700a21f4c3e887cf0caa193475c874319aa335c3af8bdd1926175c0cf874b24321172191c0530ce61064464423980a601449818eb51d961a64373823906462e4c8d088e91076484c8e087490ec23a443398a0325551d863ea87d1084a12c48ea93650d6d1d2602893551d690c8e71288211ce9014e755805284731a6c3338b9323b61f7c191405380a207c411c80530dce1d247348e5d1cea1a6433887d30fa24e1438947498d36014410d829d11d2199c5c991c123b61f7c1918e8b1d6a4dc43ea87d10d6e1f94258854b08410c8e34d821b053a1f543e8825304ae09ac55f8a030d6d014e0f8805104360a7475c8e7b0d320c8c980876300a648a2191c0570faa1f3c191423983e2014402b87d50f9e1b8c11c8eb91cf61a64980832389be1b3a11cc0510eae1f4c3e786550c9a1d0c66b8bdd0bae1f4c4b581f100a2086c02b865f0c9a053c9ab850d1bea1172028c7d30fa21f3c32f865b241a1dac44881f1090621c402887571a4e1d8434d8e7b0e8633543ad8cd680a308e4438821b112207c46c1820d0cb6197c90684830ed61bb43ea87d30f9e195432685650afe014465d8cc1197e32f430887430e921a2c3d88b9b128208644368c7f078a0c8a028c64d10e2196c448857f241a1dac6bf8239043607c46c1865f09061f4c2a88ec500a21d0c66387270662320a11cc871043622440f88d831afe1dac376920d0faa1f4c3e7865b0caa193405a85650afe385c7528ea90aa21d0c6818d0b19f61a343938bc1190e08e48c64e1788c635fa438c21b112207c44388d828ec3236434d87609b07015c3ea87cf08220ffc15f85050d9d349e3b586e3241a224410d829d0faa1f4469386750d621acc258826b26bd349e3b586e31afe4834448821b053a1f543e88d270d6e12c42678e5111d247042128d831c2e09bc9af4e5191b24b42693c76b0dc61d5c906889103e21bb410d8411080e0a6c9b384df1ca2349c46c93729ca309ac707c29d2335377623189049aff483444881f10ed6086c14e87d50fa210442038e5d1d1e35fc35b826b053601e42568ddd1ca23a5c371919a9beb03a43a54ddd83e2397434d8e970b9e37d26bfce8f241a383c44881f11cba1dac10d829d0962133c6bf826f1d4e377474b4ea783e23974371869b26bd3a3e20d805726ad1ca63a187289ca348346eece8f241a1f443e787870b9e049c6ee4df59bba049c7474c8d991a1092448c0570faa1f3c27e86ce8ed7053c27e814f09be48343b58df51d2207c47538e7508c61a6c10d829d120a1b9c3038ecb112239429cdcdcf08854d9613581f28c0f015c3e987cf0dce181c765476b8ed637d633893648ed73b349068e9104360a7402b87d50fa21f3c6fa8e750d9e137c27e8ea708c6110c44a8899238246949cd86b704d61dac128539ba41a3a449ccc4b1084937d675f9397094237d29cbc21b0faa1f443e786b704b21e2275fc7d10f9e1e1a6facd2f0b9e37d40938ebe97931b845e4538f88324e3a9cac8c512c215449c992eb084d4e4e37285510a914e46014845aa71f00a43ce538d851601dc132538ba7163b329acc02f00fa4d629c5c6e51d91391e7238254a6db094c135936ca713072c076537b8cbe196c9bd845ca70f016c09253858a964e0e4448426a7034bac34b53018cce476c5c987df0faa1f44673849f09622afc98086b68e571cac48d88eea6ff02041c68268a6fb15f4951537b8026))) (q (ReplayFast.packedGroup 6 0x189c1ed414f80320a0c0a78e911d4e082a759c08104cd3aae14e82649d53001c000826704ca081c1058e97074a3aa2753c3a51d4d3aa61e78ea785ae1052752c7ef1116109a74bc20b06ae081a11ec013047a082274ac46f08493a461418019029e0d5c1054e8f8c4e075a745c0fb008939fe2fc86629cf715f40b04e75810a12aa738c013237539a639c873f0b321d5272ec7f31125395e23284249ca31a1c9a54e3d9a2a1a5a717c6810dad38962cb88649c2f17cc26e4e0f879a37d61a88dd89bd309a41328dd985ba0e9c20a476383c6079c3b14dc983c607941c381a09b2b00740f281e724c5360e1c485d499af1a0c66b4d7f88be01ba6afd2c11079353e0f281e7027d35260f481e303ce2abc4c880c714811c4601083b10d461c446e44d438d661ad41d88d278bfe1eaa692c4630d2a110c68acdcf11f1344601292ba9a1719f43dc87368e770cd4993873a9a1300048d587ef2326111402382150ace059418d81609a0b464c8d584450e46085232ac125023e0b6432a4d038b321d4a680c35f0ea906be2f792db249a4a0c3cd81af06de09da166c2cd0db52b7e26384aa934326840468091139d268656f808f134133fe1738124912308c434b8891042933ee2cb85a502c133a60dd8ce7802e04f266bc03326f933563138d64999b169c3aa4cc789b24b1265fc07704ca0f3c1334cbd817e02e416f812280a30144991437b80a20dea432c05110c920a60288828966f014459b48d380a2234a65dc0512525198e0288662882b014420a4c9384fe0992643c69b234d320e41d81f498ff12c463cc4df095521be417886e8fa71f4c5a54c33987230ec3ae8c3297bb08a46664bcb8fb607da5cac42912c22442494c9290ef52e2e98984269713137c2214b1f80f2106c97b4b1d89fe495258dc3cb0f692bf630c83cb11092b8657e8b3f02f632523e7c7cf15c12c3e5638b1f03062c6a584c0c7018a096a4d3c10f00d125de2dc91d691e708c410948aba40215242b392a310db137c8f1483186de095a410c417161d207e03d8d148fab1b9c33347d3994e05ec58447d1810206a23e7c17d16391e5e11691fa8ec70cc40ad475980ee02ea3a4c00f1a211be68ed88388ddf47bc0fa46898dde1be432fc83103e9196e25b8ce68cab01f4132464d91be23a2303c961084d12be03a81b3017d11764618548889b01e4216c0170cd64bd2208c1b302891036115851e880f1d7459a43ff810a099a1f2c08504d10f8603c84c909550e5e03f843084bf13a4913421b8962489a0f8c03508b5053e141897681cb207c1cb81c4816b005421b40578066116202ac8e111d1014e2b1929080a31f543e8821b00a2014c22f8057016a1d8c75e80550d66096443683e101ca2e243af8b8a80ab015c02887631d7a014c3e987d10f9e196c32a86730ce23a2c75a8eb30aca15440a780550d1234243ae8d0a80ab1f543e880550eba34120a7c05700a219cc74586711d6a3acc2a886550cb615943b1864d0ba2014c3ea87d31a021a2467f40b580a2015c3e887cf016a3af43c4805700a202d475e87d10f9e195432684ae816b02d402880570dce23cc75c40b580a2015c734869b04360a743ea87d12342469405a93710d6d02d602880571cd21a6c8d091a50faa1f4432f8655016a07c41b78de9029e137433986b2829f014402b80530436136403a88ab1d161064959846f029d07c60288057089a39a20a7d30f1abd02d6135805100ae39a4707821a80af0f943cb81f11cfe1a6405a814f04364acc12f84df0832014402b866f26ae19cc338845d0c0e4684909849f0b7e1d2c6ec41f1816a014c10d83e525661e5c20c80510fa21f3c32a864d1d561d240f8800f0f0e4aec2e943e5816a106402b920f085a2084208840d016a106402980510cbe195420383ff09ba01dc1f2926d08de0c8c6a143e5885a12c41f2442d80a62084208840d1a4a0904072845f07c2086c3ea87d30fa21adc9cb8259134e2e243af868d0d122e521f2c3e50eb2053c26f8ce70d3231fc5ee8bcb085a3a5a5eec3e5085a3b325e5d1c1085247bc029882108221034692824101ca02d40a785090832117c32f8bdd0dfa04840918bcb03ea01dc014806d0f1a31e263fcd25029e137c10d829d107a228c24c85ab1d7e236472b4bdd80a62084208840d1a4a090407280b508be47bc8e084290dfa07d46a48c79005201ac098806e8eb3014c4108411081a349412080e508be1d641f0487184d6495a3cbc14f09be21c405a824b04be1a7410d814f09be106414e80570fa21f3c33786710c0e1e5c9c546078dc6181a5e3c01f25a91d663ac8ce927152b9691288d9845a084a3cbc7870f1216ac1b2922883e339742378d4e81cb117c3e987d115ca1a343448bda816b014c0f880e50cea19cc05a8749001e053c029845f00a2086c32f864d0822103428680df0f2e03a4120806a81cb03940a7879780a2197c32687970a1903960f8805304360a743ea87d10822101c1ff82bf029e4aac07486b309be0394258826b04b6236420b84d905362c3e010800c957f1b8433343e580a21f543e8865f0caa19c41f286b114070a2c26e486d904210442068d250481014e47980528ec3137c453405380a21f443e786550c9a1d8402947d98aa24e0a029c7d900a6086c14e87d50fa2053c26f886d1d9a19c41f286b104d6) (q (ReplayFast.packedGroup 6 0x1ebe6f986e3053a321a3bac0fb1a751a26125864f081e0ff43e1868927860afa344c4050cae162c3d583fd0d9a1dd40f181e5034a0aec6e886c91bf61a6c32e840b080a195c207858b1be637c433793570eaa19cc6e682411bb61594116855117861a245e0477583d2078c57c41ad8e3a078c0f281a51bf6101432b858b0f5606b41b5875f169618640e3882f12861eda0d6c1e303ca06946f98b2f15ee329c1e586190bde1e540d64071881e0ff403845ad85a61b6a1d0c67113e2078c0f281a51bf607fc3ba89630c161d7438f85ad141a19bc32e840b0cfa1d4c1d045ad83c607940d28dfb0816101420783fd0b5a37c21d0c1e303ca069433e8df713e234b40ec81e707422a6c54c874511ed0e860f181e5034a37444f8824b17c60e8238fc40b080a103c1fe841b27c10e860f181e5034a37ec696865d0816076420783fd0cfe19f46fb87530f5e2c0c15f80c30e3e2cc465581c705a614841d086da8e3f197432781d90b261c7c47b857f19452c0e61a8b03186d2f8e4f881e303ca06946fd840b080a103c1fe829d27be0a8436a86d11b32142433e8c971bbe37dc6f28cf91be12c0e2c988f6941b3744125840b080a103c1fe8b03141a0a846cc8c9727c12c0e0f481e3081e0ff435f82bf0d8a19bc57cc00b001203ba506cc390d4a1a8c5068be292c734b432e840b03c607640f281e7166a2be454e89630c1a178c337867d0ea632c42c988f7195a1af435f8c9f27be30ea47bc2d30a4223da3bac1e303ca06946fd89f10ce21a6c2058405081e0ff43b987751be216e46f2841b0cde0ff4202840b081e37c432e864f03d2079433f867d1bbe15fc6fb856f27722c0c6ed834b098e35b40468ce097bf3734120822d17bd2bc62c99266941f01e426784ac941b09ac0f481e5017a35b4047808b15e127c64f882f293eb0e6c07249f185ee101432b81e303ca06946fd81e913e227cc3d589f50d36102c20783fd062237c46e686eb18f527c60f181e5034a37ec0f484050cae27c4507875f141a162c3d549f584d6078c0f281a51bf6102c0f48405081e0ff44fa8dcd04de35b405e84cf27c128562dc8df093eb101432b81e303ca06946fd81e913e6473c3d549f393e61da43ae89f493e727cc3b98a1499c7078c0f48638992f07a40f1829d0a0a03ca0d6c1c7035a20b264acc9519c61dcc6754c95992e1d743af8c94a6d308b49b44b4d89d20a8412d4407880e1da43af8b4c880f101c59753e19be216e46f253df853a07a40f184df01e64f7a0d6d24d03594f7e0648d989637186458d53dd8fba059a9e9c58d02cd34063ee859127a51c3632e81e306920d1458b8b270e1a34029eac65d0816078c4a2893b0f661c743a886ed0e0e4f52398c65d08161cc43a953db83c607941dc83bf16564f5c0c453d98cba102c3a953d78cba102c3998752a7ab1e645a553d3807605a29e8c1851599234646d88d10ae54f3e40e816696932c1c0bd8b48a79b05ec2f78b4aa797078c0f281e7148605ec51453c98fae20429e3c1e303ca1dcc3af87d2a78b00c411253c386660bd29e0c37505e54efe1b982f2a77b09bc0f94ecda7563b329ddc66d00464aba9dcc46324793516119822d1a894ede2fb81bea5cb04849728122a76b0d6c3868754a7670b7c09253b1898e12b29d7c2b704d14eb695e8e2526414eae22d852525452f2e3328bcaa75321fc29485350da94e9e1da82d505354e963cf878ea74711bc1198e550d2a4e864738832a73f11e49c8539d870e2b3a9ccc54b02894e5e1c383fea72b18b43e1538b8aa246ca9bec2b3054e10529bdc2f3069e0bd2994c6490c96123422b4ea98cea3aa26fac3cd041637d4994537388ee4a429b8c4250926110a9b6c381065e0bd28dbc00f236d4d9673a86cb07c94d7e56f861d09594d5601780eea5871ee4961534b8636057a993c1e903ce003c6988068a40b15449029392a647056c0af80330afd4c6e01580eea627119c6b1530d8cba07a433081e700ce01bc00a8482a60707a40f1802f09fe03ba698c0290cba07a433081e7090634c403748c98456232492b530188ca4b161159306a3bb39842328d4c9af734e434e91dc81cb03940d64d318816103c12480270481084600b8210983b0bac0ad4211842200043b14211803e35ec000840b03d2078c202840f07fa079c6b98c1d00de34c400e8d6f0456270c58a92c526024b6c108530183ca079c422883d12c247bc21381f50a964bd617b8140a58b000400181e903c64b1296dc31b02b54b1614e80c501da35aa60ec40b081e007460e52c188de118c6ac52bb86ae0d3c11252b988de1d0c213920d0d2d03d600c8297041503ce079800701e94ace033806d0a6621fa955c2f1074a0bd2949c34f0cea0822415c00900160b8c16b80f0821705a4415810aa4db165c2bf526b8a36179446d5263882e106432586490905490625984b511b548a61a882d70432091a4ecc4c913b148662ce859508b50a4e14a828f08290a361468293082948169028426a41b258447c51d980fe13fc25551d58d0a19ba8ddc5050955466e2cc874ca31b1fb40224ecf8cf60822766c48d08b53b2e1ef862d03ad3b2629481249d8b1d0c5b9414f8506053a75fc2850cea1ad20a7c26504ce32fc0a74ebd8c3e1e143e14eb987aa0f341f24eb587a61f0a712c61b1c493a9e25b84249d23) (ReplayFast.packedGroup 6 0xd1459583a1164e4f5c0c4821f0d124f349e38827125e24f42158611168a1cd49ec442b8f661c749ec421f880a195c38487910f5506be0f481e301e61c7c0bd89bb072a4f2c32e81d903ca19844088887251a0fd4672893b249a1f746808b39035e1cbc10f88850bda17a45708169168600dc215848c843f03cc38f817b03c607a44dd83950c5e1b6c388821f0d121e6c20386c10d8625b45a0421f83d2078c079871f02f626ec0f286a5043e2c3a397c1d90e3e0e5494681af102233943eb81e903c603cc0bd89bb03ca0424045808d161e2b8435385ad0e2106be0f481e301e61c7c0bd89bb072a079428d852115c21c4435186a70d122c3c04581ae8e3f03cc0f18179165d1c460f181e5160a05ec5a343a181e60e84652468981e6078c0f287d28743078c0f28b4886d7078c0f3800102b90abe03c84ac847309bc63d41058d5219ba079c0f3020a06b63dc8790820b078c0f281a5020a03cc9d28df30816101420783fd03ce37dc3c787910f261eb417a831b05e60bdc6f88701121a245c39785670ade05740198dde820b078c0f281a501e64e946f9840b080a103c1fe86e51be103ce0f181e5034a07a433086571bf603cc6eb8cc51ada04146e882390836105c38f895712961374046896e820b078c0f281a51bf606b46fb86e701e6375c082829d07ca098c1348de504d60a1400386991b9a1a045ee8222820b078c0f281a501e6375c157864f07fa06b43e18cc51ada37ec20581e90cc2103c0f382b10d0238bc1f2826304d21b442868de5050a000c00386a50d4e088c6198c95049212dc0828dda8473078c0f281a5047236640f181e5034a03cc6eb836780fa4eba11cc64f07fa06b43e181e303ca06940798dd7198a35b46fd8661018608e46f2836b0d120e8433f8ddf0a1a13a41b346899bca030c1068cc51ada193c20581e90cc2103c14e826304d20a14003867f1b9a09049868ddf0a1a08b469d84e901f6271a1d0cde50b5e16d40618d2d0cba193c20581e903b219840f3867f0ea6377c28684e907421dcc6178c9d152e27b435f859311ee326a1d0c1e903b2079c6268a0b156233dc35f859311ee33d21b5c1e303ca06946fd82391bca1a640d68df70dce193c1fe87c301e6375c1b58751018608346628d6d081607a420781e7053a098c13482850006001c36882410d4a4acc3ba89f286d7078c0f281a51bf608e46f28699035a37dc373864f07fa1f0c1b5829d10da1b5a1b5c1e303ca06946fd82391bca1a640798dd7198a35b40d6864f07fa1f0c1b58dcd050a19d413380030416081c1148213108a476c24f849d09be12c425b86cf0d721c446ed436b83c607940d28dfb0472379434c81ad1bee1b9c3cb423983c607940d281ad1bee37ec373864f07fa1f0c0798dd71a5e02141f283ff095a137c14e82850d5e13f46e68ddf04720dac90d87670ee234821b5c7770ede48aa0d6c1e303ca06940798dd71bf606b414e82b10cfa37441b5871f0d120e846f246898cfa1c7c3f28df30dc61a643a8436b83c607940d280f31bae06b41588dd10cfa0a746fd86891bca1a641b584190fca37cc3718751a6ae1e5c6e6436b83c607940d280f31bae19f43448de5035a0adc6cc864f0cc2377c28684e912e21f941b5468988360e8604283ff095a1ab4337436783d207945048cf319322bfc3af808b011a33c460986af19b508e60f481e716a247ec8d582290456110c6bf8d3a835b078c0f281a51bf603cc6eb8269001619f43f283e51bca102c202840f07fa28541b540f38b16078c0f281a5035a03cc1b38dfb0cba193c20584050cae0ff43d58df3074237dc3e187510e8608e468f436783d2078c005800912b6257c4a580ed06cd0e86079836b8cfa078c0f281a51be6197420584050cae103c1fe93c326ae19bc6e88df11b9a0904339822d1bb615942a88bbe81e7101432b836b0f5603ca1b5c1e303ca06946fd871f0c9e0ff41d087c3038f19f43f240f383c607940d28dfb035a193c0f483fd038e27c43e180f313b61da44f141c7835a078c0f281a51bf6193c1fe81c70f8603cc6f9867d0e3e4d5c6e686e30d364f0c3cb8dd081e7078c0f281a501e63664150868881e7078c0f281a5081607a4202840f07fa03cc28293e086cf03146cc41c78eba078c0f281a51be634b432e840b0f5e1d5416281e303b2079c3ca836b06ce1da45618b531a52183406287b7038d1e5616281e303b2079c59a8a9d196632c430680c5078e071c3ca87b7869a493a3aec1e303ca06946f9865d08161eb43b9860b0eba30cc59983c9018a071c41789430f6e1c743a889628f5f30cc3b48c548d134f0c6e841ad880a195c344858b0f561ebc0f181e5034a37ec4b987730ebe197420581ad0eaa34720d6c4050cae1a242c587ab0f5e078c0f281a51bf627c44b9877303ce1d7c55e836706d634b40ec834d035a34641698521249616b20d6c1e3080a195c344858b0f561ebc0f281a51bf627c44b987730ebe2d2c6f986c519e2031c3a181ad1bed25ce0f181e5034a37cc32e840b12e637dc3a889790ed21d0c68f497983c607940d28df70e8634a24b9c1e303ca06944b993c312f2102c2078dd10cfa4d5c5ef497383c607940d2840b081e1da44b982f50666374433e9357048237341168bd48f5f078c0f281a51bf6162c3d74a0d8a0a49524b1c743195d))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec91291fb008e01040fa81f3042a0b041e0846b02120be417d93c893db2a74344822f06d227b45824a998b3e1d324f6c9ed0ace2a6458b8b2f20662c9434e901500ee10b2597c567085a19a4003845b08be109c44588e7165708b498f4b258cd2199c4b0842700664cea58bc5670cd619a4801900500664ac422d84df08be109c44692130e9605ac7ec8ffd0b762c4634e849e9533402481a8a990d321a74821893b202d27b65888b17207227b42164b17885a01d403b8b252062404c34e8b16964b2c5c4f9869d024e3f6a58bc8ef123624045e44b118cd640ec019874b161f049c7f34b05a002409c815902d045a1d0c95c8ef1157a01dc807869d11de2e4c5a888eb11e220ec47384b10dfe07cc9a3879304d61b6435b4a9d8d122a7458f8ae1a05615448144a9d8d1208bc1b48a9d0ace2b8433484fd25612b86814866b024e3f7c17881b30e96005c59d4a9d953a01e45828ae1205236f42f54ae180f22c3c570902a961f01e455e8b0f1de208ac95c4b0f8cd213f4019925508b216ac22f9204960b40b481d8ae189fa495425585ab096236942a44a9d80f2368c2f590008d1308bc1b4868911662b8454e8b0492e31a7480a938d053a08b42318970960b152c818805d02ca05b477a84650456011c3f787ed11162d4444a9370960724ec8094a9d95c22a7481c4af1845a118c480851e953b2b8403c903b0a962a745788aff8fe623ea57ec07909ee13142554af98fda22542224a9d953a005c232822b028605940234ae18a961544208c017024e10447f248b3a00e1544802471f82a20bc2344c8b315c21a241168463084e222c473871e95ef109c97192fc95e308b4231931e8d131a2481a4ae1a6ce137c6454ac388ca4b9a55ec66b14252a7633584311de92a6e1c482f293e308ac92b821312c709ac75548f788623be2459d009200e118c3a184271116245c178831b0e5a15bc802422f86d23fe47fb822f08423fc47fb8743163e3fcc7fa88b30d3a2a6a459c8ef0cce246c4b089f10ace240439645eb89fa12ac92a8033275908be11784218aa23fd2117cff90e863fac117819f9fea049c4b188f7033e3f5a117c463091e22cc44a91c111be238421086970d221bfc11785190db617ac92484bc95373fb409389a71fad2a661168a97972648945884a159066464c46c4a0b802e248a3f5d027201e1a741168b9311d620ec25881f304d612bc3f54a0980ea10b222ac0770fae19a421484270962117c22d8455000200a427c81230eb127ce0938fe093e319a438684271dd2117c9c849ed80ea278e0938fe4934f0e1c17949798afa25ce019845a92e347ec10988451b9e25849b8496f83ea1bec34b496d97a6109a344c22d12021a224afcffd12be400a4b1cff31fda257e34e890892b7118c9dc866712c2255e29d842692971a6434e901892770e246624935853a2362497d00320161a64484c463270523de2a88ff31ff616e434c88ef0cce230c4b091db2726109c21f849e91eb08b42318b8a91674d9c26f91f4899b1334331486d9c4a4952417c59b08a9209e26f93668fd7049c7ef47d784fa0aa413247d383be2bc23e8c7c715f91f263e388f487c70f8c13142cb83c223da079c2cb01e51ede0f0926a8cf319e46fa47b38dca4c72380c6e10e011ebe37091b288570b4c215479b86a24a4a3cbc4c726bd1e560078d108cab4ecc32a42c5801e269a122c7090589014e33b801f00a5090e122840904851dde1428ea8895f005c2574775870e1f423b9c69d09350d1e01483468ee317bc413436d80620db23b3c59f27691d7e03f930281eb19d407a43df87be4e520f8c68703e11d760408dc88ea30d8466647358a6a33fa398c673198d1cbe1e98ebc8e3f118c388cd050d2d1c3623784268d13118c10a88452326373c4b08b510886124c21046378a520482318c085095918be20c86870cdd176e95d82f08bb30dcc9be45ad8bca12f2215c52102121fac2d643e384ca01f41ca43a18bb6191c2ec4395800e05b46918cd502b50db63428337044d0da619a82f0858b0ec41ad87ab0ca21d5213bc5f50f55087e16a82be84330b5c1ea8219057d06be33484c1086e149425540f3811e09da05ec0f3017a062c05e80f3030206ba0d8c1690ab649ec40a41af81e602f40f181e5030e2b220c4c63302d102f60f280bd15ee03cc0f193d0817b03cc0f1871f279605ec0d880bd035e0f8c1b693db0742164c0c48689279a209c49a881702d203cc38f817b03c607a44dd93cb036202f40d783bb164a0ee410f8b2a831303cc38f93cb02f606c405e81af27b60e842c981e303ca0efc0c483bb164a0ee4595836903d226ec1ca81d90d861c4429082c5161e1abc59f808d0bda10ac48487e31166238c08484bd09d61b345a0442b83d2078c4dd84078a4216b2162c521011609dc42e87e3021a087e01b803924522c5a05ec1e903c603cc38f817b137607943e687c90e222d2c35186a5167e02f40468d2a836307a40f180f30e3e05ec4dd82c505a62c9438886c303d2078c079871f02f626ec169871103ca0b2c58786a7167e1a949e68689072a101c41389390b6e06c20d7c1e301e61c7c0bd8395279607640f284050cae06bc31886370b0e16342c98b4516860e84398870d0312221c9ea8757278e1c1c3d541af83c603cc38f817b279607940d7833f069a) (q (ReplayFast.packedGroup 6 0x411a206c4650819067e044819e8f9318443e44b3188062cc2165c7cd05954e2e370938a8e531b8439442cf8d360b3a140c01d050108be340822e90631a6c41847d780ee1f5a162c0230589311600a8c449b4b020c6d24cb3810632ca933c08124cd25e634189788ec700c43b1406b801e043c011806a905f020c04290568fc7106c01781028b4b169441741098fc604229e8c1b30341355e20d8d56a3a310648e853cd855210529e5c4fd26414f1e23782331d154f0e72a808f00894ed600e80111e254ebe1169376a75b19c48545199850a46629cac4fd25794d7e0d58165027d053e03b814ea6b7435434e90b690db01fc27f802f10d94cfe3cf86b8a6771ac435d8786a63b118c98ad2df18ff373c4b08c7ea61b1e4c13586b8a61309ac4b54c3385ee30ca983d30902d14c0e231822d0a3d4b8e231860725bf20e44228962a5474a8c8b5869d22654a8e34d869922554a4e9128962a4d71e7c358526785120de4133524f91f21a5a924c533091948ae34e910aa4370b8c12051f58516133c35a4633897618ca8e7c79f0e3546ce1148214a323434c34c90dea06b40d489a8699228140d634d869d22f940b625b826f1af532be17b8caf0e31409e2dd91109beb37d437586e9228d405e84e86e91c5d404657092511fc309ac14e896a9f0f211410a4ef986de48fa436c45910da4a8a779c7930ef53bc60df8140862f1d048c8428185020c5a436c75f09fe21b48ec4eed8506082a45cc8b910d13af62df849c9d5703e40204ea9a2fa1b9c8bd4e57a5760142728d33f0e3138be84a86e7212d389686e86e721bd37d689f86e72281374e2be8d129b9319a42be873c89a7045c20a445589a611526e0c6711f9536ee4b091db1b8210926d2c5cf09592cfe3dc8b3f0f0e141c27c87a10cc5258e11689629aff1c3c3c444fb821e02e2262c4fb0b92170c26244fba4aa13ec2564d2d87aa0afa58dcdd3163534ae1aa8754995313a465489069a5319cc86048b58ce619d485f4881910222d42784d219162237268fc7cd0f961a4a68ec6750ce2435268dc85f0549346633a8671216d344615b938c9a03232c2ac4b89971247aa67fc6750ce63e1a67bc6750ce6412267ac6710cea436a3fec7fd013133ce338867322b12c2e26f8b0a99e308b49de4ceb8b2e01b2663ccc711d133861d9826699b70b8c31b4cd580ce218c0364ccda4a641f2663d1c1136932ce2e792549933119464c4c79896231e42214cb188c6227c4498c7f888631fc4da4caf8e821a5a656cd1b0e09258e0f9896311b132ae0878066994b043c05b4ca385ee07d264cd35b1cad25be119896e992f11942214bd588de2d261199306968f01a496f806693e7119c77748b38aa218fa455c46518f9136e11682331e49108616c84148647137c63e42b19fee1b947fa422f8562089a0cfc22f033e1084191445589b6198a210c421006a19a45a4444d88be159c0f84421806a19ac9794323845e067c17b844d08aa10844598c97045a07d441991ef0fde239c474869d064601dc5ea901286470c8c64c846f19451156117819f089a0bdc4558ca508aa01d403b89f312be2d1c34e8ca7824e404a4f9c9f32061115617b8323045a2e2c98a81f5107247bc4b088c511d2329c34e849508de3bd477685490516159c22a4ca788de3bca652d00720062cbc47486990d3a402c49d8ffc9157067c22686691fd63fd47f98ca51dd200a4191807500ee3f5c7f685bb0d3a22aa652c23108de1c3444587ef11ce328e0228c9f88561a5264ec1b3027d131603c84c50cc613d42554c9b866a058264ccef50aa23bda191c66b0645325e8198551206132561be82f507aa09a2645c373075a099a54ed2550956186c2f985d489f713ec262419f845e2a740cf4c8786b61d5262ac6b7091202ea61dc46f18753136444870c9297252c81b869b202130ee1198b8a987307940f480b6986f1fc441c4c35895618742ea4a9d802e19a40188a9d16934aec018866906620bd41128227072a2d22619c22903e92b861c482668fa3076c3e84a15a3de47da4b8c26b07fd1fae03b8430833f08bc17b819f08422b843f584df26ce25c42a89005206208b423181f5106620e48f791ab12c24dc44744971a00e40cc4b8895f845a197a3f5c95f0aa21fac802495fa00e1fae116846319a607d20cfc22f05ee30cc0cf8ff1200240a43f5892f845a4e340fa829d1429067e619819f05ee23d44af893b125d067e0cf8ff698674d9c26f8c3300f20bdc3358c8b200208b45c5846f08623bc2619d36709be322c7f84c2f866a4b325f1c4b126292f7e1ea805097bb11945c541bd802e136c0de80be97ab154480a44cd879a1052262c4c509992f0e1e683cf1ca12d4e3c183ab0f552d2616b8248968f3f8434e8fda968b16fc8eb4b418f721e1a59fc6690d9e1a7c3c34b3b83ce079409e4b39866e089259ac2d902452cce65d813c96630edc65d878885330a641488414845f4ccc1174b2fa3de470447081f5084e1a3c3814b258b761272111c2b104452c5e294850c960b13f492a93ad09552a76335931893db049c7eb442188423fda344c465084d11ae2b285a1027910b65059000882317c42fc84ac845f08bc54e89ed0d1222cc570854b085a104481c442d8a9615446dd8dbf206210b403b805d202605940b6869d1dea199c5c9822b0fe2) (ReplayFast.packedGroup 6 0x7844be813914620b7c0ec83b3082a0f640ca894f00be4b549d44139864a004c0f081db03be05b44be894f00be030412582cd009a4a6c51b83e902710b361358325002603043cd81e103b6077c0b6897d129e017c0ec8203075e0654519824d059a28da192c05f036a0c921f4c04d07da0862192c05f02da076c0ef8325002207844be894f07e232ec94d8351009e0fa451c43f18182017c0b681db03be092c19283e7146200440f0897d129e076451b824d146606541a883e91472013c43183ed814e4b1a1f4c1db03be28bc0f0897d08be1a340368a450046134a1f3c3b305350c960f081db03be05b44be80c105be0b645188a33049a28dc008805f03b6077c0b6894f059b009494d419587aa108206bc52f09b9029e0ca800c80bf05b402f80a703b6077c4a78cd880bf029c06081df03b207840ed807300be05b44be811301ae28cc1268a3707521334347405f814e01cc06081df03c2076c02f897d13560ecc166405f814e01fc03980030182092c0ef81d903b6044c06c8325076634d414d8d67037e1e6c33a8603197610541ec878b00be28f451d8a43149228dc3b4867880bf017c0968208864b076c0ef816d1461029e0b680a6859b092c31e83ed07d207840ed93b7037e04b409789bb0c0626bc4db89bd0dfa0c944d883cd071e1d5c16643258dfa18f41f683e90ed20b369698798814f077c0f081db12fa029c1d980ad10fe194c0df40a783c2076c0ef897d0182092c32183f107da0f9c31a81d9006e28c40538a37049a28cc10c83d505b20afc517820d064a10541d78a3503da08d44248e711b962504481836f0f6a0b3452586c31489029e0ed81df146207844be894f0182092c1e682eb146a1a3c053809b022e00344dc804d057e28bc1018a3312ff07b46ce82a11bfd21fe056887e8273093451940c1827205b4060808100ee01f44bf898b03b6077c0f0897d09a6001c001898d26a2194c29781bf07660edc35b498d83b6077c0f0897d09a6018c43192b3080606fc30086030d6d262e4bf8139018201f403b8081010a001c001816d03be07841eb8ecb03ae191c32586210c564d3c0df934d08060edc09089990f1601a44c9898d130e1da46ad8ebb0922262a4bfc139018201f403b808102da077c0ee81e103b6285c4bd83d71d96075c269864b0c56048449bc2d90da919e62488eba81cf019c1a88518818305b40ef81e10cf20f5c09c80c1198a09a4133828905aa076420a8351147e03749e640c1827219e40b681df03ba07640f080c105120a2c13f84cd0eb2039c4bd4759831e1a3e9a680110285039e0ee81df0cf20f5c09c80c104fe0764144841506a205b41aa894d2406016c0ee81df145a28643478a20818304e433c83d702da077c0ee81d904ca291c07380dd0eb225340609267082a0d541a88a2d14321a3c510805b009e0032060c3d703ae009432580c100191d6606e83d7031e32ec0eb8351004a192c972801124c60032073c16d027218f41f883e903be07740ec81e112f626040c783a9197613341aa8351130a265c4bf81ed04ea216c49b80e70d1626644ca86030d4600443ac81be948f077c0f082d9147f251c218467983be05b40ed894f086114d694d934c89a714d49f5413982da04e426980251cd6077c0ed81271baa0c4c09e82f3031e253c94d4311862219e228cc3b3082a0b74a0444d3806e134a09cc0370272134e00180050a3104e67398e6b0272152c2a88e5902da050c09f8417069e0ebc26983351ced134e0b681df03c2076c38e874f0e86291c4cb815708622adc04d8d670a6e2aea09cc3311c62009473581df03ba07640ed8335064e0cb473b8d2509a605b4187830b1c061054171806d08be4b840ab8a3f0272285a970c2f703be07749708e5f0ade289c09c8ab2a5c30d1c72c822d171534960b683351cee009473581df03ba07840ed806912f625f44c7859d02ae17f42b28991188a15bc72f44d3866a0cb41938e73004a39ac0ec816d028604f426985fd281a10540df811b05c636e403687ab0b3a4b8433181cf1a4950360da8ce9824e3752269cce909a5502616f80669ae301e42184d2583be076c6b88a3490cf053400645198862352a1a0c22d08c62e3c692844318fa146444a889f23de237c91281f50d2e0854109839906821bec17f940910cd502e2a08b50a813339416344cd869e13325efc6df1a852b861a78ae117be49429d2c79f274a1e2430f85f10ba5322e03b8c8b277d501e1949405860a0bc2a01c7f112c2011c21381652803152c0a153cd804a00440b692b2a78b0cdc9e2526f827a050c2fe81be9c1f0bc417982091c1e082a919c22b24653b3e15a93cc8b7b16f482a904f0b7241322ded26f0b7e16f4869402180423b3a813d027222e417c2df910aa04f409c2de85b920b9409e8139064a7ff021413253fd866a1cfa9fdc67d0da54fde9fb83a099c3020467081a0a7f30c9c1ac815aa7ef17542f98e74a7eb06849f9c3d705e94fb61c893eca7e3180c0df53ef8c064e340df53ed868621ea110c031044109861c3808104c14fae17381208cf319e417953e98b461d328d1c67f0a0e468a06dc0b90a52036c65e53e78d6a1ac41da85fb0f554f962f885950c36198a9f1d1ad0e314f8625b849ca7b706cc0d14e7fa52210dc2ca8e7ea7b3118c9b853d7853a332a9eac083010a))) (q (ReplayFast.packedGroup 6 0xa5e20e865d03c6079432b81e70aca30740a040e9883a078c0f284050cc2195c1fe802d09ba1ab435780e90942128c36340e9880a103c016829b01d2007414b40e9881e1014016829b003a03a20fcc03f131d03a6074868f0cae198420e802d09ba106c35386af0d5a1974205800d00fe4844038848d0eaa1a040fc9321258107e6205840f048e17bc18c40e9806200b432b8661083a137420286ad0d5e1a3c00381e303ca0ff407481f90eb21284363c0bd03460e3c90886c70f0d1d6620e865d0cc2123401585ef87fa087c12d8da3046234da12dc1e903c6096a0fcc68f0eb103a6207802d0d5a102c34782470cae198420e84dd0d5e1a9c0fc865d0eaa12341fe87690816103c123841d0cba198424681e903c607940f3875f25822e8452a8b1515a62e945d189c30632164c2f780e91732185c1654769843e0c643acc03325810f1e341866e863307a40f181e503ce2e8452a8b1515a62e945d189c316ce1f3416985ef074614841e387d30c1a185c3f084a1173107e6000840f080a0a6c0fc8319041107e600081f916751a3e01686570cc2107426e840f080a0a6c3568025002619740f481e30cc2079c03484832422113e227815c8207106c08142bb8542084a14bc319167500b66ca802c84b72c8412d89dd019626ca12dc1e903c62332016c0a5016600b425884cf0d1d00b620e826b0962193c3308657091e137414b828b0d4e02cc052878b0ed21d647028e13005a367c28684e904b60a7434086d2805b07a40f1802d05751d663b4808903d2078c98c80090eb21e6415dc2bb01d91e66330841d0cba1214247864f03d2078c28692c112b225244b48965018e10aa3c5c6570cc2107424784dd0d4e1ab4145829704d612c432783fd0f16087c3cc850d0f37106492d4799883a197433086d30cfe120c993879b0f321a74431825506ca02f42d58d39114647043ce486390a625843ced2c108491e6e7008e051b3e2d34709478b8cae198420e848f09ba02940f481e3263612c43308657083a123c26e8297051602cc052826b09be1424671829d04b638143c587998816101420783fd1a9a38d48ee92c48f1709ac361468f84d63864361868e8eb307a40f38b468d1f386434787590ed3106493247599aba3a6c2328b488d8707a40f38025168d1a3e6ae8e191c8a11bc962468d82e2157c09f46798aba15843314643806639ea081c023020518d61e9838e8c5b167c8d645198f5e43c2269c46325cd0fc625b91c687d30f449f943b18b42057a112c22505ae089a195c599190d0c962cd8162859b120c245801510150866171812483b316542fd866281cf0f5c0b040dd87621eaa060c02b02c102be3c087c2813f00940ad409b813645c42df9082813716ec2dc908880c7106c977405f887e13ca026c16d0099016633a8206809b013404d81dd03be076c50b8157144e01641eb81e112f62534012800d00be286c16f809d024218dc431864b0a5e289422b8a2103ae288c21f808303363a642488a2880bf00940ef81dd009a25340ed8a170182026c02c800d03c225ec057853300c6134c09082d9143a093450f8d650c5a017a031c1dd03be0784026897b015e018c012894d03b6285c060809b00b200341eb824b022e1e5404f807903ae288c310862b145228942488db501ba287419882be81bb0a7415082211c8502be01281df03ba01344a681db142e030404d8157144e016400681e112f6092c510806d05c6086450e824d143e359432586210c5604845148a2508ae027c03c843f1446124474c405983ba077c0f0897b001e016402d84d3143228843468a2a813707740ef804d03c225ec0ed8a17129a0354218404d809a0f5c04d80dd075e07641a7841501ce044c0dc818d032a0b7c06082eb015e077c01282cc8373075c32381be81cf0044057804d075e077c0f080c105d60f5c0ec834f082a039c16b802500cd039e192832a81bb02bc02680c103be0784073802503720ea41f480dd128e0cac070879c81bb0fa40dc83a901b90fa60dc83a90806039c01280af013601341eb80c10496077c0f083f104320cac09080590c960fa4210c18d03ad0fc6057809b0841037601280e7015e013406081df01ba0354166c01107d106e602683f1004a039c057809b07ae03040ef81d90eb20fb420a818d002206e416682d9099b0b5c03343f1804a02bc04d804d081210041a883f10843004466a43f183960fb6008926e87d306e4166c2cd00190cae4c18981049a261a073c0af013601341eb80c1049607641d980e700220c960128518827319a435840e788120a6c009879a815f052402640ad883619ac20b86b30d72180429684dc813701340a48025001e077c0f0809b021e01cc4a3800c813701341eb81d901ce02b404d8117015e04e420a83b7157a1ae209cc0c10496013407381170272026c0568025001e0f5c0ef81b9001a0b3419582be859b25441268952837325540064139864e32ea073c025001e01341eb80c10496077c0ec81e101ce019c4c083510432260c1268987031e32ec76581d705ca017e31586d4809b030412581df03b207840ed805f02da25f409c800f037202b4087811714620b340138d2d1466093451b84cd009a076c0ef8a35146228bc101897e859b077c0b681db0272017c03a800f129e003209cc1df03b605b419280130f36) (q (ReplayFast.packedGroup 6 0x103c1fe82bf03ce260c205803f048e27021e1c763014a079c32e864f03c6031c18d9323013e057c2be815b06d20bdc20783fd057e001c12d88cd0786200e4ac844687870c6c0f3865d0c9e078c99180a5081e0ff43b182bf02be15f404f815b000e096c38e880308ce0f0a401c89f244a35dc30bc2a111e50f0e44c8803112a1fb40f481e501f6010c0228349041e0334068899f0c2e0f0c0bc81c510de0c82466cda31b5235ac69b8db1119a111444a91ef1b2a367c13788a7845607ba063c40f07fa1d8c15f80a503c6079c06383350f3a190c04f8007114e368c69b8db111ae256626f841b0cfa19bc25586a10da5235e223889f244a08546ca8958914f1974330848b081e0ff415f88a70ec219cc2f748a783d2078c4f48c2d018a2ca212dc65d03d20794330834b197a00b424284a11b5a1d8412d40c7881e0ff43b182bf014a106c32e864f03d2078c0f2866103ce4c8c0638079069602e40069203005a128401981591cb638e46d68d53090a3524150825b00762782063c40f080a031c6ca829a818f079c32e864f03c64c8c20783fd0ec60afc052841b03d207940638da31ae6229c25084a7001a480c0ac8d4701f626944eb80911409229e20d876303d2078c12484a5001a480c0ac8d47114e03ec46b8a06818f079c32e864f03c64c8c20783fd0ec60afc052841b018e018c00684a5094e26046de81271b31260612489759b12049c6b6424983d2078c0f2824912ea25fc5f3808b15cd25fe06280c91679031e20783fd0ec60afc05281e903c60794019802502b2031c6d48d771a9a229c07d88d7134a275c503809109422812063c1e9018e36c46b58d37114e26044eb824d04de27bc4bf8d9e9303079c4c08a6f007600e428f498183ca0934137808b1b3e2bd44bfc67526dd229e0f481e515da27840458bec818f07a40f181e505422bb459189e117da031c04588a71b0125a60938df6814b1d8c2d5865d0c9e078c0f28657081e0ff40f380710ba6174405292bf259a36e4431800700f601d418d833502ba0afc2bf856712d2353c2a58981131639e46e28d9312fe22948c9831e92ff1a742d5897e9317152c2d5865d03d2195c0f3898b1cda1ba42a488bf2326365418982151c0a15941158c451a99262e2d5898b1b1235ac3748549242a0c7a4c5c5ab131e1ba44c58548931f1a746de86f904de26366ca8e1e93171a749004981881e0ff415f8e4b1ca6368c7198d730dd21a742a488c1242625fe69c849f09be09224b4ceaf1cce3adc7228db70dd20c7c42288c50a92152c6a7444f805607a40f18639089e03ba4b2c7df237d25661158d9e8d5f1abc91f402d83d2079461c802d017125560f481e31386031c58a495389d231f210ec1e903ce08724a8c1e903ca268457d89f7011630024a7c4c71045253610980fb256d25266de8d631c9610f432e864f081607a40f181e50cc2103c989848b048e08c44e18b1501f6031c6c48b99069614324a3c55117b925061158dcc920708ac10948cd88ce34da43fc02502b9218e001864f03c6079432b80bd0342174a3cec1e303ce1e72124c1e903c60924431887f012226ac06589cc90ff07a40f181e5133e032c4cd486383c6079404780c7011a2b1a124c863011a0922431c1e903ca274c04889a28fc31a7465447618ec24b0474147d38d3a094a3cec33502b51e66233878b8e8622423b4c4b11af51d8696084671aa51be68f886afa32a0c7a227c29d0ec10a5e0f181e72356464c22382170ace4d2a124c1e303ca2ba40628aca843b009403440b383d2078c284935480e3365403840a58c9e195c2e9838b0ba101c60f481e303ca101420781e70536029403884170ce6006c39880b9000e19bc059844f0cba198424540b383d2079400d80b9082e19cc33780070816078c20781e700ce090410e809e80e30a5c052840f080a0a6c044826b0cba102c0f481e50cc2079c05986af0172001c00580730cde01c4034806709061a1c120407180e21974327840b03d219842078249091a19fc960850d04b6367c69b93a3046610ac4e146af881e101400b829a816702942078405053607a40f280b30ce2000c32e81e50cae079c2b2813e8d1f0a844b5468b9ba218be0938e4a8633049c70f4297814a103c202829b04d6382c7448e5b0d3a0a5c0018075063202f41b28255109a47bc34543198c9e195c2e9429783d20794059c017017102962078405053609ac25880e90d5a02cc05284d91c160a5c6a987631c7208ac3cd8e5b1d120c641b280bd05e616ac17b8d390df207ba18cce831cb63a2440684df09d21b246d642978cba07a433081e7052e009c317848300d10a5e698840b03d2103c0f3824100cd03a6074829706321a3c0088d568d1f009414bc0e906320a5c25086ad0d5e1a3a3acc31b26051b260f481e326351a3e042841b0eba193c9fb838924a219bc36487888d1707dc17b8b3a863303a420e86610cae280a14bc0e9051603a405e8259050a1ab435786a7052e00ac18c4453846608c47004319852e34bc26f841d096219742058661081e17bc9088453090a4b04124875306321a3c363868b171e36c2345c1e903c61a2c4ff46c7971e3562345c1e901f61a2c4fe468f971e36022f7c41b24b10a5e20d829724b217ba14bc0bd06260a5a2f7c65d08161d4c20e81e50cae079c0a087150ac9) (ReplayFast.packedGroup 6 0xa8e042843084b7087421e8763005a1d7432e864f03c6079c2bf932302ba0c6c01281271ba234ec6fb856f052e147a10ec02d0eba078c0f38335013e0874124cd3b024e358a10ec21d049222548f7836904b60bdc6ca8e1f053f08ac0fa425b805a0874124889523de1fb43ce802b0002001c1b482f70eba049c6cc825b1ada03ec02282979b2a250212dc02d0eba07a40f28d3d1872373413588a684931d8c016875d0d1508760f1833503ce4b2c0af40cb800204fa062c0850167106c21840a5a442085a038c419006605aa016c02d017a078c0f380710006001c0e2815a811b049c6de40718ec602340528071005a02f41b281e701660cd43ce8643000200ac61c8d6b1b0235cc6c280c51aed02ce3b1808d014a01c401680bd06ca197432781e303ce032c0598c391b0235cc6c28d77018a35ac01581fb8afe0572059c0cb014a078c0168763011a02f41b281e700020dac0ad85670636005c05940cb83c6079401681a3011a1064019800d002e25d2059cd811ae636146bb80c5089e35aa046c65d0c9e078c0f3808d005605743ce80cb016615fa065c02d017a02340f181e70056032c0ad40e58d3a465a065c003038902360528d9500e200b405e83650816078c0f2840f07fa07ec065808d1a6e367c6d4876304de1a7415f823f1b460954115884d16c22c4c5688b5523de18340c385e3053e27d40f7408d819636540528071005a102c0f481e303ca101420783fd0ec60afc11f808d1c6a3534702822b01f627244ce89a9138226fc2f1839f02fa183415180e4811b103c6ca840b01961d8c11f83fd057e07ec0528071005a02f41b281e9011a38046a082a101f608c44e0408d8d3a07a40f181e504de095442691ef043a351c15089cd16322b740468b08843b09bc72a40cb8196365420581e9081e079c012801500ce1d8c12041fb9b2a02947338db71c321d8c137868f1c89032e0448d95014a01c401680bd06ca07a43308657081e0ff426e8763057e032c0fd824909be0a5c10e8e671c8a357412d8e18843b12dc10e429783d2396c71c8d531c16096e150825a843b103c205823f03d208747008d411c0a0a8407d89de843b102c0f48405081e0ff410e8e351a9a08ac07d89c4843b09bc40641fb881e102c11f86570cc2022426e80711a6e367c6d18da91b6e36b4137822b096e2d62065c40f07fa1d8c15f86570cc2029404484dd1b2a01c401680bd06ca07a40f181e50196367c6d48db71b5a09bc81684b70d8627445f387cf101a000c0d193de8197079c0f180a5004a057420783fd0ec60afc32b866101121374038864f0492143422480c780220872062c69d09d20a8491f8297109d02966ca865d018e00cc3308025014a001c01683fd03c607940d184ad24aa122c2058763081e091c26f84b1057e4ec43b080cb08a6078c0f28b1515a62e7c062817d1b31032e3638d52818b07a40f18b67162a03144e140c7805a02f40f181e702b60bac06380031675031e01681e303ce05743ce865d0c9e495427e857e814b07a40f180c6805b07a40f180a5005a031e015807f0a0a03ba016c76303c6079c063856702be057419a8033005a392c729856f1c7d00b60f381e3018e159c0ae80250066001c0af831b06d61d8c052802d03ce078c2b3815d000e057c1b581e5019606840e2c2eb1675032e0f381e30ace0574019815f066a25a42b781271bbd00b620783fd057e07a40f28e6d1b7a358c150831f1082469406581fb038a0d2c0168e8c83f7358c750865d081607a42028661081e0ff4128826b18723634245931301f62772065c1e303ca173c0d08ec706ca07ea063c0c70022032a094cae3011a2752065c0c7002e1d8c05280c700021e7432e864f06d615fc06581e303ce056c18d8003081e0ff415f81e5078604a469b8d6305420c7c0938d3b0b9e06846b4836510050f0e32783fd1cda049c6eb85cf0f8619fc27e86d68253078c0638003081e0ff43b182bf014a07a40f2840502520d940d081c5024e36646ca82a1053637346b6825b81f609bc4e641c5881607a40f181e5080a103c1fe8dbd1b1a37c415080fb133e05ec4d6412983c6079c000815b0f3a102c0f481e5080a103c1fe825b1b7a363415080fb133e26b44ed872f13ca05e40948619079620b40e2425b8636000c2d581e303ca21bc1e1812705d60c4c6ca801f034235b46ed8dcd1be6096c9c9486f8cca1ba43578dc4878716ac2058405081e0ff40938d95078635bc6b58d6d04560a842e791fb0d36365a401c69b23610f0e0f281e71b2a05042a58549117e464c12d831f1b3d096e45e91ef04de495a065c40f07fa0afc0f481e3080a368c7198d731a8e03ec6ca829b1c0209bc4e689ab019613f44e940c7881e0ff43b182bf014a16ac32e864f03c6079c063831b02be4c8c0ad809f0afa0da400382f705ea096c1b283c31c9638cc6b988031136230c6a78d950a9638042a4826f1795200e71f840f07fa0afc003880287871d8c05281e70cba193c0f180c706364c8c04f815f0afa056c1b482f7081e0ff415f800704b6233417a83650786358c6a68d591006078c0f28899234a48fc34d81271ad24afc69d43c38ec602940f3865d0c9e078c063831b2646027c0af857d02b60da417b840f07fa0afc003825b119a07a433083c31cc2360415080fb10de122c4ee486f83d2)))) (q (q (ReplayFast.packedGroup 6 0x5843a8873c93df15d423e8972938711bc11993168b27118c4e142cb908a20f46e787f112c2237c2218445008a011c21284270d2e1a5430785930bca0b2a4f5cb51198e46ac63c49e984661fb48f793c28c0f2e7444888450df6181a4f2c4df196527864da8425138711bc7a240db8002036a2c2c7ef2356119c4e18442869b08cc23381f5106646ac3f788e7088a011c02286950d2e16141a689df82ce101c4edcce51031275e34e823893ab015438149d388c6330c4da49d1a69e04fa4e6c66708ce4a024e4c2131387032402240db8366036a4e0d25f203d26fe02e8ef0937b0bac6bf49bb85e64dec02849b981024b3436189a6936f0eac30181bf00224a6a091c7b90da1013e299804f0245017e288805e9307077c2f481008893165c224898293674fbc1c783cd05e126c6014861308f24ba24d7c3dd0f8526b635893a70d69269621d8cc9086921be27e92550952001c43784cb09861a8495e93212346165c219446b875610521f9c417000a11ac0a243ef8836187c2e843eb8cca46ba188c31125e1042e1f583ef07e6042a4d1c589083e49f249bc2e7126d0b4640b82d0933f00ac96e499d8c42075a0d2c1a1034a020c2e849998a5610ca058c52f01610ece00780730e920ecc05c405f8c1e017a057c3d3015d265e9ee8868932b07b49384993a51a4a0c13c498f874a0f3c20a498d896e2e3a4bbc6eb12ed1f6e37587da93170bdca00498795be19cc9d88451129d260e292848a93031ba492392fc8efb085c8ca87d2843314a410c42578efa095c3d6829d0dad25d60e5815a897f22c425f49718af210ca4b4cf1308c63c424acc6270afd2556313809e92a32ef42f28bac929313e4219442b854210aa4a0c9eb03ed039e07381d69217170c25648d7868a05a2278c50f092213c2469c3fb053523360e581a0914f340446d48998d821e1a43fc2311a7d0f560408c91134e0e1c665830504ce0f5402843ed8c3a4ca204ec007000605b49e6809d00cd0286001816d027a02841d983ec90df002c92d48658056072c0ae48638b7240b2427c38707ca01449cb484184de07da1bcc37919c120b60b6815c9053405c3758e2e901b10041ab926e900716542bf47db8b72478a3e7c12722591e7609390b48eef1b944838895113646ac8e088c316a210a424a93928ec72bf42e184328ec30bd41788bc3074a10523afc231257100b60168e0e862300b4188475d805a395a0cac02d03291b260168ece8d8f00b473f4679805a19e20ecc02d03b11b0e0168ae08d1700b49f245eb805a17aa22ac02d08a9053e016814e8cc700b459f44c5805a1312330c02d16090a6601682988bb300b42ec428d805a0a32149c02d0525197601687768caf00b49be464f805a37a2317c02d1bb10146016805086f700b41bd45d3805a2192229c02d105111460168b36889f00b44694433805a198a20ac02d0829103e2a891c6881700b4263880b000600045824405a59a0e2c18d927f0f210ff603f8a0c816302c49d943cb80f607449a143c38ade46ba1b5c399110d0d2e33984c715be000c21b4319802a040a14bc00700d1096e2dc849c849309bc129423f8b5605f210ec671267d07ee41d8ca283df01fc8dd41e98022040a0f3c26f0fb64ef20f2c26f1215078e274939a838b004409f417d896e34e20bdd20923e103a61b28bca818f05e40494059850a016205ec6830fc902361c482f4805b00b405e875d0492023422f80c6817b1d8c016875d017a03a46e840bd805a1d74074829701d20234016875d017a119c6ef40bd805a1d746f6808d08be078c0f3803312f205740ad8df70ace0c6c3748215108a20f446291ef02f616ac05e83891bf616e49e58de482f700b43ae8ded03ca079c2a4854b1b2a05046a78dcd05ee0bac0f7897110c503a6046802d0eba193c0f481e303ca195c0f380e9007a00fc4bd897d02fa05ec4c98d83130d03a62078763081600dc0748d95047d03a604681e303ca079c074803b143205e451740e983d2078c0f2825a811b00b40468077002e0a2c61c408d881e1d8c20581c5006e365411f80e903d2078c0f2808d03f608746c08e3f1c2603ec115825b933a05e44d4421d83f6102c202840f07fa08740938d8c843b02340e280fb03c6079c019815b063607ec6ca8763063218bc108c22b256e08520fdc1c5011a36540748763005a1d740f181e71ba2377c6b68dcd006603ec115815b008a0c6c3f88f86811b03a4016875d011a377c0fd8d98811b197432781e303ce0234015879d02ba15fc0fdc02d00fa00ac20c821100190716074865d0c9e078c0f381c51ab200943ce81fa838b0714001938f043a00b2108c00303c6079c019815d083200b40f486610cae1b2431c844908a208443af886304b22544337843309b907160f381e30066056c016875d0c9e195c6ab85d3038a02f210ec75d049103a60f3821d0cba193c0f180e906364c8a074c76301d2096c72540e984b6078c0f383cb0ace05740158dbd03ce078c1e5856702ba00ac1a5803704b61d8c4a4834b04b60f2c2b383c3113e110c27481e703c60574003815f06d600dc21e865d0cc2121426f80370ec600b4205840f1b2a2cec11f82eb12aa099c1158e191c1603a425543c3a44a0f0c10a43cb8696096c28f83c3845626321a5c25b043a10f432e864f03c6079c2bf887f1ac5) (q (ReplayFast.packedGroup 6 0x2e645d38b6716ee295430a850f0f8e0f244cdc2c1068a266a562c7c7079218444424a4196ca0f141e08b749453145c4d1c5e51345285e1cc81ed1cc527ee2f2858911ba22c43e249b1a142118c851499b873222120fcc99b03f227ea4cdc03d00722a8a4c8cbc5041e32224bec00702c125ee85a90b70aa242ba4a4c69f0cdd1ffe3ff85e10bca2efa3ffcbaf0bbe2eaa393c6110f8e0f143938e9325311fde3f287aa8fb700c419882268c6f19c48e74557845a280a299c59f0ece4d4c17844c18dd623a2113c2f1044e0bd21b6c55125cd089e11282272576263a1a3c30b06ed0cde0d98ce680ab1b8402a87ae8443007c33d830f15a60bc210cc6690e3106c62c681b083e3149429980ee83bb15dc2bd8432834b36e41c582f719590556334873d0e160bc2024c0491cd504ae0b682c481c3159c691409f82da027a067c30f005901260958e59082e033c0268025002a480c09380491baa348c0b6855702b5033e0958e59003e0552024c0e10092397c0958e59082e049c6ea92d51b4e033c26f84e91cca020c92a85cb0956130433c415581c2012472f812b1cb2105c0ef81db02aa049c6ea92d51b4e033c2748e6500c6054c0ac814d1481066e06d84aa82ab012472f80e10256396420b81df03c2076c0938dd525aa4b346d38e7d169a39940318083019e137c92a85cb0b8a0f8425584c10866047c0b8897d02aa2642067c1e103b6033c92e8446825f1a643ed40e18092397c2b78e77025e1a140188b3904520db414e83370ace04ac72c841703be07840ed801f1a46058c0068d4b01c2369c06687ff0fda0102097c0491cbe15bc73b81df03c238c40978e030336352c11580410fde20cc0a5419b8ace0134691418d8056366a0a5c1f502630bdc1b4412f8092397c2b78b291ced04762838948814f00a49cf8a2508b1012601980a7023a058418d804d1a9604bc22f8049066238c2024c1df03c208c45ce92b5009104be0ef81e103e238c41188b9d108a1fc4020411d814e04ac72c811d009a027c6748015082e00cc0068c45068e0b8c23c81cb1c364d4431b852f13610476053812b1cb2049c6ea812f003e15e4019841703be07740f0800d0aae063433c811d12f504be00f8033082e077c0f081db12fa248c957811f023b11d429786732485029e6748033014e05249668e7d039e072c0a5812b1cb2105c0ee801f02e205bc031800d1cca35940c6819b0b72093c5778b011cee1d4c3918b06814f00cc08e8e03061e029a08ec0330256396470d841703ba07840ed801f02da029c9578d4b025a266c08e82331589029e6dc8e7d0256396470d841703b6007c0b68063255e39942dc8131025e06d40db80a703261eac5a58b43164e1bf47394131803e386c20b81dd03c2076c0a2899b159a158408f92970c960692095c1dd03c2076c0938dd515f2397c20c80330e9635d45148d4b142e05bc3fb8003003a04c40958e0316c22d544cd80df04320884562822b1c612d560938dd515f2397c5148b5496c3335c5b0814905e12d860ee81e103b606840d1899b06fe0dd4397893708291fde20c8063255e39943fb8da6942f00cc0ef81dd03c2076c5aa815d142e25f42ba8579036e10cc299852926412d566a5803308321d2c6ba80330396369c3fb8e65010617aa3fbc1df03ba07840ed84b7012a1fdc3f788010086033c5a4c45f09be4c82514caf91cbe00cc0938dd503be0774026816d00224e3c0ad92cd00c606340cd8e7d1cca16e45144af983be07845aa8d4b08ca2d24021853b15f12d560938dd5009a00940b6801102b64b3403181cb1cfa39946d38b4d8d3213a43ed4b4983be07842328ea50085037e29480de968f0c4c1b44b458bfa159259fc31305e12cf696186d705b634b259dc313166f0bcc178836506361aba594c30f06d12c8e18780f49643133c35c4b1d879a0f5c0d04b1988c64bf258ac07325491db64768b0b0ed92c4e58491870dce4612584c6eb0dd2462a582cb0522c21bac8ac4b058dc61b948ae4afd8cb249e2075c62115f617541d0807f01d617cc2554afb8c420f6a57ac07f16390dee03981cb15ea10541bd929c95eb01cc15681110c71213e182884e95db0b241cc83f495d30ea40cb93f095cf0cfc0b345e98bd2022c1cf88e4898b01e42624ae38c3a148c2194ae19e02119c8344add800e326a569c3cd041608241a8862e95a30fdc20182be824719f40914ac789d2110a55ec41b1ae12aee1c483ff85e60ffc17a4ab7a71a47d43629366944b188c51241938cee1c6c20b801f02860bcc178814507564fc40c9886694df0c4c338879f0abe1c6a06fc0df1669292e16b82bf07f2091a524c6e10e864dd2523c26f0fa529160268d6087ff0d3c1f283ff1d720142521c699168928fe196837d05d928ee00e82810412082c16e8414947319ac51c411d85c6047251cc26704ca082c74b82d7131d155e0c6855692e319fc02b92b108ee25c251bce970d92099251ac46719a63952519c4671caa03ec61b80449463131c0f74a2d896e389a515c2331905289e051934e944b007c21b92910a4619e2165c4630595288e0198973105a05740b8848c94430c6c8d94a1f88c6473250cc02524712836012801102da281e03680670a66120a502c46f046607d49d0869694072e340fa49ff8d3245124fec4e9171d0e361c6836693eb) (ReplayFast.packedGroup 6 0xd240ef8a990b4e0d840848813102a206440b881d127a22bc93d88a102820edc08583c905a20e4c0908c6518ae144424486150bbe1ed46348757024b065c4d941218f8e145c2f287c50912236c0448c590c162ba4637410b98d631c420f85e50b82156c21f86ed233631da084c03f0b220ce202fc5a71532024401f85910692077c02f8109185630a46128c2702031f1c28b8100821300fc2c8834903be2a640f6896900de31246288c4b0a2e18540b487c7073207b440a87dd102e4a0c57688db04f20efc2f085ed011230c46278ae915d501be1b0806f073207b40c48815250607e413c405f8b22077c02f4091807e16440ef82c90586017e5f58be717d22f845f781890a2e179440e8488809b0d8402682c905862982026ca990b4e0d840268a7f14e62a0453d8a6114fa16241a187c70a2e107c2f28615142e04244fd83c5077e024453a8a77143a0d5465d404d9532169c1b0804d0242351408581ed14d2017c536410b9512042c54241218c7a11bc4b4410b8a2e107c31e810900be07b45458a870f8e18544fd8089011e04944c2405f8bca145c2c48a6314e229ac1a187c70792185451482fb1109013654c85a706c201bc0268a6314d229b45388a6b0686145c2c4841f0bca1f1c1e48615021227ec442808907360e440908a1b14ca008c4db404d9532169c1b0804d15122a2c5428a87083e1f1c28b861500be27ec084ce09045a38da02fc1f900dd01361b08343073207b44d8820f0216042455a8a93155a1f1c1e48355009a221c9468d0311764a0c02f8ab28217083c0f6839906860d845558aa7151e1f1c1e48355009a13bc9468d0310f24a0c554805f80be0a8413a41098b120d8428b841f0bca382485e8e0d02122a545588355087e340c55c410987921f4456288850c2a2abc5488157147900e61af86690cfa169c36f86a5040a2b3454c86a3086a1a0433f86bf0d761af40d883610f261d0401c803702120d0c139810b14f2299c5518aa515422a7c1cc81ed0bca185428782351bfe01341b5423587921f1c1b082d1110a21242c0823526a60dae1078a8c84e70b241618be48217077c1b085a7153200dc0848343021632d46008cb7187a06241cc881705a1042e0ef83610b4e2a6401b810906860dac0c48817021630fc65c8c0307320b42085c189103a17942c681df0a1e042c2448c468217062440c884b0b1a077c1a1810b0912301c0f68273046a1bb4107874f06aa3212244c7c70c2a19121b5c06f180a18ec0fcc0890242008c916410b83be20740858189198230141e4836a8313163446b410b8c82235a084cc611506318c62f8c5d0b1a077c1a487c70a1e040630a85e5031100e60808c611506308c6318bf118be31742c681df06920b0c1e487c70a1e18542f292991106191444288dd11c622bc4078393116e250c3da86e70072279c39a84890112030c25e84f1092624a201cc2c300724cc2080c6d90212040408582c903f1042e60289cf180e2f946018c010b1a00e4064850f0c2a179408541f9873207b431e81f91e323c4c34888f91b9e4bf478b41f983be0d0c0fc80390c22163450089dd13f227dc2aa87c70792143c30a88848c7b3c4411890a082031cd40448101059218ea080c1df068630146038c03180216343e3850f0c2a1794080463b86860e640f6827910ba216c3ee863b27a6330231dc1df0f8e20441e48c41187a30fc2c685e50a1e18544714109868629e45338aa515422a7c16183c9073207b43e3810913121cd42448089018609e442b928310be4a3443f82a48213143c161834303c20324047810915d918461a18039140227744e787c707920e644ca44ef86862aac5348a7b07922bb2239c0e702b90ce61a4816885a31f1c1e4880884e70d241cc81ed260d06c633e836115320d7c5668a5512a2169c33486d90d7a1a8c35286bb0d7e19fc3408435040a06c432886490b320ce41398bab178a296c5b68b7d176a2d745de85170f8e0f2430882c1068a10fc1cc8887158a251445d87ff0f6a13bc3ab848f0ba109ce1b08a99067225442d3874104e62de45b48a5716b22ecc5d6834505820e643e383c905a220221ebc3d7082909ce28b85e50c7609cc5e68b5f16de2dfc5db87c7079218544cd42738bca145c2398273087e2d6c5dd8b6b16f60e641608345158909ce20f90bd229a43d4742869311f620ec912827288e7183c3088bba84e7179420f851713f623740f988a103ea0e641398473063a2e7231dc5e5083e145c5288a59149a297c5278a5d0c2a0b041cc87c7079210fc46d8885217a232c17c855a8673077c52c8a5b14ae297420f843f1d0106c61b08a9912a2169c3a9874d26a60ce437687a508662b4c28b81b10f92076c0ef863d145e294c52d8a5f0c4e107c3938a5c83631f1c31d8bc514be107c0d884671d091f2628b860512a2268c3028a41178a2db45be8b5d07320b043e4888492a316242c88a5a8f9317943ff8b870c361f244a84ad38c0a29045d58b7916d2295c5d48b59170a2ecc2c481df0a220b041cc87c90f8e22145d6861b0ffd2b3633e8a990b461a8c33f82cc86bf19f42d3866905ca1a94340835e94ab29543518b9694ab19f41b08a5515322e6c2c681df0b4e179435e86a50d761afc5664a998e0e2a622d3c35b0e121d3a1b0c5a706c21d4a1afc35f048e4cf41204acd96ae))) (q (ReplayFast.packedGroup 6 0x1bec3e689778ce63eca3e6c9490aae0bdc4bb856f0f9925de683855705ee231c421891b17921f3633983691f6d1bee683883d11be47bc4228961244a08b43388463260607d421386950d2e1f3437d8d8f1f96108429c8b9292930c6c4a48f990ce219cc7cf8f9713063e544bb8fa30dc61a6c48485511f3925de966897693070f544bbcf73024e3e724a4c31b045a25243388977130625a4419876b03e9260e7df82f505e20e941c4837d05ee3f0c0fa86e3106647bc47491930d323eec0428213053a324c182841492ef0c6c178822d05ee07d441991ef12d23efc7d389771f864b347bc81271f7925de371869b11d125a68c98213053a239c8d5866908c6110c34a84df1c55252618d89488cbf0bc417b822d07aa4b347d28fb90d36197a4a4c22d129219cc17882f703ea20cc8c9821312a23ddc1ea807b255125460938fb2929319cc7d782f105ee19ac1a684311db125163398ed88b5b19a44a144219126227c2318443088a26d49b884270c1e143c2d685e50b063482036c16d004a024403682e301aa09041fc8357084204f24a1c143027a48645a246438c861d446e4493d868228d2499c45f12f124a600883132615238e50c809111b70c9c90d48d7845a233e2318125084d231e33886731f69064e18981929177000c1c58db90b9e04d40d348af870e0d9a450c30b2781221e373869b0fa122162748cf890ff224c46393930dca4a9c24a8b928a6b001c001866b061e050c1798535027921e61a3885f811a0e2419683270f4a1b2413f826290bb1a7442dc26f1265215e41c884513e1031e13780fb24ae0a84419883910021fec06380cc909708ac15d4849a44a20ec090482d80620cc4409481d899e12ba40cc2f726652056335866906d20cd435d48138cd2089a235c3cf08d5204601580f6901f0d64028472fa7f61cba404c35705e11ffe297811e8c0f0bdc48086068fbb133c0f740db81b61d2a3e8d1fd063d1f2603a93d08ed3106c996476188de3a2a05bc0b7017209ac3b4472ba66a01ec03a8f608bb70df4a038414844b1d0c370872a806b00d411285db0ec11f1e34380a68f6b00d43438459144a116a35dc7b924a6496435d87388f4b0d1c20a83050f030c9c17847778822167428184328ec71404219475b8d361a748ab475590764a4a3a9c3d101d91cce33f872788321f9238ac7150e36167c9a9470b8e864e045e44709846211bca0140e7805215f466b861102da18ac073470788ce08c4380c8e70e211bde1158a0288ef11dc21c46db81c64cba361cf6904de3fd235fc23303e91aee385832a8d4b16344c146a38aa21dda349d3a506d5157e2af93e283b71f1c0ed465d8dc237f2080c4630201017e2c6805e81b701d406d46458d3225da1e5c64b079504ce0178132819f007406740a788f2029a320c00b1471064e2b181928c7717243b1463786fe4fd2316c4011661042e00b810a8c4b161c57346198dca2c2230ac65d1aad1846012882c8c1719cc8fc45f58cfe49820b4c50902d1179e2f98ae28a3b17d45a943c58dc22f243d78743268e1c0439486970a3a179c1e28589088e23a430a875b23c9178632e800c8bbf105c37b45c18d3a44422c8c67f12e5076e0ed86191635156e31186250d9d13d692586da89e3154426944ef8b420582244c50519650fd60a48336879341a42b7906c878f47f4683403b9732271c01d8a58877f0f741e78788833b18841e8819d03ad0e763c7861f0f1107860ed81e113510e6e328865909b90dae189863686bf17cc30e927486b718f41168f1e868718742e184f508650ce694087d485f71ee431a42d1811a0a5e3618a9a84f310641e341b580664eaa0d0c1b506ea068213ac307061a1052139c00f23a109162638673129e167421d42358ce6131c56f87970409083e03f802f0cc108166c892430a4a19e20fcc46313d5077e20a828d0476080a0d8c675029d065e25b840e83130e1c1ff40b1856e01f413280b101e105a6017932082af0e1c1764125912620ec4459193024308543d881f4821706cc94541098f3e0e72080c44318fa46aca05409182da00fa037d1ed2382026421481ab2731017e1a28559279e233a026c4a90956020c2ea403f80060a5a01cc03f007200143168039082e001401f804d02860da41b0404d8e0e17ec2b2403f80720d6c12287090b4e1d542cc803f0e661e0417a403f8cda4ff201cc9490cd219f42d38a9906be2b340d886df0d7a1a8c35286bb0d7e19fc3408435040a00e402681df0692164401f805f00de02445f98bf917ee04045fa40918b4e2a64048803f069216440ef8a990b4e0d840a081691026205440c8817103a24f4457927b114204246078c151832107c2f285c10ab610fc376919b183504261e482d1072204240858bfb17fa145c2f2848882171f1c0858c090a2e17943e288db0112182c5748c1282170edc288861509121ed42f285df0eae04946064109876e302c6088bff0a2e185424487b50bc21d5c0928c1680df017c2d38a99012200fc2c8834903be04240f68399136225a4037810b26d60b42085ca99132233b41aa8d030e9e33f43d3843f082a0f341318ca1049a42c2084c03f0b220d2454c85a706c204246338c7518da145c1e486150f8e077c0a08169076e204c3ee8817127a0fd446d87b5072617843ab8c5b024a31ca084c03f0b22) (q (ReplayFast.packedGroup 6 0x208a16cd2d500f623b407782d9270d116e7cf860d1f4606647ce845b0dfa15bc3cd8f988dfb1974093831b259a3dca22dc69d1f2a26e422d460d83323e7c37086990cce23147ce85b90c1a15242b3856f025e3e6426f80332579183600f854b08760ef6258864486e31a74150877d063e1abc4238393108a0ef48ed8b110c1a0dc2034c0d500d11aae91289648c7b049c833435b8c7a0d6a330c84511e518f6119863c8b67049c83f45b185ea0bc417d8c870e7113f64798e410b6d13165e98e94881713142d884fd0cfe16cc25584a9000e11649ca85970c36013432985f70be2102c917848c8cbf132c26184328c531a8496146038ffa109209dc91711ce1d0c39486910f5a1b6409d44c589fa19fc10784c50b6639d425584a9000e17242e18459272a165c21985310da604ec3de877f0d6e1d7410f45dd89b607d22dbc2310d2916ce27e867f256215d426585a4898b0ddc26245a580ae4ac42bc8998898b00cc33f85b10b4a13f49a484c5272a32cc38f926e8b63000c00086608b4b13f46598143028a169426281bf276e180425443b3821e0eca2a7c46318fd1136524844d0cb900f6429884d0ff625848f78097084a00f40f943b18b2a0ec22a6c37d0829075603f81ef07fa14142f988ed102207542ea44bf8ade241a25ec6e1162512660cc84b709310a9e15382b300a2263c42a44718dce290a234c6690da21b4c31487c288b7049c7b94343829203b2163c6e30dce3f420ccc19900ca33fc335866926ae3e342a884bd08e20d0c7c4856f1f2220b419a8f831a460b1a1a1c4bd00ca33fc0cc866b0cd24d5c7c685510ce220b432192b11f063e443af8ed313de116c25f8f850d3a1a6c2348f8b06863e4a22dc0650cd619a49ab8cff097a116c0cc8f8d0dca1f6222dc45f08de116c0148ed2897f0194335866926ae3e341ea81271ee111c6032866b0cd24d5c25f84711f1112fe0328cff033219ac334935709e23e3225ec06519fe0664335866926ae3e342a88567097a134c7c444bd8ace11c2195c32b0e7111c60328cff033219ac33493571f1a154437286710c863e44238890d122223c448b88c511de2f2439481270a920c6c7b8876f259a3e4a238c06503321d0c67f866b0cd24d5c7c685510dca4e2c37f82f705e20bcc18d8bc90cba247446281270a923dc43b2838b1f2511a634e869b1f1621bc7c942c780ca33fc76982310e1a25a4445419980ca19c4335866926ae3e3a032c0650ce2190c37d40fd90764894116812080cb19c407e822d08d203f411682330452019437d8199105a3b520ccc6730332154423882c712c21bcc22f8a1888e320b47d042c79222004401486730ce21ebc17b82c6833320b47cb40fd80ca19cc33886fb01fa06642388fb70aa20044014816d0b5a0bdc25e8b8a88e300a4238846d12c21bcc25ec45f01b111c6416938f0ce61b947cb84710ce6049c7bb447187aa020c03d8fa51f623d8c34e899088db19a441c88f9123a07d43d8870a833303f40328671033211a64168f9e83331bec01486730ce2066418d8a0305ee0e8e00882c782da16b20ccc6fb0ce20bd49c7809f0332049c7be40fd8ce203f44638fd11dc211bc4168f9f03f61d1c3a283a306360bc417b81f5138620cc3f7919311ce011402388d90d2a146c0b389db058d0e8e2378b9d26ee280c42283990fe20bfc4cb804681fb19cc1d18fb70e86251403286710df607ac334882d04863e5c23481fb08be25cc8cd857501f907ee4488697063623ec07fc1fb05e103f6339854f0a9a1bec0198d7d1af21b94338866908b22e8c23880fd15b603fc17b86fd05e62f6c1d486030f5636e49f840ff905a3e5c33586f717020c6c096813502b6197c43586db001903f607e88250b6e4934458893911061f145d886a90bce2f6c5e885b30ee103f607f80fd17b60e7c3558b6288d300cc3a18995233615d45e085650bba194c2fc85fd0bf612345d88adb17b62e8c07f8517097e20921d1c0650ce619c437d81eb0cd215444168033048625dc3a192b91a6626548cd8575178215942ee86530bf217c42fe85fb091a2ec45e88adb17b62e8c07f83a308d211b441288e5116216c425e499588b63b349f49219178125de4ca8fa080cb19cc33886fb12ee37047e6874300ca3b7c30389f680cb27e403280d981b228624dbc31b122e2f2206cc0290cd211649c7809101b2336a032c0291f9a1d0c335845f27d21a5c47c88fb12c220ec21389e703ea152c03282f70dfa273c5ed89b705e527e611689f7905a3e724f3c1f505ee00442d649dd91be47bc237823312de4ae20e2c16d0389273e34b88fb107607d417b816d0281181e2378607140926ce47489a9972647bc912812093471b9c34c8b92933708cc95c49959f6e3f44771846f0c0e30ea321c3350c85264611682a123f5262635f8cd123a5260e2a88af68df720b437d49498466119c71e91d28df71bec4a486730ce23e7c7ce8f991f2e19ac41f888b2356260c7cb8f9908c615440f58ed50486121c11992b917060cd47d0498388c610c40b684451632159c56e8fa08df7252411686fb0ce219cc7df8faf1f7a08543728551108a20f48c98961165e2d4438682f71db600444c18fa70d363f0c6dc8377130b05b4937498387aa049c7bc47cd86e601f408dcc93082900fe003803f245a046c12046fb9292) (ReplayFast.packedGroup 6 0xcc620c802706624164374808d05e2415c17b869d11de23c43f2938b20c10cc63748027066241241168419011a419c34e899126ba3f747bb802f25b90cc601383310dd2106404682f105ee03548fb883711e24e2c206c7e520dd0cc620c86e9011a0bc482382f70d3a23bc47887e527164142111c223212908de49982f08447417c20c87e5004e413c84986e1011a0bc417b906d01ab1a744af403584562c32013c0d50d020cc401380d5006a088c59f93c5046e08be3dc8e68806b00d483b80270cf64be201ac6c7211d009e198840d082e0354013867323a9009e06a8681045e42348478743209a103420b80d5211600d484089f51e0e009c409866e806b00d406a422f81aa103434083008447088c06a90910d3641ac018822e881b1034847871706630cc406a4717a0ee1b1e8458b3f211a1ed4448468782b63a440b0444d88ce2602111c2230fea0352111c40d0446413406a908b211e1c5c8468743089a420448889f506363c1c0138813002a05b4691809f12aa256493686590d8d1136847904d0e2e423411180d50d0e1ed418d844d0cba08cc2b3939f1e0d1ed606a868700691c5e845908f0dd2088c38b90810ade199c6e791d301463c1a38bd08f209a422c111867701aa1f1c78382330dd22e4c41d81f505ee23a446f87b5003e158c22f843b0d2e13643a08717076e0512111d0770446103611380d4875f2e4c47493831076237c2a58caf03e9088e847904d0446422c37480d5172620ec40c81f485731b6435a42ab8ade463a111d08b211e088c846855104521ba49c1845f0466286478342238452422c37480d504663c1c013868104464d8c835829d05560ae48d38365048f09d417940d5881a0354110c221159d035612383352556236c2068417002a480c1278025280e05b41ca809f10d601f436d80d5082a0e3c03382e52585028e33b8015082e05b42188563087648bc0a183af0145236e826824706d20bdc783840d0b5a190c1a690808c87190c13c4247881a236c1238015082e480c18780a11b65236e82e904d045a10341238015211e105c8458de31bce480c0b688db210215bc4e7908d078a0bdc48b845f1243238c178491792424bf21e2c1f5106620dc8f791ab11ce245c47883c4939f158c189814291b711e446d4247848e273a4fcc56f08ce474c490cd15263d091e206830f004236cc16e824706a224824fbc30f13df28fc51d47cd80fa46f207fc31b01fd0a9e15382688bb317641be87cc939f103400f8f07209a4174115908b211e16b48468743139e0bdc4fa89ef210127d62b7894893df4234847905d00660bc418d8215107a210c46f891b13cf19fc38549cf8d7e20cc41b88e711e24c7c3d7845f0a9610e22d6c01f082e19dc59f83130b16158c0a18145075236440518866881b417420685ad165241dc82680e32102273c1b489db85ee155a4e7d08b168e42342a8831b01c2134a499c2f723ed038e071938e8b5b423c2069077211624cc84689cf0b5a224684084f18ade13c22d6c013083200a4006802900260c3c0b685ad1121273e499908d211e41dc82e908b209a08b44b989cf08c642024e7d08b20ee413482e822d12e6117c2068999a71e236e0488a1911b64e3c0088d23013e15e403649738de6483498f4933881a24cc826894780260c42499c94720ee24cc82e494792521032499c22d123a06fc4b949298a9624a2206c40d20ee41744cc908d066a3c1c4998921209924ce19a822b2116154417882f7128e2e2c499908093332d1c206cf0720ba423c83b908b081a42342a8875e881b10348268995803a0c42206c40d132a42324cbc46513052656115908b12ef154495c440d881a25ce3999080881b422c2b7840c92db08ac5a888e9232647bc4b4c2150f620a7a4b3c669019d25963108610862f252418b8988928b4c7c9d081f4927301f4168440d881a247618d8b3e8de31c345e988f281cf1bc434b40e38afa335c07380e30c2108f618a823c91230284105484788322b0239bc6470ac9168e23193b925ce0db434c854b20a20dac82a40698dda01a434c90550cfa1ee448e84630aa2224492c836d0ace211c68587370b46259a48ed04919ee105c92c40698dca2d448d5891d23a63bf400889071fae008c3338961107e111419a904908be05b404f80690bbd24762b38335123a348c77e491d866a159c3728b5123561bb4233844309d23f5c33e802b13e924462b7865c918f19cc92c42e3a09e231c22f84671dfa10c40b680251432024443582e30f49231e4c090531163205492c48919122222c8d58b19102a414a448c671107e4142437c56f20a5215626f84fc8e531204394484d92363942423c67d0f72342c2cf8736837f0854231896c8147180405181be88b73e6c22d8fa083a3074407743df87be1b42416c43f13f61522342c16d19550cce23391e711e5089e19986850062089a412c02b08324b7240fc1cb0f911ff62a889d48e6f1cdc695873e876f0edc9f847c59e4a08b478b47bd8d8a1ada3bec4a90ec713dc3b145278a4e14c41a54771803602fa13bc6730c164ec413b86b4876b16742454277876a09da3b7c01b00f2261a3b2caff00891d76015881e8e8f00bc22b47458a5e2cd239cc02f23d11ca623f8432840b131c339820526cd1c7e30d862309511bf635886bd0cdd1836268847f002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35433682e294b30e242c54a578d02418a52ac6810cfe416a529c69d0cce373c47488df0fda08cc233804526ba2b1c64f4a51a48212d46804a4f8d02415a526c69d09d21aac44f83710e4a111a520c67f01a928f63cf836b0a9614cc5a78c3a947701441344a39854e17661838780854f01f42ec82a705e528d68db8f7a94531aac5c94a2789d214aa346c01f237914ae33b856300a6364422f821a814719dc00f80530ac6177c051843b0a56122c3288171144e1a3250bc74304661a5a393c077261d039e119883911f2039c35f468589d2325a06ac7db01aa12cc034c02700d2285c8328699208a035482c905f0dd61a1483085511212190c82d46858dd6416434c872720b6118c6638b51096e46ac3388f73158e0ebc00b8fd9045208cc01586851dfd289620b867724b128768c991ab0f720854109831b053a494c58586d6918f158c0c987b589b24ce2259c417118d0ae600d91d082971bac372909a80d30f24034412b9fd20ae47854069942e04ac06a802700d2412483f8699045a13048f7814a80d303540958a17004e12cc03487b50d3216e4375824f06560d943d68c208f6b426c2a883690c860bdc47a908880d3009c82a905100d21ed482544b3968e035221fc5b905f50f3e37282fb8cce258446286f323c610fc9c9412b825641e215cd1b71f0104ae50b80d50e3a009c095904f1bd637bc84b869905f6420c2598a1d0ce2118c11687e5024a002c4da8755096212dc47d8f7b0d2a0a2c15c42fb883202f4512412b942e035438e80270256413c5148deb1bde41b484184b3143a0da412782f7061a0d941c782fb17960f3c36b8a2f89be0d02259ccc712124ee46ee84b3096a160c27388d094531064013812b0fca28963878a1da12e1b8c8494a1b8a82109a2bec64302ab15f419a815504f1285e06a8b470f720caa502c54b0aa20dac83741dd83ba348a500c54b0aa20dac828432b86d20cd419593fc93fb0dac0928cdc93eb0d044b54331866202324e7c31b12b3480c04f8d230c4e165c4ac49bd882e3c2c84d9089002a08b448b845f1353480c313c8e3013e348c313806c92c71a644b6495b8636276a46dd3af11230c6c0744819903202323e3c22b26b9035606a83c9882e483a06ac3c920fa416406a907f0dce009c34c904901ff08b44d180ff16190f2606a8027079220a43e3909d20a61a64448895b210d224684e85b90d32418c41484c116a2199c8f7919323b64f847bf801723a23f9c4c8907100ee258a3e3c0d5079220a401387c720ca409c34c889120b6106426088ef2382230c46d87e520c1236e9c986f30ace117c2c848918d3215bc3ea88c511b5204e0b5881308611f1e3e380d5079220a401388911266260e34c822d135213024afd1f705ee2a5a499d089045a118c2b789830a3e247484d491f8d3223bc46185b90ade236e4c08549083e1912448c7c701aa0f24414802711221a64387489191221c9c84d4891845a15444b9875f08be26647854847896e36ea409c16d26a202423e3c0d50792009c2d1905508321ed43f290508f6b1a642a884c1025e470426f842708be015a1e4d09520be035401383c90636413c41490970d320f1a1e4c0d5004e413c1e4909687c709ac1f1470b801e211a24cc2f728050f264d1883b046d08fe25b89b4844b46dc77f412b8d321a7483940d581aa0c6c095907d2092416483c86e910264124116831b004e2244833412b81aa1f1c095905320c62064116831b004e41c434e87b521321b94586412b8f8e03540138225025612641e490610aa20e241798cc505ee08fc7b943c990320892095c6e90636009c3da83c920c2415c09585510d3a266c9c1865d1dfe117c2b3939087930c6c385822d0dd222441e4470b845a1ba418d870b11231a74586470b86361c2a112c31b0b46106411290470fca41442a88389052e0bcc03b82f71ee208fe9c584b71729089620c90450dd21a743e88b5111de199c7eb919311e2476c3f28b9d20a23bf42a88743044a09cc37f87ad1ee21e4c11f87868f8f42543e3905e90ff12dc4fe47c781aa009c82787b50f8e206618d88138712276c17947c7a09e417c18d906d212608b434e86e116191c2e83780fd045a1d0c47d891f0c0e1c2c0148f008e1f08b44d9449986620e2414b82f300ee0bdc1a7870f137a0c343c783d90d9210542d5826305c209ac36981f709be20e48ed84988f6b1e7c338871505d61a4a095c6e920b6418482b856f0aa2260c4cb869d0d4623ac22f8eff1fb212dc0958f72879341a41e4906f132e21fc1b68f01244a117c3da82148e2f117c3da43318cde002c14b422386ca162a06ac02704460354843905320c641f484a808d05e241c417b869d23ee23d48f7854111d1035611180d520b2416c231905f13062cfc83040d5804e0cc42d186e901aa41d4116856f011a0bc417a906705ee0d9434e91a713224d744c48b51053a3f747bb8f0323564cac8f540d58dd2023417882f701aa2cfc38b869d1726260441d845f143e07d43dac2291431035606a90688b471ba4824904b0ade168a198d0790662413a363c22d024a26d2198c33105e20bdc84186c721251c5e834906f0d8f08b4231894486630dac2a590830ed623d2074c2f105ea0bdc0744223804e1064111833120a6418c04682f120e20bdc34e91f723de23a43f286e52131) (q (ReplayFast.packedGroup 6 0x102c7f8476184621d82509c40b21610b2e086812706660b2c51890c08597049c165833300fe043420d8a13096207ba509c463136a222c66c8f17237a08c4684495188ca31fa1f0c6a10d9d0cce0868a690596254403c810d0836284c09390c100360f8426f8abb216a0a8419992031e2d284e1658951021a049c55d90b5021a049c2318079083631fc422861714263c5a534c1271fe9254608682cb12a2049c7fa8abb021a42d47c682a1021a430469484c714d209144a7843b08be15843be85c90e523c5c4a6c231129929a6001801515be3c5c26f833294c3159c0e0861092a30b2c086841d024e38747108ff51f1a118c55d90b5068e2544422883d1b9e25842a788df23fe110c4da84270006137c27284ed096212ec2a5858309520dac4688d6721b648bc508d31f04623c5a4a8c43d05760c7c30b822906363c5c50c8a0d004a33ea413c54b06d625ea165c10d024e102c86541fb908a214c8df410d85961f7455d82cb024e0434508807903f6209c11a901e904f01e411a82a1157a3cfc39dc827066507ee00b912312a213240d78301045a119c4c482af227a07ec2b387430e821cec89f4a11824e0b2c08680790d76284450ec54f024320e442281209423083455e87c4930b10c479f4951957a3cca165cabb059628c41658951024e04347d9807f08361aec66c8ede885710ac022496988ca495c63f883892a30b2c03f810d0836049c66c89511e7e448c1378cf113124ebc419856706361c1c929915a92a31aec799872399e21bee2a788388d7708ac2328c7f0c5320e4422896886ef19f435d42cb95760b2c1bb8ca70c52049c7b44629821a10f4106826f024e18a49d7831b05e20bdc1a68673083617bc00f89591de918a6093901e86ef043421e872312a218a409386fb083649641508177045a236441e91ef03ea0bdc178831b06ee064c7e688910f323f2a1bbc377002a26124ecc5c90ef918a64a8867312a21c8c08680c7024e2244137843d083605dc92c820d0836005431449518e460b2c49989508e471c8c4e4c1271f511c8e4e48673021a2724093841b02ee496421e89d9045a44fc44880fb08ce2624108872300892766106841b002a0d1c4adc16d12b2256c93749c9859626f6093912293070244218472f866a0e521dac45f10450b2e55d83b5021a049c1658ef520263da4678872f10661c1c81d42cb821a0ed409389830e5e08ac4de82cb057526f6232822b227e3ea43b082cb173a2624391c7f10e46493a4c1c12711233b7c4998f328eef08ac64b846513910ed606283b50e5f20542f743b5876a049c086841b087a083439786c3275e1da600889ce8e5f0a84116893308c623647e6883d13fa237c98f8fca8c530d1c0b6895924de0c6c17b8a11063d0ed6093841b0c520ed237cc67d14390ed60868177227e08b42318011076a0d1c0b6913d24de1af617b89448c5310c419a8395049d148637c8891243d0436093810c88a305c423943b5868e0c4c4c242f9802e1da2169c45f263d06be0d7866913b2006c26483e108a20aba0d7c0790cd2276490583e1035e1dda136c72f0da90436086867f05a63ef417c826d202244b449981ef20510be61698fbd083612c41369011225a24cc67890291072258466c89e1098e452a169c10d0cd2083420d8079099e12ac5098243202244b4169914b13b2482c00d81af07690b4e116841d0b26121c28286cb20520a845b3413980f2133c09c84aa84db01fc0429029126644b209cc79f0d7a04e2086c40b021a2aec896410d821a48420e1c4311e890436086916f03863ef413687dd205109b615088d9107a47bc09891f6838724cc81481ef0a0a18a2086c41b021a40a403f81ef0a0a12c40e193671f79070e678883912c219cc8a5843113c1043674f8ea3045a106c06182a1126623647de8845107a4d9c3b787e5100a47bc46f84df229645b406980d103e647dc9a389dd03860b4c290810d04da0be49e4493384de1a3a2d1c02701aa293c82781ff1266260c21e85a30cd21a6400f89811b561912499c983087a415484b867d213a24cc83f9055087a42742b7820d131216b44de4989845a119c4c487b10a3d260e52f8a6114d2260c35f4a6b84d6293603e82b704c91afe33f90888a730bdc35f41ff81aa009c0ff8a69149a1ba4527853914af19f452b45398cfa1b943749099045a16b459f907d06364c0c29c81be949f19f48294a4d94d2413c527867d212a1b8484987570cda19a440c906d149a3f8c46d802b1fc609bc7bd8a351b3628f483c4a6994be1ba4533c67d0cfe421a532d1db1621298e33f907494c319fc8254a5f8cfe420a52ec56306d5293e340905e87c7346c9f642e387c607ca14bc45f2509089603e875481c30c6c07041ff9482297406a8027044a0e24046831b052e01f40ff905f20b63f6433e84e920c615bc5b987430b164182112ca5d01aa009c112869d149d0896171802701aa297452091a116a223a48d291ab23de293c42d867d0cda1a04831905f20b63dcc25f8a53044a3f6252eca4101aa009c17188190cfa08b4106866d0cd21c3c34e907120d241b4299906f122e117c2318ae120ce296e00a89a88a671e7c1b58533237128d67848a351fc50b8e52080d5004e413c82582e30d3a411c33e8389011a414c1b38693063615bc7eb905109d23b12171ca412096) (ReplayFast.packedGroup 6 0x22b48f787df10b521d609381fe90df159c22f884290c3218443a486d88be4e140a1485f81024e3a421ca191442348a043c10d010e20660ff92cd0636276c6dc476fa38a1dca39dc41717b11cbe2b786a28d7b12fc374924686e313a41b846bb8e862522346c6e112d9190e00889a882f305e4565817f165909061208cd48a671b848b64489845a2922227c45f122d108620b824f0e5e2f62117ca65091106163729152810f021c04ec335280e2cfc33e822e810f049c0c28087068e10841688389011a0bcc9bd831b065a0bdc36482630dee113c04e8ef48843043481890130d3a08b481d839520721b84524935d08be118c7b48731203d0e56338853285a700441ca9202830b021c086812705a613a40c38879041a04846e78ac708be118c23391231e66105c52d4121845a04820bcc18502f22bca0c3c2a10d3a07ec40291db01a6061c24f42d385a645ec116824f06d20e2417b913503ea48c415d42d3868e190c169885f22690b4e1168eb11d5a24cc4c882bb1f8a20f491288df08424544463873105a645e2321c1770cca1b848bc869307122cec89a44358ce610d2313c51713f5021e04381270d1a2c0c093810d0d1a40c434e8087205208b420c820d059600cc00b92f32072190c81d86e1149225b422f86271de91a360868087024e1a3449d86bb0c0e1a74341c2a1045a1a0a303c22d0832083433f87330792496c89e9123116244fc3a186071e6626641d1845f0d791aee89a822d0542236441e884323de237c48d8033059607d48bc864305ee45ec178831b13cd1a368b2822d127644b434e82a10d0748d459b44898d3a07ea043c0870ce6049c244879b2051122609380870c761222330c20d04561f1231dc6730f3512267de8933103244b20d4c683014d021e04381271f66407c49988192245021e04381a888db0c6c17b8a02810f1064043806524b5021e093810d041a021c81884b7059600cc3219039045a40ec3a1879b08da181c4b084891de90e8e01983a289a709bc90f4087824e134c25b834710be05dc043938f112214869e38e5d1d29134e49988192269122672789988597106459f83130ce21f943cf86830e2906a608681271f7a40a48b283470352217c89642af82ee16ac0c5818703021e443c78ecb076e2b220d4c69d0a410436157810d03520b2c244904e8667020c05942af821a06a419982ae8647020c9c742af82a6413a086c2af09120abc08681a9064628c483c4323821a06a4157807f0186106c55d906d06463dec26990830d7628d2269c4ff26cd0c8e20d807f04de083c841896919b23c22157c323021a06a415781531fc50abe15781530ede41e2157c153055e102c84182a126ce137c4fa42af82a60aba191c1530645117676188d0864704340d4845d064513262a584d288bb3dec4998fe2864704340d482af957641b20d4c15303510816212842908be152c2d441a983521f740d4876f040a0b2c82482af20963f5c0d48079157a3bf455d90470542153c33042af963e06a2102c1a90646132415785c904090c8e0d487dd03520b2c191845d0c763f741508abd0e763c0a31dc32300f218ec1508ae5196118ee03c8abd0d763b9a22ec2cb03520c8c03c8a71157a2aec35d8f00864701e420d832300f2106c97b8a0f08362af4458863b1e0a287c8438a6f045625cc8424323a5ee41d20d4c45d0912117403f81a90596106c191868d20910c8e16581a908ba01fc436841b1402336477e8465064621b40d482cb0836117403f8a0119b23bf4232802b0956495425884c3099617242118433111605c48d5918f0556159c64d90528d1f159c432445d82a60b2c0d4868f10da007c0c990510dca131c99c83c9129e09142a5856108be293c3be856f25fa16ac22e889a8d1f054c43681a90596106c7eb90491ee21a3c1a388b31dfa00440b6926f062641442a888b110de134a459c2a108ca2532436c15303520b2c205904a8e471b94514468f859606a455d8153208d173e01585de8353173c51881a88bd708ac9bb40b1805602c22e7c1a9091206a403f82cb0836173c7bb820f1ef2336435d8ed08b9f06a416585cf0bd609bc03f841b19b21c8c78193af13120c6c2b3856f199917ae2e781a9059601fc20d8cd915763c0435d8a708b9f06a416585cf04de01fc20d8cd90bd607bc10784b117aa41d22f5c20f1e09173e0d482cb0b9e29b443686691576419c83887e300223c045028a3d133641ba0d4c153035222cc1658f5d0bd60a8400f822d0d1e2364135883d00ca131c4a788df14f71ad422f93048353054c45981a905963ddc231822d11ae15444fe8f7c9167054c55d88b3035210f4165841b041a29ec1378933045a4ebc00f819306363f9445889591fce27e47734a7b916606a421e82cb083608340c9822d20de29ec48b88b120e129ee00f845f15c2189c5ec4a7984de08ac6af82ba91672aec0a98a7904de06a416589331fba118c11688b313fa3f9253cc15303520b2c5388a0511ad29de8c6889482a7020c0a948bb8066177a2f5cabb1ee9173e55d906883530b2c53b82cb0352054c2f58a7883530b2c53d81538b9e106c45d92cd071600340a981a894f72aec2f5906894ef020c53b840b14f33de44998fde94ef021453ac08314e7102c834452184de1482538cabb20cd02c628280b103dd29b6341886c94d3))) (q (ReplayFast.packedGroup 6 0x3fd2549c6e30dce436c51290dc9523049c013490588ce2412547c12720a92a365468463130247ec1188f18951b3c4419490c495174d043ae485981061cea194c70716a10c1e1948306880f049c54040f3846611bc72a8e95008a1a540798859080d2a269c68f8c950f020445d4a85896e1482541c4b723e511660b6802901221164294935081b311e406c80a694bf10f452f80d49503295406a4a7d896e1a74333937912c2137c9508ea694df12dc3224a5b84de0952511c6752759244e9128912940b06ac0e249ffa26e1a6c8c043b388aa0eca27dc0730be617dc27d49fd87da3352183c30705e127d64b68ed8845f1b9c11745c18d361702262c4c5173926be00c8eec92b71a7434d9182929b26bc367491f8ffa42ca46bc9ff226d08ee11d921c91a31b9c459c4b71485220617b89a690bb00cc03148518066355a043d003010e3fca40cc36f10a1203634e869922511ff634e869921751f4634c9146809f0a44027478b83321e6a37cc23308de0eba349c4b714091a3634e869921e5198626f82568c831a7479c460789be314a2efc4b706e1176e374891e85b300ac16c41b5836a288a299c1eb0cc112f637287fc84ef131c13b442b86e6176a1f6c35d10190f1630d83ec835f006c0d743778e3a12f21b8c6991d790b96002864080cb07ac03242578d36095a117c6e121c5086e25b8e9483c726e443a41ad8cba430a0c3c6e521c104ce118846f11e610ac2db40a9a3861dca02dc67f083204cc284816900fa0adc01786d301e20994298805b01524eca04ec065013a0dc2090c6e121b5027604e879b0d3a19fc20c806503c63fd40d690dd02424b3418d87d10dc233d2090c09d00ca1a743cd812103c63fd420c867f035a437410d8f17005204340ff818709be2cec95e816d0af2436c2b3886b03ae4b6c32e421b846211bc5248cf4835b1a7459b824b041a1ee41bb8b3d05d6137c0d685ab045d078e04e8dd3013a05a422f8d130ace1424090879b00ca43744128f8d096e1094445813b19e9048604e879b00ca34a204ec06504364304865809d216a24e41688ff500ee13a44c68f8c813b0194865821b2182118c34e809d1fea078c0fd409d8d3a0194865809d21ba0f1478b82e500ca086c86090cb1f1a12dc66389b513a6222c3929193024208521e2c06521ba432c10d90c108c608c4524839521b50b7620a82ad0dbe048a10dc06504360b741b8c87921690b7603290cb021a1d5c34e82dd1fea13a40c381ff1b8e0dc216ec06521ba105c865820d00560d1c52e801f21b61b845a887071e2e190c4ac816d08be0c9c1968a49082a08a4459421b882e22c20c6c6e1149d04861148a6e80cb019416e822d0a661a7446d8121045a10f440c8087041a0f140c6899f002e086c1218a7d1e7d0f161168819010e08347d984170b9e22c47e685ad1f961a3452480e91dbd048604388190a661a7411688db087a083420e88d708c604846e7896123fe110c4da858309be139c27084b1096a177c3038243090e0f12303d1eb1fc21d222efc1211b9e47fc231822d1b0e362c46889fd14923f2a299c22d010e24e440c80491cde14cc7d4818d2246235c23181211b9e25848ff9371088626d42c184e709c212d444188d124f629242ac4533810e24e440c812112c2177c11f9123082e22c42e780871272206489f8417068e16b400f913d0a661a3479945df824225843f88dcf045a021c015893910324f6489183c9082e173c33e913f068e16b400f85df227a14cc799898908ce011c3c5856702ca0c6c4be4533811210f4106895a878b25744cf42e5801e086a16ec0651032021c061810d1d623ab416e8fc5031a454446b84630242373c4b091ff088626d42c1860f0a1e179444042dd903204341168087127244d47568eb119e209bc41993af0df20c6c8bd82f10e0e0bdc7a683131a4645e42b383c481d3117c3214065929a181c074808714b6209403240e99032021c08680e903fe01ec2e789f510ba452a074c819045a021c086820d01d23ef40c6899f22960b7412184870b26257216ec017133e00ac0b6810f10d6019c3d282ad10560b7417284df0e92048c258916f072a14cc9bc40e982ee1a74137935d1c8e03a41b28693066a45b4370916e8c0f021c40c8607150107c60f882d88c0f021c49c88190c0d2a0649c912c929b2064043810d127244d440c8087021a45944a680871a26159c0b4845f0a12206408688251f8a33c41378833275e04ec18d8b3f22f129fe14e86f094fb121c538c46712b929be0b68011141a286432885970b3a21944e8406580ca1e6a2e7c07b0b9d286e4458a1b16a1086e08791b700e600ac0b682c510d6019c22f87a505ba20ac05d84df0435206608681271031279e33289e694db0adc9bf887494cb01ec4a44a5b845a1a7446dc26f11b64d72527d1a111d246948f7885a947b117c52d43b589620ed251acdc703fd2886116935c940b36ec3334a0384de12dc64742d983960b62500c63713f70a6458a841493eb276c7de454396a2478c8d58543088d279e8f988918a82151c8e3485d84de0e2c25b889110ba16ac3fd92ed034d276e9668db9069e0cb41bd49a9a32647bc4f8485d90a620e442e4629845618a24ccc8a508be159c8c9884292d30bdca018844929b374c8bd4949882e485a459c11300cd224634e93e11146) (q (ReplayFast.packedGroup 6 0x18620b8060833701e40cd49e988be27a254bc16b1ed5032e55b867101952a4e2148c8f111a0bdc3fc801102da4d8404c411d823a25c229fc54b0a7e4b5c21d4a8f898e36920ddc1bb08292a36473931e812b152c0a281430356059404a841f00852a2e201926e80df12dc03742578b7e095a444c8891d2902a625880a894ff1ba4372917294fb0e2c43a47db8d021f6a0c3c6e9030d293e55f82fb12c2150c24892a68df71bec72a46078dd2458a12bc60704ad28f60939072944b1a6c5274a138a960c5a508c4670466245a1f9c1450be20fca4f5c61d079526c609380d4935b043c007806692b3106c3f248f384de0b3a44bc1271051215637486eb22ed213e7ab86e71ea90dde1bb8b130dc646223a3cfcd0dce3f3a281c673135910be2ea807f0c96140c9a14275870e0bcc648937b065e09d2186ca7d1f1909d618682750cae09f413043c580fa00bc27f8af523b22a749fb8747078a10bc3f1484d951623b2030c01b00c120662a2854719511ef604e90d281df03ac07747ad896e331a3cbd1b71f191d9e086815320891cfe09385a28e7b1bac37490e481b7133c06d46c5a48e325a30bc0790469029637286eb21c5014e02980a52192428c08690d10d36284c86584fd87aa4a22091c3871989029602980a5214a13f409190d30b630f545484319824e0c62091d0bf21a6118c859869b21b20d1c30b867d26da501c20a86df02464b0c14e82d5055a137c57e8c2f0212225c18d85b08c2f118c86b83950ade0db486a4537824e434a27ec0a500a613f485990d3083a105c85288b524b2435c46390d502ae3c54548851d81021cea27ec41d082e429434d88b521b2496433790d721a615bc00f8a5d21aa055c78a8a91259a4eec18d8ff317924c4418f4157846227e2052c053014a429c0ab909f031f049c0c4904482af429c34d84fc814b029402940cb8a3a3312052c10d0836029486f81570196431c59f83130636118c33281c70ce243942b78b1925ce226c2a5884c82af043486f90e302ae431c231836d0ace15bc872824f06d20cd433e873d0e7e1d9c3a8816102be00040158ecb031e04fa0abc10d02ae437a194c0850469055e086823501062a3a052c41b0d3602940658157010a09de1ff8b3f06fa0dcc193811a82af1bb433290b5215e346423181c7217215bc58c92e71136152c48d8b3f06260c6c72840cb883619dc33781af0325029613b80cb010a32541ff83730236501c04280a5024e106c86d90c121ba118c63f88f908622842052c08508360ca429b8463014a15441b6856f20a62a4c53f8cca814b4384828856f19960a7415a80a5109e0c6c0ab453787aa4122194c3d5209d032e34d810d216a42bc4bd846325ce159c2b790b906d20cd4127867d074a1cfc39e86350ece1d440af8161031e032a13bc69b021a14dc042867304ee2b7c19486c5199514de85a89eb0469046e364811a8653131c9d887970baa194432984111349014e02983292191018e01280628653428c08690d121961bac19490bd09822e4c8e092250a6e152c2a890cd167e0c4c18d8b9d1e264ed498545378836049c386904b1e26131604184308653432c00f810d21a21bac5c992252512106c04192d50e763fc4789861711e64f5c509405380a6434c19490bf08c6260486b867d098a4ee42b3824f066a4ff41b292530f5a436461085372705131637286eb21aa43642c5838b15210ca686984c5065212cc86b4329882e42941948981147a3c52262c6e90dca435c51290d486330f542d1405380a60c6426289b121421ef43338dcf1302111485585670cfa0da419a873d05ee0c4c3a084bd21511ef637584fda15a054c6e144c5896642ac26286671b9e106c2b7898123a6117c3218f0c898b1ba437290ab144a42a2029c31900a613f426286670f7a106c7f7807f0a0a336440c47bd88c631fc041807f13d913f62628b93244a014c27e87bd1302117c3338dcf08360ca458c86431e2113f62628b930d56501c2628b93244a23a446f86671b9e13f404283ff06e610ac3648c9289fb19f48578ddd23fe118c26f856709fa0cd46918f0e8f7b106c86287bd10aa42e23dec2a1063e1da454645ad8022256228ed367099e4e34507828b0a3a1ef2029c5ad003e131420d8a970ade260422f8053152a1c74477891b1fee0ca45e489cf939e3ba254bc4b308363fe454ac07f237916b62628b930d5616b2549c4311e3116b606185ad13d7049c9ea45ad803e261a262c10d08361ba437286eb21ca438c51290c70b5a3fec03f81ef0962336459f8f1b063613122d6c6eb021a1b948718b3b2176062409385ac8633429c54a83192182118c54b8667234246944f58ff500fe31fa4f5d04f021a437c77c90b510ab02140fc45ada0aa1b8c37390510b5a414a40ccf1108ce23a45c9832911be4894862867d09f917be23389ea8b5b19c42f74319952a2a4c42a90b50b5a413c18c810d1032437a42ac8550b590c6618c8ff490ab106c0428bd88b5b2a4c54a8f1708ce08c42d68a490cce23a45c9885521b916b62d690da90ab373c46f92250cfa21542214a93821a2a4a54cd23f232a0aea549ca9321bd2a560418a952182118c4f58a97821a437c20d86e30dce436c0e390dc952b043486f8a93031242d454a8f17063228a47fa4a95831242d408690df1526488c14e82a103aa) (ReplayFast.packedGroup 6 0x8bc3ed801b0592049c74390448593006c3ed909f045e42a43ed8127208a054c6dc92cd185e429417b831b21561a7432e853b00a908be3ed801b045e0b240938ac120890b2600d87db03c6428c164801b0fb642a411790ad03c6428c2dc8699024e4114040807111763e0c0cb90a0845f006c3ed81e321461ccc00d87db03c6428c11782c988164292117c01b0fb642b42dc90a9213e1a6c0f190a3045e42842a883f11f06005c0938923208908be0f187db0036428c13890ac82fb19cc17e401b83c605f400d822f0b160e2c944422f845e13f4858422fa1a21a6c59d417d82fa102c18c417d8816006c396801b02fa102c19540a78cee029a0bec40b0e7e006c205891f0cfe1064450858b167e0d9418d817d141615f439e86af215e2a0c7c2417d862619dc97d81930ac61c6c26b87f6803708bc0f1817d003626e4944404f8e961cc426c81b300ea02e402784ae845f078c0be90cd0036043486490b10d3a1c8a0bec01b159a006c086817d216618ec85f812703fe15f4966831b1b720bdc08690d521ae0c7c489938a82fb006c566817d0d3a18ec857897b003604349ad822f1f0a049c25b81ff085236e4617888f05ee42e4478938a82fb18ec3ed822f05921b9456990b721863e3c456854702f90b26117863b0f722a0c3c5422f80361e6c0868127141207fa00dc40503c6006c1178699014a0b2485e8a83024e3e24825812311350b262028767080a006c11780a50d3216e41648a2912f642bc1f88f848593123c00b831c845f123c0528319218e38a471687fd21762a0c5c982a1243e469c91291fb07260c7c16483b9067a264a00dc405014a08bc3fe801b21760a847148e2d1726487c8d391fb244a0e4c164831f07720cf443d88731a2d006e202827100350c7609384be85fb13542b08d90845f101400d848f045d09c600f812f0c8a137c258880b1046158423a8970803710140f187e12162029486690d10ce60a8434c8e111c2a105c92c90cf04e2006c39884d908be202c3a18a490a96487c8d3888713aa0b2417e4271a19e029486886731c2238547c4801f05421a642dc812f11de199c32291fb243e221c27584e31186476c25c82c904e20c7429f856b0a911f860f184fc880b02943f0840503c6102c44dc0a521a242c434d8a288fc30c643ed840b00a5101648f8404897f248c2d14405945242ca117c127150e168a0f1c7db045e078c8538a35214e10f486f80530d32101486084bf07aa42d40fd8dcf08c62b1a25fd0df0d3213a4247904f0b7a2a7c65488a50ace46ac8c98ac7192e117c4218f16880b437c34c8a2683c708bc3ed8acb15c22b9c5a390ab03c61ba42b784bf213e1f8444d85ab0b76246c202904495c32b2c3ed90ad0dd62b9c274869915c237748504ae1a15a221425990aa959708bc573848f0e5a123c3b3891f169a2cec85d4767891e0c62397c3351a451cb60938e8703fd0cae48f8b3b216508be3ed822f15961cb411787db0656428485487670e5e049c61790448e5f1cbc8554767a14a049c3b34aa7912620fa195c72d045e04345738ae106562a9c575869d26b61cbc85c4aeb830e2baa3dcd0af0d3a28a2195c7b90cfa0caa575c4e90d7a37748624ae7887a2b8e3ed80528e5b08bc39687db1597429c51ac10d0f791cb620b822f087a1f6c396805303c6427c34e86bd116242aa0f1c48f03c51cb657087db045e043456584b3030e2a8c34e935b217215bc25f889b0e86246c396812714692b861178acd821a078a565c43d00a51dc6339801b00ee1364662828b08761dc435c85fd07521eaa409c025102508be21e87db045e2b2c56e8acc95a742a435590b6959b247c0528b93244a1f7c56690a5237e42ca566cb930fbe4894274812f215a46fc85d4acba14e436c86f90b50dc61a6c575422f887a1f6c56e87db045e12cc565867d07aa01a60938068959710f486d90df0dc60f5456e90d3232216f4351c4e923c508be3ed843d15ba2b2c11786a315ce247c566891f21822b4c86946a395da2b8c56587db087a2b84029856f110a1a8c8634aed845e434c8c884e923c60f542de4acb8fb610f456e8aca95d728a485a4acb95962b9e86e8ae3a1ae2d348724acb95c6247c11787db15ce2b2a570cae121a92b9e21e86bd00a52b2e339891f1596434a571c43d0fb62b8c85690a7215622140294ae38fb610f456e8ae295cb0c6c1764ae395c60c648694ae395c60c648c84ae38ce6007c1178dae959713a448286bd15952b8686d888521c52b76247805295b73a9c7c94ad389d23772117c22f21ca1b8c8704acd8d7a260423190be95973c5c00a8dae9593045c0854ac58afa45ea560c313134d069647881a4945728ac65846078dd6181a55fc6e50dd2457a55cc69d1f912ade7ab86e31ea5256e3718dae8fa3256c3e84ab593022c3a559c6eb0dd2410a508ca111e611f463e89138942344e4508913695631bac37291448c832ac434c864095633d4434d8f30852f4a8c8999131225644bc322829714912abe0938f0484c30a741358260955b049c83e4aab824e452a554c63d22452a9e857869d0d7a43124ecc9d90e51247e3fe891f0d364362552d401084d255e449889f08c6255c22247d58d361f5246bc48f0d3a235a4c3c083130d036e06d9366954713a42a14aa1a78e30dc72a4a1788ce285a54fc4e918a5)))) (q (q (ReplayFast.packedGroup 6 0x11d427e83d5076913f614b8127213a055c84d44d7824e42721dac1271e150dde46384d7059e0ed4095801f09fa45b48b8822d0dc61a645c98b5110764894473856b2106290c25881f304d60dda27ec0d90255135e16783b50c7645b48b88f450dc6258a034c06911c6027a1dac4fd02560b3c00f84170ce6496416480d909ae1a645c98127244a08b42b59087076a421226bc3d509ad15ae49a8cca8ac31da41e340d98cfe4e3c03b80d889fb04ac27e86eb0dca0f54093909a89fb04ac27e812707aa290478244fd859e04ac4b1829709af049c35f80d488eb19f4227c3d513610cf634c8dae865703ec53b8ac6852f02046658387053a099c13588c88257088426b812a83271c7c19e412b918e064c0be8673003e105c106925902560bec81a87d1045a0c3495181570c82480c2d6844f11c504ae339841724b2231c09584b9032605f400f8297228244d489e913f045a292422f882309620c34521847525aa41b214bc417118e04ac25c8193003e0a5c11688e923de237c27e81f304d60ddc2588645065513f696a8a3c852f064c463812b097219cc20b925902fa007c106822d11d247bc46f829703e609ac27e83770962191489b913922564c7c508845f240614fe47185ac86ef19cc53d8822852f08b489d8377061a0a5a275c64d0d2904ae09584d7898e05f400f8245118e4ce433993e70a4e10cc38f894f0816122c19ec9650ef904ae27588c7032619cc20b820d24b20b2409590351726489419e843d1442341c7e2831b14a616b476f433d918e19cc20b9259059205f400f8a21061a3ef2095c8c70ce6105c92c82c909d6064c00f84d702561a74195412b918e19cc20b92590592007c10688e917262d448d088df244a46ac909853f087a2884683831b0256117c97e8fc70b5a294c771412b882e208c258833d01863f547e48fd3142e4b54592812a867b0cf4195c127065514fe4638673082e4964164817d003e08b4510830d1f763f0c7e08fbf076b19141da8a4889fb007c18644d789ae1a6c34e894b12663f2226bc673082e49640be8673003e26445a891ab061a135c27e84b11046117c97e8a211ed913f65108f670c8a3dba27dc1271dcd13ae3da855d0e62117c26c88c7032619cc00f841724b24f9c36e84fb009e13ac27e82fb206a1f44116891689fb0b2427e8991091340e4244903a89fb264455a44eb8f6a157446384d90ce64f9c36e819302fa13ac08e92a289d7007c20b87310f6a157446384d90ce64f9c36e84fb0db2496416484eb11d2237c27e8479132240a227ec45f0a661a5227dd1d1236e122a275c8c70f6a136433993e70dba105c92c82c90aba1cc400f804f09d611e409389911fbd13ae1c1848a89c708b437589b289af28847b244d582620d3225fc6eb0dca45d225ccab122821b8c89e4475a28244b489a913d12b6404a21fcfcb0dc63f3a203c29d0ed9101621082c8877345f437191788297049c0a54393a0721b8c81e43838cfe26c20eec17d03b90dde6d79018810f188404341dd8c1a077219ec5b91a710c36019867f0bea047490c9372859f105c00f801b0f9a064e00d820d0326123c186805283270cf448f801b003e105c96a899f0b7a064c20b801b003e4b542d1831f0ce60c7486990b523420dbc52191a5248a12c4167930d0ef50cf618e90de86574b54013431d824e0c742d1431f8dc61bac86d431d8b9e006a186c01f0fc5008633d801f273a0c3c01089af07da27ba13dc6c9010228dc134827b070610520f1c69903c5013e20b804e85fb1f6c3e242fb91ae27fa164c61906ed0ac601189ac845f106c54a4223801e13ea0d2c0171939067e3ed90a680db145c4164069800601b200dc01b00d23fd2043c61b0c2101a6034801b024e0f547eb40698036088c0d2801b1fda1f6c7f58223021a021c34e819f1fde01a47f882b11fee2a0c09382fb1ebe3f5c2d58da084471f6c034805300363fb47fd869b0dd6067c7f780691fe2088c7fc856f2771088e00d8ffb1fda08bc111867d04e316e434d86eb172623bc09787df12561982117c01b1fda1a6c375819f1fde01a47f88ff70cce049c7eb81e31fe6106c041843100363fbc4a88ee883c71bac21f419f833e297400f801b1fee3fb43ed8feb033e0434043869d082e01a47f8867324b23fe40ab89cf1221067e0348ae30036007c7f68ffb0d3601a47f886eb082e191433384b11b9e19cc411925908be4bf47fc406980d2006c7f6863b033e06962c5838b13d9067e00d87db1fd60434043869d0f36006c7f78ff70aa20ac43ed8feb021a021c0cf8f5f096e0fc409384290b563f5c0d2888e80d3006c7f681e30e66006c21e806914d23fca034c01b1fde3fdc2a88ffb0d36123c2dc83f11ebe005c3ed867f124601a20f1c01b1ff6102c1388ff28037006c3ed90a7146a006c0f190cb0592006c11790c121be078c86587db214e1a6417e8b3b216a055418686e721b90bf600d81e321be08bc86090db0dc60bf4186d0cb091e437c1ea8a5f00e222cc7c642fd8036437c86d86e3045e430434c848f03c6432c20c87db214e42d415082fd1e2e00a4186874b1d3a297a186c67f06190bf600d87db214e437c34c90db0dc642d415092228593102c869422f83c6006c31d90ca803708bc16487db00360bf455d90a485fb006c164822f03c6123c4dc84068593) (q (ReplayFast.packedGroup 6 0x9c03d824b02da06dc4ba837506fe0c9c20a81130ee104be0368065035a3ec41e586070f8e3cf2036c1ad079601b40328607049604bc035806522c6181c7dc89810e2e4d72097c0650c0e092c097806b80e6043c03583a18c720bd2097c0650c0e04bc67c812709be1d9c476829d074106560d085d903290e8667c84e70ade16e45c986670c8a26043ef88c50a92291c6be8d790c4d04be032860714423eda036c1ad00ca0f2c30383a100da25b47a1406d8b720224097864509ce01943038667118a25b47a08d511aaa01b44c043a180ca181c1d08fb90f8e3d0a1d0c0650c0e088e51289f483a30e8411181d10ba10f2e0d6806508ea19f419a824f06ca2d1c58283ca87a301cc1f943cb824e2d448d380d52356101a0d6d151035a01948ae83cb22b61b9c23683d105ea01ae18d806a87a3043c007807304960f4431c83270ee20a641d486ae8c734aac31c446d80ca45748ad86e714a63cfa1e5c07300ca092c1b48335049e0e941e583f3821e18e2035cb51161a46ac8c98229042e01ac14e845f17110f2e79f896d1e7e08ac0328b05038e3cfc23a820d090e090c53841ad80ca45740d6915b0dce28847d941ad9f6609bc032915d06d2093c17b83651796289208ac2f308da0bd204fc0d90eca027c3ee8475218242f48628115218e276c39f411588ea42fc67c84df022a049c40f9048822b01cc093904903961d741bf83750222267c00b81b3082a068c18285d907e5027e23a80d90eca083456e8475218242f4862856f013e045417a831b0b1606b208ac47507161cfa04fc475217e430485e90c5218e33e426f8115013e049c0db9048813f049c82481cb0eba23b41ba809f064e065208ad0c1217a431485f90c719f2137c0158127209201ec0e583cb036e0dfc3ae884d0342045432c84150afe05bc432463987a200ac3c081730ee10f4615e83d10c711dc61c78415055a0e123b2c47501b243043b287708f0321ac4ba838e8ee311d433e90bf049e0d940939049185e09c4863476b8dd21bac7ad476988ea1cfa18fc02b01d5029618f80a521bd1d9e5108f768ac30c6c20342c78ac20b1a3b2c4750e5b123c10680528a8f501c45081b313f5096e34c825a8a1711bc541854723bd03de017850901ed074603a810f0046142c0e84529839614a2391c92320fd1abe0398ca486131dfc36a423b8cea08f4184838104750c0e18187808cef45ec8bc87991e9911de00382d0830b061423b8b928cc315f47de46578b2a11ca326c3871d650f5e1c38c9126f60f5a30dc3870102069a2fed1230dd644a22f0d193143516f63729040885f106c9ab40eb85060ff40f781d50be603ac21744578dca1a7433388c50aa216e4097939309be159c9c1845f0066115a2bdc42325d615220f8c07b03e1095e1b791a52426491412b456b8dca1bac7e9423b8cea08ea163c2c71fa5158637186e11fa914fe34c85bf23bd08ee20a829304750e061c0853e865f19f419787c11cd114fe19682f48a6b08fc8be42838a0a0a0a297c4c7048a253c21d848b0a4e4f9a261c29d03a907c60e5802f083205a428481f087db1a6c55c428381060a0c2554315909a14bc3ae4283898621320efc80d0eb644820dac0270d323c2a0a8c01d061e077c9ce82030cd20bcc178837324de05440a481b484070074187831503bf0a0c03b8c8b040632fc13282f106a2077c9144315a73a27dc00e831507da0822299c657082a074c294c07d102218e4294865489fb05bc93740a1861e106c00e80a124062af40b68535041513ee205912c8143106c21880830141135e18782f10cd6007403a8867066d06f6039802b03a606f40ad81630f5605c42bd84550d7112462dc83f0836f227403d802b039623340db85d10c3618444f54185830a4542172c28500b20b942f041c98832072223bd1210d56407223ac675019d0a5625b8198839b21bc56340f58cea08f4012816d0cea007410580f5027a050c14a829324de17f42b28595039a057218ec08318fd0806248820081b303640328221021a1ef406c80650442043418e4421803e15749b944059e1e299439f43b9a1ae1a7485c432b88ce0caa06cc22101b104ae8b886e322d9036606c832902550ed6093908885c70ee4167c6eb0dca46020dcc54b0ace07140dc861081b3231c17183b5059e08b48bc812b003e105c10687cd206203648b284051e9a480c21085ad09ae45ea202c22d22f2105c23386730ee249647e2917b01f61d9450b40d9882e007c3e69031045a45e4106857d006601c456280d90bea3f143a182431e9a195407d89cb0e9a167c23b43b5859e0b8c09584fd15210dde29f843085c7231c1da837702560b3c00f8417236a101434c8b931076489411683c711b20c6c14e82e2876b0b3c1da8377083a105c23a82c90dc633cc92c44758a661a641068b93161a20ec18d876b0bb90dde16783b5230e0ddc23a8f570256105c00f91b5059e08b421e820d0842480c2d6918909af0c6c47187431a0e117c60f4475845a04ac00f841708ce1dc47e7832b0f9a40f21dac37702560b3c1da84d708ea105c3758699087a08342b044d78dd61a6400f8417172648944b6856b0ce636bc3e684fa876b0b3c1bb812b003e105c1da91b508ea183426b84fd024e08b484d891708be204a27ec08119960e1c14e930904cd135e1ea84d6876b) (ReplayFast.packedGroup 6 0x249a111c83b121d061e03281868343068406c841902d2142423d812705b23dda0d0c0d9034208ac46d80d900ca3ee43758222834311d4032820d1e863b64375835b26b9065e3f28f6a814f027c05380a4830f15f407740a7830e029c1398475081600a420c81fd14be019411680d922ba407c1b78a98830f19fc0328419041a065c31d8f3f255a08ac0c34197814e10640b48d130b2e142433f8065045a0ae49248739053a061e0cb91fa814f061c0d0867f00ca10f411682dd1266288480f80a706e90b760328f69054203ac8fd41a18cfe019420c8169030e11e47d98a21032f1f94582418780ca03647d98f3f04de08ac9bb935d06362cfc58240eb8cc2071a052c09f0816027c05280eb08ea209400d40eb88ea006c09381f10b45029604f847521a6006c01784190cfe029407590c10d264b747c640eb813e11d400d816908be19fc20c84791e2e08c43f290db149219cc92c90dc814b11d433f90d308321f9423a809d0149039628282ad0da5027e072870f01ca01ac04f84750036432c0c3841b021a01fc0158431133e03aa0c3c475003643240c3812720960e2c0e58e87113a1f2486685ab032e3e220c3c4750036049c825807b039606840c390cd0bb22cfc196841515063e240d9801702220a44945418788ea006c093904b039643442dc8551081e0fc42588f89095e1f2413591a881cb01ac0c380e482f71b9c0bd418780ca04ac0c39171168e21520c3c06502561b9c375817b968e45ba095c4bf0255039623a90cb0dd21b948678b47219901ae072806b0e1d03b677a84d31dbd01ae072847500d6043404f824b02f603b459f858b079a0e3c1d48187167e0c6c1898b3b08ea04341d0800305ba04f40b68ef50dd63bea0c3cb3f063601fc1c940ed88ea0434076837505422cdc0c382f724662af409040ed883601fc4cf80ec82f7020c0bd83a1967e0c6c1c9c54f108a341a0bdc8a1010611d4086841b0592501c1c981b30c6e10541d0837505422cdc17b923302f604841358ac88743005c66c8b150222048413580b909624c021c9c475021a061c076837587261bac2de40ed88ea043420d8cd901da04820c3c475021a106c59b82f702f609bc0c342cfa07a1b9c81d41c78e8e1bac3748fd48297214c41c885a81db08ac03f8475021a106c4a88839277a061a072c4750e5a01ae03580e50e1e019407682cf0dd61ba45a3918281db01940768b471d5103b603282e281cb027c035814b167e0c6c1e3814b167e0c6c1ba814b16760194072903d0dce2d1c81d40e58ce22cfc18d858b06ca039414e83cd0626019412581c7002e01cc16e855f168e213c011810f23d602ac076838f0c560eca0e3cb3f0636162c1b28313038e2914376822d0d8e4ebc1a09303037e079c25a84e70b0615646c588cb2481071e032822b05ba079c00281c70e8d0dd623185e11a0d0b76115846528063e1a163c22b08ca126414f42499322118c24441bd80ea02ae055830502ea0cda0a5c70f00ca06f437586e503f615ac0a588192081052e0328619035a052a0fdc4b7112106f603281bd07260a8427486ab03f6227c4028685120e034c5308120837b019412582c90492005c03981ad237a0da419a824f0cd60bdc1858365071e2f2c13581bc8493019421f826f03a312dc9b44187858e066492c418588ea0834121848712b9048655b86eb0dca3d62035c09f08ea083409080530ce211d400d8b3f062601ac3cf812f0e2901ae2c5824b167e0f34338847506360d94072829d168e0c4c38a87a7071e061400d87ad00d621dc2a1406b88ea01ac7c64185968e044a090c475041a014c04f8121030e11d400d812f03a2049c54185a313b606120e8c4750139061e090847503a21eb40c3806b049243840f190e48493293c2ed90e280d711d412590dd00d62d4423a87071e2d01ae23a806b003508be03d8cd883a3468400d867d0f5a061c0d680d5024e095c86f41ad802e01cc0d986370a8d061e7c78f8d03c63e4a0c2cf8f1f22293c7c6412188ea006c0528121025f4db41a3940705b904860c3812121b9044e39e8e24816f0a8490f81ed23f5027e01a809f01b202dc5148035013e036405b84750036019459d8b0481df181c8ad86e722b902de80d847500360194812901f0dd628843338f631b9e4d9c26f8443157a27ca04fc03501b2092c04f901d16760612055c8a1036618dc20a82991591027e23a801b0d06407c23a801b00ca409437581271fba027c7b18075036618dc23a801b00ca4094375864512da12c477784af02da0a641828336813f11d400d8065144a4092036c4750e1e006a020c22d12bd00d606c809f006a01048a58065229e1bac28281ef045e075414e919d106241d43ae80ab04923eba020c03522964524020914d00ca453c2dc86eb1346478c91284df11b20a7447691ca808300d48a58065229e45242dc824b00da01cc1b48335049e00ac17b92ab06ca1e041e88165025a3cec00b80b7045603e40fa8c37008101b6032914f0dd628847d74035806a019403f83fd0a0a07bc036802b045e0754055875d01dd01b6032807f0836336418f4035822601cc0d6806d00ca092c01a810f03a2049c01381cb07420e1444e81a3064e0ab465d4035879601b403281ad0c0e3cf4093802704562d4401a91fb23561582089c1ad00da04bc0118065024e))) (q (ReplayFast.packedGroup 6 0x19fc1ea8de081d31a04070867f21ea44142a8867d14fe441c33480e92146007407a90e9029e3e6416e8615220103d687a91050aa21d0c34d84bd189a0bdc07a8f2081d3154433f86810cfa441c33681eb13363c840938a5507aa43a434d80e92705038633f867d0d0219b423a80e1046e0d1485e8065229e0b6488f837787aa049c531434d88be09221a2c0e10cfa19b4340867f046e11d41a290c300ca458416c9125024e0f5483d43458cda1a0433e867f01c208dc23a8345003643140ab8f110022008c9579294868b038433e866d0d0219fc11b806506ee458c16c9127068a021403e9155169a408a1a2c67d0cda01948b182d9224e08b42188f4108ce215c3aa8dcf0fe223ec2228047008a1a541a68569068a277a1bbc22d00ca19b4340867d0cfe038411b847502ae245c22f83770c863d0a1bbc45f01c219f433686810cfe08dc23a82d906b6190c796435b88be11d4340866d06b610c41ea927686b7021403e82491e7a2d34777423788ea452c860915b22b201948ae82d9224608dc22f84670c863cfa11bc475218201948ae822d263e292447d869922a20896042875481c311d433f867d01c208948b6918521b6118c032822d1626461c16c913d075245e434c88e916a2237c388422581c211d433f86810cda089411b845f08de190c7a3424982da01a4471895512f908de070867f08ea089433e8a7f219a01948ba82d9225e45cc336823722ce02140658fbf0862021433f8475219a3d1c058885720561fc49e3423788ea4334032917505b244bc34c85b91346199c8ef883b1f7e47dc00b87eb05ee1c247a3422588ea19fc33e86810cda08942318237003643848718981021a29b49ad423788ea01948c5856f2606262418d85ad1eb1089623a82250bb608dc1168052846f2c6444a91ef0ade118c23a851f00a60c6c11b42258dd611d487082d922860ea48bf8b4d0d3240fc1128b9281c303842a88249045a233c116867f0cfa1a04336838d06b60b6433f867d06ee44c41ea812714cd0dde2a884750cfe19f4340866d0ebe25cc22f83a106ee3cba1d0c3d5152219fc3368085024e10c450f435b845a01942a8847522ee1d7c4b9845f06b50e3603285510dca0e348bb869905b20b7462691311f821fac7a4438d8aa208b403284750ebe25cc22f835b0d32138a1adc3771e9509262a884750cfe19f400d8249219e1d7c78993b527764a22124c47500361544372867f0cfa1a04336846306da15bc4cf8f912706092424782dd024e0ee4872838d20a5092623a805281c311d433f867d0d0219b41ad83a101c2090c243805300ca08b412483a906aa462416c913e86ab118c3a1931f174623e43a6874f0ea2166463f835512f90926116846322f619dc3d8894481c30044231847501c245ec8698743045a1a5c4a288f902da0bdc4b08aa481c3004423a810d02060b2400d80e123120ea489f869b04910ea623180852629038623a80110206006c1168463263e23e447d8dcf244a47fc0708d06874311d433f867d0d0219b4865916f22ca0194116917107422514524931f05ee1a6c47c88fb225a258441d922505e20bcc0428427079a0dcc4f8854b023621f47a243a188ea117c2c983838022040c55e843100d2260c0b6864b26a10d6e23a809d05920d6c865916f22e208b434c8a4908be0ddc2c9435b88ea0274231835b070615542a983931b9e258475383a10f2e006a1d0c463088613848ff860f045a4f645248ec108b90e4e247847511f2199c34c9191165646221c1c463091e11d45e7888b12c246ac3338ac70d3240d48c8903d00fa4b8a1adc46308ea02741c18961084e11d404e835b0707123c47c86670d3246447ab8a1723110d6e2318dcf12c24f645638ea711d22d448f788df06b63b7c4cf8ef486b711d4383896f21b90b7634c849085b31a6c05242b99bc2440a15ac127033d0a1e0f7850507fa0adc52687850d4e1b52134c3bd0c25093661a84ac841f10c479541fb86d644320cbd00b15423caa0c3c4311e3d03b63eb80ec82671f5c03b940708560146133826905e60ad402840ed949a0d9c143854c81d708b450e40b7998a4e341b986c8814f0ab496440a5814a029c04f80eb016e102c0768a29083211d40998187005207f41c1418781da04cc093896d14163b9a099c0ed144219fc03284191ede3d9c22b819681db1a0c032857d156502de04f840b030e03ac05280a7013e264433f80b7011223a446f8b93244a199c3f891a100ca11d481e903104ae297c03a870b02663bd205bc0b701da00a433f89911ed21a4c81840b7972620ec23a829f24ae02dc3614187814a027c03284190cfe15f43f282c881d7027c20c802f25ba027c05280a701d61c3c032818681d7029405380eb17261f7c41d885b0f16027a075c09f041e027c01780a500ca10f4075814b0cfe211c8be86e7158906867688ee1032b072c476875d032a2cfa0c3c5410dd61ba40c3814b03f6258421481a1096247620d0c57d2305061e2be81c6814f029404f8419014e068406c8187005207f415c824d024e26447ee424d813e029405381a104e6061e06c8187104a005c03281270e46093411589231e0509365c9883b23f607cc150824d081619fc138901c8343029404f81a10572288415c80d913223d8a15cc0d9030d068604f80a5014e03640d0826f030e) (q (ReplayFast.packedGroup 6 0x86607483a900bb03cc074847500b219fc33e90cf00ca45dc16c9131043201748b4421988ea433c032885522ee0b64898869917262a0c3aa80771f8103ce074847500b219fc33e828701e609ec33f80e908ea19b4143867d00b203cc37482190672006c86890c906ce01f466c85b913461a641b28f13244a2d44610823108de2e7447387210d2d0ce62d886e907aa2cfc18d83c70d32049c35f42198cfa19fc02c80e9050e03cc07084750036017648e80850eaa224c33e86690aae4ebc17b826b04ce4ffc3658e751a5e12c4214854b04321c6c1b0805d15d20502079c339071a24740ea84e300ca4a8c116866d0cd2155c9d7821505ee0e64422883d05e60bc43f8896123de237c38a83cd01e61e9c1c784c51e5d0e36336833900ca027c34d92a3045a049c35f8b3f0626020c18d8431275e08547a5826f108a1c2400b8fc2867311d4858809f08ea1a7434d90c9021a4342143c0e908ea016433f86810ade0a1c2318b1925ce22542a591ef11be0d5419c805306d61ff21aad1f7045a0bdc34b874104310ce658c88952382118c23a867f0d02006c52682810516014c2ed8ada84f7019413d411b86e60df408d42878ade1ba49dc428188ea09ee49c801a847b11d433f868115b9083e16c84fa83ab11d485880652265068633e868121e20f5452b40e981d2016433f867d0d02049c0ea81a10406083c82c9063004e415c52c85db20c9083e1ea90e721d643c42318e870d1a2602101ca5507aa43a20d0c1270cd206848838a5522021ba47438313167e162c10191a122121c541b292450b723bca0d0c1270cda080c0d090fd20b243dc3748e8712ce43fc8508b4d144a294c395818684071a742e08e87004d068623181270dda19b44c081011436295c88784df09d246ac74389672012111488e90ab133e08bc03d8545144a294c0d041d583aa03a409380590cfe19f4340866d040643f487a90591d0e020c87f81870d361132101c1d501d2049c02c867f0cfa1a0433686690406441c52a86e91d0e259c0419109214610c434d86f91e41080e074895710761fcc0ea812700b219fc34086690406000c03f807901060c4400d8f731fb24f1c9de83131dfe08a42af8a0c8407118c0ea848f01d2049c02c867f0cfa1a0433686690406295c2188e8712ce3ca488e805304661bac34d83ae8407118c0ea80e900b21a0433686690ade26044e992e70d3612c42a581ef04060c5c4b3801a84070dac10741d581d2049c02c867f0cfa1a043368669105e075487490e721e215bc231896708624b9c84f8a131e390756074805901c2049c33f867d0d0219b433483d520b2418c82d856f08c610c410192e71dfe284c00d40e980b219fc340866d21f2440c07490ed03aa442c070900501963e7404291990862067c7928cb10fe64f1a0eac6810cfa445433f910303aa445c49d8f9d096e2e3c274893920090756373814f8d32377466384e9096e40146888f9c81d31a0433f910321f2118c7268e490cfa445402c86ed01d2442c34e814f222e1b9c19c8cc7270615b42b88a50829f016409cc67d072903a6340867f220619f40748f9d0dda445409c8395222d04e62318e4d1c921b9c34d93b91bba331c9c1856d0ae203d628784bb114d03a6340867f2206118c33e911500f231fc09c87d5222d038615b8367050e075202cc68101c2016487c911301d2442c340867d222a1b8433f91030cda03d479280110862053c876869d198e377425b84e9266d053e8da87eb200a21fc7ce40f58d0219fc881867d222a1b84231866d01ea40144cf8f9d1d4e12dc4458cc711ce1a7450b90ed033e0a1452640f58dc21d0c2318ac709d222544828b8f11be277434e84b10d22067c87686d91d7d03a6340867f01c2016487c911301d2121c340911301d23c9433f91030cfa4454334848f019e090c029823306a903a6340867f2206118c33e91150dc203a487680f50d36445c55e8f9d0022040c334802502da018c067886b068e006c3d2926f04de1b7c17b8c8d128a12c411493cd0d6903d60088463198e07e49c18ddd096201e4041854b09be12a40e2816d0bee4d3a074c66d0545016634080e10cfa19a407480f521f643f455f856f00b2439c0a786bb13f24284114801d246d053e340866d0cfa43f40a790f7024e41640418186829f15bc34e89cd0d7a3c7c7ff81270022008c957905880b319f434090fd21f619b402c8187010248ea02cc56f0d7627e48508229003a016207ac67d0d0219b433480f5071a08f41d0814f09e242ac231883f1116224c3f5899f235620ec79490091caa2b1c093826b221e4e5c52b423d81ea0e3411e84f10cfa1a043368463107e222c44991ab0fde20ec13d8f29002246d401290091aae2b1c887427b8cfa1a049e38e5514d6402211ec6690d0219f407a838d047a1194379888b23560aac10190aa847b19a4340867d01ea0e3427890ab1e520074140823d04f60ece0939062874313c47d0438d8d020d1609383d520c103d633e868101ea4464877846313021a6c34e81272236443411bc15320c103d637285510cfa1a0423184f121e24e0c34d869d024e44748878c7d13ca295a074c68101c219fc33e866921ea03a488480f521d208dc06790a2846f44142a8910713363c8400882372202018c6f042378e861a7425e82f7024e36e452a40f58d02) (ReplayFast.packedGroup 6 0x27c07f860d221a1d0c2b7867f0cda36442a58679010e06843c986ff121a26dc2d6409f82fa007c33f866d0cd206bc2638235013e253c122808509161df43b185270c16140c18442038cfa1a048878a8f07650686334933a81eb123c0c6809b0eae259c02c80350cfa1a04334812703fe04e40c981a10d3a150c07a84e90e62117c4c085cf201103d60c9801f01e90686340867d032606842b792cd07aa0c6c87787430b9e2dcc2748ffc83271ba43729118827304e404d40f58d3a123c22d8daf172609bc07a883b0fbe4b640fb87d305860e441dd82a510c2345a0c6c09b12ce016401a867f0cfa1a0488390a30dd2049c52a82030b9e007c5478db9009e440417b89d71f3103d634e935c8137259c02c80350cfe19f4340809b21462154884866d024e2954101801f25aa28940278f98813700d404d84c70cfe19a400f817d25f6490c122852f03261ca204dc035003e259c02c80350cfa1a043368669031a083c11e856f013642b479586bb01ea446a04dc699110a0924093809a84ef46ac8e98f0c84931134775409b889a026a11ed0ab1e5244743758b4d14a640243e690f0841f063402c80350cfa1a04107911d169a049c8048a6514ad083e0c6896700b200d433f867d0d0219b42b78127041e41942d6851d118e0c6c346865d2235083e34c873b069a26020c6c96700b200d433e86810cda19a4852910f22221ba407f8127004e1e5428e8f9b144a43aa07fc56f1e461aec88680f58ac60c5a079c5010106172c92a40a3824e415a04fc4c7129e09144ec85c30f421bf4254409ba5aa3bfa02cc059006a026c110819e81371a0402c867d0cfe00d404d809f21da19a43369103221603cc802869d222a00ac00f92af133e028c7ce818d222503ce34e911501d21b844639112813f1a0402c867f2206026c885809f00fa401433480350cfa445400180f310f2445a079c6e70679027e02c86810136442c33e91150cfe440c01a866905a2445c3738699134620ec0749005149a09ac72a809e81d313a46d78905002a3c9204fc9491e49026e02c80350cfe19f4340866d035e026c04f82a321d9027e00f8f9d03d644541378431000e020c051816d0492444c240847f0dc21d0c5129117068e49bc17b81f7106e23c438184c70a960b3204dc035003e1a0402c81af1f3a19fc881866d013e43b4137809b152a401204fc3290069026e79284db1465016606c80358cfa03a423a809b006a43048ad806522ba03bc02c80ff22a101660748475013600d4860806522ba0b64891808504ee016201ac09b01d219fc33e80f3050203d4092856f006a0194894809f0eb6049c4c4907f06663d0a01ac67f01d2026c07984750036083c857869d006903d6074809b01e611d433f875701ea006c11e90af123e00d207ac67d01d2026c07982810cfe19b416c911f0ade03d4890812720ce020c21889891e5903fe34c80fe850311d4862912700ca0b648b140f3813619f407983d5155903ce1ea80f2824b11d485e8065229d03ce079809b08ea049414090c6824b03cc04d80e900ca16ca079c0e907aa049454883d50136021418e856f01d20494079820e863b026c1bb420f813611d411e90be824b03d4247876881eb1a64374870e81e71d5444f92fd23a60d6a04dc0e901e6019402e867f0cfa026c332809f1bea03d41d4867d0cfe017407480f300ca026c07a8665013e37d411680591d52083c2ec81250a6a02dc0e3420f813619f407480f300ca199402e867f013e37d41ea882901ea118c02c86e70a7e3f34089c5d9016d03d68b786e722e1026e07980e9045a019433e867f00ba0164334811301ea026c81a83af144203f6231912c8137044c03286690136086407e820e843345c434c9164841f23ec449822d08c608fc213869722f6152c682883306a9026e1168065075e2e4c33384630eaa476c8b2808101364f8207ac2190cfa19fc02c80e900ba03cc0898065041e03d416c826f126625ac261903c81eb118c116913f01ea47dc380883281eb39bc02486ed05ee03d442289011a0d03d62318dcf12c247fc2308443136a109c30780f4841f01941079170843319f433f805901d2017433680f30226019434083a9010a4b7c070916f22e21fc481487611e8a086422f8475070508660428755125a23ec449822d0cd2109421386970962152c3a09365095a1c6438983650b560bdc3c985570e421de2089c065022645bc8b88fbd05b244b403b87551346032c8b24113845a01943348463075e044c7e782d90d323ea41d48fc48227118c116811300f231fc41c9367145e07ca089c463045a019481a807725c61d542a5889f112623ec9b8869706aa45ec682883281e7017407484750cfa19b400d80f30632044c10c8796863311d451a421988ea017400d867f2196437c10c80e100fe07e434d90b48433434c8c887ac81e719f402e80e908ea437400d867f21963c5c383888b13c212c40f790d3013a044c8c88b5080bb03cc07484750cfe19f4340805d0036086485c80e108ea0c6210cc475014a1a74029405d80ba03cc07480590cfe19f43348219067219a423180650b162cfc189831b0e2a0f3468383ab071e0c7442242878cca0a1a19cc0650fa2118c11683af050f01ac6fa421981d20174079867d04320a1c03e8081152201940938fe7169a4272143c75512ad))))) (q (q (q (ReplayFast.packedGroup 6 0x40f4274898d01fd086600a807d016a01dc0938fcf03fa06fc10c800b0cca036433f915d0fca461c22c857d08be3a9c4b0839283fb005404087db016a07f415ed06504e7049c88b41fd802a06fc3ed8699010200d401341bf83fa1f6c1398127037e00541ea8efe84e71f6c0fe8015018a3c920fec015010a106c21881fd08ea03d4205801b002a02147a2931d03ff036479f41fd802a0f5400a808508ea03d42058aaf0036049c98e80d91e0507c606c8f3a837f031400a41a183120f1207ac01501c2005415b80f5037e03b607681a0837f02d400a81bf0d324e3477241bf802a4e3476e40f5802a29341358367070e016c05a81bf036a03d40e8c1271e9903d63ed80b50d323cac78d8f4b03a203d20dfc0150112068600883d5054e10040d040ed804603b4007810f064e05cc404806683430c140d04175824e3bfa0b4c4311e49043623a810c822b0044204817513f902d643c8014813b0e043d24035824e442a00ac09d002a00d423a810d00ca006c05a90c91e2a434c3cd850902d2344c68e88b508be11f42b392050de616ac44586630276435a05ac09d002a00d423a80650036043434e8f0f216209cc18c812703e207fa04ec015006a11d4032801b025e0194106843d08ea014c34e80d9215e04341dc8395216e13c404e406388c608b46588c7f1076489447c91f703e6236410a8d1f0d2a0cec1a0839905820f0428984f4806b07f4031801508ea083401a90351e6642d420d840b09f602d4001811502da16b418d81be822b40d405a8083206a026c4ac8475216a08b408a9407065e0e3c19a92aa816b02cc81a403580c611d415e841b006a3c3c1cb801a806b07f420e8035016a0af420d8063024e0b34262840c859b018c3f28f34816b0af40fe841d00c6005437682cd08160c2417b836901690c26031840b1e5e00540fe855111e90b362a882cd11ea049c17b80b301060da42789070859b106c0938a7508610af60fe80150c82026c15e92a3271e004420c87e505f600a423a891f024e03542be81c90e961f4422c845f045a25ca15ec2bd0fa20b34180c5670e5d06fe1168557131606fa166c475123e118c981836d06362cfc17d42bd89e20bec2b78475123e0c4c57841fd802a027c031801501d6036489183330c7903ae06c8f2c80c71a6c00a847500c6190478d840b1e963d5c09380f51e16020c0754063802a11d4031891f0d3a1a6c81a8127004e004415e81c9124607f481b42bd8d361a74031903501b2455c0b68025024e009c23a891f25460af443289750ace1d6215ec69b0d3a11d448f9037057a01d40fe42bd8d361a7481b8475123e02ac0fec93307d9018e23a80110206006c0318abd0d3607f40938fe912663e020fecabd0022040c23a801b0d363f3c499903c816b3cdc7978f351e6613c479640158fb607f434e80150b823c8c05a869d0b82442c11dcc2f152107ee2a5855103f502d6885809b221e02d42b3856f22021ccc9cf879b0b22443487b845f0aa2109c44788f127160bdc1d140b5813602d4180873306d643dc2649100816b443c885809b016a0f2487b40b5a21a199420e855109e244043cd823b214a049c01383a3259a0bdc18d8b2f122a2f2200ac1fd0d3602d400a911702a6417a00ac0b503fa1a6c15e80151e5643fc42c9064802b07f405a82bd002a3c7c5478efe802b07f405a82bd083600540418a8f030d005600a9058857b1a6c15e841b0d360b342629064859b102c166815320b50b3620d809b0fca08dc1999211102a13c483142bd9e56054c77f417784520bdc5458cd4816b049c0bb40158ce6131c05a8015048a05f44ec417782ee0a9613b90f882ef07f4205841b0d360a8c04d91171e4a1f948899211068e10bc0cf881508c6004420e8177222a2af40b68f9d24de09bc17b8941128a152c11489d10ca22832151c40b220507f678e81fd21da083c05941fd84ee439c875868d21da080c0fe8f95096e10a444788f1024e415c74390ef1b7230bc17b851883fb3c7487682a321d2106401481fd01450a8e8758f1d21da1a3413b90e70406118c01282a31ffa01cc0878bcf111646ac093905727121d7415e84df06f611040b9868e8547118c4a9427781360f22124d057047b049c876420f824e20ba101c54b0aa20dac87740f180f603c20d7c7db213d06860ba926e831b40d405291408273036481240ff81b2457207ac0d91e85027e06c81de813700d406c8058810f231c0c9405992ce00d4043801b1462259c0438681214a01640c6867d215615bc374809b006a19fc3368669003e29748548743013e03fc09c80f50a9619e42a487bb117a1e1c47092ce82731a04852801b0cda16ec96a81fe81ff42ac85487430c96196430684d10afe1d347868cdf1a1a12544e6409f94ba4294855856f0dd216ac07a854b013e15243068277117d03d600f90a521561ba400d843b0962475c34e87cd213d027e2d590ab21521d0c00f856f0dd2006c2a586790aba1a2c2a4861d0e9a22fc46088c319de46ac90988ef0926474c69c8f0d236a427a043c18d0136259c02c80350d0219a407a801f02fa080c04f80ff0c1a04e426c81a1010e10e433c85cd10e9021e04387288343007c0d092910e521eec3c3879107160edc0e241a18cf21eec53e8790827300d4334868100b2063404d80f50cfa04e40c9820312ce) (q (ReplayFast.packedGroup 6 0x3ce345880303b22d02049c8990d6d010e3ed827701ee01e403f800304d6043400a80f31c923e7487c8e4d200a03ec04d82a308ca04d42a58161084a12c40b388950fda47b4021935f0125059e00a846501ee01fc0038063192e111426f8567095217242e1847302e210cc36e86d30d9e0f7410f4161802a119407d888b111a46ac3f787f9192e0114021809309ca13b41a486a4826b005423280fb084e22ac445888d09ca13b48d587ef0ff211140228043233e161c1a4863302cd03ce0798134827f026c205816302b6166c2bf855b0d4e1c7a09ac0f700fe006c031807900fe09ac0868015024e3f6482c8aa11ee504c6086820e81ef018c04e828f05c20a44135823501ee1f6c086840b0136039400d923b002a04c47cc8aa1200104c637d801481ef1f6c0868015033e43e420586fb220503ce1c083030525027e0b8857508e5018e04f815300c5036e00a80ad12a2400407d8f98815b3ffc07d8f9680c7027c0c480f7002a08cc04f840b002a03dc04187db00c609ac0f988331072464c056869b01b60aec8848951046a43fa06dc06304d6005407b81f31066464c41c809f081604c404187db205e402c4a88215204a0c6c09a40ad80c609ac00a80f703e620e404f840b0262020c3ed80ad1ffa403c08a8951063604d480640ad80c609ac00a80f703e620e404f840b01061f6c06d90e912a202b206dc015013e106c01b80db013e04c4031826b01ee045418d8135002a07cc4199193042620e43fd87ef2356102c3ed80f30962467c7d38777253d03ce04f813100c609ac07b8115063604d40f988332326084c14e883912c203cc0418475095612b42e2809b0ec605cc0b88191027e050400083ad02c2056c14d857705c20f7a0c8c3e703220fec170815f0da215dc3e14173881600548c982130a961c3400a8585223d04d60418adf098e4ec44c384f70b8a00043b18cfb086a1a2c2774131826a027a08ac5eb002903de04f8475026a006a04fc475013e006c0318115123e005401b838b0702276c4dd8156813f04540988065013e252c03d80f6813f04540988065002a018c13592571066464c3f791ab02e64a8c3bb809e82e70054115806503bd03de09880150456018c13592571066464c109829d23564ddc18d811500ca072c3b680f72545055e03d817305be0e1208ac131022a055a0dac46f0029055e23a8157003504c623a87db0262006c852869d02ae427a098c7db00c609ac09883d503a243ac6dc838b07024dec17b809b21da0a640fb83c91f2a20e487389610406310a0abc0630516005401b8139856e14a2098c69d049600540e88db905ee026c0da83c9063102b611a90e680c711d432680ad02a6020c20d8015026a006c3ed809b0fca04e40988063043243bc11989f921e212cc1b490e705ee28aa031c04900c6106c3f2815701b244920abc2fb02ae0f248914157802a055c14142fb89aa0052141c0d9050104c620d87e508160054874912d225e04c406c911e826308ac2a8846f0ebe2e2c0989130827302b423a81350fb6005400d840b02a61a6c09c9109205e08ac1508213107a47bc9de881d1f8504e634d80ad0836026c3f28475026a1f6c00a801b02a6020c09c9117223608d487f8951132e20e488e81858a720da209cc69b015a005423a81350036054c041822b030a29e49de813912a220e20c2c475015a04d400d869b02a6020c0c2881d1edd061600a822b0d360a8415d9233108a0bdc6e7895106d203fc06c801522c6119c97e4135802a00dc3ee8282815b193423a81350036247c04d80ac826b06140328134830b005432687db03a208ac0c281df883215f433f87e5206a1f4417d8977013d061632687db03a240d404d80152546119c11580370792077c0c287e505f6212455341358c9a00547118db905ee06d402c83c9026a1a7418cd0f703f630ea09ac01521ce080c61d40ad87020e2c6dc802b00f6276c44e88cd0f4a04d415686df001a1b443bf80ac862f443487b910f09e24402184c09b0cdd0a5e88b8699221509ee873869b21fd086688b869b21d9074634685c121d506fe7fe869d200506d691590ec82e723b47648384822b0a5c00a40f588ea09ea066c0cd03820de205ac37306160bca01fc3f9004a0c9c0b981611d1e056a00ac01526f606d200ac015007e045413281b508ea03d405a8387004a05cc1938686822b0054145838708ea03d40da80b5004a04520dac015007e046e08d8050816b06fc05a86991e9a02d434c81bf0b62005205ac1bf016a00541ea8219036900fe0df80b5002a020423a82cd007e074434c8219824e3d5a0e8c03f037e005423a808103a20b3201fc2190d3206fc00a808108ea01f403b800b000e000c3ed80b501361f9401f830922ca04542be816d04820fec201827f05521b7c93784691a850c2623a81bf002a02040fec127059900fe23a82190d3207f40df801501020b3401f812701b2454201fc1fd087a11d4005809b0fca0054040807d000e1f6c20e816d061200fc44591ab2326118c2228567108611cc2ce8736807f152c0b6800700ee01f404081150016109c22f803f10250c260b6808100ee01f4005800313a219443298483102508660df8015010211d416680b50432049c8be4219837e0054040847504320b3604d80d4843307f400a807d00ee02d409382191f9e) (ReplayFast.packedGroup 6 0x2c8c0188063007a1e742d1403d8d3a1a64018806300ca00f4839403580c600c401387db006a00c45918063004e14dc01880e580ca00f206fc03100c60b3206dc03100c6009c34c906481a3429434e909e818f049c14b40518136483a026c127226900f609390348063005401b803d0062000c02884c7048a208c205848b098e194c32585250099014620587db08ea00c403c80db018e0144031803d00fe006c55480150d36409453c8fb8818f00c403f801b007a01e4001806301a21a6c06f83b5018d037e34d80150456119406f82a1057625a491940df9fd2049c81e40d1807a014403180df01a241a206fc03100f201fc028806301ca037c6538fda81cb27247ba40df802a1194115803100fe001c03180fb0422011418d87ef0fda222c44a8425192e463c25884df0ace12a40b183e91339036e018847500fe006c01e805100c609ec06d9057024e086206dc03d006201fc03c8015006e1a6c7d180cb84de065a018c03d00c6032c255824d09ee194420880df0fb600c4028803d01b609ea06fc40b0ce6269206dc03d00c6014401880db1551032e3ed803100a200f403184c704f6032c06dc69b0b6603fa065c0510062131c0318aa8806300f40318031095a07bc12684110bee032c498801a819700c40f7805100c6005401b84ab09ee12b401e824d0bee032c3ed840b01b61a6c06f90651fd229e47c040df8d3600540688951108a049c10c884b2079036e01881ef002a00dc25584f7095a00f4031824d0bee032c08f80510fb6102c20e8651090a137c12480db01be034609380d081bf12ac26f893d0029036e00a8a731eea25442328c99107221c44d040cb802e32f2018c015007a00dc267831f0062032c26784b10816014401e806308ea005400d80c7201e14847d340c780361f6c00a869b205e3f3c84480c722110346896869b22e100c6065803d00a2018c26584b1002a00dc4a884651932211421284df111649548d584450ace026c2ea861f0c42036c36b86cf053a0b6c35380d10062086406f82130456006a06fca4b1a5a320410340db8cd20f82065c41d00ba014403184cb0962005401e80370196119464c842509be222c92a8a9d0fde175430f86210dae1b3c16d86a70d4203440008031149634b4103815f00360594119804681a3058c3ed8d2c8197102c0938a730d364222058c37d05e90146042805101270c9c08d4051810a014400080cb00c6046c182840109f9014600a803701620214031809307ca01440b786868127024c00a8037010a02c420d825901a2036c318819d02b61e341b4813e81b7140403186a70cbe05c404d815b1d961b42068c2591cea34bc353826c8127005401b80b1010a018c1328687008705bc08d403d95761f6c021810d00c600f4049824901a2036c20d84ad121612ac3b18015006e102c04d83c9090e0e044588105001a1e0c17982f50b4e0392049c03d03de010c20d809b00c6005401b800300f20e04184842f048603dc25484f70db6047c04987a30f421a7c1db877d01be0c9c20a80f305d20344366879105d6051207bc41b00860c241c0803d0136129c07b81058d6e1b7c3d240f78d3e1dfc36740df800e0c940ad403d81be1294251807f099e131c258809b021a106c00a8309085e1aa4350819900361e3c3698365053a03cc137825110a600f43fd919f1ffd03ce086813121d9037e08680630492133c06d8043013603441e4841b0fca102c00a803707020c2445891bd001a03cc24382430d421ffc06f92550da61b3c2e482bf0f0a197c20482f50e9e039643381590b51037e20d83090d421aa41c084a10f0e1b3407b40db81a2106c031800101be132c06d925507fa14043b1817107020d1c18481d7137e1aa40ad82eb0f1d036e04d80df0836018c1af810501b60c2404d86a10da603941df87a481b7037c2e4865f013603441e484cf01e605c420d806306be132c258840b021a006c33786a103321b4c1378ad1137e0bdc0fb88390ff6036c04b40f3883619d418440df808603440f784ab095a242c3b180df0d6e1b043c4819d02e20004031815b05d626fc316814081bf005401b809b00c612ac256842f048607bc00d890b0ec6160420d866f0a02102c1e48487021a1d5c3d1869f0efe1b4406f8afb01e6166c00b89bf03320edc17b826f03ee4d1441c89a1026e04a406d85170bca076c4d540f380021142068c2770836026c3f280d100c603cc2e485c30aca16842ca8135095607bc0b041358836026c3f2806301a203cc2e185650b2a168409a802b02ba074c3d286df01c904d6031841b01361f9406880f30b8615942ca85a10b9204342a5847300024d9c258809b083619bc21781990d42006c13786d315a249bc17b8c8f20b2049c87c40f38836026c3f2925507fa12a400384cb0aca19242d0865681a3102c021850109ee03cc282854b0836026c0318015006e0f24337842f003604d42e184a706be1d8c0b884730002034435b8c550d821e240ce934d127e0ec2068c4a7002a102c086850509be106c3f280370cca1e4c3d1869f0efe1b4414e80df01760664937826f05ee07dc4198839106e200406d88f101a21c1480341358136106c33785050a02018c09a87a10d521d8c256817102c3001c23941358a0a005401b84f7141e047c04d842f04861e3c3c383d30d9a1b0407bc2e90f49))) (q (ReplayFast.packedGroup 6 0x1d2426f808b015243b2068c2b1055a043c004800b0685031e05a82f1018e0d4c1a882b0818f0f340078cbb082a0e9c35740b5821e002400583a50166263c3a9841481670d641ab82b08163027c0cf87db016200e43ed82f305ee162c889824f02da445415882c50452117c4a240b1802a1f6c20b90f90836442c20c910309d2162c889824f222a1b846ee40af822e02ea04fc41b0cda023c4d8409389722d1c6fa408f801602aa045d0f908c6440a036cab3059d01ae00a866680c70054275405d802a4b42021c01516a100e613b8fff0086400c802805d0072018c805806b03c64002031c01504ee3ffc802805d007215443728043200611d400d81271fb236e44dc8c2f05ee3ff48048a03149e10b47b0405d84ee3ffc0219003200a049c7ec8e8700ba402a021d00500c6020c021406380da006c0478fff00c6022c8004063802a023c7ff806d00364014031900b0982470420d8b711dd640143868551132a00e2036c015200a018c80584c12382023c7ff806d20122d1c01c86f308c611bc09390011dd60c8c7ec406d802a4014031900b0dd646848d2809316a246ac0478fff081601b4800409380c6402c041808500f23f647fe88f31ec1023e00f808e80c7018c802408fa00a261c021408b802a4014045866712c2265441f80388117401437286e900722d1c804406da00a0aac0598eea80d740142a882dd1ec2005c49180432009017620e9005168e40242ed9001083201743f2406382a6010e0938fd8807b00540fc403b802a01b201cc0390fb603648034039807240ac01980150fb6401c23a801b007240ac01a8375172600f441d9225202a00ec8198085271e27c477b403b802a00e4815803d202a1f6c803803506ea199c8ed9041204240e420c85b927c22a5a01cc03b0072089c8034039802a40e4810803506ea199c6e7896100723bdc8c7853b0d1100e601a804300724052021c015087a01aa01dc03b202a00f63ed9007006a0b64820403b807600d43ed90068077410400a903f207240844c085db08ca40cc0628ef68073410481c89e3070e0204127903f0bb602cc819403588ea019400d403183aa43a200ac03d008600e401a87db006200548758f9b04de00ea00ac7db006a00e434e8f9504ee439c25b803103a2010c135801500762a14119846f1d2a06fc44588e70d2a1b6408490ef263e04bc8784043807200d43ed82770062005401d803d03a2010c34e90e71f2a12dc5ea404384ee00c400a90f708de08cc31f81fb221500f60188063007607ac166803901c900ee01e8043002a00c401c803b046211d400d803504ee1a747c290af096e11bc0978e9507720e544458a8d26b5010e01887db007211d4068403d8062018c01384750a6d00ee23a891e8073018c01a80c7002a00e4115803708ea1f6c01d831b01260c9c19681150dee0854001826b05ee21143f88243007a02d4364403d802a098c1b9841524de1b7c0b28eab05d100ee05882f106160c143648b3f0076031c01c806508ea1f6c0188015006e105413f86df17be19a423482430da61b442be87bf162e0ba201dc0c7007211d401a87db002a00dc526836704d60a2413f81150a660c6c0b78b3f018210ac182824323360d8a01cc03908ea1f6c00d805b00a500e623a8035002a00dc01c803d003500e6063803904d6045418d82f105ea0c1412e811a8073031c23a806501be00541158699006a00c452680390076022c286862b0c46010c4228857042a001c687408b8ca61b7429186b50d6e19c43d580dd277d00ee00a803700c609dc52680390076031c23a87db0486019406f822b0d3200d4019867f12f213e42838655008620e442288f910ae495c0fa821504260e6418d833b07820a741318d651d6a0b040f0815b0da20d8436c928710f64a3440d927306424d1c17f404392c2049c7e7821b01fd00ee243844b089200cc283809f1d9900e6063806504ee005401b8039090e00cc33f8cd7257a15d42bc848d0a6225343694039802a00dc06384750fb6090c526822b00ca1a6401a8277007219a40cc805700761a84369829d042621144b08043024a0cac8124043836a3a9a01dc66900ae005411580650d3209dc01d8493172e06d409284e9204900ee1158ba917320a5423381248073005401b80c708ea1f6c1218a4d045600d413b806300861ae435a83b70e6a1b7401c803b0c0a022c5d48b5b138e2b5c5dc8b99011e146c1cf85ed0f96163c472408b8c0a005411580650d32124c24b89c5172e2ec45ac8ad5175e14543e5858f011618842f48f6f1f7225fc378403b80861ad436e8015006e00d439a80c708ea1f6c121822b00ca00c403180af0866175c0b8803b0926125c5d740af80861ad436f803500c61ae41db80c7002a1ea42fd80db053a1b24919816f25e9010e063803504ee00c400a80af09ba191c30085f90bfe1acc36f80db053a48cc17b81450282000c02140db949a09941318003000e35940a293f9074a1532057c0c700ca00c403186530c961b742eb86b301b6098c36986d50cfa02ba06dc03500c60edc00a8037018e11d43ed8243149a019406f822b05520f6c06d846b02f2125c56c817f1721036e20085d91a4d00f6526807d051209fc01e8532818f1f6c43c8031018e036a01ac03500ee046c01ec093280900d63ed8063006a1a7412480350d3a) (q (ReplayFast.packedGroup 6 0x17c419b85a10aca152c05284b1168e37d4084421987ea0bc2108c1b313720e1c30d87c90c4217442f885f311fa12bc185827d07ad083e06c80a5224600648578065225216e42fe8017041e40340ef8923223d083e06c80a5003242bc03285fd001e05bc796420ba3de037a103d0e921ce13c48764155802612dc103815521e21ba432280ff21e616ec743905682ab004c25b8155040d082618880a0840f0474050420380ea042c025800c835315440d441fb81e6088c09f41f984de0bc417a82f706ca07dc90381bc82bf057c09f82ef018d06b62d58f991b42283c88485b9002504762a881078dca0422050c11d215206b487d91130142049c8308b29061e44646dc911b020e176c8824107a226049c830811d21520c3c6dc911b014206b487d80191f3e12dc12d88a91186228c8e091ed114a1fbc2dc8b290326007404d81c9006600e44a1857b02da3c9c07d80948143028488d8013020e444a0fac4630269028688980130dd6102c8829113035a43ec08e90a900d6373c59480a122320aac79341ef823a42a433d841724b2064a0d6c11d044242a208ec1ad220a00cc0f790fb0ce610840be85f5023907be0d691050832444c093906100661d2c7cf857d0326102c009867f03b506b6889827721f6049c83081ad0026106c11b80830862446c79386eb03a506b613b90fb035a44640c981e78ade043a0d6c1e70072049c830827721f600b48778c2f049e06b488d836510c63e7a0f3c27721f613a408041bb8376052a083c127046d033e0f58a23019d010603f841b020d005600a8040814b0054052414b802a052a074c01501d1078600a850a83bf005435141dd802a22220edc0150d25076600a922283af005455141d5802a36ba0e9c0150bdd074600a8c4c837f005452741bd802a296a0ddc015108d06d600a8a82835300541f8419d802a477a0cbc0150a85064600a83ce82ff00542954179802a4e0a0b9c015122105be00a896c82cf00546ee4163802a4d720b0c01525fd057e00a865c82030054080415d802a4f820acc0150cb5051600a83c282830054516413f802a4b6209bc015149104d600a8980826300548f0412d802a079a094c015081d049600a8908823f00548e3411b802a489a08ac015198d043e00a93b8821300544754105802a478a07fc01523ad03de00a825e81e700545c940e5802a23ba06fc01511d1037600a91a081b7005424d40d5802a1272068c015093d02fe00a877a816b005412a40b3802a094a02ac08f0fd500b61a29112804f00543624013a216004c01690f68027009c00990a4804f009c05a80552201009e01386eb0dd2444411d910e804f005401380b3220224a448440b38e66009e88680270166440205ac733221a02ce05990a5003a02d2059c0b3016b02d454840b3805a43dc0088f230aa21bb4059899b221d02d605a8a0b1f3636e488886e5134e43ac0098a25214902d64918015061e429417b86e51f3602d4791938f010208e487540b5805a43dc18790a505ee154461d40b3817e009e88580b304d6049c02a8027037a3e6c137864d21d502ce88680b3002a034441d81f3045207dc17b80b5002205b44368a1881a3005488680b31725031e00a8c7a816b442c02ac0151e4611944c0910f04762d1c17187d9221900b68858015118e443402a910f0dc200b447788f10ce602d49c7847924d2152c3d7822105ee248205ac015118e443402a910f0dc22e4c41d8f230026429405a82331caa3e6c9de826b21d619345484055a21619cc063805501a1031e0d480c681a316c48754055918e443488586e5044242947918055144a02d47cd40c7805a443c19a81dc805b005488591010ade231c88680c71e46197418d871d082e00b42d640c7802a442c880856f118e443437289cc80ab08ec88840138442004a016c0152202442c6fc89108027004c4ca910c8027442c00a80b30dda43dc2a8805506d20c5c6268f2300260e8c0164055802a02cc17b8055221e15f44849100817f15f48804019803201d40d9830f09ae082419b820b06ba0a341bf8b1d05d902d600a90a5046619cc39884d908be442c3728b9300c620ec36c8e5504d61ad2059c6e52215003e04791b6801b003c006808f88ea023a058c00b27b500260048417083233ac50340af802a48f2054c01523f5027e00a8bd6811f023c04f803f064e02cc178409f8016027c17a82f3065a02a451d82668153106c336808f01aa049c00a809f049e02a4052841b0cda023c06a90b500ca02c204fc0150152029420d866d011e035420c80af013e42d4896913500ca45042df80b1066a0da4955838f0c6a0fec9fe80b50ace32a480940b1802a106c0529135228216fc6fa91d7096202c2057c0090016003c1be8373082a045c13e826502da1332054c41b0cda023c06a87db0152006c01c803f024e02ba058c0090016003c0b6886b016102be00a87db0012105c20c841b001e43e4881910b09d205b443580af114647bc8e080bf1c4e10a422f854b143230cc0a140bf8016003c25880b1853202ec05f8117037502be00a800902da21ac3ed841b2216106488184e90016003c24f849b204e12c43d28299015d02a620d866d011e035409380b1018e10241fd80a9056203441788299001e04b435740a98fb6106c885841721f210241fd841900160b5c317882b0c9e) (ReplayFast.packedGroup 6 0x4c00c8fa3096e02d4795818304de0f5487940b580323e8c0658013016a44240d981b4816b032c009843d020211948798145016a00e2065c41b030a3e8c0658475215a445c0939065010610c479580e521fe119409a911d031203c487940e5a22e049c832808308ea42b4065843d118e0392065d10902e243cc06584ff029e000c88b819d21fe068c0508127032a41920a7d1090fc6032c42890f2819744240ce90ff034602840db9109033a43fc0c28fa30196442488b8323029d067600f827310ba4192072c73b01c9060e0c187f9106a22340f987170849060e549854b140a026205acea7111a46940ce85ab096e09bc05a860306ca060c0d5932520c9068e88b81850aa2068a0dbc995215906ce374857d223906c600c81b680131b940f74005800a0022043c0d9010d06b6338926a834f1f6c12041a58dca06fa0d1c1072212445c09390650346004c19181d11e55068e0da8fa2830b042c88b40e59e5602840c29108809709cc02580e520c906160839117046627e406f911d23de0612085c12700324192080c46502023e8c25b80f700722934135828517aa42b2080c10109d2042a0bfc2731c0e4192025c4e902fe028408386730095066e372820882e3445c1ea814e82b71f3401c4145a212049c83280191f4612dc08e814501422d1c88e41018202445a0a7c12720c9053687390f9024e0f5482c41498fb6428a0a3c475219504a637780de8247038400d411f800e48ea083c6e50dc6445a037c26f23de079403740f9a206049c00c905a80b301641e440f1866a07e2074c4b70229032626f8097016603e4064829d01e200e2072cbc70071035e0eb80388097075c074400b8066073c0ad400784ee26e40a9838b00322b3c7438007014a01947c28827216642d485b90af0dca12dc084400787162b3c3ed8e87003236e417b89b90142001c85090f921ce3e5c372820b1081001e003838b0fb63a1c05081530026002c00c8db9259a0bdc4dc84b7052a3e7406b879300961eca06bc78f0f12047c35883d905c2114a025c7db1d0e028400c81530026001c25b8f9d0dca23c4072400787162b3c3ed80191d0e02844dc8153002636e417b8007028e035c0cc85ab0f1e1e4c09190ed033e280c09489c30a9606ac0e28f24800f1f6c85090e71f2e210413780d7107220d42d587fb23b6469404c80970ee6291c0d580f909be032414e81a71ffe001c078400b87162b3c3ed8e87003236e417b89b902a612c40258107002602840a390a121ce3e5c420826f01ae20e42d587fb013206ac00541478fb626e40a980131b720bdc1c580d70b561e3c00587930356048c0cf81291f39041e0528065104e42d485b8107215d04a609190ed04de4a3c0a541238aa22e543d940d78fb6035445191ef01ae048c4208f9d02523e5a091c7db033e04a485040d7a1da04a4873404b82a600641cd838b0cd219ac0cc86ad0d521a843c78789073a16ac2e385e70ba6035c4c18db9259a0d3c1a383d9082a054c00c80d707162b3c3ed8e8704860ba414e8123009600d2091c15301ae0e6c25889b90716004c05080d5115a1f7c127875d0b4a006c523820721e1047e35c86b30a5a385a005c38b034e002c18441198026029489540d1a392034205cc013096e06c47ce40ab9e4a3e742be91150816004c25b8a85007224e4238911680eb09ac326402d9576445c03a802d21f101d655d8075222d00b6042841b017200b45a391150dce02aa089d0f9017200b42c5838720be10f400981131f3a022c29f41138172044c01640b98dc602e40a780128217344401c40b98dc6021420d80ab80d625440b44075882e007c46387cd014200e437180750652004a03ac06b23b62a7c027c3d520bd012e18a80198246013c3ed8019036601d4058804b05ee0c1418583130172004c0528637015642cc8909135226e10547988551043e08ac5f140b9899e0be455e819a809706cc03a8017066e042c26782f90172012c0cd410b80ea1f6c02780b10026086c05291208163036411a8012809f02c40278337036601d417888a10c6e0d4c20a40b1809e23f410f85f908120fec19b85a11b7201d408c92f3043202c42f383ef0215046602782f1029a0cda027c1b300ea0c141858637082a087c0278171023201d40d981a3039e115208cc48f009e046430f85e707f60c14085c299126e042a08cc5f30ba20524966404f834a01d408c804f011e10c208cc305036601d42fc84af0c6e0a62027c30b060a06cc03a80171402069418980170232013c2b241198fb6046418980a10032006c2478211034a06cc03a80170cb2157465e84b1023e43e48738f1f0dca294c49190f4823f06942cf859502321f6c01c854b002e0224102811f111a484c0b08923035a440a08cc48f003206cc03a80170422083c450863704360bdc1828415043e12c408c81a50a960a6458a841300350466052848f0422083c10d8313002e06cc45080750c6e0c1420a8223162a00d425c821f096204642d580fe8233088c10188a100ea06cc31b8305082a042c08c801712462c54173821f0e8a068c0e781470a1a4bcc33686d28447228403a81b30c6e0c14148841482930bac0a487c8843f06cc03a8017043d086e03a81b30c6e228400b82f1066e0d4c20a821b043f02e416f84ae843701d40d980d9042208640d18db911fa)))) (q (q (ReplayFast.packedGroup 6 0x3c0e384b70d8d03ee035896101da344411f8ede81d703b47a640e388ea01f609380190599002e020807d0016030e23a8127115e0b32005c6e9041a002c06181e70231030e05280a9883a1ba4000400b814a11d40058065080a42ba005c0a501d6029423a800b00fe4482005c0a508ea002c88f807f94ca07f2005c6e9014a049c02b8a65225233e426f800b11da05b40d885d900222cfc18982ad166501f623a804100fa01fc03d81fc80ff33644a480a508ea083403f912701f642e489c800100ca0a1a03fc66d08ea113a03ec0a508ea01040618f371e9e01f407a876b00fe19b4227407f81b23d040da80e280a71f6c79240418fb601040f4807f00a63d0406c8f2880a7123c0298101014a08b40f881ff0dd201ac6e780f3107615bc0548447053a137c0f9826b27fe049c4768f0082033c8478f8f250dd201ac6e7856f026a111c22f84df069501fe0f487db00fe04040848f2103ea3c92084c07f0fb607a408080a501c23cbc0fa8f3282033d247aa8f29021a1dac01e40fd92c2052a07dd107014a44c2034c28121f9013687c812702bd01260789114802b440c1998de08003002c000804d00323a1c00a81b51f59005604a8475009a006400085b901ba03cc909883b02ba00547c2400b812a000402680fb003211d400590b71f56019425b8048801701ac4b0801908ea08342a8811d0de620fc0e884b708be3e9c76b938f02da238c005806881f711d41068100812b04dc000804d00321f6c7ca84b702aa045487440498c8a04748a2400180021f6c8764001a24644d40268475216a01940c680191f5212dc737804902b203fc084805d0c1216bc288858911ba22dc07e8475216a056425b805d0a2203fc30480f310761fcc06e87f90212026c21e81db09e600040148f33053e03ec17b809482d7049c02b413b8fb604ea026c7db009a04ee02b812701b243b202bc475059901360268057035e04ec3fa90ec827706bc09387f520ad015e0f587db047a0b32026c475059a015c3ce89bd009a01940938fa91166063202bc475059a05ac0b8806501ba010c90987cf024e44d40c68c5309be026c958856700ae117c2be913f08321f9409d913c82e3006c41290b082d711d416680dd01e601ac909883b024e44d485a80652246063400b8a9f058e404c0078f3282bf02ac82c4145907605120adc7db0071054617f85590fce21a2065c0cb1e51053e0a7829b074e091a0a7c3f711a505363718a24828b210449281bc82731f6c00941378fb6439a080c061020104c6148809c817f1e4c05f924501b9044e00d822f1e19042e1148136816709bc0594101a142029485740e391ee33644cf8ee28173285406f409f99220bdc18d81f704c2027a046c0d900410186079883b002900b60168020809f3c2c3758f08805b037c4d48042801b01dc00640218fb600844ca80211582013c01681fc809f00844638021009e00b452c811300950086030801f005a018400182d100960084089804e80c30234336815b004202e403090f8817300b4027808d0026008433480a103aa041c3708389049e4452046c02100c20f2487c4061883a0084030804f005a044c025893907120b4407180770119018600e80a10136018406e81070cea0cc2030c021044243e401680b9009e004c9098161007201f41724021821601846e1802102160284027802d0026049c0809058821704c4030810b273a022400d8a65027104c6030939d214200b4009810b014206a42dc89b90095042e00c8061273a3e0a080c5510dca01ac4b081910402059a06ac0191da901860f5802d03fa26e405081eb0dca013c0168013009616e40ef812700720b340308196815700647cb406189be0adc476404f805a042c1ea8a81024e042c080819f0156013c258867304f2445400f86730c26208c22f84db026e231c050404f820200cc055802d00260404030804f127226e41c4905f055e04c406a404f815600b400981010096013c1b88131918e484c050857d02624452046c08d1f39038e0168013096e33147ce40ab820200cc085824b005a04040a68013083202ac3938f9d096e0f549c7905f00fa023402580e311a24452055c10b033e0404125814d08320f540b580ab20bd042e080802102a104061ea82b881cb12dc08e40d1896e03fa066c0d1088d032e0078fa0815b15f488a402d815a1f6c205802d220502b63ed840b010a0b4402586eb015a0ffc1c380ca8163106c05840cb8836049c058d05b0862074c77f40ad88ea063c042841b05a2012c37580b1247619341c38ccb01e609ac14e82d5100e20ec0fb88af05ee00e40c3801926f628fc05680cd082902c6042848f016102d605a905e811b1f6c01a803900360394009808d107225848ed842502c2036c22f910309be4c8423b80cb21d903963ed8035003610742058abb21da052c4b0808b084902363ed80350072006c06590ed011a2a6c1c4834f05ee07dc1358263068e1b22065c26f02961fec8ed919f02c2026c7929103005206ea05ac0191f39012e05a804b044242b2025c0b5082e032c00980e500964422072c0b5222e03947d1812720ca22ec2be88c70102447404380a121e619fc137816302be08cc2b3939f1e5503960bf80b5a1fe445c05a90ad003a03940d1820881cb032c009810b1f4612dc00e819b022902d688b82bd0196) (q (ReplayFast.packedGroup 6 0x35201ec127001500ce001861701120132001c003001600c637280310141000e015800901e6000c005803d00663e5c087853b024900f601090e7047a20bc01e40338fbe0512001c2350056002400580030106253c093845f105e3dcc09a80f120c500ae205800b00260104024802b00961bac2dc8033014219c42c58313167e01442be87148067010402480130056012c02c800b0b721bac2a8803302f22d240824041808210f400581eb003e049c5408019033205f41864059801601040f5809b00b10126009800b0042012202cc01301560b341b782708093012404a405186ca02fc025404180a2012c00580410092008406f840b002602543228673003e12c4134843713d23c72028c00b0082008400380a28093008420c86e50dd2028405e90f08083002c205801300821bac01cc0750095008e13780df027e058c8f783bb05860f8c420400b8072004c20580390026002c7ce800900f2008c050805121f2106c045816918fe039c01e400b8046028401090ed00160122011c02300a243e401090ed03d60dac2a580591f3a052c4b08429096208740d682e1029d0166011879f0ce200e400981311641008e01c80130836008c05081070096002402890f90072004c01090ed144a3e7403c803c80a300e4009841b00a100e601c82a480170084876826f0dc2002a01cc02121da1074015804b00721b9c88a806700a500e601090ed083a00ac025803900b1019e01090ed083a00ac02580390dc6016606e80b5004243b404d825680733924726826f096e052c3fd896123b6026404b84291d4e057406d85e30a2a16242da888324f6178c0a685588057123c0f5806900ea001c166802b1f3a09bc25b814b0ff6476c04c818102b900ae02c807500d204c4033854b06d6028400b8009013a00ac258841f007201cc08880ba807300e42748ac702ce225437a86e123de44542ee824f066a023c169402b813a00240158039011603da015c00f00563c9464c84df014d019e034807500b20024098806709621dbc26f84e902b600ac053809c80cf002410e80a1011605e463e84e90dc2056c097911480b301d403484190596028402c80df006615f404e911513ba3c940b4801102da01bc7ce81170122019c22f810a80b30b2c02c407583d6123c0938007059901a608f90f880bb15f4004405981421b840564053968e028201ac6e50dd60284743804a8063106c011c09b0fc9005625b89e70369002601884750fb600540048365029200d402c802321d209bc48c80c6802b00241b287db0062440c374824f220d002623a803102921f6c01a8059004643a40968009002a08cc790400988ea1f6c01a8059004600c48748149037a214c4b0800921ea09bc88184b7205a10a429e813e801300c43ed9103118e002423a803102921f6c01a805900460104874400b81be04fc8f7800a806302940298023225a1f6c01886eb006a016406c81b5223d00d601a80a50fb603e202cc0231f4e1f6c0528f9880a7029400a802308ea42c4797912d041a00c4375816e806b008c8968127003241a200ac01500a60294011803480a7005423a80232256432403282d922d5005609c87db002900d620d912d024e13148344023804203640118147006a01dc029803500b20084011814700ca04ac18380b680b3008c8b780230042051c03291710dce00d403b8053805a01547a240238042014c3758023021a0f541da402380a61bac01a802108ea008c02c8065024e215409582750599016623a893921a1008e010820d004604cc01a4053806a11d403e841b006a267c01a807708ea006c016841b0312016201ac03507aa11d40fe84752512021420d8053005a016609384311e09014e010810d0dd60ed201ac021028e01948b8803500b24594042841b0042051c0b781c2806b3ef401a80530042051c032917100b305ec0954053896e123c010814700ca45c423a88b301ba03fc16687f90b56186c0d58075013100d655583d520e9008e3748855006a441a005c9251081001600080210016008c3ed8005220e3c8487490a30dd2003c7cc804184de07ea002c0230fb6010400080130016008400286e921e242ac0658053010e43f2029c0fd047d001602980230fb60104000801300160014065806b024e2584166823f14ca43f2002c07f0fb600840078127059a01ec0f38f970396439c850816d0c22058c66c82290009014e00087db00163ca402981f51e3d014e02080230016049c2e782cc8047002c00080410fea004c0298023128e064c050806b12c2016402e8a6507650176010883f00d101664a380a11bf205ca029c04100021fd4009800b1e42003c0298a651bc1014e7cc90f5128e0394050402380463c7c015882100f605d2011cf29034a033a005c0010082014c0078023004201643ed9115002643b47ce90f9096e002c0cf826f00ba1b84373814b0142012c3fd91db013205740c08e8720bd01760cf802121da09bc00984b701ba056409f80ff0ff246940c580c90599002e87c894701421b84045805c8003010423a80a5001603a479990b500ca37d4000912314ca04ea000d135083a0002074c00b008203a407681fe81d303ac07a847501d245bc7a29171001e1b9c7de84b7116603fc16685ab199d03a607580f508ea03ec78b90dd21be003c37380e91f1903ee07a80fb109e) (ReplayFast.packedGroup 5 0x49c00a88ff1da1005e0078027004203d400e8017001211d4015801b005e1cf401183870c9a332c14e82b301e6489410b831b05da203c4ba4023804600843b4801c8057009c01080f5003a0f5444b816f0041008e00b8022803b005c004803700420074032802b010a00b442b87f1034215f403693c700e2071a015c017001215f40158021003a0194164816e8057008400e822b00ca1bb4013816f0c523aa43f8896108de1c3474a8ea7008e179402f892f038d009e00b805c803b005c004847500b6006a00bc02108ea10f42328017003a048c00d90d3056e026c526802709be1b4c01584b7151100ae01b841d08ea08343538487048608c45cb402788ea007400d8a4d002e048c869846505163e3425b811a803b007400b8465004208ac0158c97004e326444a889f0bca1fb48f79225008e0a7c0f982150b1a0cfc37a839902a100ae010801d002e00d42328033084a17940218833053e1bd4115805f008e1fc43f68845112a240c10a844507820cec39285830c1e00aa01ac4650042005c00e8033084a08ac8d587ef232611143bb8047008a08542b385830c1e059418d80350f6e205c3124035818236fa019c22b08ca222c449896123561fbc8c9883b00d611140238215053e07cc37a85830c1e0cfc39283990ae622e417f401d802e1194010801d158608ac0bc868918fa222c30787ef2326011c48182150b0e0cfc1e08725005715cc19087e911a9007600b847500360adc544802108ea006c04d82b7002e048c8698465096e108c08d888b09be239c36986d90b6d005e232801702f2005c232854525cd005e2a084650a7602ba007c475001e00740048035006610740158f0f08ca005c4bd90b70dca05e200bc01d001200cc007802b1e1e119401a8b47026a42e2007c017006a00cc01584750036003c0818f85216612dc054811d21722d1c85b401d88ea005c01a802b035e006c3f181c90ed1005e01a80330056007400b8011035e006c7c28f0f046211bc0f090b3021a42ec37581d103b2077403181270aa20a7425886d9208e34640ab86b4806b00ac23a90b4806700ac0198475215d00ce015847501b206ba018c7db00c2000a015c7db0006019404980608047102c004401f85ee07b40a1813d042a4d34572400b802207dc0bb81f2800707ac005800303fa000c009800b00720064005802b0012000c00f86eb006203cc3ef8013169a00cc71b8e3b009a008c05940338006004c0158009001629bc0f185db00a63e82018c0130042025200fc4170006004c0158009001607ac09382cd003e00d496a80d68007000c015800b006600f401880790112002405881d3157a))) (q (ReplayFast.packedGroup 4 0x4e5c135800a802b00042188f02802302340074005801e0234002800f002228e4007802101ea0004582816f001e000423a80c321810046070800e801b03bc5a38b04800b0014011800e801722040fb4001801e005c00084750016006c006800508ea008c00d400d88ea4d6400d400b8002002c004857d0052003401080f508ea4d6400a803f002205b40d3840324de0bdc18982c90171005642f800880170054000843d0016008c002400b804203d4005801d003e45f481e84e9004201547e784b7028205844cc83ea803f008407a800b003a11d41ea82cd003e00947548a9f09d216fc45280cd2356464c0e640258016008423a83d5059a007c07a8b4705c613a42df83010199007e01080f500da2d1c1ba401d88ea049c1ea82cc801703cc91280df23de01ac4b0801d00420154012801102da002c00f81290452286466a845f07f6100c21381b9015d00560628001804203d400080270dd600547a88189024e013a00ac001004203d401386eb002a3b940938019009d009e000802101ea213c5a381208047501c1534001804211d400080f3244a008c9c6829d05fa084a011c00100463c2401084751e2e01ac8ed80f301ea3d5c76f85df044a3d32011c47500023c5c00ec0df23de008404f89a68003008401d80e10042038c02d80010b62) (q (ReplayFast.packedGroup 3 0x16e400c80d11f05002600d800500f61f6c00090a1033e106c0a990ad0dd6102c00481d3022500163ed8001208a0ad4000c0a5001e0084008800500b6000423a801b01ea00340184005801e008406c800f004211d4002801b00c20004007800b004203d45a380ee801700140078021001203d40008011160a002c247806b100a476c00a915d1382407c54f81df00ae16ac3ba81c127ae034a00ac00f004203d40008011160a03cc005848f08ea001400d812700ae02043aa400b80020044005915102d60f54007400b801e008423a8005003603d40008011160a0214016841b001600540938984801703cc41d84750036) (ReplayFast.packedGroup 1 0x43ed8003000a088400287db082e006c003819f024e2f1c822400781b2001623a87db0002067c85080050012004c00390ad0dd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41086 : (runProg 6 (evenMask 217) (s41086,get4 s41086 0) p41086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h89 h105 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41086 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3384,Z7098,(R u65 Z19 65)⟩,⟨Z927,Z4867,Z927,Z927⟩,⟨(R u96 Z1648 96),Z5464,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6350,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,Z7453,(R u65 Z237 65)⟩,⟨Z1126,Z4978,Z1126,Z1126⟩,⟨Z1859,Z5668,Z1859,Z1859⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6533,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z359,Z3827,Z7597,Z359⟩,⟨(R Z1333 u10 10),Z5178,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u119 Z2017 119),Z5844,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z2968 u50 50),Z6781,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z625 9),Z4736,Z7816,(R u9 Z625 9)⟩,⟨(R u89 Z1505 89),Z5349,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2242,Z6066,Z2242,Z2242⟩,⟨Z3135,Z6945,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7134,(R u65 Z71 65)⟩,⟨(R Z983 u81 81),Z4911,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5508,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z6375 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z281,Z3656,Z7491,Z281⟩,⟨Z1160,Z5013,Z1160,Z1160⟩,⟨Z1899,Z5737,Z1899,Z1899⟩,⟨(R u118 Z2772 118),(R Z6574 u105 105),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z403,Z3859,Z7644,Z403⟩,⟨(R (R Z1383 u11 11) u25 25),Z5225,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u48 Z2050 48),Z5868,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,Z6809,Z3006,Z3006⟩⟩,⟨⟨(R Z665 u73 73),Z4758,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1534 32),Z5378,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),Z6116,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3192 118),Z6969,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3501,Z7171,(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1037 u116 116),Z4931,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5544,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6416,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z299,Z3701,(R Z7524 u105 105),Z299⟩,⟨(R u32 Z1203 32),Z5055,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5773,Z1951,Z1951⟩,⟨(R u119 Z2821 119),(R Z6645 u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3883,(R Z7672 u105 105),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5287,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u9 Z2093 9),Z5974,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3052,Z6846,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4785,Z724,Z724⟩,⟨(R u32 Z1577 32),Z5400,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2317,(R Z6144 u105 105),Z2317,Z2317⟩,⟨(R u119 Z3255 119),Z7007,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z185,Z3540,Z7420,Z185⟩,⟨(R Z1089 u81 81),Z4952,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨(R u112 Z2485 112),Z6458,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z340,Z3761,Z7564,Z340⟩,⟨(R u96 Z1242 96),Z5093,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1978,Z5806,Z1978,Z1978⟩,⟨(R u49 Z2895 49),Z6728,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4512,Z7767,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5322,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2180 74),(R Z6001 u105 105),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3111,Z6888,Z3111,Z3111⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4820,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z5418,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z6316,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,Z7105,(R u65 Z27 65)⟩,⟨(R Z933 u81 81),Z4878,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1652 96),Z5473,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6361,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z247,Z3632,Z7460,Z247⟩,⟨(R u118 Z1130 118),Z4984,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1868 u116 116),Z5692,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2645 52),Z6538,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z377,Z3831,Z7604,Z377⟩,⟨(R u89 Z1338 89),Z5185,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u119 Z2022 119),Z5850,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2985,(R Z6786 u105 105),Z2985,Z2985⟩⟩,⟨⟨Z634,Z4741,(R Z7832 u105 105),Z634⟩,⟨(R u89 Z1510 89),Z5359,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2253 48),(R Z6074 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6950,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R Z7138 u105 105),(R u65 Z118 65)⟩,⟨Z989,Z4916,Z989,Z989⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5514,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6397,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z285,Z3666,Z7498,Z285⟩,⟨(R u119 Z1178 119),Z5023,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1918 u117 117),Z5746,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u118 Z2777 118),Z6596,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z3869,Z7651,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u89 Z1390 89),Z5248,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2065 112),Z5872,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3020 u51 51),Z6816,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z670 u73 73),Z4768,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1548 96),Z5382,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2292,Z6122,Z2292,Z2292⟩,⟨(R u118 Z3204 118),(R Z6975 u105 105),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3510,Z7401,(R Z166 u3 3)⟩,⟨(R Z1041 u116 116),Z4935,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1796,Z5552,Z1796,Z1796⟩,⟨(R u112 Z2473 112),(R Z6421 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z310,Z3708,Z7531,Z310⟩,⟨(R u32 Z1212 32),Z5062,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R u119 Z2831 119),(R Z6652 u105 105),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u75 Z544 75),Z4012,Z7733,(R u75 Z544 75)⟩,⟨(R u32 Z1430 32),Z5304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2104 u33 33),Z5980,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u52 Z3067 52),Z6854,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R Z749 u11 11),Z4794,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1581 32),Z5404,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z6168,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7015,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z189,Z3569,Z7425,Z189⟩,⟨(R (R Z1094 u81 81) u117 117),Z4957,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u52 Z1830 52),Z5620,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2506 113),Z6464,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z345,Z3765,Z7569,Z345⟩,⟨Z1250,Z5107,Z1250,Z1250⟩,⟨Z1990,Z5815,Z1990,Z1990⟩,⟨(R u49 Z2907 49),Z6734,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z590 u11 11),Z4576,Z7774,(R Z590 u11 11)⟩,⟨Z1480,Z5331,Z1480,Z1480⟩,⟨Z2191,Z6026,Z2191,Z2191⟩,⟨Z3115,(R Z6894 u105 105),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4839,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1634 32),Z5423,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z6320,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7081,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3403,Z7110,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z957 u3 3) u17 17),Z4900,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1656 96),Z5481,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6365,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z267,Z3639,Z7467,Z267⟩,⟨(R u118 Z1137 118),Z4994,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1873,Z5713,Z1873,Z1873⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6560,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z382,Z3848,Z7611,Z382⟩,⟨(R u89 Z1342 89),Z5192,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2035 48),Z5859,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2991,Z6796,Z2991,Z2991⟩⟩,⟨⟨Z648,Z4745,Z648,Z648⟩,⟨(R u32 Z1520 32),Z5368,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z6092,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z6957,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3488,(R Z7145 u105 105),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u52 Z999 52),Z4922,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1755,Z5535,Z1755,Z1755⟩,⟨(R u48 Z2457 48),Z6401,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z289,Z3675,Z7503,Z289⟩,⟨(R u119 Z1187 119),Z5035,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1924,Z5751,Z1924,Z1924⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6603 u105 105),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3874,Z7658,(R u74 Z499 74)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5265,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2073 112),Z5954,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3031,Z6821,Z3031,Z3031⟩⟩,⟨⟨(R Z697 u10 10),Z4773,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5387,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,Z6134,Z2306,Z2306⟩,⟨(R Z3232 u55 55),Z6993,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z175,Z3521,Z7408,Z175⟩,⟨(R (R Z1063 u5 5) u17 17),Z4939,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1808,Z5571,Z1808,Z1808⟩,⟨(R u112 Z2477 112),Z6440,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3719,Z7538,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5073,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1962 118),Z5784,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6716,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u75 Z548 75),Z4064,(R Z7741 u105 105),(R u75 Z548 75)⟩,⟨(R u96 Z1444 96),Z5311,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2144,Z5989,Z2144,Z2144⟩,⟨Z3101,Z6862,Z3101,Z3101⟩⟩,⟨⟨Z765,Z4804,Z765,Z765⟩,⟨(R u96 Z1601 96),Z5409,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2342 u105 105),Z6298,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7034,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z193,Z3579,Z7432,Z193⟩,⟨Z1103,Z4965,Z1103,Z1103⟩,⟨(R u52 Z1837 52),Z5631,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6468 u105 105),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z349,Z3773,Z7576,Z349⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5139,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2001 u55 55),Z5830,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2950,Z6739,Z2950,Z2950⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4632,(R Z7781 u105 105),(R u75 (R u74 Z595 74) 75)⟩,⟨(R Z1489 u25 25),Z5336,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2206,Z6048,Z2206,Z2206⟩,⟨Z3120,Z6932,Z3120,Z3120⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4854,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5433,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),(R Z6324 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,Z7086,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3436,Z7117,(R u65 Z67 65)⟩,⟨Z967,Z4905,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5493,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2411 48),Z6370,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3645,Z7486,(R (R Z272 u2 2) u5 5)⟩,⟨(R u118 Z1141 118),Z5008,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5727,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2698 49),Z6569,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z395,Z3854,Z7630,Z395⟩,⟨(R u74 Z1353 74),Z5208,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2044 48),Z5864,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2996 u121 121),Z6804,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z658,Z4749,Z658,Z658⟩,⟨(R u32 Z1530 32),Z5374,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),Z6110,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3181,Z6962,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z158,Z3495,(R Z7155 u105 105),Z158⟩,⟨Z1018,Z4927,Z1018,Z1018⟩,⟨Z1762,Z5540,Z1762,Z1762⟩,⟨(R u48 Z2462 48),Z6410,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z295,Z3686,Z7510,Z295⟩,⟨(R u119 Z1192 119),Z5046,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1933,Z5767,Z1933,Z1933⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6624,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3878,Z7665,(R u74 Z504 74)⟩,⟨Z1413,Z5272,Z1413,Z1413⟩,⟨Z2086,Z5960,Z2086,Z2086⟩,⟨(R Z3047 u121 121),Z6828,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z705,Z4778,Z705,Z705⟩,⟨(R u32 Z1573 32),Z5394,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2312,Z6140,Z2312,Z2312⟩,⟨(R u119 Z3248 119),Z7000,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z179,Z3528,Z7413,Z179⟩,⟨Z1070,Z4944,Z1070,Z1070⟩,⟨Z1814,Z5600,Z1814,Z1814⟩,⟨(R u112 Z2481 112),Z6453,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z330,Z3756,Z7545,Z330⟩,⟨(R u96 Z1235 96),Z5083,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u118 Z1969 118),Z5788,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2840,Z6721,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z558 75),Z4216,(R Z7751 u105 105),(R u75 Z558 75)⟩,⟨(R u96 Z1451 96),Z5318,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2159 u10 10),Z5994,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3106,Z6882,Z3106,Z3106⟩⟩,⟨⟨Z777,Z4812,Z777,Z777⟩,⟨(R u96 Z1605 96),Z5414,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2346 u105 105),Z6304,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3320,Z7069,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3613,(R Z7446 u105 105),(R u65 Z227 65)⟩,⟨(R Z1121 u54 54),Z4969,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1848,Z5647,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6486,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3799,(R Z7590 u105 105),Z353⟩,⟨Z1322,Z5147,Z1322,Z1322⟩,⟨(R u119 Z2009 119),Z5837,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2959,Z6746,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z619 9),Z4732,(R Z7800 u105 105),(R u9 Z619 9)⟩,⟨Z1500,Z5343,Z1500,Z1500⟩,⟨(R u75 Z2233 75),Z6061,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3128,Z6937,Z3128,Z3128⟩⟩,⟨⟨Z920,Z4860,Z920,Z920⟩,⟨(R u96 Z1644 96),Z5442,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6344,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,Z7093,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3385,Z7099,(R u65 Z20 65)⟩,⟨(R Z930 u81 81),Z4868,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1649 96),Z5465,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6353,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R u65 Z238 65),Z3618,(R Z7454 u105 105),(R u65 Z238 65)⟩,⟨Z1127,Z4981,Z1127,Z1127⟩,⟨(R Z1865 u116 116),Z5669,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2615 113),Z6534,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3828,(R Z7598 u105 105),Z360⟩,⟨(R u89 Z1335 89),Z5182,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2018,Z5847,Z2018,Z2018⟩,⟨(R Z2970 u50 50),Z6783,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z628,Z4737,Z7817,Z628⟩,⟨Z1506,Z5353,Z1506,Z1506⟩,⟨(R u48 Z2243 48),Z6068,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z6946,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,Z7135,(R u65 Z115 65)⟩,⟨(R Z985 u81 81),Z4912,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5511,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2432 112),(R Z6376 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z282,Z3661,Z7492,Z282⟩,⟨Z1165,Z5014,Z1165,Z1165⟩,⟨Z1901,Z5739,Z1901,Z1901⟩,⟨(R u118 Z2774 118),(R Z6575 u105 105),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z404,Z3861,(R Z7645 u105 105),Z404⟩,⟨(R Z1385 u11 11),Z5229,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2058 112),Z5869,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3009,Z6810,Z3009,Z3009⟩⟩,⟨⟨(R Z666 u73 73),Z4760,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1535 32),Z5379,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),Z6118,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3193 118),Z6970,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3503,Z7172,(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1038 u116 116),Z4932,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5547,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6417,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z300,Z3703,Z7528,Z300⟩,⟨(R u32 Z1206 32),Z5056,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1953 118),Z5774,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 Z2822 119),(R Z6647 u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3885,Z7685,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5293,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u9 Z2096 9),Z5976,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u52 Z3054 52),Z6847,(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨Z738,Z4789,Z738,Z738⟩,⟨(R u32 Z1578 32),Z5401,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z6160,Z2329,Z2329⟩,⟨Z3260,Z7008,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z186,Z3564,Z7421,Z186⟩,⟨(R (R Z1090 u81 81) u117 117),Z4953,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u52 Z1821 52),Z5616,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u112 Z2487 112),Z6460,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z3762,Z7565,Z341⟩,⟨(R u96 Z1244 96),Z5095,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1981,Z5809,Z1981,Z1981⟩,⟨(R u49 Z2898 49),Z6729,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4552,Z7768,(R u75 (R Z564 u73 73) 75)⟩,⟨Z1463,Z5324,Z1463,Z1463⟩,⟨(R u74 Z2182 74),(R Z6002 u105 105),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3112,Z6891,Z3112,Z3112⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4824,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5420,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z6317,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R Z7075 u105 105),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3395,Z7106,(R u65 Z30 65)⟩,⟨(R Z934 u81 81),Z4882,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1653 96),Z5474,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6362,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z261,Z3633,(R Z7461 u105 105),Z261⟩,⟨(R u118 Z1131 118),Z4990,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1869 u116 116),Z5702,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2646 52),Z6540,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z378,Z3842,(R Z7605 u105 105),Z378⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5186,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u119 Z2023 119),Z5851,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2987,Z6792,Z2987,Z2987⟩⟩,⟨⟨(R u9 Z637 9),Z4742,Z7852,(R u9 Z637 9)⟩,⟨(R u89 Z1511 89),Z5360,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2254 48),(R Z6075 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3154 u121 121),Z6951,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3460,Z7142,(R u75 (R u65 Z125 65) 75)⟩,⟨Z992,Z4917,Z992,Z992⟩,⟨Z1749,Z5520,Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z6398,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z286,Z3668,Z7499,Z286⟩,⟨(R u119 Z1181 119),Z5028,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1920 u117 117),Z5747,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u118 Z2778 118),Z6600,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3870,Z7652,(R u74 Z496 74)⟩,⟨(R u75 Z1394 75),Z5253,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2067 112),Z5879,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3021 u51 51),Z6817,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z671,Z4769,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5383,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨Z3207,Z6979,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z172,Z3512,Z7402,Z172⟩,⟨Z1042,Z4936,Z1042,Z1042⟩,⟨Z1797,Z5559,Z1797,Z1797⟩,⟨(R u112 Z2474 112),(R Z6422 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z320,Z3710,(R Z7532 u105 105),Z320⟩,⟨(R u32 Z1215 32),Z5065,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1958 118),Z5778,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2832 119),Z6704,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u75 Z545 75),Z4032,(R Z7734 u105 105),(R u75 Z545 75)⟩,⟨(R u32 Z1431 32),Z5305,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2136,Z5981,Z2136,Z2136⟩,⟨Z3075,Z6855,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z761 75),Z4796,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1582 32),Z5405,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z6293,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7019 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z190,Z3572,Z7426,Z190⟩,⟨Z1095,Z4958,Z1095,Z1095⟩,⟨Z1831,Z5624,Z1831,Z1831⟩,⟨(R u113 Z2509 113),(R Z6465 u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z346,Z3767,Z7570,Z346⟩,⟨(R u89 Z1281 89),Z5108,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z1992,Z5816,Z1992,Z1992⟩,⟨(R u49 Z2910 49),Z6735,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R Z591 u10 10),Z4580,Z7775,(R Z591 u10 10)⟩,⟨Z1481,Z5332,Z1481,Z1481⟩,⟨Z2192,Z6030,Z2192,Z2192⟩,⟨Z3117,Z6898,Z3117,Z3117⟩⟩,⟨⟨Z883,Z4848,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5424,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),(R Z6321 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3432,(R Z7111 u105 105),(R u65 Z64 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4902,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5483,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6366,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3641,(R Z7471 u105 105),(R (R Z268 u2 2) u5 5)⟩,⟨Z1138,Z4995,Z1138,Z1138⟩,⟨Z1874,Z5714,Z1874,Z1874⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z6561,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z385,Z3849,(R Z7615 u105 105),Z385⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5193,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2038 48),Z5861,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2993 u121 121),Z6797,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z652,Z4746,Z652,Z652⟩,⟨(R u32 Z1521 32),Z5369,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z6094,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,Z6958,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3489,Z7149,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u52 Z1005 52),Z4923,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1757,Z5537,Z1757,Z1757⟩,⟨(R u48 Z2458 48),Z6402,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z292,Z3677,Z7504,Z292⟩,⟨Z1188,Z5036,Z1188,Z1188⟩,⟨Z1925,Z5752,Z1925,Z1925⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6604 u105 105),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3875,Z7659,(R u74 Z501 74)⟩,⟨(R u89 Z1401 89),Z5266,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2074 112),Z5955,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3032,(R Z6822 u105 105),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z702 74),Z4774,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1559 96),Z5389,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2307,Z6136,Z2307,Z2307⟩,⟨Z3234,(R Z6994 u105 105),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z176,Z3524,Z7409,Z176⟩,⟨(R (R Z1065 u5 5) u17 17),Z4940,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1810,Z5581,Z1810,Z1810⟩,⟨(R u112 Z2478 112),Z6442,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3722,(R Z7539 u105 105),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5078,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1966 118),Z5785,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6717,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u75 Z555 75),Z4068,Z7745,(R u75 Z555 75)⟩,⟨(R u96 Z1445 96),Z5312,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2150,Z5990,Z2150,Z2150⟩,⟨(R Z3103 u116 116),(R Z6866 u105 105),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 Z767 75),Z4805,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1602 96),Z5410,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2343 u105 105),Z6300,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7035,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3589,Z7433,(R u65 Z221 65)⟩,⟨Z1107,Z4966,Z1107,Z1107⟩,⟨Z1840,Z5633,Z1840,Z1840⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6481,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z350,Z3774,Z7577,Z350⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5140,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2002 u55 55),Z5831,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2952,Z6740,Z2952,Z2952⟩⟩,⟨⟨(R u75 Z599 75),Z4708,Z7794,(R u75 Z599 75)⟩,⟨(R u89 Z1497 89),Z5337,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2212 u11 11),Z6050,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3121,Z6933,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4857,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5434,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2376 112),Z6338,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3437,Z7128,(R u65 Z68 65)⟩,⟨Z968,Z4906,Z968,Z968⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2428 112),Z6372,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z275,Z3647,Z7487,Z275⟩,⟨Z1142,Z5009,Z1142,Z1142⟩,⟨(R (R Z1894 u5 5) u33 33),Z5728,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2699 49),Z6570,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z398,Z3855,Z7631,Z398⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2997 u121 121),Z6805,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z659,Z4751,Z659,Z659⟩,⟨(R u32 Z1531 32),Z5375,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),Z6112,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3182 u54 54),Z6963,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z159,Z3496,(R Z7156 u105 105),Z159⟩,⟨Z1027,Z4928,Z1027,Z1027⟩,⟨Z1763,Z5541,Z1763,Z1763⟩,⟨(R u48 Z2463 48),Z6411,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z296,Z3688,Z7511,Z296⟩,⟨(R u119 Z1193 119),Z5048,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1942,Z5768,Z1942,Z1942⟩,⟨(R u119 Z2818 119),Z6625,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 Z505 74),Z3879,Z7666,(R u74 Z505 74)⟩,⟨(R u32 Z1414 32),Z5274,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2087 9),Z5970,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3048 u121 121),Z6839,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4779,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1574 32),Z5396,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2313,(R Z6141 u105 105),Z2313,Z2313⟩,⟨(R u119 Z3251 119),Z7001,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z180,Z3531,Z7414,Z180⟩,⟨Z1071,Z4945,Z1071,Z1071⟩,⟨Z1815,Z5601,Z1815,Z1815⟩,⟨(R u112 Z2482 112),Z6454,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z333,Z3758,(R Z7549 u105 105),Z333⟩,⟨(R u96 Z1236 96),Z5085,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1970 118),Z5791,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6722,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4236,(R Z7752 u105 105),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5319,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2162 u10 10),Z5996,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3107,Z6883,Z3107,Z3107⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4815,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1606 96),Z5415,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2347 u105 105),Z6310,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3322,Z7070,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3614,Z7450,(R u65 Z231 65)⟩,⟨Z1122,Z4970,Z1122,Z1122⟩,⟨Z1851,Z5649,Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z6488,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3800,Z7594,Z354⟩,⟨Z1325,Z5148,Z1325,Z1325⟩,⟨Z2014,Z5840,Z2014,Z2014⟩,⟨Z2962,Z6747,Z2962,Z2962⟩⟩,⟨⟨Z621,Z4733,(R Z7801 u105 105),Z621⟩,⟨Z1502,Z5344,Z1502,Z1502⟩,⟨(R u75 Z2234 75),Z6062,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3130,(R Z6939 u105 105),Z3130,Z3130⟩⟩,⟨⟨Z923,Z4861,Z923,Z923⟩,⟨(R u96 Z1645 96),Z5455,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),Z6346,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,Z7094,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3388,(R Z7100 u105 105),(R u65 Z23 65)⟩,⟨(R Z931 u81 81),Z4870,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1650 96),Z5466,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6354,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7458,(R u65 Z239 65)⟩,⟨(R u118 Z1128 118),Z4982,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1866,Z5671,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6535,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z3829,Z7602,Z372⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5183,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u119 Z2019 119),Z5848,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2971 u50 50),Z6784,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z4738,(R Z7830 u105 105),(R u9 Z630 9)⟩,⟨Z1508,Z5354,Z1508,Z1508⟩,⟨(R u48 Z2248 48),Z6070,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z6947,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3455,Z7136,(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z986 u81 81),Z4913,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5512,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6392,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z283,Z3663,Z7493,Z283⟩,⟨(R Z1173 u55 55),Z5020,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1906,Z5744,Z1906,Z1906⟩,⟨(R u118 Z2775 118),(R Z6576 u105 105),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z405,Z3866,Z7649,Z405⟩,⟨(R u89 Z1388 89),Z5230,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2061 112),Z5870,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3015,(R Z6811 u105 105),Z3015,Z3015⟩⟩,⟨⟨(R Z667 u73 73),Z4762,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1546 96),Z5380,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),Z6120,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3201 118),Z6972,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3505,Z7398,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1039 u116 116),Z4933,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5548,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6418,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z308,Z3704,Z7529,Z308⟩,⟨(R u32 Z1209 32),Z5057,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5775,Z1954,Z1954⟩,⟨(R u119 Z2823 119),(R Z6648 u105 105),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3886,Z7686,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5298,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u9 Z2099 9),Z5977,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u52 Z3060 52),(R Z6849 u105 105),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R Z747 u11 11),Z4790,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1579 32),Z5402,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨Z3264,(R Z7009 u105 105),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3566,Z7422,Z187⟩,⟨(R (R Z1091 u81 81) u117 117),Z4955,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1822,Z5617,Z1822,Z1822⟩,⟨(R u49 Z2499 49),Z6461,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z342,Z3763,Z7566,Z342⟩,⟨(R u96 Z1245 96),Z5101,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1984,Z5810,Z1984,Z1984⟩,⟨(R u49 Z2901 49),Z6730,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z565,Z4560,(R Z7769 u105 105),Z565⟩,⟨Z1466,Z5328,Z1466,Z1466⟩,⟨(R Z2183 u105 105),Z6020,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3113,Z6892,Z3113,Z3113⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4825,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5421,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),Z6318,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7079,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3397,Z7108,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z936,Z4896,Z936,Z936⟩,⟨(R u96 Z1654 96),Z5476,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6363,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z262,Z3635,Z7465,Z262⟩,⟨Z1133,Z4992,Z1133,Z1133⟩,⟨(R Z1870 u116 116),Z5704,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2647 52),(R Z6542 u105 105),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z379,Z3843,Z7609,Z379⟩,⟨(R u89 Z1340 89),Z5189,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2025,Z5854,Z2025,Z2025⟩,⟨Z2988,Z6793,Z2988,Z2988⟩⟩,⟨⟨Z646,Z4743,Z646,Z646⟩,⟨Z1512,Z5362,Z1512,Z1512⟩,⟨(R u48 Z2255 48),(R Z6076 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3155 u117 117),(R Z6952 u105 105),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z7143,(R u65 Z126 65)⟩,⟨(R u52 Z993 52),Z4918,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1750,Z5522,Z1750,Z1750⟩,⟨(R u112 Z2437 112),Z6399,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z287,Z3670,Z7500,Z287⟩,⟨(R u119 Z1184 119),Z5029,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1922 u117 117),Z5749,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u118 Z2779 118),(R Z6601 u105 105),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3872,(R Z7653 u105 105),(R u74 Z497 74)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5260,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2070 112),Z5895,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3023 u51 51),Z6819,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z694 u10 10),Z4770,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z5384,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2301,Z6130,Z2301,Z2301⟩,⟨Z3211,Z6981,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z173,Z3517,Z7403,Z173⟩,⟨Z1044,Z4937,Z1044,Z1044⟩,⟨Z1798,Z5565,Z1798,Z1798⟩,⟨(R u112 Z2475 112),(R Z6423 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3713,Z7536,(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1216 32),Z5068,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z5779,Z1959,Z1959⟩,⟨(R u119 Z2833 119),Z6708,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u75 Z546 75),Z4052,Z7739,(R u75 Z546 75)⟩,⟨(R u32 Z1432 32),Z5306,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2139,Z5982,Z2139,Z2139⟩,⟨(R Z3099 u116 116),(R Z6856 u105 105),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u75 Z762 75),Z4799,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1599 96),Z5407,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z6294,Z2337,Z2337⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7020 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z191,Z3575,(R Z7427 u105 105),Z191⟩,⟨Z1100,Z4959,Z1100,Z1100⟩,⟨(R u52 Z1832 52),Z5625,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2513 113),(R Z6466 u105 105),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z347,Z3769,(R Z7571 u105 105),Z347⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5109,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z1995,Z5822,Z1995,Z1995⟩,⟨Z2946,Z6736,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4588,(R Z7779 u105 105),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1482,Z5333,Z1482,Z1482⟩,⟨Z2197,Z6042,Z2197,Z2197⟩,⟨Z3118,Z6899,Z3118,Z3118⟩⟩,⟨⟨Z894,Z4851,Z894,Z894⟩,⟨(R u32 Z1637 32),Z5425,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),(R Z6322 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7083,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3433,Z7115,(R u65 Z65 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4903,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5487,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6367,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3642,(R Z7472 u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨(R u118 Z1139 118),Z5001,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6564,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z389,Z3850,(R Z7616 u105 105),Z389⟩,⟨(R u74 Z1347 74),Z5198,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2039 48),Z5862,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2994 u121 121),Z6798,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z653,Z4747,Z653,Z653⟩,⟨(R u32 Z1522 32),Z5370,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6096,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3165,Z6959,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3491,Z7150,(R u65 Z130 65)⟩,⟨Z1010,Z4924,Z1010,Z1010⟩,⟨Z1759,Z5538,Z1759,Z1759⟩,⟨(R u48 Z2460 48),Z6404,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z293,Z3680,(R Z7505 u105 105),Z293⟩,⟨(R u119 Z1189 119),Z5041,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1929,Z5754,Z1929,Z1929⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6620,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 Z502 74),Z3876,(R Z7660 u105 105),(R u74 Z502 74)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5267,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u112 Z2076 112),Z5956,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3035,Z6826,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z703 74),Z4775,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1560 96),Z5390,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2309,Z6137,Z2309,Z2309⟩,⟨(R Z3235 u55 55),Z6998,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z177,Z3525,Z7410,Z177⟩,⟨(R (R Z1067 u5 5) u17 17),Z4942,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1812,Z5586,Z1812,Z1812⟩,⟨(R u112 Z2479 112),Z6444,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z328,Z3724,Z7543,Z328⟩,⟨(R u96 Z1229 96),Z5079,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u118 Z1967 118),Z5786,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6718,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u75 Z556 75),Z4080,Z7746,(R u75 Z556 75)⟩,⟨(R u96 Z1446 96),Z5313,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z5991,Z2153,Z2153⟩,⟨(R Z3104 u116 116),(R Z6867 u105 105),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 Z768 75),Z4806,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1603 96),Z5411,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2344 u105 105),Z6301,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7036,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3594,Z7444,(R u65 Z225 65)⟩,⟨(R Z1117 u54 54),Z4967,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1845,Z5637,Z1845,Z1845⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6484,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z351,Z3793,Z7588,Z351⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5142,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2004,Z5834,Z2004,Z2004⟩,⟨Z2956,(R Z6741 u105 105),Z2956,Z2956⟩⟩,⟨⟨(R u74 Z605 74),Z4720,Z7795,(R u74 Z605 74)⟩,⟨(R u89 Z1498 89),Z5339,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2224 75),Z6053,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3124,Z6934,Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4858,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5435,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6340,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,(R Z7088 u105 105),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3439,Z7129,(R u74 (R u65 Z69 65) 74)⟩,⟨Z971,Z4907,Z971,Z971⟩,⟨Z1712,Z5505,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6373 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z276,Z3649,Z7488,Z276⟩,⟨Z1148,Z5011,Z1148,Z1148⟩,⟨(R (R Z1896 u5 5) u33 33),Z5729,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2700 49),Z6572,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z400,Z3856,Z7632,Z400⟩,⟨Z1369,Z5213,Z1369,Z1369⟩,⟨(R u48 Z2047 48),Z5866,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2999,Z6806,Z2999,Z2999⟩⟩,⟨⟨Z660,Z4752,Z660,Z660⟩,⟨(R u32 Z1532 32),Z5376,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),Z6113,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3184 u54 54),(R Z6964 u105 105),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z160,Z3498,(R Z7157 u105 105),Z160⟩,⟨Z1029,Z4929,Z1029,Z1029⟩,⟨Z1765,Z5542,Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z6412,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z297,Z3697,Z7522,Z297⟩,⟨(R u119 Z1194 119),Z5049,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z1948 u54 54),Z5770,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u119 Z2819 119),Z6628,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3880,(R Z7670 u105 105),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1418 32),Z5277,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2089,Z5972,Z2089,Z2089⟩,⟨(R Z3049 u121 121),Z6840,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4782,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1575 32),Z5397,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2314,(R Z6142 u105 105),Z2314,Z2314⟩,⟨(R u119 Z3252 119),(R Z7002 u105 105),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z183,Z3533,Z7415,Z183⟩,⟨Z1076,Z4946,Z1076,Z1076⟩,⟨Z1817,Z5608,Z1817,Z1817⟩,⟨(R u112 Z2483 112),Z6456,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z3759,(R Z7550 u105 105),Z334⟩,⟨(R u96 Z1238 96),Z5088,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1972,Z5801,Z1972,Z1972⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6723,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4276,(R Z7753 u105 105),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5320,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2177 74),Z5998,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3108,Z6886,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4816,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1607 96),Z5416,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,Z6312,Z2348,Z2348⟩,⟨Z3326,Z7072,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3615,Z7451,(R u65 Z232 65)⟩,⟨Z1124,Z4971,Z1124,Z1124⟩,⟨Z1853,Z5651,Z1853,Z1853⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6489,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z356,Z3823,Z7595,Z356⟩,⟨(R (R Z1328 u10 10) u25 25),Z5160,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u119 Z2015 119),Z5842,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2965,Z6779,Z2965,Z2965⟩⟩,⟨⟨Z622,Z4734,(R Z7802 u105 105),Z622⟩,⟨(R u89 Z1503 89),Z5345,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u75 Z2235 75),Z6063,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3131,Z6943,Z3131,Z3131⟩⟩,⟨⟨Z925,Z4864,Z925,Z925⟩,⟨(R u96 Z1646 96),Z5456,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6348,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,Z7095,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z7104,(R u65 Z24 65)⟩,⟨(R Z932 u81 81),Z4877,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1651 96),Z5472,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6356,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z244,Z3620,Z7459,Z244⟩,⟨Z1129,Z4983,Z1129,Z1129⟩,⟨(R Z1867 u116 116),Z5690,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2617 113),Z6536,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z374,Z3830,Z7603,Z374⟩,⟨(R u89 Z1337 89),Z5184,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u119 Z2020 119),Z5849,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2984,Z6785,Z2984,Z2984⟩⟩,⟨⟨(R u9 Z631 9),Z4740,(R Z7831 u105 105),(R u9 Z631 9)⟩,⟨(R u89 Z1509 89),Z5356,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2249 48),(R Z6073 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6949,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z7137,(R u65 Z117 65)⟩,⟨(R Z988 u81 81),Z4915,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5513,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6396,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z284,Z3665,(R Z7494 u105 105),Z284⟩,⟨Z1177,Z5021,Z1177,Z1177⟩,⟨Z1912,Z5745,Z1912,Z1912⟩,⟨(R u118 Z2776 118),Z6592,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3868,Z7650,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5242,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2064 112),Z5871,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3018,Z6815,Z3018,Z3018⟩⟩,⟨⟨(R Z669 u73 73),Z4767,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1547 96),Z5381,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z6121,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3202 118),Z6973,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3506,Z7399,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1040 u116 116),Z4934,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5550,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6420,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z309,Z3706,Z7530,Z309⟩,⟨(R u32 Z1210 32),Z5058,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1956 118),Z5776,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 Z2830 119),(R Z6650 u105 105),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u75 Z543 75),Z3976,Z7687,(R u75 Z543 75)⟩,⟨(R u32 Z1426 32),Z5303,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u9 Z2102 9),Z5978,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u52 Z3061 52),Z6853,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨Z748,Z4791,Z748,Z748⟩,⟨(R u32 Z1580 32),Z5403,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2331,Z6164,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7014,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3568,Z7424,Z188⟩,⟨(R (R Z1093 u81 81) u117 117),Z4956,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u52 Z1828 52),Z5618,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6462,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z344,Z3764,Z7568,Z344⟩,⟨(R u96 Z1247 96),Z5106,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1988,Z5813,Z1988,Z1988⟩,⟨(R u49 Z2904 49),Z6733,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4564,Z7773,(R (R Z588 u10 10) u11 11)⟩,⟨Z1475,Z5330,Z1475,Z1475⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z3114,Z6893,Z3114,Z3114⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4828,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5422,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2360 48),Z6319,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7080,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3399,Z7109,(R u65 Z62 65)⟩,⟨Z941,Z4897,Z941,Z941⟩,⟨(R u96 Z1655 96),Z5480,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6364,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z263,Z3637,Z7466,Z263⟩,⟨(R u118 Z1134 118),Z4993,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨(R u52 Z2648 52),(R Z6544 u105 105),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z380,Z3847,Z7610,Z380⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5191,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2032 48),Z5857,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2990,Z6794,Z2990,Z2990⟩⟩,⟨⟨Z647,Z4744,Z647,Z647⟩,⟨Z1516,Z5363,Z1516,Z1516⟩,⟨(R u48 Z2259 48),Z6089,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6956,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z7144,(R u65 Z127 65)⟩,⟨(R u52 Z996 52),Z4921,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1751,Z5534,Z1751,Z1751⟩,⟨(R u48 Z2456 48),Z6400,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z288,Z3672,Z7502,Z288⟩,⟨Z1186,Z5030,Z1186,Z1186⟩,⟨(R Z1923 u117 117),Z5750,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 Z2780 118),(R Z6602 u105 105),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3873,Z7657,(R u74 Z498 74)⟩,⟨(R u89 Z1399 89),Z5263,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2071 112),Z5942,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3025 u51 51),Z6820,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z695,Z4771,Z695,Z695⟩,⟨(R u96 Z1557 96),Z5385,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2303,Z6132,Z2303,Z2303⟩,⟨Z3224,Z6992,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z174,Z3519,(R Z7404 u105 105),Z174⟩,⟨Z1057,Z4938,Z1057,Z1057⟩,⟨Z1799,Z5567,Z1799,Z1799⟩,⟨(R u112 Z2476 112),(R Z6424 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3715,Z7537,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1218 32),Z5072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1960 118),Z5780,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6712,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u75 Z547 75),Z4056,Z7740,(R u75 Z547 75)⟩,⟨(R u96 Z1440 96),Z5309,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2142,Z5984,Z2142,Z2142⟩,⟨(R Z3100 u116 116),Z6861,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u75 Z763 75),Z4803,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1600 96),Z5408,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z6296,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7021 u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z192,Z3578,Z7431,Z192⟩,⟨Z1101,Z4960,Z1101,Z1101⟩,⟨(R u52 Z1834 52),Z5627,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z6467 u105 105),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z348,Z3771,Z7575,Z348⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5133,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z1998 u55 55),Z5825,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2947,Z6738,Z2947,Z2947⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4604,(R Z7780 u105 105),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1486,Z5334,Z1486,Z1486⟩,⟨Z2203,Z6046,Z2203,Z2203⟩,⟨Z3119,Z6900,Z3119,Z3119⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4853,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1638 32),Z5430,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2364 48),(R Z6323 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7085,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3434,Z7116,(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4904,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5489,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2410 48),Z6368,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3644,(R Z7473 u105 105),(R (R Z270 u2 2) u5 5)⟩,⟨(R u118 Z1140 118),Z5004,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1885,Z5724,Z1885,Z1885⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6568,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z391,Z3852,(R Z7617 u105 105),Z391⟩,⟨(R u74 Z1350 74),Z5203,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2041 48),Z5863,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2995 u121 121),(R Z6799 u105 105),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z654,Z4748,Z654,Z654⟩,⟨(R u32 Z1523 32),Z5373,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z6098,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3179 u54 54),Z6961,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z7151,Z141⟩,⟨Z1017,Z4926,Z1017,Z1017⟩,⟨Z1761,Z5539,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z6409,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z294,Z3684,Z7509,Z294⟩,⟨(R u119 Z1190 119),Z5044,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1931,Z5760,Z1931,Z1931⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6622,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3877,Z7664,(R u74 Z503 74)⟩,⟨(R u75 Z1406 75),Z5269,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2084,Z5958,Z2084,Z2084⟩,⟨(R Z3046 u121 121),Z6827,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4777,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1561 96),Z5391,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2311,Z6138,Z2311,Z2311⟩,⟨(R Z3236 u55 55),Z6999,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z178,Z3527,Z7411,Z178⟩,⟨(R (R Z1068 u5 5) u17 17),Z4943,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1813,Z5599,Z1813,Z1813⟩,⟨(R u112 Z2480 112),Z6448,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z329,Z3741,Z7544,Z329⟩,⟨(R u96 Z1232 96),Z5080,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1968,Z5787,Z1968,Z1968⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6719,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u75 Z557 75),Z4172,Z7747,(R u75 Z557 75)⟩,⟨(R u96 Z1450 96),Z5317,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2158 u10 10),Z5992,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3105,(R Z6868 u105 105),Z3105,Z3105⟩⟩,⟨⟨Z774,Z4807,Z774,Z774⟩,⟨(R u96 Z1604 96),Z5413,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z6302,Z2345,Z2345⟩,⟨Z3318,Z7068,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3595,Z7445,(R u65 Z226 65)⟩,⟨(R Z1119 u54 54),Z4968,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1846,Z5642,Z1846,Z1846⟩,⟨(R u113 Z2556 113),Z6485,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z352,Z3794,Z7589,Z352⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨(R u119 Z2006 119),Z5836,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2958,Z6745,Z2958,Z2958⟩⟩,⟨⟨Z618,Z4728,Z7796,Z618⟩,⟨(R u89 Z1499 89),Z5342,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u75 Z2225 75),Z6054,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3125,Z6936,Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4859,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5436,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6342,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3373,Z7092,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3451,(R Z7130 u105 105),(R u74 (R u65 Z70 65) 74)⟩,⟨Z972,Z4910,Z972,Z972⟩,⟨Z1723,Z5507,Z1723,Z1723⟩,⟨(R u112 Z2430 112),(R Z6374 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z277,Z3651,Z7489,Z277⟩,⟨Z1159,Z5012,Z1159,Z1159⟩,⟨(R (R Z1897 u5 5) u33 33),Z5731,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2771 118),(R Z6573 u105 105),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z401,Z3857,Z7643,Z401⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨(R u48 Z2048 48),Z5867,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3005,Z6808,Z3005,Z3005⟩⟩,⟨⟨Z664,Z4754,Z664,Z664⟩,⟨(R u32 Z1533 32),Z5377,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),Z6114,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u118 Z3189 118),Z6968,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z161,Z3500,Z7170,Z161⟩,⟨Z1036,Z4930,Z1036,Z1036⟩,⟨Z1770,Z5543,Z1770,Z1770⟩,⟨(R u48 Z2465 48),Z6414,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z298,Z3699,Z7523,Z298⟩,⟨Z1195,Z5053,Z1195,Z1195⟩,⟨(R Z1950 u54 54),Z5771,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u119 Z2820 119),(R Z6644 u105 105),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3881,(R Z7671 u105 105),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5280,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2090 9),Z5973,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z3051 u121 121),(R Z6841 u105 105),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z721,Z4784,Z721,Z721⟩,⟨(R u32 Z1576 32),Z5398,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2315,(R Z6143 u105 105),Z2315,Z2315⟩,⟨(R u119 Z3254 119),Z7006,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z184,Z3536,(R Z7416 u105 105),Z184⟩,⟨Z1082,Z4951,Z1082,Z1082⟩,⟨Z1818,Z5609,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6457,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z336,Z3760,(R Z7551 u105 105),Z336⟩,⟨(R u96 Z1241 96),Z5092,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1977,Z5804,Z1977,Z1977⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6724 u105 105),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4404,Z7766,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5321,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2178 74),Z6000,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3109,Z6887,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4817,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1608 96),Z5417,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z6314,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3616,Z7452,(R u65 Z233 65)⟩,⟨(R u118 Z1125 118),Z4972,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1857,Z5665,Z1857,Z1857⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6492,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z357,Z3826,Z7596,Z357⟩,⟨(R (R Z1330 u10 10) u25 25),Z5167,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2016,Z5843,Z2016,Z2016⟩,⟨(R Z2967 u50 50),Z6780,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z624 9),Z4735,Z7815,(R u9 Z624 9)⟩,⟨(R u89 Z1504 89),Z5346,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2236 u105 105),Z6064,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3134,Z6944,Z3134,Z3134⟩⟩,⟨⟨Z926,Z4865,Z926,Z926⟩,⟨(R u96 Z1647 96),Z5457,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6349,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3382,Z7097,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41086 ok41086)
