import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s32681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342675) (lf 1044946175365283878) (lf 90117)) (node (lf 1071961176731410574) (lf 6715371534432717832222) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 990906280989769868) (lf 1157560353694859278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735759) (lf 9002686725987477143566) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11745239183) (lf 8043483056850111528976) (lf 9076743947946906239044) (lf 11745239183)) (node (lf 65424633258007) (lf 6715425583125804515368) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 11141390374) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 1071972169565224974) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194837147) (lf 7895963151853741735960) (lf 137455329984628) (lf 120407194837147)) (node (lf 4094074925) (lf 8043681231726390607918) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139091) (lf 130855977885778) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204310388927) (lf 9076743922658138800150) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1324087980348211239) (lf 6198817663272125448220) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 11953868503918762827780) (lf 9372062998708729348180) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 729121) (lf 6125057699778824273932) (lf 729121) (lf 729121)) (node (lf 3408159) (lf 909824992269975588) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2751602693) (lf 3342697) (lf 1108016361357885478) (lf 2751602693)) (node (lf 16174686381) (lf 8043564129339985739806) (lf 16174686381) (lf 16174686381)) (node (lf 131406606491851) (lf 1098966829831716886) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192074449) (lf 909817294212071438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147990681) (lf 7895990169053459496976) (lf 115462009143366) (lf 12147990681)) (node (lf 135801968320663) (lf 9371765736944066543656) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 17248436274) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 1126035156303265806) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14832345243) (lf 7822203197156533583896) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 16375881844) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 9076536759274302636058) (lf 3219847) (lf 3219847))) (node (node (lf 7046766631) (lf 6420223628153316507676) (lf 7046766631) (lf 7046766631)) (node (lf 118211393167559) (lf 693631317086257164) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 7231925394598193938444) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309867) (lf 108862657576996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 221195) (lf 3342711) (lf 1044946176170590258) (lf 221195)) (node (lf 133053390684339) (lf 8043618172535514284062) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448521) (lf 945844442769276954) (lf 14027448521) (lf 14027448521)) (node (lf 16309182643) (lf 9076545759876487626766) (lf 16309182643) (lf 16309182643))) (node (node (lf 1252047979033067543) (lf 6198808653873847435288) (lf 14094516306) (lf 1252047979033067543)) (node (lf 12416639157) (lf 9150512894450206359592) (lf 12416639157) (lf 12416639157)) (node (lf 8191327264458147414166) (lf 1107993271278157892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204713140411) (lf 1071946881334280214) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 86441664369572614550798350) (lf 8043600154838469885976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 9150548930943806783542) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 5682236762817187397644) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 9002893898167406329882) (lf 3211529) (lf 3211529))) (node (node (lf 1044936280432255140) (lf 7895990175650529263644) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 128106595147973) (lf 9395511308) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 8560181039900245147660) (lf 16577847527) (lf 16577847527)) (node (lf 3359035) (lf 9076743930354720194596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112160656195725) (lf 3383707) (lf 1108016362163191858) (lf 112160656195725)) (node (lf 134702591025317) (lf 8043744273325080887326) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055269994707) (lf 945846092506480676) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641205973) (lf 9002893891570336563214) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 7822131139562495524888) (lf 16778936402) (lf 1269787)) (node (lf 138001394393243) (lf 9150485875051465343020) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 137452242346054) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245789) (lf 107762206408726) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 9371846792941266337816) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 9298140900131284402234) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 7305586270103599759372) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 134150754304026) (lf 3277079) (lf 3277079))) (node (node (lf 846773498580074636) (lf 9297996768450533867548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14631420107) (lf 1157522970298957838) (lf 14631420107) (lf 14631420107)) (node (lf 128108608430249) (lf 127552744914956) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211591) (lf 7305712385186817523750) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 565253) (lf 3359067) (lf 1107996570148585510) (lf 565253)) (node (lf 7583703087) (lf 7822176178857304195102) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 738678859641421846) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773452463) (lf 6125012664882062114830) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927837191354318991) (lf 7379409277394614468624) (lf 134153572876356) (lf 927837191354318991)) (node (lf 93696104730989123407855638) (lf 7896017203845363302440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368581) (lf 1098969579348983846) (lf 14564368581) (lf 14564368581)) (node (lf 1684415537855774774) (lf 127552879132686) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983952629915) (lf 9297915701458217795608) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107757) (lf 9298122879135705120814) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 137453047652434) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 134150485868566) (lf 2105473) (lf 2105473))) (node (node (lf 100617059377319) (lf 6715326497336932417564) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 9372026973210245202010) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827025) (lf 909817294077853708) (lf 1827025) (lf 1827025)) (node (lf 3227941) (lf 9002812838871671652388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751668241) (lf 3441009) (lf 1126035157913878566) (lf 2751668241)) (node (lf 1466419) (lf 6863008537417445982238) (lf 1466419) (lf 1466419)) (node (lf 122609439662223) (lf 137449759227926) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011731607728) (lf 1071946880797409294) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12080873624) (lf 8043618164838932889616) (lf 9003056051943247773766) (lf 12080873624)) (node (lf 9076626847213796245654) (lf 7896044225443127574568) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 1157560356110778418) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 7748326147769501958166) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 9297942723055982067736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 9150422830154240180278) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 2048161) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 91269800181786) (lf 3285391) (lf 3285391))) (node (node (lf 97318121824421) (lf 7379454319987958022172) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430052551) (lf 1157515273583230988) (lf 14430052551) (lf 14430052551)) (node (lf 16242229476) (lf 8560090967907697573900) (lf 16242229476) (lf 16242229476)) (node (lf 3506477) (lf 1126008769500200996) (lf 3506477) (lf 3506477)))) (node (node (node (lf 15944059559941) (lf 3449251) (lf 1107996570953891890) (lf 15944059559941)) (node (lf 64324987412517) (lf 9371783745845017919518) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 130852689494042) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 909824990793580558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171548823) (lf 7600761203478323494936) (lf 137454524383336) (lf 118208171548823)) (node (lf 12416622761) (lf 9150548923247225389096) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 1157540566243360838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204578660539) (lf 7305658333195195957270) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8191075032088930599054) (lf 9371765728147973521432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9372062982216054931510) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 7231763265011608305676) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 108861986488346) (lf 3244301) (lf 3244301))) (node (node (lf 3959791627) (lf 6863008536317934354460) (lf 3959791627) (lf 3959791627)) (node (lf 128107668906181) (lf 1098966829160628236) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 9076689873965052117004) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9076843009546522525732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171471) (lf 3506559) (lf 1071965576119238724) (lf 1171471)) (node (lf 16443154597) (lf 8855419026968287068190) (lf 16443154597) (lf 16443154597)) (node (lf 48933972369477) (lf 130852890877988) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664461493) (lf 108861181181966) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 32437539397643) (lf 9150296712871999160344) (lf 16779116648) (lf 32437539397643)) (node (lf 138001260109979) (lf 7379508373079091216430) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885013) (lf 1654817) (lf 16711885013) (lf 16711885013)) (node (lf 1153060609204125884) (lf 909835986446893078) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1315079681447600132) (lf 7896134288639582126104) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548449) (lf 9150539933640156676168) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 1071939184081682444) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 1108016360552579098) (lf 3424537) (lf 3424537))) (node (node (lf 103365704188044) (lf 9150485866255372320796) (lf 103365704188044) (lf 103365704188044)) (node (lf 12249052440094493409292) (lf 1157532865903755278) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 128108474212521) (lf 16778362892) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342663) (lf 7748515307749944885286) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1237135) (lf 3440993) (lf 127554489745446) (lf 1237135)) (node (lf 3288670225) (lf 6420241643651337650206) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300615) (lf 882794047717539862) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144046262788341934) (lf 7748326143371455447054) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288473615) (lf 8043492064049366286352) (lf 137454926987332) (lf 3288473615)) (node (lf 135802102669479) (lf 6863008542915004121128) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 137450094862374) (lf 16443416773) (lf 16443416773)) (node (lf 140204310421719) (lf 15973072910) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 51129237069837) (lf 7600833261072361553944) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 9372062977818008420398) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 141303217979496) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 137454926610454) (lf 1056881) (lf 1056881))) (node (node (lf 15503532199) (lf 7600770212876601507868) (lf 15503532199) (lf 15503532199)) (node (lf 125358017413317) (lf 9372081032898448162936) (lf 125358017413317) (lf 125358017413317)) (node (lf 1810641) (lf 1071946880663191564) (lf 1810641) (lf 1810641)) (node (lf 3162407) (lf 7748515306650433257508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989885655154692) (lf 3539313) (lf 8560172053591711318066) (lf 1188989885655154692)) (node (lf 168229171789875) (lf 8855256897381701435422) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465225) (lf 801725399423000602) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 6567788565847425204238) (lf 16846332147) (lf 16846332147))) (node (node (lf 116560313417880) (lf 7896125277042280857616) (lf 135253218738246) (lf 116560313417880)) (node (lf 3825655861) (lf 7822320299542938452008) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1157533969039278148) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445145505848) (lf 9002704744784033169430) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915351) (lf 7600869289869380583448) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 8855337975369133785142) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 141303754899574) (lf 8389369933) (lf 8389369933)) (node (lf 3350935) (lf 7748434236359582302234) (lf 3350935) (lf 3350935))) (node (node (lf 128105521160359) (lf 9150341751067296202780) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575865450695) (lf 801717708143345676) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16443547845) (lf 9076599801972504543244) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 130855441039396) (lf 3195187) (lf 3195187)))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 1071972171981144114) (lf 42334217805837)) (node (lf 101716973740197) (lf 7896107270340352737310) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157846528083) (lf 137449759260698) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675405039931916340) (lf 1071954577378918414) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12282224791) (lf 6346391613663047041048) (lf 2048202) (lf 12282224791)) (node (lf 16711622825) (lf 7895990184446622285868) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 17248600134) (lf 5973401625) (lf 5973401625)) (node (lf 1135045111048782010) (lf 7231925400095752077334) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1318945) (lf 8043618169236979400728) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 8043681238323460374586) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 8559928838321111941132) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 13557252122) (lf 3375377) (lf 3375377))) (node (node (lf 385035) (lf 9371765730346996776988) (lf 385035) (lf 385035)) (node (lf 1044953874296258756) (lf 137449759145996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642313) (lf 13557137420) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 135250937036836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43432789811215) (lf 7379382255796850196496) (lf 13557596228) (lf 43432789811215)) (node (lf 31339772796951) (lf 9372026940224896368670) (lf 31339772796951) (lf 31339772796951)) (node (lf 12544308438262711230546) (lf 882796797234806822) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040563618513076) (lf 1126008768023805966) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 50029859659787) (lf 6420223625954293252120) (lf 1126035162343063656) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 9150404811357684154414) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711884953) (lf 15973564577) (lf 16711884953) (lf 16711884953)) (node (lf 14093889002893308837950) (lf 945866982489210902) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125906229502117) (lf 9371873814539030609944) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 9372026963314640552008) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 6567734521552385032204) (lf 17114587295) (lf 17114587295)) (node (lf 3244315) (lf 7231871364596804927524) (lf 3244315) (lf 3244315))) (node (node (lf 4228243471) (lf 8043708243428550230044) (lf 4228243471) (lf 4228243471)) (node (lf 114912724082829) (lf 1044923633766301710) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835670185) (lf 6124994650483552600078) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490125) (lf 1126007670122774566) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1630359) (lf 3539297) (lf 134151559610406) (lf 1630359)) (node (lf 11879702673) (lf 6715398556030482104350) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 1157552657650221078) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 9002704740385986658318) (lf 1974385) (lf 1974385))) (node (node (lf 792721505079378060) (lf 6715389541134645952528) (lf 13557612614) (lf 792721505079378060)) (node (lf 135801968418983) (lf 7896026211044618059816) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 111062621102130) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 1099009160492515342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280076) (lf 6862972505321892069400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 7822320306140008218676) (lf 16980091061) (lf 16980091061)) (node (lf 138003407790235) (lf 137454524047464) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105585) (lf 7305649328194964455450) (lf 2105585) (lf 2105585))) (node (node (lf 26940786663461) (lf 8855148809891132719132) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468220762757857351) (lf 1157503178955145228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 6567788564747913576460) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 9076680879959936892964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1812045835) (lf 3211639) (lf 1126007670928080946) (lf 1812045835)) (node (lf 133603213615283) (lf 7527109338470707314718) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965257) (lf 882794047985975322) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 7748380186566983991310) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 9372026932528314974224) (lf 137454927003718) (lf 47832447000599)) (node (lf 8120639541) (lf 9298059825442386935848) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 1044942876494856260) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 7305649325995941199894) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882882575) (lf 7527091320773662916632) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325103) (lf 7896134305132256542774) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 137455328985121) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 7748515301152875118618) (lf 3514795) (lf 3514795))) (node (node (lf 8560118009301034123428) (lf 8043555121041219354652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 891801246301208588) (lf 7047028807) (lf 7047028807)) (node (lf 16040927463) (lf 107761535320076) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 8560235096289913225252) (lf 3391797) (lf 3391797)))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 15973367858) (lf 95118293082253)) (node (lf 12148170917) (lf 8043699237328807100446) (lf 12148170917) (lf 12148170917)) (node (lf 185823505596499) (lf 882795695575695396) (lf 185823505596499) (lf 185823505596499)) (node (lf 134706483601589) (lf 7748515294555805351950) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 6862900447727854010392) (lf 127557442535506) (lf 1253401)) (node (lf 4228341787) (lf 8043618180232095678508) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 1107994367903711265) (lf 8120901705) (lf 8120901705)) (node (lf 1711438235534524476) (lf 9076599807470062682134) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 270353) (lf 7896107267041817853976) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 8043708259921224646714) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 1125977981563551756) (lf 8523604047) (lf 8523604047)) (node (lf 3490065) (lf 127553684439066) (lf 3490065) (lf 3490065))) (node (node (lf 3020201997) (lf 7896044218846057807900) (lf 3020201997) (lf 3020201997)) (node (lf 119860593524939) (lf 1157515273717448718) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621357445551554600) (lf 115458116829196) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3260741) (lf 137454926725156) (lf 3260741) (lf 3260741)))) (node (node (node (lf 43433863667727) (lf 5829873768000938803216) (lf 8560235113882099269700) (lf 43433863667727)) (node (lf 34638307680279) (lf 6715398561528040243240) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368595) (lf 141300801519654) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040562678857908) (lf 1107996568537972750) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404368998033204142090) (lf 7379454317788934766616) (lf 135256305746036) (lf 10404368998033204142090)) (node (lf 4094124085) (lf 7527172397661583638574) (lf 4094124085) (lf 4094124085)) (node (lf 1558297154291458130) (lf 1044950573076250706) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 140204578824415) (lf 1098989369820086294) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125356406571173) (lf 9150548914451132366872) (lf 125356406571173) (lf 125356406571173)) (node (lf 9445588753034933305504) (lf 9372062994310682837068) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761945) (lf 84671790792716) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 91270471270436) (lf 3440925) (lf 3440925))) (node (node (lf 131404458745999) (lf 9371927859933582409756) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 141303217242126) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 7748308128972945932302) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195219) (lf 1071965574105972774) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 17314168836) (lf 3391829) (lf 13557350438) (lf 17314168836)) (node (lf 8781505959783715618958) (lf 6862945487022662680606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989720716) (lf 137449759162382) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203907735727) (lf 9076473702282449567758) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13892722831) (lf 6346391609265000529936) (lf 127556503011396) (lf 13892722831)) (node (lf 34638307581975) (lf 7379508369780556333096) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 17248337958) (lf 14295916741) (lf 14295916741)) (node (lf 69826975031351) (lf 9002956941965119864846) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073885339) (lf 8043537104443686584344) (lf 137455464202358) (lf 120409073885339)) (node (lf 4094074909) (lf 8855337970971087274030) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439131) (lf 141303217799250) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099733975230) (lf 127553416003606) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 161631296618535) (lf 6346391615862070296604) (lf 161631296618535) (lf 161631296618535)) (node (lf 1459208065542299652) (lf 9150666042126304673878) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 106390194915959185433296928) (lf 6567779557548658819084) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490079) (lf 7748434241857140441124) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899086341) (lf 3285391) (lf 137454926741542) (lf 4899086341)) (node (lf 16174686377) (lf 6862999530218191224862) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 1157559254720086038) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074417) (lf 7748371179367729233934) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295474329) (lf 7379517363785671557136) (lf 1071972173323321414) (lf 14295474329)) (node (lf 7010591510958326464662) (lf 7379535391378320605224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 130853830402098) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 6051225692985136201750) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 7895990173451506008088) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341815) (lf 7379535399074901999670) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 17248977012) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 1125990077131161626) (lf 3227907) (lf 3227907))) (node (node (lf 7046766629) (lf 6641584557038233780252) (lf 7046766629) (lf 7046766629)) (node (lf 127007486189767) (lf 1157509776025010188) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892581) (lf 7305712370893166362636) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1071965573971755044) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155085) (lf 3375481) (lf 13557448754) (lf 1155085)) (node (lf 133053390700723) (lf 8855274911780210950174) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948559) (lf 1157540563290570778) (lf 16174948559) (lf 16174948559)) (node (lf 9224480056519836713138) (lf 1125991175837499406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1252047979033116695) (lf 6420169582758764707864) (lf 137453047988306) (lf 1252047979033116695)) (node (lf 12416639145) (lf 7896161319033439420456) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1157560357318737988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067229371) (lf 9076536757075279380502) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 86441664369572614550765582) (lf 8855256894083166552088) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 9371909859828724056118) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 6051171644292049518604) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 9076680874462378754074) (lf 3293449) (lf 3293449))) (node (node (lf 3959808045) (lf 8043564128240474112028) (lf 3959808045) (lf 3959808045)) (node (lf 128107132035271) (lf 10805673996) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 108861046964236) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 1126015366570065956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112161729937549) (lf 3408255) (lf 137454926839858) (lf 112161729937549)) (node (lf 16443187381) (lf 8855401012569777553438) (lf 16443187381) (lf 16443187381)) (node (lf 133055538430163) (lf 1044925284308811812) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905641205941) (lf 9076680867865308987406) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 17044376608779) (lf 7895918115857467949080) (lf 15973810280) (lf 17044376608779)) (node (lf 105015911276699) (lf 9371864818334892130348) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885015) (lf 141304023007302) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 1071964473520586774) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 7600977376260437671960) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 9371927876426256826426) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 909809597496344588) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 135250265948186) (lf 3293463) (lf 3293463))) (node (node (lf 103365905588388) (lf 9371783744745506291740) (lf 103365905588388) (lf 103365905588388)) (node (lf 1679437) (lf 882783596853862414) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 15973056524) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227975) (lf 909824992404193318) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 2483134469) (lf 3318163) (lf 137452510822438) (lf 2483134469)) (node (lf 3288703017) (lf 7895963155152276619294) (lf 3288703017) (lf 3288703017)) (node (lf 12322848423588720590862) (lf 747686058896179222) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 131407143362735) (lf 6567734522651896659982) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1187857) (lf 7526983229984559317008) (lf 135253084520516) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 8043591156435308150824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449557) (lf 1157559255793827878) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672215) (lf 1071984264193310734) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119859250954395) (lf 9371702677753190219800) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107741) (lf 9371909855430677545006) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 141304023105618) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 135249997512726) (lf 1056895) (lf 1056895))) (node (node (lf 11745435815) (lf 6862900449926877265948) (lf 11745435815) (lf 11745435815)) (node (lf 125907840344261) (lf 9298276037806919712880) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105567) (lf 7748371178268217606156) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 9076599815166644076580) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151889) (lf 3457393) (lf 7305793456577180106802) (lf 4899151889)) (node (lf 32439284441139) (lf 7379517371482252951582) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 738678859909857306) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464106941382832) (lf 9002749776382260445198) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14228357272) (lf 7527172381168909221904) (lf 1126027463479853126) (lf 14228357272)) (node (lf 9076653869361651826838) (lf 8043618178033072422952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 137450900168754) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 8559982887014198624278) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302559) (lf 9371729699350954491928) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7822320307239519846454) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 2105594) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 1125991176642805786) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335525) (lf 7600815248872875294748) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 747686058225090572) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 97865930522636) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 945866983428735012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 137452510920754) (lf 24740957921293)) (node (lf 11363464596172608782372) (lf 7527172388865490616350) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432081) (lf 1157559254988521498) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 7748434229762512535566) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282175639) (lf 7895909108658213191704) (lf 1949898) (lf 12282175639)) (node (lf 12416622745) (lf 9372026945722454507560) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 1044943976006484038) (lf 1777753) (lf 1777753)) (node (lf 1144052860663513306) (lf 909818394260586518) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8191210140627843104918) (lf 7379535382582227583000) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371806279240076607646) (lf 9372080996614564446262) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 7305550241306580729868) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1071965573300666394) (lf 3211535) (lf 3211535))) (node (node (lf 483373) (lf 7379517370382741323804) (lf 483373) (lf 483373)) (node (lf 8560262142083443769540) (lf 1157559254048997388) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 1126008767889588236) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 1126027461198151716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 25839664226315) (lf 3539327) (lf 9002902928456405270596) (lf 25839664226315)) (node (lf 9002857885867424759972) (lf 9150566932148176764958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 130852890615844) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664330421) (lf 1071965572495360014) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029725442059) (lf 9297870665461944008728) (lf 1108016365787070568) (lf 50029725442059)) (node (lf 855787295844221082) (lf 6863008546213539004462) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564368537) (lf 1654945) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 7748524306153106620438) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 8043708241229526974488) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 8855401035659521736776) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 9002686724887965515788) (lf 14967038111) (lf 14967038111)) (node (lf 3473689) (lf 137454926643226) (lf 3473689) (lf 3473689))) (node (node (lf 846773498580074636) (lf 9371846795140289593372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1495245659191222284) (lf 891801246435426318) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 136905372803273) (lf 1108016359613054988) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 107763280150566) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1368207) (lf 3473761) (lf 9003056034351061729318) (lf 1368207)) (node (lf 7583703057) (lf 7379472335485979164702) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 891801246972297238) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317645164718) (lf 8559982882616152113166) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957263) (lf 6420223621556246741008) (lf 9076897070334237114436) (lf 5435957263)) (node (lf 105015642841255) (lf 7379517376979811090472) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 141304022745126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 135805995245751) (lf 134149948997646) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478020867438799962124) (lf 7895981166252251250712) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 7379517383576880857140) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 1157559260223012968) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105599) (lf 9076897045045469675542) (lf 2105599) (lf 2105599))) (node (node (lf 12282355879) (lf 7822131141761518780444) (lf 12282355879) (lf 12282355879)) (node (lf 125358554284229) (lf 2105377) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105565) (lf 9002749775282748817420) (lf 2105565) (lf 2105565)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989886728896516) (lf 3178869) (lf 107764085456946) (lf 1188989886728896516)) (node (lf 168229171806259) (lf 9150404802561591132190) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 801729254693158938) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 7231871352502177021966) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 9371864802941729341456) (lf 16778838086) (lf 1237015)) (node (lf 3825655833) (lf 7896107275837910876200) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 111063829061700) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 9076491721079005593622) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 34636696870927) (lf 7896017195049270280216) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 9150485880549023481910) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 17249026286) (lf 6241755165) (lf 6241755165)) (node (lf 3416479) (lf 97866870046746) (lf 3416479) (lf 3416479))) (node (node (lf 128104984289445) (lf 9371702679952213475356) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 1157522970164740108) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 1125997772773146636) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 1098989370759610404) (lf 3277107) (lf 3277107)))) (node (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 127555295051826) (lf 80999653353768227677749252)) (node (lf 12416622771) (lf 8043681222930297585694) (lf 12416622771) (lf 12416622771)) (node (lf 1522266157846528083) (lf 141304022646810) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905641320629) (lf 9002812826777043746830) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429708439) (lf 6420178589958019465240) (lf 135255903780982) (lf 14429708439)) (node (lf 16711622809) (lf 7379508371979579588652) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 130855172579398) (lf 5973385289) (lf 5973385289)) (node (lf 1144052310303523002) (lf 909824991330451478) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 270367) (lf 7527172385566955733016) (lf 270367) (lf 270367)) (node (lf 499769) (lf 9150485882748046737466) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 78074720927756) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 8560235090792355086362) (lf 3408145) (lf 3408145))) (node (node (lf 483339) (lf 7379535384781250838556) (lf 483339) (lf 483339)) (node (lf 1044953874766045382) (lf 1157507577135939598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642281) (lf 130855440842764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 16778559524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863553039) (lf 7895891089861657165840) (lf 1098989372907094084) (lf 43433863553039)) (node (lf 31339772698647) (lf 7379472340983537303592) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262711230532) (lf 891803996489564198) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9298276040563618382004) (lf 945866981952339982) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50031738740763) (lf 6641584554839210524696) (lf 16376512628) (lf 50031738740763)) (node (lf 1126003273486450842) (lf 7896044228741662457902) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 17248927946) (lf 1794139) (lf 1794139)) (node (lf 140204578889967) (lf 1044946174291542038) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 98967590600869) (lf 7896161310237346398232) (lf 98967590600869) (lf 98967590600869)) (node (lf 1450145) (lf 9372062992111659581512) (lf 1450145) (lf 1450145)) (node (lf 9371950412022486253726) (lf 7231817308207136849932) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277083) (lf 7305658340891777351716) (lf 3277083) (lf 3277083))) (node (node (lf 11142112670088899641358) (lf 8855419025868775440412) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849541) (lf 10805690382) (lf 121509793849541) (lf 121509793849541)) (node (lf 9150666052579048063176) (lf 7231799294908138962958) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 909835987520634918) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1630375) (lf 3178857) (lf 135251071254566) (lf 1630375)) (node (lf 16174686383) (lf 6862972508620426952734) (lf 16174686383) (lf 16174686383)) (node (lf 122609439695047) (lf 10805755926) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657395039200477232) (lf 6567779558648170446862) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7674638256168252850316) (lf 7379472327789397770256) (lf 130855441317958) (lf 7674638256168252850316)) (node (lf 135801968418967) (lf 8043600163634562908200) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 945853789087875122) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 137454926544910) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020239958028) (lf 7379481339386699038744) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12684992669) (lf 7896107282434980642868) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 141304023285864) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3162371) (lf 7748371185964799000602) (lf 3162371) (lf 3162371))) (node (node (lf 2751782949) (lf 9150296715071022415900) (lf 2751782949) (lf 2751782949)) (node (lf 179225630408775) (lf 725162012774154252) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 7231871351402665394188) (lf 1777825) (lf 1777825)) (node (lf 3326247) (lf 1126007669988556836) (lf 3326247) (lf 3326247)))) (node (node (node (lf 106507) (lf 3252619) (lf 8560181060790966075442) (lf 106507)) (node (lf 102266796671155) (lf 7600896314765679738910) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436416017) (lf 1157532866709061658) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 91268994875406) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 9372062961325334003728) (lf 9076897071433748742214) (lf 47832447049751)) (node (lf 3825541145) (lf 9371846801737359360040) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 1157552660737228868) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 909817294748942358) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52231030431767) (lf 7600878297068635340824) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325087) (lf 9371873831031705026614) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 137455329091700) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 8560172040397571784730) (lf 3547567) (lf 3547567))) (node (node (lf 1044931881915957412) (lf 9297933718055750565916) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047028805) (lf 945844441829752844) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 1071964472849498124) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 115459727441956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479126669) (lf 3506557) (lf 134152364916786) (lf 112710479126669)) (node (lf 134702322573477) (lf 9371864810638310735902) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 1157532867380150308) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028069) (lf 8560172033800502018062) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028833030774806) (lf 7379409281792660979736) (lf 15973630034) (lf 10330573028833030774806)) (node (lf 3959840795) (lf 7527172396562072010796) (lf 3959840795) (lf 3959840795)) (node (lf 5973286937) (lf 1107994370789785670) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 7305793441184017317910) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319071) (lf 8043681219631762702360) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 8043735281518988918842) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 5682272791614206427148) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 1071984264998617114) (lf 3522833) (lf 3522833))) (node (node (lf 11068316686594672459788) (lf 8043618171436002656284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119860593524939) (lf 747686058359308302) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361843598065704) (lf 1071972169431007244) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3293509) (lf 9076897052742051069988) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9961448981879765196810) (lf 6862891436130552741904) (lf 115461874925636) (lf 9961448981879765196810)) (node (lf 65425170161715) (lf 7379481348182792060968) (lf 65425170161715) (lf 65425170161715)) (node (lf 121510330785989) (lf 945847192018108454) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 137452510625806) (lf 2023543) (lf 2023543))) (node (node (lf 10404369013426366930954) (lf 7527028270378879615000) (lf 16779214964) (lf 10404369013426366930954)) (node (lf 4094124077) (lf 7600959373956556062766) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625000986) (lf 1157552661676752978) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140204578824383) (lf 1107996569074843670) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368103) (lf 9371909843336049639448) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 9372081008709192351820) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 1071941383104970764) (lf 761937) (lf 761937)) (node (lf 3473693) (lf 1071947981785448484) (lf 3473693) (lf 3473693))) (node (node (lf 855780697969049742) (lf 9372026939125384740892) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 1098966829294845966) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 8559964868217642598414) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227987) (lf 9002902911963730853926) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 106501) (lf 3424597) (lf 130855441055782) (lf 106501)) (node (lf 1071961176664227982) (lf 7379454321087469649950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695823) (lf 141304022548494) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 1125982379744346126) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13892837519) (lf 6420178585559972954128) (lf 1126027463345635396) (lf 13892837519)) (node (lf 65425170161687) (lf 7600869298665473605672) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443416787) (lf 130853025095718) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537923154006) (lf 9076743918260092289038) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102265185861787) (lf 8855193843688383250456) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107765) (lf 9150485876150976970798) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139083) (lf 1108000967859552338) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099197104318) (lf 1071984264730181654) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 161631833489447) (lf 6420178592157042720796) (lf 161631833489447) (lf 161631833489447)) (node (lf 1459212463588810756) (lf 9372026971011221946454) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827037) (lf 7231862344203410636812) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 8560090981101837107236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2751668229) (lf 3375473) (lf 9076897053841562697766) (lf 2751668229)) (node (lf 16174686353) (lf 7379508364282998194206) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 1107974029086474262) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191877809) (lf 8560027918612425900046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295670937) (lf 7896026197850478526480) (lf 127556637229126) (lf 14295670937)) (node (lf 9076653869361651925158) (lf 7600896320263237877800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907479) (lf 141303217537074) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957162926262) (lf 7231817313704694988822) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861581) (lf 8043564126041450856472) (lf 12684861581) (lf 12684861581)) (node (lf 4228341807) (lf 8043618185729653817398) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 16510099574) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 7231871359099246788634) (lf 3252619) (lf 3252619))) (node (node (lf 7046832169) (lf 6715371533333206204444) (lf 7046832169) (lf 7046832169)) (node (lf 13893181639) (lf 738678858970333196) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 909824990659362828) (lf 1990885) (lf 1990885)) (node (lf 3440941) (lf 9002902910864219226148) (lf 3440941) (lf 3440941)))) (node (node (node (lf 15944059559947) (lf 3408249) (lf 130855441154098) (lf 15944059559947)) (node (lf 1482805) (lf 9150422816960100646942) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1044923634571608090) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 7231925395697705566222) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 6862891440528599253016) (lf 15570911336) (lf 10671562903)) (node (lf 12416639129) (lf 8043744278822639026216) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 137452108128324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 1125990076862726166) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 122608365592731) (lf 9150404799263056248856) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 9150666024534118629430) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 6124958620587021942796) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 1126007669317468186) (lf 3326217) (lf 3326217))) (node (node (lf 3154485259) (lf 6862999529118679597084) (lf 3154485259) (lf 3154485259)) (node (lf 128107668906183) (lf 17248124940) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 1071965572361142284) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112161730035853) (lf 3441023) (lf 8560181070686570725444) (lf 112161730035853)) (node (lf 12685058213) (lf 9150548917749667250206) (lf 12685058213) (lf 12685058213)) (node (lf 133055538446547) (lf 1157552658589745188) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641074869) (lf 1126007668512161806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 8043492068447412797464) (lf 134155988795496) (lf 32437673631771)) (node (lf 138001528610995) (lf 9372026947921477763116) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384921) (lf 115462278226002) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 9076680872263355498518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315075283132653572) (lf 9371864807339775852568) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1548473) (lf 9372026955618059157562) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 7748308127873434304524) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 16778477594) (lf 3326231) (lf 3326231))) (node (node (lf 96768634421388) (lf 7527172387765978988572) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388872717) (lf 882794047180668942) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 134149814779916) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260743) (lf 1071954578989531174) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 4630618117) (lf 3375457) (lf 115459861659686) (lf 4630618117)) (node (lf 3288702993) (lf 8043537107742221467678) (lf 3288702993) (lf 3288702993)) (node (lf 1504253957957607438) (lf 1157516373765963798) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 140203773255855) (lf 7231817309306648477710) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1140973581) (lf 7600770206279531741200) (lf 16778821700) (lf 1140973581)) (node (lf 101717107957927) (lf 9150395800859894513704) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1107976778603741222) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 9076842997451894620174) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250970779) (lf 6420241640352802766872) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107381) (lf 9150666020136072118318) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 17248878696) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 16778444822) (lf 1056893) (lf 1056893))) (node (node (lf 127005338443943) (lf 7379409283991684235292) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 9372063014101892137072) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 8560027917512914272268) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4899282961) (lf 3482023) (lf 909834888814297138) (lf 4899282961)) (node (lf 1378133375436881971) (lf 7896026205547059920926) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125297806) (lf 1157515274522755098) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011328954544) (lf 9076536752677232869390) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14228553880) (lf 7600959357463881646096) (lf 15973531718) (lf 14228553880)) (node (lf 9076653868811560468630) (lf 7527172394363048755240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 141304022843442) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 84672461881366) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 17044242358287) (lf 6715425574329711493144) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 7896107283534492270646) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 141303620681844) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 7231925402294775332890) (lf 3318163) (lf 3318163))) (node (node (lf 128104447402149) (lf 7895963154052764991516) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023109831) (lf 801717702841606156) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241477) (lf 1071954577244700684) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 1044946175231066148) (lf 3506479) (lf 3506479)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 8560235103986494619698) (lf 42333143965709)) (node (lf 11363716799950966136882) (lf 7600959365160463040542) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 1107974029354909722) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 8560090969007209201678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429659287) (lf 8043483061248158040088) (lf 16376217716) (lf 14429659287)) (node (lf 16711622837) (lf 9372062974519473537064) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 1157552660871446598) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513274) (lf 7748380190965030502422) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8191210140627843104910) (lf 7600896311467144855576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516157) (lf 7822320309438543102010) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 909805199449767948) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 9002902905366661087258) (lf 3244303) (lf 3244303))) (node (node (lf 368651) (lf 7896026204447548293148) (lf 368651) (lf 368651)) (node (lf 972891882211819716) (lf 1107974028415385612) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 9076870068535266164902) (lf 945866981818122252) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 15973253156) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43431850270731) (lf 6420151563962208682000) (lf 1126008771647684676) (lf 43431850270731)) (node (lf 1499191) (lf 9298140884738121613342) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1107975676944629796) (lf 64327135158341) (lf 64327135158341)) (node (lf 134705544077493) (lf 9002902898769591320590) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50031738724379) (lf 9371657641756916432920) (lf 137454927282280) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 7379517380278345973806) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885001) (lf 1654913) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 108861718052886) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 125905692598437) (lf 9150512885654113337368) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 9150548940839411433544) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 6051225687487578062860) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 1126034057596928026) (lf 3490073) (lf 3490073))) (node (node (lf 1433647) (lf 8043699236229295472668) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493409292) (lf 141300801323022) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 5682272792713718054926) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391821) (lf 1071964474594328614) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1630351) (lf 3490145) (lf 1126027461332369446) (lf 1630351)) (node (lf 11879702701) (lf 7527046288075924013086) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 1157533965952270358) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144046262788145326) (lf 84671925010446) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5436219409) (lf 6715371526736136437776) (lf 1126034060415500356) (lf 5436219409)) (node (lf 135802505322675) (lf 7600878305864728363048) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 882803394304573490) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 135249460641806) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164982626875817996) (lf 6641611576436974796824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12685058221) (lf 9371765743541136310324) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1108013062487457896) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105597) (lf 1126034057328492566) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981531660455) (lf 7895918118056491204636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125358554316997) (lf 16778535041) (lf 125358554316997) (lf 125358554316997)) (node (lf 1810593) (lf 9076536751577721241612) (lf 1810593) (lf 1810593)) (node (lf 3227943) (lf 107763145932836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1188989886728962052) (lf 3277173) (lf 1071964475399634994) (lf 1188989886728962052)) (node (lf 102816619602099) (lf 9371765731446508404766) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965261) (lf 801725404724740122) (lf 7583965261) (lf 7583965261)) (node (lf 16443662515) (lf 7305658328797149446158) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650343447) (lf 7896134284241535614992) (lf 1099009164250611782) (lf 30238650343447)) (node (lf 8120639543) (lf 8043681228427855724584) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 945863684692525124) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554793) (lf 6567779563046216957974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52231030431771) (lf 6863008534118911098904) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 9371846809433940754486) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 1108019659557224564) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 1071954578184224794) (lf 3449251) (lf 3449251))) (node (node (lf 128105521160357) (lf 6862963500321660567580) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 882794047046451212) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 7305793435686459179020) (lf 15369543845) (lf 15369543845)) (node (lf 3309875) (lf 1107996570014367780) (lf 3309875) (lf 3309875)))) (node (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 1071984266609229874) (lf 81000834017446539126980612)) (node (lf 103915996995749) (lf 9150485867354883948574) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823237144659) (lf 747687708901818404) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576213) (lf 9076599803072016171022) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 6641539518842936737816) (lf 1108019662308687988) (lf 14429905047)) (node (lf 1531963) (lf 9371765739143089799212) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 141303217700934) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 7748434234160559046678) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 7600959361861928157208) (lf 270365) (lf 270365)) (node (lf 1056829) (lf 9298059835337991585850) (lf 1056829) (lf 1056829)) (node (lf 8523604055) (lf 9002650696090946486284) (lf 8523604055) (lf 8523604055)) (node (lf 3440913) (lf 115459056353306) (lf 3440913) (lf 3440913))) (node (node (lf 1342104577880981514) (lf 7600896313666168111132) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1044953874766045380) (lf 725164211931660302) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129453998121) (lf 1098989369148997644) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178821) (lf 1099009161968910372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 25840603750411) (lf 8043465042451602014224) (lf 1107996572161851460) (lf 25840603750411)) (node (lf 65424767508503) (lf 7600833269868454576168) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 111061814788129) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150688575524852891828) (lf 1044946173754671118) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50031738707979) (lf 6715371531134182948888) (lf 16510730358) (lf 50031738707979)) (node (lf 1126004372998078618) (lf 8043618181331607306286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398278171) (lf 16778870945) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578889951) (lf 13557219350) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 125355869667493) (lf 8043744270026546003992) (lf 125355869667493) (lf 125355869667493)) (node (lf 2105521) (lf 9371900864724097204300) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 7305604284502109274124) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 909818395200110628) (lf 3375389) (lf 3375389))) (node (node (lf 131403519221927) (lf 9150566931048665137180) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 17248141326) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 7305586271203111387150) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3539279) (lf 8560181054193896308774) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 108862792450190) (lf 3211625) (lf 16778575910) (lf 108862792450190)) (node (lf 11879686313) (lf 7379481342685233922078) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717255) (lf 17248206870) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161131920359472) (lf 7231862345302922264590) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 936845490254913678) (lf 7895981161854204739600) (lf 1107996572296069190) (lf 936845490254913678)) (node (lf 135802505322663) (lf 8855256902879259574312) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470487) (lf 1157540564901183538) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 9076897040647423164430) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10537361549) (lf 7527055291976643887128) (lf 10537361549) (lf 10537361549)) (node (lf 16980091053) (lf 8043681235024925491252) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 1949857) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 90170288537626) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241189) (lf 9297870667660967264284) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167279687) (lf 1157507577001721868) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 91268860657676) (lf 2105553) (lf 2105553)) (node (lf 3195179) (lf 909835987386417188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1812062219) (lf 3277175) (lf 108863597101106) (lf 1812062219)) (node (lf 1089973376620331187) (lf 7822257243650597011486) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965201) (lf 891801247240732698) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 1071947980309053454) (lf 16846315731) (lf 16846315731))) (node (node (lf 1252030385236410391) (lf 9372080975723843518480) (lf 1126034060549718086) (lf 1252030385236410391)) (node (lf 8120639529) (lf 9371864816135868874792) (lf 8120639529) (lf 8120639529)) (node (lf 135804116066455) (lf 13154656324) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302006923448) (lf 7748371183765775745046) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664234464075638292494) (lf 7822239225953552613400) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325179) (lf 9371900852629469298742) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 141304023400566) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 107762474844186) (lf 3383707) (lf 3383707))) (node (node (lf 1044936279962468516) (lf 6862972507520915324956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614661) (lf 1157540562351046668) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 9076680866765797359628) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 1071972171041620004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 135251876560946) (lf 112711552966797)) (node (lf 16443154611) (lf 8043708244528061857822) (lf 16443154611) (lf 16443154611)) (node (lf 1089990970954121427) (lf 891802896977936420) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028053) (lf 107761669537806) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14564139161) (lf 7526983234382605828120) (lf 134154512400466) (lf 14564139161)) (node (lf 11584834534455804051482) (lf 7822320301741961707564) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901657) (lf 1107994368642302022) (lf 8120901657) (lf 8120901657)) (node (lf 1711438235534327868) (lf 909834886935248918) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1319069) (lf 9150485864056349065240) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 8855419042361449857082) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 6051207673089068548108) (lf 8523603999) (lf 8523603999)) (node (lf 3211543) (lf 1126027460527063066) (lf 3211543) (lf 3211543))) (node (node (lf 97318390243469) (lf 8855274910680699322396) (lf 97318390243469) (lf 97318390243469)) (node (lf 13826097355) (lf 1157516373229092878) (lf 13826097355) (lf 13826097355)) (node (lf 132506789404873) (lf 9002956940865608237068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 1126035157779660836) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9961593105863934074890) (lf 7379400270195359711248) (lf 1071972173189103684) (lf 9961593105863934074890)) (node (lf 30239992635415) (lf 8855220874082240544808) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206611) (lf 1044926383820439590) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 8560235084195285319694) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10404369013426501148682) (lf 7600815246673852039192) (lf 16779231350) (lf 10404369013426501148682)) (node (lf 4094124061) (lf 7822320302841473335342) (lf 4094124061) (lf 4094124061)) (node (lf 1558297154291458074) (lf 14094180434) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 140204578693311) (lf 137452510691350) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 30239724216359) (lf 9372026936926361485336) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412161093) (lf 9372026966613175435342) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056861) (lf 9076491715581447454732) (lf 1056861) (lf 1056861)) (node (lf 3490077) (lf 1125991177313894436) (lf 3490077) (lf 3490077))) (node (node (lf 1071961176731410598) (lf 6346436652957855711262) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 990906280989769924) (lf 1157559254183215118) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052578913616040) (lf 82472901722126) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277139) (lf 9076689888258703278118) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 303109) (lf 3539285) (lf 1098989370893828134) (lf 303109)) (node (lf 3288719377) (lf 7527028273677414498334) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 725164212468531222) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452495) (lf 6051225688587089690638) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892968591) (lf 6862900443329807499280) (lf 15973515332) (lf 13892968591)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 141303217438758) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684412239320891446) (lf 1126015365093670926) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119857371906203) (lf 9150341748868272947224) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094009373) (lf 9150548926545760272430) (lf 4094009373) (lf 4094009373)) (node (lf 121510733373595) (lf 1157560358258262098) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881518900173848766) (lf 15973138454) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 161631833538599) (lf 6641539521041959993372) (lf 161631833538599) (lf 161631833538599)) (node (lf 1459212463857246212) (lf 9298276023513268551766) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827033) (lf 7305649320498383061004) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 97867541135396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899282949) (lf 3408241) (lf 1126034058402234406) (lf 4899282949)) (node (lf 8855234388183685070992) (lf 8043591150937750011934) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491847) (lf 1157560354231730198) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731804368) (lf 90169483231246) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295670941) (lf 9371765723749927010320) (lf 1071984267951407174) (lf 14295670941)) (node (lf 9076653869361651925142) (lf 7822257249148155150376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1157559256599134258) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 7305604289999667413014) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345229) (lf 9150368770466037219352) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 8855274924974350483510) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 17248993398) (lf 8389369947) (lf 8389369947)) (node (lf 3260675) (lf 7748380193164053757978) (lf 3260675) (lf 3260675))) (node (node (lf 7046897705) (lf 6862945485923151052828) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 738667313360044044) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990887) (lf 7748434228663000907788) (lf 1990887) (lf 1990887)) (node (lf 3457325) (lf 9076689887159191650340) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217674763) (lf 3424633) (lf 1098989371699134514) (lf 42334217674763)) (node (lf 64325524299827) (lf 9297996769550045495326) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432137) (lf 10805788698) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 7305712371992677990414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 100615985504407) (lf 7379400274593406222360) (lf 1108013065238921320) (lf 100615985504407)) (node (lf 16711622839) (lf 8855401018067335692328) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 945864784204152902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578857179) (lf 7231871356900223533078) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 7010483411371519295630) (lf 9297978751853001097240) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 9372026953419035902006) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 6567680478356856487948) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 8560181047596826542106) (lf 3178765) (lf 3178765))) (node (node (lf 385069) (lf 8043591149838238384156) (lf 385069) (lf 385069)) (node (lf 128107132035269) (lf 130852689379340) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 9002902897670079692812) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 1071984265669705764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828892453732493) (lf 3473791) (lf 108864805060676) (lf 918828892453732493)) (node (lf 134702859460773) (lf 9371909846634584522782) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 17248321572) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7748524301755060109326) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50029859676187) (lf 8855148807692109463576) (lf 135255500439656) (lf 50029859676187)) (node (lf 138001528610971) (lf 9372080991117006307372) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 127556906131560) (lf 14564368585) (lf 14564368585)) (node (lf 1153060609606779068) (lf 1126007669049032726) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1315079681179164676) (lf 7822347312344609701912) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1548465) (lf 7896134315027861192776) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 82472767504396) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 1099009161297821722) (lf 3408153) (lf 3408153))) (node (node (lf 103365905588364) (lf 7896107269240841109532) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132458639373) (lf 882783600947789838) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835899561) (lf 135249326424076) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 7305793449980110340134) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 4630814725) (lf 3408225) (lf 9076743931454231822374) (lf 4630814725)) (node (lf 7583703085) (lf 9150341752166807830558) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720590862) (lf 1157522970835828758) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1144046262788341966) (lf 7305604285601620901902) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 26939175854093) (lf 7895918111459421437968) (lf 1108016363371151428) (lf 26939175854093)) (node (lf 101717107957911) (lf 9371756729744811786280) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804037) (lf 1157560355305472038) (lf 14832804037) (lf 14832804037)) (node (lf 136905775308983) (lf 1126027459721756686) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 7379472332187444281368) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 9372026949020989390894) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 130857454280808) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 1108016360284143638) (lf 1056889) (lf 1056889))) (node (node (lf 12282306727) (lf 7526983236581629083676) (lf 12282306727) (lf 12282306727)) (node (lf 116561924391109) (lf 9372081028500401651824) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810649) (lf 90169349013516) (lf 1810649) (lf 1810649)) (node (lf 3326245) (lf 909834887874773028) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4899282969) (lf 3506545) (lf 7748515314347014651954) (lf 4899282969)) (node (lf 168228903354419) (lf 8043600158137004769310) (lf 168228903354419) (lf 168228903354419)) (node (lf 8781650092566125265038) (lf 747686059164614682) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 1125990076325855246) (lf 16577896691) (lf 16577896691))) (node (node (lf 14228553884) (lf 7896107262643771342864) (lf 134153707094086) (lf 14228553884)) (node (lf 1515577) (lf 7600959370658021179432) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 891820489163980868) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 1071941383776059414) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 34636696870935) (lf 7379508360984463310872) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341879) (lf 8043681236124437119030) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 135255903445110) (lf 6241820701) (lf 6241820701)) (node (lf 3326211) (lf 7305712378589747757082) (lf 3326211) (lf 3326211))) (node (node (lf 128104984289447) (lf 8043537106642709839900) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430101703) (lf 801729253753634828) (lf 14430101703) (lf 14430101703)) (node (lf 15638241445) (lf 9002812825677532119052) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 13557334052) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 115460666966066) (lf 42334217707533)) (node (lf 11363716799950966136868) (lf 7822320294045380313118) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 1157560354500165658) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768820) (lf 97866064740366) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 118209782161559) (lf 6198817661073102192664) (lf 16510435446) (lf 118209782161559)) (node (lf 12416524441) (lf 9372080988917983051816) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 13288874054) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 91269531746326) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191210140627843072142) (lf 7896044216647034552344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516153) (lf 7896107285733515526202) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 7748272099076415275020) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 9076689881661633511450) (lf 3293455) (lf 3293455))) (node (node (lf 483375) (lf 8043600157037493141532) (lf 483375) (lf 483375)) (node (lf 1044949476249747652) (lf 1157560353560641548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908841) (lf 1044946173620453388) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 134151425392676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 25840603766799) (lf 6715299469142098378768) (lf 1044946177378549828) (lf 25840603766799)) (node (lf 31339772796967) (lf 9371927861033094037534) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544200349672429731908) (lf 1157522971909570598) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9298276040563618513108) (lf 9076689875064563744782) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 32437673615371) (lf 6346436649659320827928) (lf 1126034062831419496) (lf 32437673615371)) (node (lf 9224227824150620029082) (lf 7896026214343152943150) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 2105546) (lf 14564270233) (lf 14564270233)) (node (lf 1720445434923302974) (lf 1071965573032230934) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 125906229469349) (lf 9298086838244058185752) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515681) (lf 9371909869724328706120) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 6125012663782550487052) (lf 14966972575) (lf 14966972575)) (node (lf 3195163) (lf 1126035157108572186) (lf 3195163) (lf 3195163))) (node (node (lf 3154436111) (lf 9371864809538799108124) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 945844441963970574) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 6051207674188580175886) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 9076680881059448520742) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1368215) (lf 3514795) (lf 15973269542) (lf 1368215)) (node (lf 11879702697) (lf 7895981169550786134046) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 1157540563022135318) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712428351662) (lf 1071941383239188494) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 82209907429036952849072140) (lf 7379454313390888255504) (lf 1126035159927144516) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 7822239234749645635624) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 1157533967831318578) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323383) (lf 16778379278) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020239958042) (lf 6715398552731947221016) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 8043618184630142189620) (lf 12685058205) (lf 12685058205)) (node (lf 138003407855771) (lf 1157560359734657128) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105593) (lf 7231862351899992031258) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 8043492070646436053020) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 725157614727577612) (lf 1630279) (lf 1630279)) (node (lf 1777873) (lf 1125990076191637516) (lf 1777873) (lf 1777873)) (node (lf 3260711) (lf 1071964474460110884) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3342709) (lf 9076680887656518287410) (lf 1006739467)) (node (lf 133602945179827) (lf 7379535385880762466334) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448785) (lf 1157522971104264218) (lf 5436448785) (lf 5436448785)) (node (lf 16846348531) (lf 909818393723715598) (lf 16846348531) (lf 16846348531))) (node (node (lf 47830836387863) (lf 9150548910053085855760) (lf 1108016363505369158) (lf 47830836387863)) (node (lf 3825639449) (lf 9150485872852442087464) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1157540566109143108) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 7231862349700968775702) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 34636696838159) (lf 7379517368183718068248) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325111) (lf 9371864823832450269238) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 1157560360539963508) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 7305793443383040573466) (lf 3482023) (lf 3482023))) (node (node (lf 828759099802173604) (lf 7379472334386467536924) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 4899528773) (lf 882782501436162060) (lf 4899528773) (lf 4899528773)) (node (lf 1099005867796758692) (lf 909834886264160268) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326259) (lf 137452510806052) (lf 3326259) (lf 3326259)))) (node (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 9076843017243103920178) (lf 81000834017453136196747268)) (node (lf 12685058227) (lf 9298059819944828796958) (lf 12685058227) (lf 12685058227)) (node (lf 185823505580115) (lf 882795697723179044) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576181) (lf 7305793436785970806798) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419859607) (lf 6715326495137909162008) (lf 137455463907446) (lf 963870386419859607)) (node (lf 4094124083) (lf 7379535393577343860780) (lf 4094124083) (lf 4094124083)) (node (lf 5973385241) (lf 1098987171535028294) (lf 5973385241) (lf 5973385241)) (node (lf 68727329235005) (lf 97866601611286) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270361) (lf 7822320290746845429784) (lf 270361) (lf 270361)) (node (lf 466993) (lf 8043699252721969889338) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 9076437672385918910476) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 9076743924857162055706) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 7822257242551085383708) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 738678859104550926) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500509225) (lf 1107996568403755020) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195205) (lf 1108016361223667748) (lf 3195205) (lf 3195205)))) (node (node (node (lf 43433863536651) (lf 9371630615761105649680) (lf 137452511068228) (lf 43433863536651)) (node (lf 34638307680295) (lf 6641611585233067819048) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771155) (lf 111061815795750) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298262528114529304756) (lf 13557153806) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10404224882845128286218) (lf 6862945483724127797272) (lf 2048238) (lf 10404224882845128286218)) (node (lf 1548349) (lf 9371783754641110941742) (lf 1548349) (lf 1548349)) (node (lf 52232909905947) (lf 17249026250) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889919) (lf 130855440924694) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 125356406538405) (lf 8855401009271242670104) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105505) (lf 9372026965513663807564) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 7748326142271943819276) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))) (node (node (lf 131404458746023) (lf 9298140883638609985564) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793849485) (lf 130852689395726) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 909809597630562318) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162451) (lf 108862791794726) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1677860869) (lf 3309929) (lf 1099009162103128102) (lf 1677860869)) (node (lf 11879686289) (lf 7895990176750040891422) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 130852689461270) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161131920359472) (lf 7305649321597894688782) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 936845490254913676) (lf 7379481334988652527632) (lf 137452511084614) (lf 936845490254913676)) (node (lf 135802505322647) (lf 9150404808059149271080) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003847) (lf 1157552659529269298) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 1126034056791621646) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12684861595) (lf 7600842268271616311320) (lf 12684861595) (lf 12684861595)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 2105582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 1071946881602715674) (lf 3195139) (lf 3195139))) (node (node (lf 3288670247) (lf 9371657643955939688476) (lf 3288670247) (lf 3288670247)) (node (lf 179226167328839) (lf 725164211797442572) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 9076545758776975998988) (lf 1712289) (lf 1712289)) (node (lf 3244331) (lf 7748524313849688014884) (lf 3244331) (lf 3244331)))) (node (node (node (lf 122891) (lf 3309943) (lf 945866984368259122) (lf 122891)) (node (lf 133053122248883) (lf 7896044219945569435678) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448525) (lf 111061480194074) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 9002758783581515202574) (lf 16846315699) (lf 16846315699))) (node (node (lf 1252047977422454807) (lf 5829873772398985314328) (lf 1126035160061362246) (lf 1252047977422454807)) (node (lf 8120639513) (lf 7822347321140702724136) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 17248583748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 90170020102166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550798358) (lf 7896026202248525037592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 8855401025763917086774) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 5534662810227242549260) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 1071964473789022234) (lf 3178761) (lf 3178761))) (node (node (lf 1044936280432255142) (lf 7379481341585722294300) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 119310502125765) (lf 1044923633632083980) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 1126007668377944076) (lf 15638257831) (lf 15638257831)) (node (lf 3522871) (lf 9002956954059747770404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 94568470151309) (lf 3359103) (lf 16778674226) (lf 94568470151309)) (node (lf 12416622757) (lf 8043735266125826129950) (lf 12416622757) (lf 12416622757)) (node (lf 119861130461395) (lf 111061681315876) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028021) (lf 1071964472983715854) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972878685320454294) (lf 7600770210677578252312) (lf 135254024044626) (lf 972878685320454294)) (node (lf 138001394393267) (lf 7896107278036934131756) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384981) (lf 1157560357452955718) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025498824769596) (lf 7748515298953851863062) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319065) (lf 9298059816646293913624) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 9150566947541339553850) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 6567716507153875517452) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 15973171226) (lf 3227927) (lf 3227927))) (node (node (lf 103915460010125) (lf 9150422815860589019164) (lf 103915460010125) (lf 103915460010125)) (node (lf 14631403723) (lf 801729253887852558) (lf 14631403723) (lf 14631403723)) (node (lf 136904835915945) (lf 9076743917160580661260) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162439) (lf 7231925408891845099558) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9961593105864873598986) (lf 7895909104260166680592) (lf 9002956971651933814852) (lf 9961593105864873598986)) (node (lf 65424633258023) (lf 9150368779262130241576) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804051) (lf 1157552658723962918) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511223) (lf 115458251046926) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102815008792731) (lf 7822176175558769311768) (lf 1108019664724607092) (lf 102815008792731)) (node (lf 8389107771) (lf 7896107279136445759534) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 17248698450) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388959) (lf 115458787917846) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1324087980348211239) (lf 9372062965723380514840) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 46734143692805) (lf 9372026969911710318676) (lf 46734143692805) (lf 46734143692805)) (node (lf 1056857) (lf 1125984578633416716) (lf 1056857) (lf 1056857)) (node (lf 3359007) (lf 7231925407792333471780) (lf 3359007) (lf 3359007))) (node (node (lf 1071953480082833550) (lf 6641584558137745408030) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8117504253868195217548) (lf 1107974028549603342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 1071939184215900174) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293523) (lf 1126008769634418726) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p32681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd741b7825f028e02a41678a02a3430bac8cc835d230605ac50280df119d467e19b82eaa337460c0b588f701be2a8a8c2c25f035605da8c1c0a9230a02ba8adca1d01be234a24dc49b021e04b4059801f000e460c2d2863b0c7e19048cd8fdd1f86128c05f845922b61d728cdc259015202bc0bb82cf2309460e8c1810f0116002400380611f2a001c8cd519d871616a28c1c49b025a007c000918304da02f43ae87210ede03f416a919784b209028c2c4eb0e951d8612c80a88937126c0f6857d021e02cc0458009000e1d8431f8061230a3edc1fa8f9aa30b18fc8ce85a70b4a461411b9196a33b402c1fa8ff0a30b46741fa8ff1198a46128ced00b19ea46160ca8259035602a48c280ae8ec3043c0458009000e01843b08f9523370fd47d74c778b8a06523b0c10f0116018424d807309e615f409680b30046007c004918304da02f43b087290fca31dc1cd9071210e419c861c41d07c131de12c85b507ea05dc0c782c3015202bc63b91848f3b18fc2d440df82be13bc06f474b82be037a24dc52901da15f4087812d003e024c0ac808b000e000402f81d703aa1e74390874b0eba01fc05f80bd04da153c20284f307c2126a62fc01b1f3d126e24d91830c7618fc32090d70946430a24dcf7518be006c24d8f9ca333056c19d8146a32f063c0bb51958b92464e2e3801ca323456c3c9518f80fe12743f1518d8b4a18ec5e68d9504b202bc054817709d6462e16780dea3130c2c8bd51878b8216a28c2c4eb01bd1e563ca849d90761d3224cc49d0932160a8c1c259047d460637985c10d4d13e614384f8a2ff1c2c2ac86f0a2fb1c2c378517b8e1a14d41ac811b0f9245e642b8776a2ef1c4430e8359105620b43e651758906118a8b9c63908c913e605e87610e521e5c0c2449b8942126c27c858310122184406517187820ec28b5c25904ba364a88bc5b30b51444631d85a8976321843f9457d8042007c09681ef22d60a1c13680070afa0b545d88bb70042007c0f7916b050e09f40048005000e36c46d98d831b4218dc2da85a90b8236b25d8c021003e07bc8b5828704da001c5d88bb78476090c31d863f04b23f725d8c021003e07bc8b5827d021e022c0049043174f01841fa90328afb15f401081ef0002445c0ea457d8042007c09681ef22d60a0c139827d021e02440ac8009000a001c0eb83070afa046c3bb87330f920d648b88bb7174e2ec42da9110a2e3022c02f516f84d205e22bec12d003e00840f7916b04e60a0c1838007000a0564048857d0f470d643e487330f46076a8b6c7b90f761ccc39a87c90ef20d642be811aa2d705fc05e91698f2e459e4118760980305ec38c871306ea0d8c68f8c010c1e184404381fa9987330c1cd47e790161f9a391c72300051cc63cd84590e6220028b2d1250f21325e88e8770980333bc8b28d1f0b72170c2e08c970e2a1c4c31f86cb09e605ec38c85990b160dd41b18513097e459c6008d27093e458c22c84050ff2185439081fb0f261f840c38183073a0a1c5c18c19802230625c1c7190e2e2e0a600c7190e2607b430a8405084a458c0f78c00a2cf1c543898c970c7e1b2c2898cfea2cb347c2e18cd08e5b000c395c72d0e554566398879aa26f1e6c1cf8cb78e621fa264bcd1f02f61c6438b87150e26164c2c58cb70c6e170436586cd226e183c34e869f09e60b5428d8405092a09b420e8c97046644fc3d88cc9193b1c843f0839e992f32748b08c96996f1c54389836b06c632dc2d29140a2af1dbc8a5c8510e9532de1b18d1f0e321c54389836b196e452a89ad135030d32de1b187150e260dac65b915699871f9c4058798996f10148ac817b06c60dc41528d1f0e321c5c27991650a2610741eb8cd1196e341c8b387210fc20e6c1d98cc31a2e16e42f94cc387660ed41c88cc2a2cf1c5c38a87f908ae119c1ca8cc308da34dc318866e996f1c6438b87150e2609fc8b387210f6208cc16a86cd0b4e18440f681870f321cb43f3839f0736127c1d985f319f60ed41c88cb6a2cf1c6438b87930fc206141cf839b032e127c1d98b450bfa33ea8b2c3630e2a1c4c2c9858b06d6459428d4b458e321c5c2ea85d716892e0e2ea85d71705456638a871306d60d8c8ac8c9d22cb18f48a051599952347c8b39159089a164c2c584f322ca146a8b3c7190e2a1c4c1b583632297452c3075165880a107464b9163893e45861cf915f88b245763f0915b90a21fe28acc7150e260dac1b1915785d61b3a8aac38722a71f5438e871b8e36000a8a8c00f02d11e3e398878ea29f0fd41ca514da22a1fda885c003221605a28a5c5a72281452624f913ea28f202c3ff5145809e2f128a1c8230ff9450617586cca27f1164119913d8ffe202c3da513b90a21ec289cc19d030944de38b871306e20d8c34e869f09760a8a89ac7930e421ec4119512d84fa44b2899c5a30e321c5c2ce85990b7a0f342fe5131845a061c88387b0a25b44b4116512f845e44b63d887210f260612895c27d184d44a613f8232a24f1ebc892c84f0f09448e12482308e8f213c3a35121890602ba88fc8230f65447641d8722a237120c1ca4b118d062c4288cc7170e2a096c33851178f3a1c843c98182a22b213c3ea511385b608ca888c25902f1443e0b3910d8006442e3c2884f0e35442642887e08f3f20ec3cf510790a21e4a882c5c90d3d) (ReplayFast.packedGroup 6 0x236c27386c1119e02cc034800111b203dc19b833d06721dbc46b88ed22b61c84039875d11be02fc22083a5234e125434183d3079a06442f881ad09061a947d384a11f811b06096801f000e0014004815901260244010802301c2126c5098147117e476418b815d11b6233c0598069014e23848e588d10f4a0de410b915b00e6237c36087a911ba151c8f881288f5314ac3d451f188820e948d381af079e0f4c1fa91ef8b0e10aa8d3c3a500391b0600f80230166008446788bf062e05741bc82170446001c002800911b6029c8e588d111c2038400082fb0612236407b88eb0ede1524390875d017e02f424a91a704ba096411c86e508c21b1436088e511da113c3418fbd1f82170430847a58e2a1c5c47588e90a5a0c2432384d508e6076c40288490f49472e18b821d239605ac02e8c5b038247b62f48394a3d716cc0bc51d9825a007c00380050012056404980910042008c070849b1426051c46a88db119e22fc8ec82f706ce0c6c18f812511a223ac8f488dd088e47ac8f68389071623840bc864d0382364c2f88678a3db36141ea85e902f147ae26584e109da139c47188e911c20ae4325852d094947a629887a983b60fb43d487f1902e1fc28ecc1590122007c096849b000e001400480930042008c0708a13028e23548ec88bf02ba236c46780b306f20874111821711a2239c8ad83010e2201cc46f91e723ba04a429085430a922384475864d03b61b7c3d3882d10b147760ae812723b9479e38883010002152c2b6856711da238c19991e5017a1d74390876f038603da8f2c2b10d06478e1ac917d23c31f1c8efc86110bd477622085a123b7139c05651d9800e000438487130e2a1c5c47688eb11d20c1432482b9049e1ee439987c906b20ca419780f7017a1dbc8ebc8510eb9474e38487130e2a1c5c47688eb11d20ccc8d7c305057213e632491b6828f001c004815901260244010801f00460384096849b142602cc034815b028e05241a08345069246bc190835b0b0a161c2c4856b0ade230c09491cd239e1c2c8d988c9234613e4478807311f9468e48d807312a913e6053836306be007c00384f9036e07042f085e90be21a9400d83cd229e3edc8e3903705b63e2a81bc67f0d0625e227cc0b3003e0084004825904d236648de83d50bc206b435291a309f209f481b51b385f20ac411583592366092a8e7c92b00e625c28e6c91700e624ea8deca4b14af06fc00d83d2949706b41e0801c9193245403989309187230c03988c8942702cc034815f0e96132c2c3858f0b3213ac27784f109ca05245028a51149e29544c6870f0142289432582b903e21294295852d1496295c18f837902520c8402e8a13060246de127835923671ee442b87c8894b1c3c23988030e66203c4228583094a1aba0f8c21d042e284c8ad8301049e1ee439987c903e20d626c0c0fd0ff61dc641d877098b7316c62b83789767163c1ea457d8b5a0e4a24dc12d01c202cc011801f004202440ac806900120014003849b0afa0d748d8810f237a0db41b2810f05960b3c50289ff060602bc0f3817313fa36141c491cf140d15f600380050012056404980910042007c011857d093602cc8d98bb306b6043c09691b7119e236c8e680a91b02043c05480ab23a636148eac49104d5474e27388d11b3a06b48e8801b07a14746183838911ba473e2998ba70235360612c8d97238e36028e6c01f016646cc0968021000e001400481590126008c24d857d176646dc467810f239a05ac6c28d971b0202ac8e3849122d9473600f80b3236604b400380050012056404980210046126c2be8bb3236e043c05451c785ca0a4c8e2c63f048546de08780b30e96132c27584ef09e213940578a0514a2293c52a852f0e1e46dc5098307238946de1af835b238d2ece0968069176536662f886be9767043c05991b7119e02a48e68bb3061a09948e888d8976703848d38bb31b32473c1bc81a923a30b6c6c151cf85b62eba6ccc2db1b312ece16d8bb2a39b02a412c8d8ea397087418a816b17532ea45d28378a393087418a91c782d607828dbc10f01661d2c8db84cb09d613bc27884e5142629445278a55060e14bc38791c582361ddc3bc87330e6a203c402849908dd470e0af874b0b320de28e0c11b049e1de442487baa37f18dc2d451b381c201a40ad814701c246bc07691b2a2db05ac18a826a974f1df40ed87390f51126e24d810f025a0384059801f004202440ac8069000a001c5d3835d06ca46c417591ab22da46f646791b9859202a28b6c2fd055e0b2c16782c513fe2804115832322da092a5d3cba7021e04b40598023003e0084045805f01c201a48dc835b06be078a8ddc5bf0b5146e68d891b70152233c18a821d03c546de0af874b0b3213ac27780af140a46d618a821d06f12e9e087808b174e017a8d9c36100d205241a285870aca15bc3a5892500e625aa8d8c15b028d46be1b0806902920cec1a285870ade1d2c8d6c94d00e624628d3c2eb234e051c46c80df146d46ae50182cf11b146a63be83590e721f3a8d3c15b02be23628d2c5450dd1242648480df157146860ad815f119d466e37d8610974f126c8d08009093601a4010801f004602cc070812d021e077c8cd808b05b62e9a8d1c2db1fbd46860348021003e008c05980e1025a043c0ef919b05b6410a8cdd1a12336)) (q (ReplayFast.packedGroup 6 0x1c2c1aa46f183120a8a1aac937125e1fbc4a541db82b604ac0a380b300460084048809302b201a40048005000e076c157835d06da0b2c16782c505a646c40a7854b0b0e16242b2856b0ade15c4378835501fe028c3d388650fde2a6c54c846f152d21965548aab08de2a9a3d3ca8b150e11bc544435580421bc40a38023003e02440ac800502160b541aa8a8313520c0c3d381128de31c2c3878acc86ab0b540a3801f00420244049815900d2001400383550de21e9c08989b3135a268c4d2832f23c91e9e00387770ef21ccc39a87c90f760d643d3824b04f202f4119913b0eb91e9e547832f15011bc61a687a7136626b44d289b10cfe133c0fd801b07a61bc42e788650d621ea639a88468f4f0c0c5458a8d151214a4267876f822a1b0e2c1877710ae203a1aac15906aa1b0c18181130eee1de439987350f921eec1ac824b04f22a841998a788d8726ac03989a086ab29dc0398a8483b7056c059874b0996161c2c7859909d613bc27884e50292053c190833b06820d141a481db0202028436186e506aa1c2c3878b7286ab1dbc2918355163646cc596476f963a46cc59746e596d22c64595870f23651b0e5a9870f169a2d3c5a8846f8a460d520edc32103b62a8c55b8a9313520bf438782b506a746a408941db815e0d7c0ed89bf1396279c4f489d30d020d4c0b581c3136d0d4e0db81c10b7e15f43528f9883b70d7c190835302261ddc3bc877b0e661cd439b87c9101e20143d386c302d61b94297846f03b62b7c570870f09311b9656e8b4d03862bf2361c1b7038216fc352801b0afa3e347cc8c59094e0d645b682b516590d4e1af835b06a60bf41858307169a2d3c5a98b5515ae14bc252816b0c8a06dc13591c70dc9126e290853d0a86239447083558a9a480a0a3c15901260244010801f025a126c0a38069016603841ae91b106aa233c16888e90002001c16488d50586235c38787ef01ee1dbc390875d017e133c8d588bf06e20d9415787a9050a1914325864911c223ac2a186e50d8608fc17547ef864646ca3d4c15901260244010801f004604b424d814700d202cc070835d23620d5446782d111d20b2446a88db117e0d94157800900020c0417c88d101ee47743b788dd0e421d7405f84cf03622384325852b094906c61b6835d00d2139c36088d300e6237c22083a5234e06c41e946c1831607ea1aac365055e0384004800700020b2c16782c505a6260450089ff141e028c504864b09aa0a1418082f913fa03dc8ee876f140e1c84295875d094a02fa142c70f049e1ee439987c9108a0d6414286ae828f1fbc360835f06b604b400f8007000a00240ac80930122008401180e10936284c0a388bf02ba233c05388e123ce23441aa88dd0f520c248fd88eb0a9204a28fdc08b06aa001c004801f00460564049809100420384096849b1426051c45f88cf0d820d6c1af87ef23ce018a1aac12d003e001c004815901260244010802301c2126c5098147117e233c360835b06be1fbc8f388d1014e238446d80b300d20d548fd88df074a469c0c8818b22b6070c1ad88bf01c205742a381290012000446c80f7067a1dbc47687210e161d7405f855523fa111c215842f07ea0f3c2f78610a3f70d7c19088db02b201cc8ad833f0316235c0df85cf0bde17c447388e9056a45da1aac0070012056404980910042007c01180e1025a126c5098147117e1fbc360835b02ba151c09488cf06be479c46880a711c20d8c46d80b300d200041aa82fb0612236407b88eb066e0cf419c876f11ae23b48ad872100e61d7446f80bf074a469c24a86830aaa06448fd91fd8ac223942919202a3f7111c2d0842b09da0fd435291a504d23e628f3c0a7025a236c07080b302d606dc0e085e10bd247741ca801b03163e348ad807311be11041e684e111c6128425385a91f2218e47cc51dd82ba151c02e81288fdf001c002800902b2024c0488021003e008c070812d0936284c0a388db01661b0446a91f522b601cc46f844106c60d7c1ad88bf02ba233c3f788d10602476447391e723ba04a42a1854711c247e63d488dca3b317bc31647ef8d820d6c096801f000e0014004815901260244010802301c2126c5098147117e05748ec88e123f604a429085470a92237447591f90e1a193436d88590e6e1fbc1f451fb825a007c0a380070012056404980910042008c070849b1426476447088db01661b048fa915b00e6237c2208363117e0574000812700ba237429591f923f60b548fe88ed06961c2c13680bd0eba1c843b780f90aa2480c47184e10ace1682901c4cd089e160c2379201901e47fe42b8802a3fb11041b18321068615b446b85a1236613b438788e8a3f70c8400088d901ee0cdc19e876f11ae23b439082b10e161d741ac80bf0f9e13342aa88158e7220542c151f5867247d446c51f98a561b041908147000e00240ac80930122008400f802301c204b424d8a1300020d5417c88d901ee0cdc19e876f11ae23b4390875d017e13342aa868323ef160c406873d10be45f28ecc6c106c604b400f80070012056404980910042008c070849b1426051c45f815d11b6233c05980690a86139c8ec82d523ea456c03988df0882469c2d0818f0ada0d2a8fac321067e0d1c46b88ed23e71c2c8d951d9800e00240ac80930122008400f802301c204b424d8a13028e) (ReplayFast.packedGroup 6 0x5ac0f148f787120182171c101015109d605d893a83b7040407f81470046007c048815900d2001400382e311b6231c0378137027201c448d8955015209d4487816b185a076a13ac217060e044c3ba87770e7a1ccc42f87c903f608040c4860d126e2584385917d04ea0d62171c10101fe051c00f8009000a001c17180a8919311044d285a085c702cc04580ab05c62e7c5d18d6d04ca09641bc8d71042e06a46b782a304fa126646b806f122d0b8e171849918590b8e0ed82e300cd1fae038891e893330ec0b5838900cd0b8e273844707123c5c1ea8c3904ca06cc1bc41db82d630ac8da410181fe051c0598023011601a40048005000e1d2c2c3859709d613bc27884e50932076c1af8101015e1fac083810505c60cdc46488f70afa0e4c2da81c091ef1a846d08dbd05022ccc596867d1669232602f806102d60f5c0db801b08551fae27d83390209051622f84610c7a147a080c35f028a02cc045810083b702cc3a584ef09d616642cb858f02be03fc0a380230042022c0048005000e076c05791b500be1fac10b84fb020e041416a8009000a001c4648d85071e0f5c20048c9848a002400281a902de09641c98da1225a366a3f5c74b09d602bc3f591c283b71d2c27784eb0b32057c04581da893302cc045849906be0cf4082874b09de13ac0a2874b09de13ac080d183020221960b5805e89331d2c275859902be126405791b500be1d2c27580af09ca13c42cc8587020e0414364830d0e061c1433d85c110ca1a8c11a82ec90cb463417647eb861a041227dc4fb00e601c450e44fb949a01bc57d44998e9613bc275859902be076e05791b500be04020a2c1c10afa3c5a080cd6d1ae605bc1c940ff828e02cc00f80210122024c0ac806900120014003815b03b60404157835d2362053c2a585650ad615bc2b8814501fe12644858903120223dc385832909f60b1c160890711e619f43e0c2f923c514968f0835889f7242c385890108de23fc47a87ef014e23ca24cc36d06ba01a416482c305a2268c3608159119247343f791ac828b02cc034815b06ba053c2b8856b0aca152c0ac91b9093104060ed80b30046007c010806909f60d041a2810111f223c403988fd0ade11041d2842f18ee0072080c7c109f60d241a2834106760d8c1af832103b6056c0598023003e0244049815900d200240028007028a15bc0a4810110ca25844a589370f4e256c3858551024214942d084cb0fd6257433f82b5176e1bb442f873d0f8e210c1ac86af05f619148b6890e8fd713a4271895708de2562292c5510e1610fc4a985250dde217c39e87eb07d9281e0b581c090cb11041d2842f234e06448ec8610828b13ec1a4834506820cec1b1835f03b6051c0598023003e02440ac80690012001c8e691a3239e46b438587ef119221942c385890ad605144d890370d4227a67a191bd1e41219600f81db09f60d14003815901220cec8d68341239a0d248e7870b0fde232401191a306be1f041b1815b016601a400480050292040443284e109da40dc350811d09ce13848d68dbd1b2a0efc0b5845f1b9224446ef84a10386248a432d1cf239a01a44328a0713d229dc223867f137d29de35091950d3e18e41d484c0937f029c08e8dbd137e3652503c1210b4121962f88d99037e1af433286530b921a9c1d4846309811f0627d834906820cec19081db028e007c010809102b2001443288c1121623dc3e088f490cb13ec1a4834106760d8c19081db02b6051c0598023003e02440ac8069000a21945458a070ade29dc0a44a0786920d141a0833b06c60d7c1908a069517231c4b0894b126e1f0638582fd02261dd43bb873d0e661f043e4835904e20b7253bca8b14ed2a362518281127d2a2e27380aa94ef11042d0810b0a6e02aa503c159239a468c8e791ad11861c2c17e81130eee1ccc3e48359056a27a42f881c109da09a46cc49e992da01cc49347a78f4e25824d2c3bf08551a96308842e89f7076c0ad80b30046007c0108091012605640348009000a001c8d8814f0b0e16242c585650ad615bc2b884fb01fe2694352890b12062404385846f014e23fa352c31706f202cc034821723461a945038a77046e27a4543d1950d39281e2f88d9907a61af433186530b8e16a2352c217239e47344d89037176e047450386a18d42169c3524a079b62365413e81a91b3d26960ac89a511e6242c47e88f70e1601cc3f788f111ea064c15182ab139718ec12049a593961c2c4d189a512c11bc650386f0939705644e58217119246b43f791cd140e29de0c782a2940f090431d89e9831e0aaa4e5c11f06f126962f88d9907a61af431785c70d4e006c12082a289f702cc034815b029e15c42b585650a96076c0a3801f0042024c0ac8005134a1266460890b120624043858529022a1dd43bb873d0e662024407849909f526960038005003e008c059814703b621944d280692362056c0a78565021526fe0b78394936317c46cc83d30d7a194c4d6c5c70d4d2696034815b029e15c42b7856b0b1616242c3854b02b2022c1868379043a085c02f91a3239e230c4d28911060e044c3ba873d10be26b48e68235054e0a8c17685c90c6e1a724d6c32f206e45f2488c90d00e624424d2c5f11b320f4c35e86450ca6171c8b586a700360a8a4d1c70b0e1e25fa4d0c73b103121960ed80a88f4f))) (q (q (ReplayFast.packedGroup 6 0x1bc09c813701660564034854b124e1c3c15c86f1124602ec24c875f0dca1c5449484f9860a13e2372c15d0dca16823afc53d0a86249423789208dcb0ae4387856d125619f4392891911820874372890c8e4b0ae438787c08de311042b383a1098e14841e9842f0b761c4c38c86108a9711040378139026e05740ac80690e2e17c46cc85210d7a0f5432289230cf616c405d88f709322494346892b0e1611bc490865d0a9624a2125c007000a002404980910042007c01180ff020204540a3815900d2235412581ed042e47d446988d70de223a427686ec8de304040ae80ff003e02440ac800700021c3c15c87ef0de2236403f83110e9a0de439287150ebe23ac05f83050c92133c14248d3842e231e0c481fa8de30ae4387815d0fde236418883790e261c5447688eb065e19fc182852522fd1bb60ae87170be236641bc81c10b660c6c0bc424b8166056403489110496456a2a5c3050a4e126e37686db10be2184429424ba3b6092a1a9d1dd11b9092e0ae88d523a6092c474870f0882148447183530a96126c2d0454b85721c3c2a5856d11da19f419986f111821f0446c48c182ba0c4419b83788de30ccc15c870f043a2344372c30123c51486220815d0ace0e842d083d3079a150c2a391ec86a723540ae91d3049623a438782b9088202cc47184cf06a6238432584a508de14844a988e486a723a446b88e30d020cac387844111aa05742a185a10a9615b447686a106a60874468830123c90d4e4f4811d1b2a46f46de424b888213b42f88d9907aa07c624880ac822b02cc0ac874b01be028405184cb0b0e163c2cb84f109ca0454037813703e2085c46086e504960d4c15882b916651b9619f86f086a7092c1a986e50e1e2db405d8b3291830c4419c91c28dcb46cc37282f91666192c8db4353964602ec5a7424b962602ec58d41f182b213ec57e8aff15d22c1432582b90e1e1294237852b16022be41eb8145023a10020a2c1450a350456059874b09ca13c405180a101be043c5288a4f1426289452a864b023e0ae438781f108de470c5298321020628dc17c91b6820303fc0a38023003e00840488159000a04041578115049623e450289a905960b4c09b8a8311a62ada125c2af05920b3c168892f11b6231c4a5895c822b04041b6835d055e03fc0a380b3003e0084048815900d200240028007022a092c46788c100de04dc03888f111fa26ac1a9830311e60b0416688f5040202ec306890109c2159c1d08a77098d26ae220837106da1c2c38787111216241c482860d0c5717ac315424b86e20dbc1578159011601a427782cb058a0b4c125813700e226ac2208a8f074a041c1e983cd0b5a23da547ca8f1ada35cc553c5b502ed2a3e030844115163c5c1ea8a8d8b5e05da545c389015d29361b2835d05d60bc4525c63f047d26ae5428ac111a626aa125c98113fe283c50083030e1e044c3bb87790e661cd43e487bb06b209e4125494b826e234e181870f06a51dbe039807111a5045608082cf2371040607f81470166008c00f8021012605640028101022a23e450289a90e9604e426584eb09e22ac455b852f0e1e1dba08ac10101fe051c059801f0042056404580690012001400380df119e01bc09b813900e223c408a88fc84730ce41bc41158166037c4608239129604524d2c21503cd252e05584e70882233c05983a5020e469c0c983cd0ac223d424180bb0982240208acb9f174635b46b98ba10b6a05dc0ba88f704ca096410a890306f235c42948347067e045448588f50eea0a0439e885f0dd908e605980df0156139c22083a500c2076e1c483cc820303fc011801f00d204040ed823911b601bc48d8217020a1b0619c86c085c71f841ce423992960b8c0ed810101fe02cc011801f0471254e2b085a0847302ac1af8069020a0ce411c891192221e4a47bc4410ac223dc46485a107ae139c1ca494b85c6076c08080ff0046007c0458009000e02ac4a58953134a041250ec55f0b41269610b8005061a2f0c5e283789187085c461818b036d254e05989110f26041405580b300d2254a4adc58b0b1a0de24a9c44109ce041c29b856104720dcc1ba85a084730c3422084e7074a0f4c1e685e10bd212448de85a9047209aa4a5c05f00c208740b583150712316a48fc56108820d8c1b0853907ae1684216842b078a07dc0df462d8e3218b2488c07300e2456a47bc5370a720e52432c447074a15843f5c3d708551e9e1a38339067e1e9a3c9c8df00de247a3aec7c906b1076e08080ff028e008c00f809102b200140ed83210eba236c037891b068e0ce419f8a8a8ebb0b8c12281db06c60d840808147003e00840458009000a001c05584e70fd611044328d6d1ae609a412c848f090636646b885a11aee15b42b3875d0d422a346be475d84da08bc3d887210eba1e4c06080bd094601bc6be817f053a35ba432c4410156139c1b1836106be01a4432894b1e2e0f541e6816b035a019c0ff853f084e1682432c4410156139c1b18361016623dc78b83d5079a05ac1348259035a0e840338f2d1e4a14fc0f7827d0926168448b856122e60aa23f5c10101560b8c0ed835f01fe051c059801f012201a40048005000e21946b68d7302d61fac461ca4b031606fa3f5c159118624448e8806f0fd52196055808b1296219478b494b86be0d6c1c48067121f) (ReplayFast.packedGroup 6 0x244049815900d2002400280070116045446788f900de04dc09c807111e223f408f81450e121c5438b8909120e029c32988fe828b02cc0a280a704ea138417bc901017623d40c991a6823f02cc479811f0e121c5438b8909235e241a08fc8f311f211040ae8145023e23fc13a84cb0b0e163c27084ed1202241c23782b90c96240c252852b11f60f5c46483fc84eb23fc22084f90472240c2378900823f23e4273811e828b1c3c0a28906847311040ae8567074216841e983cd0a8e06362d68394828b1104385871112162414306821b0c55047e47988f90882057405985430b4215b42b3890b12021c2c05d88f5067e047c1bc821502e623bc1808145120e0ae433e91e2828b051408e8d850922120c35f8d8b078212846c341459e2e120c2488f1b0d7e12841e08f18823f23e417b831b063e05cc477890923d223ec1c4811f1e2d04560ae80b302b201a43a580df0142028c26585870b1e165c2cc84f109ca28145418ab1156e2acc03780710c961c3c15c80bb08de29ec55784a515262ad4296852b067e2ae4556831f07ae0de42168145042a18340fa811d02e60aac1518d930c6a2a1a045c10102ba03fc0598023003e0084048809302b201a40048007022a022c46d806f026e04e4038891b12aa085c0c6831704720de419f8937049702ec4ac83af0317062c00e42398e121c5438b895f12ba029c3298956831b085c0ae892f0f4e06341bc87090e2a1c5c4af91af12b906363d3821706220c7c4af870d118e0d52045c007000a002404980910042007c01180ff020204540ae8147016605640348239062e022c09b813900e20634265859909c213b4273824b042e09d41bc8347067e1a841a586e5127e25ec81b88d312ea247c19046e5868e0cfc35089a3042e02cc05d849b1292251448f867d064326fc190424b80de02cc0348911124602ec4608498831b01c409c813701660564034824b031a1c2438a8717014e1b943af896d12de259c329c4d50ca51b9610b87c10e2e1c4c35086e5127e25ec81b891c8dcb1c5c389859d016602ec4a489450cfa24644f4434b927a02ec4b9418d842e0c5c0ae80b306f20d1c19c833f031a268c372875f12e224ec4b6867f014e259c26a88d312d614f42af85a1088e0d2c4b146e5862e057410b8379068e02cc19c833f031a268c13a844109f2029c24d893f12f225ec4b9897509aa40dc469449b817624f42378940831b17c46cc8665031a1af4322865f0ebe19ec4b78971129a259c386849a849704e403780b302b201a448886f11246029c49084cd04961c2438a87171252249c329c6470a5a152e2c1920108e5092e22084f9124a11bc386870f1252249c32f8d9881170c5c0ae815900d2022c10b87c111ae092c2cc84e109da0de447188e9068e1a043508321118604746de432191863d0a125c7c111ae0c8446f875f11c6092c47486810dca152c47143218f82235c10b83210e121c4c38a87170e3223b447588e911ce156419782b50cfe45f442f873d0f8e20941ac861d0612173c50388d086431f0446b8217062e05741bc8321068e0ce447688d90ab21bb43d288e90cfe029c47084d50ca6234c472853d1439234e385852323ed1e9638585f11b32199435e86450cbe238433d88eb09370bfc296849a8ddb0c5c0ae821706f20d1c476870b06421f0446b88e30d06063447486a1099e029c470846f11ca14f432985a113d214444df88c3023a0ffa329c5590e16111c46e834b8a5647da0c6c2170be2366432986bd037e0634353408b82b2022c03489110dda161c2c7859909c213b427388e311d22384387846f11ca234c46088e911c6235c34087a50695234e470831702ba0de48da88d111a6040c46c886505f647e2469c15d025247c4031434b82ba1a841a581031e863c840b788f68f4b11043d28865074a26fc380842e8f4b110418b815d025205141eb83a500c610bc0b587011e411bb622086f111c61bb4474870f014e238423788e509f20d8c3d291cb11a123061d2818f00391bb622087171b32199427c865f11c22394475870d08dd1b9638986a11239152e474870f088213e4472846f014e238227cc15d1219092e220815d0e2e17c46cc89b10cca198c1ea856d072a151c2d04239800e001400480930122008400f802301fe040408a814702b201a41258137027201c42a584f90996166427084ed09ce230413a87c1042e0574372893f12f225cc158870f0c961fbc142894f05ee08e2372c21702ba02ec4a2893d0e1e0ae4376864b08de0de425289410a56247c49c427592d21f0413a44f9842e02cc46984f90dca1d7c3e0815d122a24fc4bc870f0fde253c188833906f21c4c350897b0cfe247248ac0bb128a1bb448a871312921a8433e891d989e246608e8bce922b05741bc83470672252449a867d0e49243629e89528ddb0ae438782f7063e0d644a387c90c921ccc3dc824e89f3085c0ae87c112760ac448686ed12da1c3c3f7894d06220de438a84f912dd24361a3833912e247cc4a648d3816624c43af88c1926602ec49687c1867e234a3afc4410ace0e8426084c707a618e42dd85e90b511b9622082170e2e17c46cc86ed0a421af41e9862f068e0cfc4d6454b80de02cc0ac8069122224542a584cb09c213b42738923124e248438782b90c9611bc25289250a56219448e454b8882)) (q (ReplayFast.packedGroup 6 0x16bc1ba836b03ce05d238ec71305ee09a458f46f18e260bdc58f859d06ee0dd40b58ae3013e17ec45942f79a1a16bc38b871316f21c545bd871906e20d8c12286491a460bdc3388ca10b4e18bc2fa8d27035a320c152827f02311bb623781648dcb029c4f746798e6e20aa339c013013917f626e862a8bf7043c0eb804b00ce2f1221cc5fd0b4617ea107c6790b4a19ca09dc37506e206fa08cc11900861c4c378894902762cd42ce837706ea00ac04f88a682331c4c38c8b4702762cd421c87171692174438a8b4b0e3a2b54384820f0c3e20ac39b88130f9a20a439a8769104e1ccc3bb86e51a46192458a86f112920afc0ab86ed09b2029c06d811913a11c763898719168e1c5c5a4813b166a174438a8b4b06ea0dac38e8649162a34340f187190e2e05c40b585fc8e3b1b9469146f18dca1bb4389871716921c545a58d230c921bc2372c6ed0e261c645a38717169204ec59a85d108721c545a587090c8a1b942d585f30b4e19c438e8ad5041e0c2430f88270e66215436f8535014e274238ec6e50b561c5c38a8719027617cc2d386710b7e17f41b881448de3029458a46ed8e2a1c4c5a5871716922cf4323813b0dca0df469146e58e261c645a3813b166a1c5c5a485d11a190df638c87170e2a16ac33785a70be505fe1be8cbe82771c4c38b8b490e321c545a5859d0b3204ec0bf8b3d0c8e348c1f683d5079a32fc2de85ab0bea002433c866f032e091431a8ca1045e1ebc134871d18ce1e140b343ed8b620e520bfc7130e322d1c09d8b37086a1c545a585310e2e2d24384859d0b321b941bd817f07a6173c37688a70426187c41387330fda0fb402689d1014e124458a86491a451bb638987190b3a0ddc1ba809d0102020c30a8d1e8dcb16642ce83cd02ff1c4c2c5837706ea0dc41b58363002a00641d4814f238630745a18a35016e252209dc7130b3a16641bb837506e20dac1b1813b154205fc08a8015003202748e188a7005225220bfc7150e262d2c38b8b49167a191c38c8b4702762a842e983e31a1a348c2d586e482771c5c38a859d0b320dd41b8813b1a4605fc2e783d503820e241c582690cf105fe09d8d2307c634342f4817f0dcb0ecc38987170e2a16642c586790cde091431786330c6a349c67f8ca1045e1ebc38e87d50dca32fc1e08cd1097e127c5a146e580120e0a0bfc19707c60ecc2cc84670712045465f800907021f543eb871d0e421e443a083b30e26005400d83a500662fd46418b3b00e605fa09dc7130e2e2d2438a8b4b0b3a16642c9837706ea0dc43238649167a2c541c48115014e100c00a801b013a051402f411981661c543898b4b0e12162c1bb83630a6a0c2c2c1811906b204ec070814b14691b0e1ce83850d8344543ef46a5842610f430f4653860a1b7a315c30b0a6a1acc36f854b908a148642b885489f344cc2fa44cb8c8e135429686b3094b11c48ff884489371f743c78168893345940c2446f8f1a0ff640587da86ab13cc24a846486a714d408d434b978a076463341db8c7a076a190c63f05d2090a17bc5b30c6a4462157c459050b000c3fe88230e4d09d62e0860e84970ba40824239909e1cfa0edc7150e261b2c28b8c0083631e6c0c5ccb70739051e13e9134828b08740b581b6823f047c17f82fb1375047e4da830913c1045622381da82071b0c08d4101837e06f410e91ea81ff162c38986a481170d8c2c5814c8047008c00f80210122024c0ac80690012001400380ff0202022c1578371022a040c46788f900de01c447888fd1356047c47f8275099613842768901120e02ec23788f512060b04479864b094a14ac43288fa823f11041b8815d0166150c27385a10ace0bda081c1150166056403482c30206051c09b813900e2047c49b824b12a9047e16882c305920abc059811f028a062c0d8834b127e24cc4bc84d50c960a14180891306da0d941ae81fb0356078a0d8c4e10ebd062e16882c305920db4498893b12da1c3c3f786c11299051624a80bb069624ec496894509aa192c252870f0a56126c4328938823f0b4416182c906e20574059854309ce062c0a284410ebe168449f893312f215b438786a112f61fbc33f811f129d05160a289688317139c2a182d105860b241b8815d0166125405d893b125a251422085a10ada1a844a4867d0e4a24d408fc11f023a36541d281ab0039051e03482d105860b241b6815911aa235c474870f0fde1b048d541458752062a08fc2c305922932081c2c3022a02cc034876f09321e4c081806f0176246c49184e10de1040e08a876f0f260b0c24c82d105920dc41b282af0166056446d88d511d21c3c3f791ab0362238426a864b050a0c04468811f09c2238c23784a511ca14ac0818352823f110429084f911c611bc472411586da0d94157815905960b3c16282d3023e04e4038814515062a4c55b870f0fde2a8c0518ab109aa192c1428301022a29ca0a2c2d3058a0b3c1658371055e13bc0518145088213e40a3823915122b245618ac50e1e135432585230a95051e05d8a9b15022a5c54f852309aa192c252414586da0d941578ac1150a2a5455f870f09aa192c3f78285154a0c0408a8a74823f0b4c16282cf05960db41b282af13fe2804507870f0fde028c8d58a0909aa192c142830113fa0456526811d03cd022e08080ff028e02cc011801f0042) (q (ReplayFast.packedGroup 6 0x93c0db860b0b5e17ca081c7130e3216741ba8377013a22e42cc858b086610ec21b8b7d16e204cc21583f50799025602187150e261c645c78717171a1c242ce837706ea1e9406280cb019a00440518a7102322e1404e89fb02a60ad419684cf0aae22e429a830b23120254081473b8e2a1c4c38c8b8f0e2e2e34323864916fe0294590428b909a0a2c39d87be8f3721843de40a38e2a1c4c38c8b8f0e2e2e3405182f716fe191c3cd47a586ea0dc41b5836323851e6e38987170e322e3406580cd02321a845c286811a6d1e4e38488550dbd1dbe40b876c8ebf004c0fe47218616046a329c6490ca5093e1278cb1077232ea15ecca719160dc41b18c2305461c820c7c7190e260af42e8818e857b1c6438982bd16e11d6e1ba8371140d1d4e32c880c8e6f16741bb83750106026a339c76910922042336c7370ead03162cc8371018a1d2a32cc8610efd18ae42888388bfb115489e822e89f30a1422a437d8e4e000a127c3bb0ea507ae6688cff093e349a0c7c5d7159504062d9817681031c4c2ce859906ea0dc41f6810107aa020400d81bf1a1a32fc64181a107762aea040c08105ee04041f6837506e2063c1be82690381063e1f6810101020bdc12787170e2a16642c5837706ea0dc41b1820f090a0df40df818f002e004c08c84c1029e07aa1bec59d0b320f54389873f09f21d6c68682bd8ba62aea127c59d0b320f5412782bc85ef1c5c38a80a30142083a15ec59d0b320f5438c87170e2625f44bf875b12c1093e389859d0b320ddc1ba8371002a006c00c809d037e1d2c43b890b005a2582080c3ed01021c5c389859d0b32162c1bb837106c616ac1278101079a0ea43178635002a006c00c82ab029e1d2c08c872503d625fc340897a83d71c4c0f58a67016a30720f5c0b9183905fe260869c82031c5c38a8671014e19ba040c10107da1c6438b87150b3a16641ba8371010209a42d991830ce205dc00c80170b4e06fc1e685f2810304cc040806102fd020638a87130e2e2e4438c8b8f0b3a16641bb83750ce6027456780150102020c2e983cd0c2a10e4688417f8e2a1c4c2ce837706ea0dac04f81eb117a4514573410187da191409987170e2616742cc837706ea0dc41b58363020202ac05785fd04d2470c0db80190022033406583cd013a04641be862b16e605fc5c0410187da0af405485fd0e321c5c38a859d0b320ddc1ba837106d60d8c8e180190022033406583cd013a046408085ab05ed04062cc859d079a191438b871306e204043158b73159a00b445d462b8b3216741e687190e260ad4315875b159600b445c462b8e321c4c3848b71157627ac5b785d3099e18aa2fec37506e20dac1b1801723850af624283ed0c8a1c5c38985990b160dd41b8836304d219b412e80a50cb20af400d80170026130454382a7023217f437281c08bfb16642ce83cd0e321c5c389870908721cfc27c82b50eb62aec4f585fd12c11d6e2e88cbb0ea70edc66644f98e2e16642ce83cd0e261d4a15ec7190e2e16742cc837506e206dc15e84f907a90af61b88375036e1c5c38982bd0ea72dcc4bf802f15990af61b88375036e1cfc38c871708721c4c3848753157627ac4b082bd0bfb174c2fe475386e20dd40db87130e1213642e88c6518fe066c4d9890b057e18aa39fc7190e2625f4565802f16e11c96654912b191d093e2d587190e2e1c541be85f3014e093a372c7190e2e16742cc837506e206dc1e685bf0be50fb624883ec8ce716741bb837506e219cc0db424d8c920c1412686b30f72215c42246d782720e0a30fc37106d64752237c387027311bc0b341338266005c0098138826704cc633871306ea0dc439241398dca173c38c871316ee16741ba8377013a22cc1098709087a187c415873710261f344148735108e2fd45c9871716f21c545bd858b06e20dac1b18c1d2386053c4b28a5b09ba0afc09c81370d66160c36b83588e4b06dc641819b15791c8613e81188e3b1cec3ad434b86ea04cc389836b03d60d2c57146e582661c4c38b8b790e322ddc1ba83711a1a174c0e08abc82671c4c38b8b790e322ddc0998abd0ba61b940ba85af1a191b9638b871316f21c645bb8133157a174c68687170dca05c438c81330bea16e468f46e58e2e1c4c5bc871916ee04cc55e85d30e2a2dec58f81770c9216cc2d78d1285ef17cc127c5a70ce104ce17b87130e2e2de438a8b7b026619243238b1f16ea05ac053806482670bdc02181630e2e1c4c5bc871516f604cc459824f13de019429a830b02d62c7c15c835382aa4702127c2f700b21b92099c13304d2348a099c7190e262ddc21e821302b20bdc02181630e2e2de438a8b7b0e122c7c18282b90e3a259412787b90f761ccc39a87530f921de404b835902660d4c4f7413380d21c5c38a871306ee0474051808b041e296c0998c4a8e3b1c5c3898b7909ba0ae438a8b7b060a1c645bb843d0426056417b804302c61c242c5837706c6093c3dc87330ea61d9c3e4809701b60d6403480b3026e053c52d42f786ea0dac0f382f68de316742cc837506e2295a17bc2f70dcb348c2fdc5b322dd0bde389871716f21c645bb82f70ba62af437888b30e2a2dec3248647163e2dd40b58ae30bf61b92378c59d06ee0dd404f42f78e2e1c4c5bc871516f60bdc58f871d0e421bc44f78d23014e191c5ba47219a1a) (ReplayFast.packedGroup 6 0x45c107825d0eee032415340cf811e1c4c38c83630b1602cc1bb814b14e202d405b8717171a137404d84f30e2a2e3c185853502aa0b540678b7f0c8e312c08b820f04ba1de461b8735227e04f64028470819f1c4c38c83630b16023c0598377029629c438a8b8f0e2e2e3438485990b26137415f80b7016a2e1408c845b098619ec34d86930b52033c322864909262c842da82350c3d033e18585350db6152c35740c98e6619ec42286ae81371c4c38c83630b16023c0598377029629c4096805906ea0dc41b5809b019204cc1ee8737117201345cc8013238606dc09e40c98e321c4c1eb80c916f9026e04780b30b320dc4067874b0e321c4c04780e30b3a0dd41bb8059013622e40968b990092000c39387290f660394087897d015202d41228259045a2f82067c0b30e321c4c1ba837106d60d8c00a8013238625f439f80b7016a1e4c2d78b85023216ec34985a881931c4c38c83630b16023c0598377029629c40728b6501c604c409680590b3a0dd41b8836b0192214c42a873d0e661fcc40780cf0026027c8e181b7117204f6049897c819f1c543898719171e14d40aa80590e2e2e34384859d06ee0dd404d8b9917b222e400584330006160c205872f099e13640c540c98e261c641b1858b011e02cc1bb814b14e2023c38a87130e322e3c18585350e2e2e34384837106d6194c36f8b210c8a09ac11a873b023202d44be408f8e321c4c38a8b8f0616023c39988550a6a1c2436e40c78b6a0e4a049c029159502460aa811a811f1c4c38c81550e2e2e343b3808f12fa137415f80da811f0dd41b8836b06c6470c02c87130e3216741bb8375011e027c45c408f8e261c5c38c8b8d01922e14267880f0f021c545c7853502aa1c24047834f056a04640638a710aae160c0498142811f21143898719011e2c8438b8b8d01922e142678091101e1f243c08715171e0c2c29a81550e120dac1b183590e761abc3408119018e29c42ab83270b062d9411a82eb01c2024c09e40918e321c4c1ab8211041a2b2c57287130e2e1c645c687090e76024435940c98e261c640478b21108a1f2438a8b8f0616055402c8717171a1c242ce837706ea03240678a7102320ad419683590e76029404f8b7f11721354108820d0d662b2c57280918b9e1d6a047c7c90f021d9c38a87130e322e3c185815500b21c5c5c687090b3a0ddc1ba82b902d625f40c68575099e2e143d280c9019e29c408c832d06b2050c034809b1172024438c87130b320dc41a8808f028629c4064874a81231c4c38c8717171a06342678b850aea1d9c0b5897d05721f243c08715171e0c2c0aa80590e122e7406480cf14e2046419683590122050a0c6c7130e2e1c645c682b90e2a2e3c3248709108a1acc0c687150e261c645c78717171a192412280590b3a164c1268c23041e0204184c491080509362e787130e2e1c645c68245021e01642ce837706ea0dc404f88b9009a0d2c126818f002e06fa126c59d0b322a2c1ea418d8b9e1c4c38b8719171a0ae438a8b8f0c920c2c29a837506e20d4c0b181c103462b2a0b5c2b902aa137406d41458e2a1c4c38c8b8f0a6a14b44fd80a716fd04de424876881ff1f2c1ac40958b5a17ca045c7190e261c5c2c5837706ea0dc41b18019002a006c0a781bf036e29c42de85af0c1617cc5c283a5016e2df40388bd280b31c4c38c809512fa1c545c7837106d6022c1858305061227ec5908ae5023a029c8ee8059117200ac0148b7115961bc40a2816b031a17a400d86e481171c4c38b8719171a02544be82bf09ba010c38a8b8f0e120ddc07f857b0a6a14b429889fb16fe04cc08e80a700ba016c5908ae5117219241068103011629c409b86b30b9e00ac0148b710de22b2a09bc157108e212c39a87390eaa1f2c3b6809706b204dc06d41038e261c644be8599002a04540158b7081ff1c4c38b8719171a02544be82bf09ba1c2408180ff002a004c39f85cf049a1ac4359867b0c8a1e4c1f4424d8e261c5c38c8b8d012a25f415f84dd02ae010c38a8b8f0e1216642c5837706e20d8c422884b0e661ce43bb876d0e42036c4fd811d029629c405b80b5170a046426082a3089a08a4265824d0f4f2dfc0538b208e7f16742cc837506e206fc1e9873e8f271c6438985990b160dc41b184c70556093e5c280b9023103fe67787130e32162c081836306ee053c5388717171a02544be82bf09ba055c38a8b8f01fe2e1405b80db07d21d9c32287330f2503fe38987190b161c5c5c6809512fa0afc26e87090b32182c26084c7089a19ec07f8645090a1abc2528b7e81ff162c2cc87130e3202544be836306ee053c538860b098e16741f480b50232093c34d83e101fe064c00e460b8e321c4c2ce837706ea0ea404e843796e200ac45c43e98e261c5c38c8b8d012a25f415f84dd02ae010c38a8b8f1846036c32386490ece2dfc5908733014e1ddc39089fa849f1c4c38c858b06c60ddc0a78a710e2a2e3c38b8b8d0b32130422d851516fe191c6258bfd025a308a081c7130e2e1c645c6809512fa0afc26e815700861c545c787090b3a16642c5837706ea0dc405980170022006406d809d0ece1da445c87330e6a1ddc3f687cb10221c844fd811d011629c408185830aa6156c2ab8b8916fa2e14215842f07ae0354099811907d20cb41bd8359079a081c5b8873f161e))))) (q (q (q (ReplayFast.packedGroup 6 0x16638b80590cfe1a0c2ea408b8e2e1c4c321805901162aea321c67f0d062db230fc7b110a21f841cd461d831e2db42e98ab28c17330c0c3457b909e1e140b24557a20e1f5a2a5c7190e2e15ea1d2c1870193000c3958798813f027c2ab8cde813f152c1d24081813e020406485c10b921c4c2d387150d9a0ba46008c8681930d8c04085c10b8e1c4c2d38715013e1b3436587170b32162c1b582eb0a2e2fe400880c909821a822eacb831591155e66484a31829152e24f84a7182d063e38c818e810302042e2854a86e3128426a4081813e175438985a70e2a1b3436584f301020b546438d311802076c1748d03194a09fc89f849f002a3352040c7130b4e1c54366808105d2300464140818b8616e438985a70e2a1b2c27986cd05aa0dc41b58363054a0bac28b84710276020429980110aae3034392828118dd020664f8ccd1a2e02048a48cfa8bab1c4c2d38715013e1b2c5ee8c010a322fb21d2cd070942309a0c7cac717062daa02cc7170e2601640c783a50baa2dca2c9c5d30baa2c122bdcb0d14fa175c581454b80262fe204fc09f1a6513561cf84cb80061f84428871e813f17142e185c10b7233dc38c8713180a109430a83e103da027c28a8c930b32162c25f847102760f8427984d50a96337c2658287002230522a5c3e109e6132c00887190e2e152c1438c17093e1cc40c18b8316d6174c5b6454b984e341c250873108b2060c3fc8b8305c7214417144cb86e20d8c26585338e321c5c2998b451662174c59944d59a2e333467d849f0e62061c1438c18813f027c2e285c10b4e0dc41b5836305e2135204fc42507c2171404f85151926170c67185c109e61c64389861503da34f46568d0b04fe127c3988186813f17141b185c106e20a941b582ed0e321c4c30a81ed0b72027c2a585930af6324a2c9c5c50b721c6438b8b271652174c09d8a908af717042e280110aaf1c9413f8287181d152e63f8081226a327a299c7190e2e2a7454f85d1152514c62e185b908e114b62e285b902750e9638b8713031e2b3208cc7170e260e9408c867f0cfa2bba08cc7130e2e0e9408c8681161513f689b818689b3174456444d58486132e00882aa88e316742cc83d2886f168c1c8442d8b3a162c216840b8b3a162c1e885c308550fa627d88ac80ff01fc001911d0e990f4638c871306ea0d8c30a860f0b8a07ea1e7c6550cce16a21d2caf116222c1a1bbc3cf0b2e0f421abc31f0dcd0d4621f87ea869b111c29c85a086971c4430e43098412186a17bc715059a197c35d42bd86161b7215cc637022d093e270856708821682126c5830ea6050a08dc159009a14cc08d42378006325c07b422d8c661214231418d857e13742c1867301b5062e31b86cc82d706c40c24095878202520a5c3f500c1051640b87588283084c21e8096827b12441c941338c5e16ac08bc5bb0b51044e2f085a882070564038855b012e1d443ab8861105a1dfc3bd8141069a044a067c8170ef903162d885a88127024c4fc89e301e6267a049c0931492039c5b140a38712100a04fcc5305b632b2049c0ed01ca29ba047c5c30c1d022e0be8c7e810331fc68b827f193d016606280590102028c5e54081810201642c987150e2e16740458309041d022e3898719011e27ec17b80cf0e261c644be859d06ea0ddc02c809f1172022c04940cf8e321c4c02c8593011e27ec0538b7f028a1c5c5c682f712fa0afc26e8081018a1c242ce859908060dec2d884730726200c1e987330b9e211435940a38e261c642ce837506ee016404f88b9018a02345fe87130e3216741ba837700b2027c45c80c5014625f40148acb01020dc4009810300220af40db82590159028e3898719011e27ec2cc83710145020638987190b3a0dd41bb8059013e22e404789fb0b320dc40408acb005225f4051c0a30e9503163898719011e27ec38a8b8f0e2e2e3432386490f4d020638987190b3a0dd41bb8059013e22e40628715171e1c5c5c691c9164219240408d22818b04cc02c87190e264514572408f80b21c4c38c859d06ee0dd404f88b9011e04cc0268bc4811f167402c808f0b26100204dc7350279023e047814b0e321c4c04d80e1018a1c5c5c6837506c60dac1b8808f0166470c4be82bf09ba16741bb8059013e22e40678b890a2a146438a8b8f061614d40aa87090b32162c014811715961ddc39988450de2173c35986b10c8a192433d8b210c86130c11b824e818b1c4c38c837506c60dac1b8808f0166470c4be859d06ee016404f88b90136033c5c485150b32162c0a5802915961bc404585e1098203145c280b714e1052e389871906ea0d8c1b583710166470c4be859d06ee016404f8436819f13cc06740c58b1602cc1b18377029e1c6438b87130b32031400a801312fa130434e8792819f162c04780b306c60ddc04d810f020e053c04283e081930dc41b182a30b920a9a04dc7190e26026c5c487130e320d8c2c5808f01660ddc0a58a710aa6039c38a8b8f061614d40aa81170eea1cf440484fc81371c543898719171e0c2c29a81550e12026c064897d0e76045c3be873910b61b7a064c09b0e261c641b1858b011e02cc1bb814b14e21c545c78717171a16642c980b7016a2e1408c80cf01922dfc22d851d09861a4c36640c9857e1374185853502aa1c5c38a870906e20d8c23386471896) (ReplayFast.packedGroup 6 0x231e13f8184918718f48ba48c1850e061245ec46708c122ee28b87569173027403147b983ae1ee2459c405073d22b616d8f3a914f0a041194877862a08541bc48658da61b3429d882890c32ef45dd837890bf310c620837890af07dc8cd485584fe08ba327c6ab0c9d1e4e224862c84ab18fc12a879290a708843144851848a05da427c27f100b06140cb88049093027c3cb4805900a05da423c3b71c1921161db8e448fdb128c3f6483f893e0e72292c5250ddd09860da8261020120f623384f308ad20ee24a8454907312541cf483589061182419c26d047d20b688f837c90571b4c36583130d2520a618c8692904b0b1c32946ed8dda0e0a156c7db0f190aa6156835d0551208e16d91288edb0a1c0c3868903da1db240ec1a10309206e2d683c10721206623f8462902f120c2be481385a2194a408c63d0b7216a2285c63d0b511406280850b0b41203e368869306b619ca406d1250ecd202e7f481ef1cb11d5e31e846485c304742ce8107015602bc17082e702b61d5a404d15307052016122822e9007002439141af8b7e0d7c1b681f5035e0a9c0ca4123820e057409185a08fff18c42d585a88ffb0a043e247f3802e3bba3f7c46708ad1fb614380c28fd70044777476783361d9a3f0c43f07211f6e003872c8fab005400c8df28fa707bc3e8c287030d1f3e8eb80c28e831d0441f47cd8c7e1f1a3e5c1ef030d1f2627984588f8f16b42d447c5849208ba3e1c3b308ce0e4a2ebc6870bae06123dfc3b507391ef61dc839c8f770a0411747b9832e05d23dbc39d0f67457422a47ab8182459c1be47a780121cb23d2c72d0f6a08ba3c9c2df04811e0e17087828f1318c436986d10df61b8c1bc478584c206ac080478385ce0de23c0c4f101591dfe13281788efb1be430743fb87f60e523bdc24502e50d061a0814e8ef309141184777876e0e723bac0091d6d1dce24f84a31d711db637586168ed3068c3b3c00702c905a6122878902d11d9610480fe8ec70c74349475b83da18643094055811a0014391870700a91d6689381688eaf0b2c1bc4297852e0c82062c63101891d562e1873e8ea70c3c0f3475188da11523a7c81510d11d361d980c68e93047403247458b6a0e523a1c63f05d209023a0d14708a90b8e17186bc8e7f18c488b473d84ba090239dc63f04811ce608e80ae831b1a2422c86eb09e61b4a081c4330205055e0ab818c86a70c0c1a9473782aa45ea184c71106110af638682bc8e6b1c5c6cc46b38e1e1aca358c70f0d611bbe38586ee8d5f1c3c35746d98e1a1b6204bc159012d036e0ab80da8dbf1c3436f46dd8e1a1b7230dc7110c351cce40b878280071f14001472f8f8a1eda395c7c50ec91ca63e287448e4f202c3b1472590161d0a390c8570f851c7e41188348e13208c3b9470790761d22382c85110391c0e42887408de3213c41946e9909e206a2c1c8190b051b9e40885828dcb203c2c146db901a160a1acc7cf06b11afe3e6835880071cbc00146bd8e3e000a35dc71900b21c4c307413f82a604fa0a1c15302850d462b0835086af1c541ab414182b20502352c7110d49045627381148d731c548d2469b859245b204cc161013102760b0809c82530574094414f82b6053a314c7190c51189e38c86268d271c54374467f8e2e1afa339c7130e0d195638b86bc8ca71c5c35d464d8e2e1ae20a4c15b029105360ad814c8c931c4c38246438e261c0a30ec7150dcd175618d91dc8b9b101430945cb86b2160c4d087d08b3b0474085457b8af61e422c9c49902c914c600a8f9c88e3004475a442d8f8e0d62205c3590fa61f42102c0111d8107fe0ff835f04090f4631985a8874721843d542a1a2121e1a0bfc69f054205fa0c5c7150e26062a0edc7150e26146431b86ca832344243d8418f8c9a2e1a08cc80b0e9d022e253839e810328b403888a480b302040c88d2b00b2076c2988c78810302042e2811901021714699408181020f4402c8cf703b631e2040c08b010201a42dc840b0a62346a045c08b0746063a1e8c5311a650e8e04080690b82102c2988d3c831f34cc08cc53119e5022e33d85cf06ea0d8c040806903f604641e8818f0116173208cc37506c6020403481fb085a11c42e183a3031e0462238c5310b9e0dd41b1808100d207ec238811903de324a2a5c6ab0d0d14ce28a83e08a6301642d3852d8e2a1c4c28986ca87570e7c09dc6870fca027e411883c80b3027c02c85cb0b7a04ea04fc08100b2172c2e1818f00d20d8c1ba82030b7a3444045c3ab0231016602c85c90116005c04f408b80b2162c2cc85c9097e06442ce85c50b7e34442cc83d3011513660398079111d016604080590b82063c034836306ea080c2dd84710276344408cc717023111460d0818280b301646988081191e07bc1ba836300d207ec38b85b91a2e14c409d81198a96164c53f85d114f501662cc858b097e0204034837506c607ec02c818f09b20464136858b0b3a0204034842f0b4e168c38b871516122c1c6438d03030e1e64679880b07c21ffc279845108ce191c3378d2c831f07bc6434059810201a42cc858b097e16e41e884050a620164136813b03d6022c0408ccd18fe175427e408b8e2e063c30e40598a6216e41ba8363010201a40fd81190a5a17542998059011517560f78c7e89b3335424f8d02831f1c5c0c78b8309b1)) (q (ReplayFast.packedGroup 6 0x11466d8c1318e6128c3988182808b0d841b782ab02c22a1c22c87f92212475c88381831756302c022839d114a00ac0604a87893e128461248dd9546166c1b7865307ba0f8c544816102ba167c1b9836109e6052c55285af11ba2a1c00a83cd002600440fe85b90bf2065c65e888d1a6a335c6448a6f18412a8e1ee85bb154616a455085af154b0da41b981e31535237646e888d007e2fea46ec59b0b1a167c2ca803f11b92a8e544863b0b2a16342268637119707a428e488d800227ba0f4c15d02b60da41b08964808b05840ad815d02be011203bcbb9006e2faa03ac4a104fa44fa035c16102b601d403b806b11190116465804503d12a862cf85950f8e100a54fc3b919f12a46452804513992a265488041153e310428c8a88953f0104289851518a12a761db8c3c953705840ae805e952f01045ea475980021d6254ac16102ba01823acc75904612a4e0cd8c0895232a2c0208c3e951f170431c85a89517056c0ae8ce5126633d2544c5151a112a1e0b0815b02ba02241eb80608937003c24d40ff81b604dc07f4a8586161b7a540c635047d29fe416823294fb00fc5cb4a7788ce02c253ac63f05be1b32512c3bb0d560e1451285da94e309645464a6f876e24c20f4c88f016a21ca0f2c1e506ce07a2264c36d06ca0b040f38172898b13242c384c494cf138425f4a5b80de0cc40a14a598586085c0c481be94ab0afc3574a4f8ae2053a21bc3f5086d2936353869f095e19fa524c1dd03be062a518c455145b45341c24a2587fa207a50ec41f07b9284e2e491be941f10941ee4a09847200ca503c4a108a9087e23380aa813302640d4821f02e905361a48571029927fe23380ac93fb14ec30e49fb888e2ecc20149f9876a0e0a4f7c46d12d127b62b186c90c8527ae36789e98da618c434949e38c1e274630b821b0c5926fe1278567018e137c0f549bb8b6a1d141ef839109ce158429b844103d525ee2af897a9217242c36f49b787760e0a4dac08d006526ce81d83b720611e0e1328782936305d418a8176935b1a7c35384e30cfd26ae2b6864893530edc1c149a38d5626864aa85da933f0ed41c2497f8a261d5a4bec4ff03d525ee27082f492f30fcc1df81ea92eb0b0c4b9c21d061e062a4b8c1ad0b7e17e24b7c1ad02e91d860ae815f0ec125a64b4838692db200422a496b807e000a4b4d14d08ad259e250916092cb0bb408249638336060c406879083271f7c88a87a88103058445a815b111e01e4450895f016a0204059836f06c2064c155496182ba057c055495f82c2056c0af896910e601c4471495d8c8211824abc3b50bb20e6c4aac7e7103d254e00286bc929f15ac0a4494d89be24462b381ea92131704379869c8d03441c884839d0d02061247fc27d11fd23ee271865491ef137c22d84c2919316e43ff45818af215fc2c083291191226e25d863908c11cd6168873490fb0c8c158875c8dbb148436e46998ad20d0c34c864290ef21dc0268051113521de4db804f10f920860d085db10420612089c5e902251776316861d0bba1e263ff86928f070494054471789e219fa32bc6570b511c5628983de8e2718dc8c346bb8b22163c2c280130036131c26086390b42166429e854308c5168629c853f08c516660328061043e02722c5c47f015e02ac165874a8a5b0fdc1ee405980b221da170c05905c1140602c878882470164091437980b214021a6c0590f050bd602c834c849f016412742f380b223da0f5c0590b41062e02c837882ff0bcc1ad82f480b3347c69586bb080a162c677852d0b3201640c58911097e1c5c48486310e2a1c4c6688ca103d6348c1cf91610fca13cc47d817e8e2f34ac677852d19fd063e251812d050228b20bfc7170e2a447c8a1823108aa192c0c740599a5605fc02c879c929713cc20283e0928f0f8c4a1c40507b9250607389e0927b00dc396490982fe242209cc00f02720e1249dc19702ed24e63208464926f157419a91f69197265405a88ca926b27b452c80e516ad24ce28b81069263129c143816a925f280454c80b711e924b6156876692530ff41c249258c6a16a248fcb6101ca27da0bfc17f19dd1ea600783828e331ea437341db88da0e120bfc17f1222347a0bfccd100b21c643898925123e16940ed817f03d6169449480590e321c543898d1f0c1e10141cf87e5228634ac3e486ca82ff016438b87130b32162c0bf492b807e01f2494c91f19fd249e1228738823304643c649258c22347a491c51507bd2486201811d020d247e2968d2a923b0fd41ee491b890a118241ac6411069246613f84fc922b003c1c34913833a060a376c00f0dd9240e481823090434564410485184da091411f4375832e21421b5c3e307050d8e3d9839e83b7016438c871306ea0d8c0fe81fb084a183a0c5c36b06c6062c0ed82ea8d0b1aac342452d8c7a14b224dc49b0705244602c87190e261074307490d807a1cb2485c5210dc9242602c85a8920f1d2c0564905928602dc5184055806e0152481d13d08ad23fe06481848e531ca43f448fd800a1cb247dc2d50d9d23e6360839a91e70c2c29a885b0db923be0948317015923b629b851e91d718fc8cb48e98636079a470c4e709be0ec246fc3bf072523765f28be90b41236e31e851708c52356265839a8d0f1aa434348d3832208ba468c7990305232636f85210eb9) (ReplayFast.packedGroup 6 0x11ce1b9836103f906e60c4858d06de0da42ca837306c2187434986d5109a06e433986970e7d0e062cf83730c0618a2067c28901ca17840b0815b112205440ae83690b3e16541b980cf040e084c5108a690c5217a4302860314a6297404989eb0876156430e86ef11ca1d3a074c6df14d9033e14480e502b60e0451388cd02c222440a885e105fa0d6401580cf0816201c42e80e906d216542f786930c8a19ac52f852f0237046c239801f101117be14480e502b6239415e8a6c8bd3167c1b985ef0c5917860ad87110e1e29a435f8a6a8703056c14480e502c2224446683690b3e16541b9802b14a60e04388870d14d2177453643818512056c07288cd02c22244074801f00061f740158a53048a0bf42cd815102ba167c2ca8359019e046c49a832714be0e041c48cc507aa17a42f085a90ffe18f4249432782ba057c53b42fb89421162144c15d06d216540af828913ee1a4c17d865f0cba02c217dc15d051227dc0ad8997064e058444088cd0b3e0dcc4fa86d90c5a27cc41882fb05f226e44e389c3005226ba4e1c36906e6243a418c15d02c2220421e8213057e1c3c0a8840b1062186a426c36f06e618240c4873f03711fd64f4861c8db316541b4861d0d2618c436986d58b1a0d840998a628513056c0ae8997064e058444088cd0b3e1b5417f828913ea34a436786d90b9e1fd41068207042626e44e189f30c06214a3fac6d50d9e137415f870d02ba0584440815b132e16340a88361081621343fa88310d6219ec3398a9122ee27cc30089f10ab601c420646d9857e34a4386815d02c222040a8859f06e618b44f98213087a102c8bb885d0daa1b643558d25139f18dc368479b8262036a144c6d5051210b63678d2885131b542cd858d06de0d8414486430ca618c4368428985fe1c340ad815d132e0c9c0b08881119a05442cf837302be19ec346868b139e035c05a82b318521bcc31489f304260b6c216879b0511277e0b0815b110e084c521494182b6057452280e713bd23660ad815d128123160ad815d02be231407388d8952305840ae88810d4a10cc4f9860113e12396072853514d923360ad815d02be239407288cc8e331c3c15f84dd0e321ac235fc59f06e617b4316466d8cda1afa4a0c941148d29d6330867e847b0a6431d823f0c760a64379823d0b8a1a7c8c082cd152e29d436582e5153a2a4433185a8953b157c16684e30b8a065400d801703ea13040c5845b12c12a5e2e286f3053218ec53a82e5047a1a7c32f8a91032a07d40c5859510512a462e282990c761bcc34f918109c619fc2f385a894eb0a6431d8242847b0b7c53a831904792a2616082aa950f0d1c30482030b9219ca0b2c1d902c905662af84c082ab1dc407c415382aa05640a981cb038e03dc8ab807a94fb14f40944a638c86232433949cd859a199433f49a9807a000a246c487091a07aa4bbc041000525d61ef843f07c125662da911a929b00244d448cb88ce02ba2b8c5710c851fb619b817912ea04023abc43f0c7a168431e8757129a118a3afc4750af90bb623c84ad08bd0a9e2dd87c6805b00b467540458b7a0f042d685f6805b05840ae802d07ae0184036802d07ae05740b080610089038e64e87f880d70e7c8ae8452808b0044035802d080a2a24279916109420112035c06b005a0f5c50e8a9500d901ae01683d7152a2292016c2a70b362a2422680e3002a16340b0801109820dcc016836f002606fc2cf83d302ba165404087ed02960bb4316851d0ebe09d40358a870946304a13ac6f304e91d7e0208c39185e2a743af47ed8b3611342c684c1008a229425083b90fd9229601d8bb88fdb05840af88af12b200a455942ed8b362a2422680e3002a163400884c106e600b41b78013037e167c1e982ed195e31c460884a107721d7e0d08ab285db038c1b9802d06de004c0df83dd07c62a242cf859509e6223420183610a320da40ad815d020a0bb41b98a9b03c6348412d8100854f00b40208c450a323462071c03f17e502060b0815b06e60d843af8088808b00ec5cd402d951211342cd858d02c205742798aa3005a0114021814b00d6020426182a7119616fc2de85b91836128c22c87f92212475c88380e301162ce41438c7281c7167c1b98629094623740b0815d190a1f4414387ed041222944e680e3020523760ad815f167e298c05a8976919700b42d587ff0b5218d42ca858d151211344654873894644fa153c5ab06de0d8415382ab0c6a46ea040caa3151211342cd858d02b6057c03b803f0102004454b408182ba056c0af8519020a020411a80a881030da41b082ec80d701ac01f8bfe80ef035c00c84be80d73304226859b0b1a0dbc0ad859f06c2057c00a84bf079a336c0098011150e0edc1558c25165a294405a8958808b2a240b0815b09e601b400a808903da004c022402d82c2056c46e802d03da01ac044803b172d00b646e802d002201b601d8a7c805b2a2455188dd07ba0f8c226859b0b1a13cc261802d0b7a0ec401d83c1179222345da402d89e62a2455188dd005a004c2cd858d1512113426184f300ee2a1c8b0803b17362e5c0368080808b0044016ca91150e11342cd858d097e011422c87f9221205840af839d005a00bc4394a9186c20dbc155844d0b36163425f816102ba2ee466d8c1318e6128c1438a90808b11342cd858d097e))) (q (q (ReplayFast.packedGroup 6 0x29542528a3c8263039c0ad80cf0a9e28ec075854d147e16341b4859506c2046c33986490d2204cc34986d08237173c073815b1486033c0ae898b0a52058444381110d4a23644138521057903ae2cf83730c0218a2074c11f02b6039c067815d023603ac074854d0aa228fc2aa8092823f056c073815d06d2167c2ca83730e221c2c3868a430126291c31686d50d2503ae0ad80e702ba262c06788c50b360dbc26b84d109b628f451f8a370aaa024c07589df0146047c32a867f139a1a3c32e8a231452236418282b7065e1cda08fc15b02c2221c2f880291405028e0ad8161110e05744c5859f0b2a010c02680a3147103ae2cf837301d5046e0ad8161110e167c1b9843d0876290c51b80eb8bd618b2074c0cf02b60574073898b0a52054440a86e510b645e48ff80cf02b60574073898b01d614a446283690b2a03a407fc6450d260af446c40e982b60584443815d13160da42ca8a85148e1a4c32e865f147a288c181802b0235039e0b0815d019e039c43d811f13ba10f4109815b01fe024c38580e90aa623142cd836f02a20da42ca86ef10ce21a433c834b0b9e04d430e88d90a4e205426e8941026219fa09ac3690b2a27aa098c64510c61484434815102ba149c36f8815060a135c4e2866513ad047e07f859f06e618a43168111085903fe0b0815d019e039c43d815b0b3e0dcc07f89dd0c520e0430089bd011201bc5f940ff81d2057406780e7118a166c2c6836f02b60d840af80ff023e04c44a082d90aaa272406b80b518521bcc1a7413182c20574073887b137a01bc21e82130e2203c42a988c502a2137409888150db61eb4417865903e60d2c52d85d3016a061400f80c8826305742cd816102b60da42cf85950a4e148c27a89e113ae1a4c08881310b86181c0448bf117de174424083cb13a5047e06780e702ba03fc4de816110f6154c462858d06d216541b08673026a19ec4a084dd023e149c4f086930c8a04c452a86950d2e210c4ec89c90cb202ec52d40ff81d2033c2a980e7118a16340ae83690b2a0dcc1b080ff0ce619ec09a894109ba047c29389e10d2619140988a550d2a2a1c34b884313b201a44e486590176050a08fc0cf118a137415f816102ba039c43d843d04261c44074855302a20da42ca83730e32172c40a85d31096269c35786450d26236408f8305121e271209ac15d01ce23140ad815f05b215544e480d7016a306a07fc16102ba039c43d843d0e22154c46281510c1218344ea8071026203fc4a082d90aaa27244ec80b509a2093207fc4dd01fd04c60ae83690b2a149c29189e113ae04be1e7869281ff05840ae887b087a084c388859b02a2167c40a86db105e2ec41a5840f0b9e17441cb83d313a503a60b0815d019e039c43d80f1118a056c19a8331065a024c4de89c90052007c39689a70f3206e40c4818108e632443798558819f056c0ae80cf148203fc5ae80e9066a0cc4049838115e903a60ae80cf13b6056c520859f06e603fc5ae86290c5a044448f830b0a6a057c4a880e916be137415f828902c222a40a8812f01261574377886910d620542058433040e2d643028af4825f167c1b9862902c222a40ad8a4102a20e043008af516b2081c2ad84330b9504461b485950c3a232434940ff82be033c4a880e916be137415f828902ba276c0b088a902b629040a883690b2a0dcc097891f0d26044407f8303060e2c5c56c8029121e2aaa088c15f12a20584454815b1482057419a8331065a024c57a8b250daa00a452c8aaa81ff03fc21e82130b960d6408881450ede050409680da81ff084c07f412f8426137415f830b025e03fe09a813101fd04be1858535087a084c26e82bf0b9604bc0ab40e98512033c0af895102ba276c0b088a902b629042cd836f02a20da42ca82f701d20aec15982b715562c9458b86bf05b22d74049843d0aba0bf434986530e6a247c33d8b510a6a136c49b42fd82be25440ae89db02b629040a886450cca197c5ad891f0a5e135c4854289819e056c520815d06d2167c2ca83730e221c2c3868b9516ba024c48f86290c5a17fc3c440e9819e057c4a88161115203a40148aaa81d3033c17e82f701d2058445486bf051210f45ae42fd82b629040ae8335065a024c16c8b2485ef057406789db02b629041b4859506060c2c58b85ef123d0a260af895102ba276c0b088a902b629042cd815106b21d743b7852100562d4439a828916b614bc26b879b0b950a26322865d123e14d436f40e982c222a4108821315561afc5ae40cf82c2056c0a8815d119a0a2407282fd1122033c2ba857f0af2135c26884db09ba297c5308a5314d60bdc2aa809301d217842058211042628342f48a688bc3166c0ad82bb056e283451386650e6903a62cd836f02b621ac42e917d0cf6194c322865d01d115562cd858d06de0d84345834f8caa298c32942f782b605741918329145e0b6404940cf82b60a2407281611122233406780291419033e0ad828901ca058444888cd02a205741b485950bc2033c1a782b3057e0adc5178a6b144e1afc534843d05b2024c17b867b0d1e29842aa917d10d2205447285ef8cbe1a4a17bc15b01ca058444882fd0b360dbc17b8655104a239453685cf0c8a1b7c42c86790d490b662cd858d06de0d84346865514c62092067c2d9019d15662c6836f06c2190c152863f0da1) (ReplayFast.packedGroup 6 0x33426345538a261c543ab83e08a9f1aa417b454da322060a29ace67003237e214ac2951ced14be24a82fc89b7003c1abc19b08dd0a561ab82950b4a3a5c37984db094a3a0c7118e4b0a32003c70884dd80820b6c4169122881f057c0ae80b086af0a541ab8e970de612942798519081e1374294c46d1d25137626e84570fee200488a872f122a0f8c1ee841d1cda383c16d912289bb003c7298e47083a0f741f083e309e62454446915286af0a5474b86f31c761294279851906ae11b47298e2b1c32003c02082db0e5a0abc3da8495046609b417e43578de612942798e27001e0d5c22b84950ff2200417e9107000609b426e44a58b4a12941ef4527876e066c09c452387ee07aa290c51d00e5086610c805e852b0a542d28e970de6132473f45018082384226ec1d1030d136e37984c98a261c54252c3f7105511ce3a580df087713941d842958876169411f82951d2e168c3798e69083a09d430b821b03f510ee0978e27001e169411f826d0876119c2368e01094202b405780d9023a1eac21ec0411c3110ee7138433801e10b61ab84a11bf9103e70f8e2b083a102e23683dd07c20f8c2798457111a0024142409789e6025a1e7c4a112ee25b21c0c46d06af11543fc87f7221244541c38947073d0d3e0048a2482a701040a9434b8b8e29321a4c5b30fd90cd617c887c86670ef44bc433193760f72197c0730a0105960058164865b0b0c2644329806e254a0dec0170d75033e21e80ce827b16c409e41bb837a0db40dd432587921d7a185c55f11ed0c162d7896e860716bc4b842fd8c6e460217bc63712110b662e28856857b19048cb42bb82be462a15bc3490ae10a261a48a4e849b0b4c38b4215867a27b2109c6410485081e2da83908373190412041898a920d5a0c0c6810bb5055e2368151907e127c3d9414580120eec1c24143863a150430e4135876a1ea2098c4a7073904be31d829b047d047e10a81fa8237168c1f7839108820f72088c38712ee1f72084c62f230d03fe61e841d189103b62e485a881d716e43e340e98c7212dc23240e7884a0f82067c2130c35028e31a873c812f0f8c1ef4093893e2462039c15b02ba0424623859b06de05840ad815102ba0da42ca815f019e025c07980ed117e21e405189990e22084c21e80e700e6024c09a83290c3a1bbc4ce886310ce477c29382ff0a4219e436d86df0696137432285cf0cfe266a039c0e901ce0574067809701e605840ad80ed10f2028c4cc843d0e2203d40a883690b2a03ac03980ff0d4a20bc088881481ff033c04b80f301da03a4073815d02b6028c4cc80f501fe1bcc69440ff8b9e01cc075815d02b6166c2c6836f06c2190c32a899b0ba203fc4c641118a4e148c4ce812f132503fe0ae816102b621e421e87110b3605441b4859f0b2a0f540628693133a149c17f86dd0dc901ce0ae816102b621e40af88bf0b360dbc2dc85c30b8a170430486070caa26140448991133601cc5ff8beb17e22f6c2e885d30d02007c35e40e982b60574067809701e603b40af88bf0b1a0d8407480ff0ce61a5434b80d7132a262405c8c1e81ff0da42ca89eb1a5103a61b4859501d21a4c216859506d21a4c2c683610ce6273c32440eb82ba056c0af88bf09a213744ca8555133503a6073815d019e025c079816102b603b443c80a3133210f4109871102be22fc0a8864501d2267429382ff0dbe216c40a84d709a213744c98995133619942aa898701260adc2c040e986d2165430e863101d219a42d440e982ba057c1e780b081cf033c04b80f302ba056c076815f0b1a0da42ca83610a9a15444ca809301ce19cc32486910d2a16a436886930cce19a405840e782ba033c04b80ed01e6056c2a789910aa2024c1b485950c0e039c17f82f9133a261c34986690cad039e04b80cf01e603b40ad815d0aa2024c2a789910c1a2614192815f117e15344ca855513360afc0b088790146266421e82130b3605442cf91770b9e17444c683a107a5028e067809701e603b40ad815d02c221e40af88bf014600ac4c640a382b605740b0887902be22fc2f480291301025e067816102b605440ae83690b3e16541b988c501ce262c443811f01d2250415f80970aee10f4219843b148628ec51b862901d618142ee80931436236419982070616149204bc15b01ce033c462815d131603a44a084dd023e14a40a880970126154440a83690b2a1fd447988d8812f033c46280e91282137415f811f02b60574073898b0a5216340a883690b2a0d8409888151096216c04b86730cf603fc3574097823e033c46280e9128213740ad815d01ce262c29481510262160c38e881510960afc0b088870b3e0dcc08d8a3b028618b41c085cf0222286c35988d9040e01cc323802b012e28f40518a368287056c073811f019e2314074894109ba05744c5852902a204c440a882f1486277c30d411b823e033c46280e9128213740ad815d01ce262c2948151026220544178161110e166c1b7859f06e603ac52189df02360d2c01585d3146e295c5014131819e03a44a0815b02ba039c4c58529118a153427b854f147e28ec0758a430262050c30381571a521bcc0a2415782b60e8420e8a370ba2339a0a2c59b0b1a0da42ca84bf0c7a1b440978462828713740ad858d06d216541b086730c9219ec34a86910da216a434986450cce)) (q (ReplayFast.packedGroup 6 0x8c242cc3b50c39215e42c885690b740442d5901890b316bc2d990e490af3f3c2d58fc4909b43142d78fae9097132c30e4849a18a16ac8664839801e00346c44831807601046b848279b1e16d46dc471d825a1c7209dc13b02612096005803b03b2442a40ac5b11b71201e83d85b121b91fde20288388feb1c1c02b47ed8de61b4a3e7c3f310551f260ce81648f8f3e1c2da90328f6700dc703457b833a15ec48947ad88da281a3d5c03900051e6e30e915d140d1e2676084251bdd1dbe1da824d894211b43d9861c829b09340a680d68edb16cc6c7475f844218b23aec6670b6a420a3a7cf05084a37ea39ec46d133d1cde01c872c8e6b463c1cd414783de051a393c1bf02e51c7625380c289631adc25847198a320f8238bc19b093312640b34689876e1a22377c00910111bb61f18943073504d61da87e90fba0e6c4a3813488ef11dc22e46e5a1121b7e2d590828dbb3d1416d90388af315e43cc46bb833a1aea2bbc7b10aee1ed236cc7cf0f611b561ef83b506d51afe37986108d7709f40c246b381b20302352c03d0d2f000c2bac7e9100215d234ac27f02d512c625882f68d23168c4f1468d8942457c30e4193876e064c1cd468991f22532333cf950b5a3f12332c3bb03461bb2077c7f9227e475c07780c28c3f0edc236861e8cbf0edc1cd465d876a23e409a465b8b461bcc4e882748cb318b430940e38942038c5034657a2a60512323c3e107ba13cc1f189688aff24741fa84050afe0f7a142c285140d187e1c286c10c3b12841ce4577a21215da30dc65b0d99136e2c2858f098110b60c5895b0b361302035c42d003601aa1abc56111d901ae216806b09b60d5c2338e770b4a118425484b30972118c27f85e10a52057405545298a4607ac20883dc86af39dc1228e271c760d5c20e8e9086af003c1ee83e306ad136e73b85291c4e003c12284db07c60f7c2798e3b0c361fdc22b8e7e8c3744940cd816689b7136c71d460d89262582112c221044a018a304c3e107ba157c29c851c8c0b106c2914433862a078a216c42d08650c5e13583170155180e166867e8bc30b2c272874a82730eec0d18138885b10b473b444b861a084a04ec317062a112c04e442d8bc210b204ec367062e0c5404e805e885b14a42168e768bff0a640ca442d9cd217fc00b800f085a39fa2ffce23002e37bc5038009076e28b2219ce77086617865f985531d2d10ce29484328bbb0a841cd45818b4a168c2c0443380d6389c1228e690a4e38ea15dd13d08a9049e1db813880d701ac15d843280cb049c03243278c3e08c215dc32708ce169439c852908c2118c05780ad00361774092869309ca157c0f5837b0b6e16942d180170576131c3a585350bc20d741b68291040206522f8c3b7101114a62948e7e8bdf39b42368e6688970194225805e8bc70cdc0c5452387e2148a219c06b003610cc03580170bc50d3e0d1834e8bc7178c73b85a508c211e423285d10bba14240f585831d21178e2e885dd0bc611e422d8e770bd30f844ba89108bc70dec2db85d10bba169439c80af015a118c09284e50abe1a4c26381eb0a6a3a442f0c5a50b06188428f86f305b245022b2c6f30d9505262b28148868b0d140a745dd88fe049c05745d182be057405445cb8c42111c21c443380d6006c73f806b1c4e39dc734801708651606379869e894b1bcc2524535853208fa207c56d085d01ae0358e90852b14dc29f83de80d701ac73b40cd850e0614424854a80d701ac713829506f616942d18583081e119c2c085cb019a107429683e10b6e0c9c2b883b1092a157c2e885348ae3168c2b845d183d612a4230453588ce14d40cd8019015a380406c8287030a45a4060453588ce11b429a819b050e0614056879901b21c9c06040cd88ce1694736846d1cce1184056846309ca033428484c68b97119c2c185a517b638fc71a846d083a38e429683e108c214242e545818b060dec5ff8e9d1cde1604236841d1d0a14b425985cb895207aa207c06b1c4e0a541bd8e3b081e12542c08e6906f6168c20e83e107ba00641d885b707c60f142f189150c26183c3eb81ed0ac6441c0c182f50fa22a4a2c0c5830b462ffc737841d0a5a0f841d885b70ae30f142f181eb0ac6183a207ce3b081e3a542b8841d00320f741f189150fae441c3158dfd0b461db22b8cbeb0aa639c22acc4ad08f21182207c40f0ab2399c20e83dd07c6245400c87d71bf2066c88388c08ab315646fe80191cd1156600784550ff22004883800303a21f42229c4f307bd103e7378e85083a0f841ee84f307c61564229406b9c4e0a5403585710a52103c23385a50b0212542308e728b03119c00783b703360e743ef82390b01155606c80ac8993144c231440f8a52119c20784950b4a118473f440f88ce14a41cb8555081e160c2d28e7f0eee1f9404f84c91bfa1184231855f095a25f22c1c41307e20f722c0c0ad01b200d22aac4670b4a1554742457f89e645822bcc7e70aef451c2bac39f080a1f241f0457188ce0e5c2d28e3f08da38e42aac55508c1157647c838480d701ac73b8e7f0aba12544bf8e968abb003c1db86c28993169414386890dd6132474b406b80d639da2acc7f7222a2452035ce95093e01ac1f189150fae1f648849143073e252c229406b87be0f74279840500d5055e1da81568aab02b423184e50abe) (q (ReplayFast.packedGroup 6 0x195c1da88590f361a3412687df0fc61f943f4846b08d21b6427991150dd21dc43cf9167223e1eac431827104fa09e436a800105b608c412283532032040407b85b3032e04b40bc85d90bb6075c35781d5108608240f946578012025c07880f30082164c25080e1079e0abc233846d09e6404c1ef85fb04d21754057459381e201042c983b510b2212c3f287e9001e447c8ac899b1ef1164e02080f10942025c0798f77001e1a5a290c179131205d2078c00901e2148400d85928c37087418e81e68bdf043c4794593930e400a290c0f121310cfe40e8557028903c6078801b00820cfc4be90b0867f03c400d833e87330eec0d189b48697013c019433f808203c42908399089a0b6c2c9833f0696387a2c9c0031385148602083990a420b6c19f8e688a43000c290442985b60cfa1ccc01301e10d2e2f785b301d903c60788987069601044be80151c8240844d482db10020cfc4e4434b930e03c442a421b833a164a078c09706960e644c380f1002a407410d8f7b0b6638ec01e89a91002407c236887d22a903c64c383990b8e46fc00a8e4313522004811810901e227221ccc34b012e0e644c38ff51ee616cc7fd846d0082195a1ccc98710e61c4c7fc434b812e0e642148937130e405c10dc5a3002a169410d433f807a0df488f916708ce04b4472421b883a1bcc13a8617043607ec1ae833f06720d2c30d8580926f261c7fb4429930e40721ccc399085221a62e391be8853261c21485c11ff110a68df83998732261c08490228733137421441118942000c15787e909e60edc40483e3073203d620283d881e7002407740978012025a078c46d204d03be250827d01e603bc07a80f110d103ce13e84a106fa0abc079890e812f025c02083b71095025e00481110036025a472c709046e239411848818b7e1ffa04bc9371102025c08885bf0ffe42fa440c097022242ec16d80410e5a13743da8fa7046206b44e241118012044404b8881126e261c2de87ff2051224688687669103025c4c3885490e7261c7ff411180122604440846d012e0444439898720110446236887308da261c02082db02220f8c50e8e41025a114c44849c3a2aa200443e4981910211b404b88732161220604b8009126e220247cc5af0b5122064c390248853261c8134097812e10a444088f90b9e213415c48f98036003c15c85ab09ba01044c090069103025c84c84298852006c15c85cf1102002447c846d10ad23e64bb888790021f744434881801e0ae42d589770a4211b44c3901888fb0a8c161843888530ae42d7842908fa3e82214c4290571148640087dd1101025e4e18097213e14843da88f91377006c8054521802a271c73d40978266025c00d89bb08da14824ddc0151392200416d89ba9393107422b84f307c126ee397823304fa390c00489a88a4326ec813409785b642f423689c91ffe00240098e71007a455404b852093930b6c13e82330f6a0ff48a3845709e60f7c1f18009070d271e01e87a6938b091454649c3a17226ec4dec01b204526ee0048986937309fc3e549af893e26724d5c7e50fd2447c427d159109d0aee24f82ba934f0f84363860e933f11b43db499d801e28c24cdc27d030e26360e7823292a30ed442c868d0fbe13cc88a86d48db3128414086d906fe2634346861d0f6a1f9445380f3a2ce03cc06146d989420a044be80ef01ea03c436c88a681df12840778458926f01044be487385b6254242acffd05b6128c140887312b613cc71a8ff301ce3fe215dc2bb08aa1fe440091070e5e24dc42a480584fa201249bc245045624da15dc49f057644a24ccc4df0d45265e0bb8179035629224c9c449132526562fc8993844618a24c8c49f08a926363f391470c3a0dfc50347ab801a1eaa076c62f01d921ce1408872819b128c066498b83a6074489a4989848a065c89749878082260616d890e92fb128c140837d055e459c88f80c301e6229a4bcc2db04fe21ea4b8c197030925a6251845504fa25a24b7c51b00e522fe01d8d4c81fb04b407e452190060df41578771223e22fa177c3610b2a0da4177852092db09f4140900e92b700f4096895b06f91c2601e812d0e120df2435c86b0d3925a63fc8801220e1cbc0c2837510a91cde006873692b7459c06143db8b221624223851d07b5254e004865692a3128c15d88a6929b18bc35a867492871ad434e4941893a01f249dc6b502f219d40a1c1430ce124de49d8184926b0cf4339491f8a8a100a343c6870ce90dae1d9836a874b09f41d249198b4a168c25e86a2922b3f342d990f2922309f43d2490f84fa29fa23ec00f09b9117674485ab1d250de60f5837908fa1172485d0a5085316ac8574419885210640f5490983de244a47cc27d222523de28c83de91e7036405848e5848a043c22780b101b202fa46cc799030919a633486cc919b0c7436648c58c0a143c2828528917f03f405d82328e131c2407e474189460a043a0854a8c0b0f8430283de91530cfc0fd48919b02115a443c87d070d220648a887d812e115a0a3c2db028d21ee0f7913490d71a8c1a189aa8ebb0b1c33f42898b4a0a2236dd0710b6a3eba333c6670b5e1d72206c6db17621032372c6e50b6216b487248698db208ca144c14923320a24369486788b2218e06180f304650e8e7d785b3219907ce1d181f290bb072c11841c98392) (ReplayFast.packedGroup 6 0x166c1e5858d06d20f742178a8f090a1744135817117a205840ae887713ca22ac0258ada920717dc02f815b02ba057c3ca801700be08a41b78361054a226c2dd863904520dbc1b484850ba223e41354897854a1e564fa80d68bef08a4237c36906c201cc4ff82ea8407017c03ec15d02be120c055405f8452056c0ae846f04062774481801718f6286c2e88a27145e00445f7889700fa017c016810680fb240c1018229143627745138a2f02be0574055838919d623dc0f4405f86de0da40b0815d06e60d842fb81970d36017c430808d03de281403e8795030528162028ce50e3234222fbc5bb0bee2894684489797de31ec1cb859b0b1a0dbc0b0815b02ba167c1b98cf9153e0f4c0df81a1112e2814046807117762abc0a5842a945f0bbc3898d009207080c1148a271205049e2368126944f0dbc1b485d1143616d41354903802e2774101815b02ba289c082810705aa13cc4814a2da246001c4164a2784520dbc1b48373144616ec0df896f13da05840ae836906e605d450d814b03cd087e10f8456944b167c1b987130c51240e4b0846713e2240a101c20302b605740838a250a3233aa512c22903d1080e4ee8203045211bc1cb859b0b3e28945134a2987722fc2513c3d302792776114846f072e166c2c6815b02be12fc4ee80d6840708a42cd858d02b6057c10189dd00ed080e11482ef08de0e5c2cd858d0b3e0dcc1b08a270796005c00883e914521c4c217820300f22fda514c22905de0e5c2c6859f0b2a0dcc1b085a30b6618b44b78aa503f6100c1ee86bf085d289e1148a258b7616ac511d1bf05dd287615280d693bb0dbc1b08017054911be00c815d02be02ac50e89dd18ba124465785d1001e119c0b0815d048a005c0088c7317d6066c237816707c61e34030893d1771287650e822906de056c0ae836906c2057c50d80ab0ba2119c122826b0b6a005c00c8a23092a035c13682a5045e1ed48a3845719a613cc389810705dd288e2c6816102b605742ca845510021cbc11882d500e60414279802d0a360abc0a58005177128861e0857c943b00646634a1b8b36165430641e983d20bbe2c682ee9407006425d8cda929312842538d0487d3280c1f48cae927f251449f867d1291007e0b0815f1436225400f88f4943705840af8025004221ba506c6ab1041280e1f483b9197127fe0ad815d020d27de88387d292df16341b4859506c225ba4b2c15b02ba0da41b0893312c915ee0f7857a93eb116c055496f85d625ba4f9c009112127c612285d093db09ac2e845658c6e15924f4c1a3034231524f0c58d0b3e16f42dc842e93bf2ebc5cd8b9f05b61c224eec2690ba101e60b0815b00f1266e091899a93b707bc0c1499b86e60da40f348898ec20baa091c3e312ae05740af87610156048c233802d0012455227dc59b02ba16540af85d1015609a424943e987760edc665407989f60fa444f807911110fa60b0815b07d1255e1b4837303c5048e2cd858d02b60da42cf836100e6048c175495585d601ca1fdc6b107f6237c0f546b18912123c0f5428b85161ac247dc0dd015923a631d823e91b30b44417c21d037d0cf619e82f084a306ac12887258e4a05da3f8c5ad0bf1178e2d785e28e670ee42ed895507391c962d2823e8c070ed436145e38bc62a322ffcaa70bc725cc0bc444b8532112c32b45d78b9217fa2aec65511f613a423044eb89ca13ac230455b8c7644144e3853589c6180a24ec63b0a690b7e16f873a886b16d40ba405b80b6266a1f5c93d11b10c2610e88e8814f08d44e880a70215011e0ce800f076a19744ab839b0aba1fa4295915903062354023843507d61fc4417830880cb2a6c0f5852300c90d660d083b912610b5e16085e2833f18ac8839109093e09fc2eb883e827f208c020882c81e71c941fe803501e60e12078c1ef007e0014046872d0e4603c43cc87a1093a1f2c0c181d5125601ec1378277033e0b6c16b855b06b21ccc09f49d9815202b42a181288d2b127c34a49d78b7a16a24eac5370ac607aa07ec03d01f9274e3b984a11f4d2746320846292fb0a544be49cf84b204ba4e6c53907ae147a4e4c29b0d4d271e31d82990b921a9a4e2c213151206e24e1c6170c2a16e4316499d8c8208fa2a4c5490251266e2a3812884b718d412d823f069209024c4c63308c216c4479466f8c6219dc33784ed059a19523bec5c3084e1df2222c061088a020c2cc498785ee1c4c17e82c70b5a19fa4c0c5a707be118c232853f12fb137c2f4497b8772235249bc53709be157c0f548f391e60e4a3c0c7810ce924964bd83f3049e0f82479c39512f6118a472c46d133921f61fa839090e716ac492486380121b6242ac46d110d0406134810090870214086479f92ea1b7e2a384028db309f44c580f08dab0edc0cd816a86f318f41bc43db88820f6a04ec015013911be007846e8d5f16c436f46578c7214d2302c11d11c210ec055459385aa04321a9c3530a22181221dc4ef087514a61578809092a0ecc1d84469a20e1f2a1e2c3c505e910a60f7803f07490d4e30285070a51082608e80a881e703644ff40f1921e073c1d2409781e2025c42c87e9001225da04bc00901e608240788097002639d413cc03d08520a12079c0f101e6082404b900084130024104427189421a5a104c0f112ee07ce250857481ef03c4250859302c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x283c669404f99d60f7c279802900720aba014cd2919d62a5447b8b9f0cd60dbc1b4837306c201040148b97002a283c0408715177210141b88860805323dc02483df09e600a443789de80532e7c020866b0d7a475c8a5871b224a04b402484f313be1c2431f82d50e76090c122826d02ce442c05e81c3005201ea026c04d02c2056c0ae804f131e012c445404f82c2056c0ae8051009e21e244fc2452215227625082ae912f0da41b0889585e20412449ca95176921fe25182ae809b05840ad815d142a260c026888290db002c4364877998e17dc61e4061801e0184437c761174921b63b08c5682ab04b40aa87228f2b101426a410580e616340ad815d0b2a041428e466b8092306a306c1a100ed181e23389608407056c0ae8203020d17de28a89fe89b3251405b8b40899718dc35144bd809230e45f28709182112ee0248c07094e3132237c2390e350fa6233895c8363125415740d58362061a03bc0c9030501260248cea80df16e43ce404980de1d84024407180ee27a463e4049809201cc1b0836902b60574037810705e20f7c4ab8a9b0b3600642cf80110c7e0f842c6842f01aa0f4c1b9801703f61654201846f0b46170430383930d9620ac3358481047e12fc13683e917b62ffc5f78beb093e01c21f4c06f009201cc1b0836902b6057408382f10c7e167c008801907c20f7c2cd80d507a60dcc00b81fb07d111be2cf806f009201cc1b0836902b6057408382f10c7e0f7c2ca89571536100c2d4838d12c103564f080d5154a2a821f4cc8106e60dbc0db816102be07bc03b8a7b112600ac47840d593c223e203cc7e5013e152a03bc19b0342318a037c46f00930044675804906d20d8403786410032145428982f10486338403c80d500ed01e6037801719d6144c648407792ba119c320851506c20da428982f1048609b40dc824500ee1d8403e8bd70a4e2f9203bc02d0f961e6403b88fd0a262f42037c049002e056c0af806f092a035c14d801900f231ec646849f18e501e60af815b009201bc24a801901ae0a6c6758cfd00f20fa45ff849f17d50fa601683e880f305840ae814b020601e21f4c15f02b6125400c80d7053609b41f48bcd0f9623f43cc43e9893e1f2c5dc83cb8f32001449e40799982127c657407782c205740a58103197901be1b983610092005c0fd8ceb005a166c2c6815b02be01bc13680d700ee12f4097807907962eac00284cb18e60dcc1b081fb00f2321445985f68797012400b8ceb02be166c2c6815b00de09b403b80d7097a04bc1b9836103f601e41e5863b02c2167c3068bb903de02341f484d9113d0fa60b0837306c207ec0af886d00f218ec1b783b307d200bc25d81bf11251836024801719d6057c2cd858d02b601bc136807701ae12f4097837306c207ec03c863b0c1a0e7c1ce840507660fa41dc85f70976343a306c04904da057c2cd858d02b601dc675837306c2005c0fd812f01ae12f403c802d178608443f443cb8c7600b45cb8beb000a0b8c1d98a29076e12ec5f2406f86e60d84024801703f633ac01683cb053604bc00c807900de2e5c5f5800509aa10145fb85f78c76167c1b985c107ba184c550862c80df18ec2cd859f00de13661e682a707a501be1b9836103f601e431d836f09b20fa425d81bf09b2057c2fb806f122e00a453c45f782c2057c437802f112901be0ad815f00de00ac46b44bb8b7616b4550839087d312ec1f444d982c2056c4518aed00de28aa25dc59b0b2a04cc30640798b3605840ae859f0296166454d8103079a255c1eb817117ca01e488885bb07d10f2e1b98361002e07ec675859b0b1a05840ad815d0b3e057c03b83cb0296018408183d7003203546388be5079a257c0f78079005622821e5c37300920da41e5876103c111a627982ae8797057c2cd858d02b601dc1b98361002e07ec675816102ba11a45ed8bab07960f5c06a808d10fe227402888b0879705840ad80d50796023426c88b488d3057c2cd858d02b601dc1b98361002e07ec00c80d500e301c45f943cb82c205744e088a100962b42038c16102b605740f789c1143e22845688071009613f45dc42a58ec23182091c00f02cd0126024812304063262108c0050005080e28a851903d1048e024816102ba080c4b782110296048a108c20309e601245d78005009230cc64d815d02be02ac008846717be115c4d488008407012464c80490a2632aa091cc9502072a6c0918a9481cb052c675405f86d20d84289807312ca0baa024c01700320124639805f00222fac07284690f61039600c804918e6084402fc04900be056c0af826d04fe280c06b404986de080c02f80191206005c1f485f7005a08a40ad836102be012424a80d704da0a9444d846702061cb400187990fba0e14072410382061ec4108c9f1045d040e883800901cb31c440e8cb88093167c2cd820300be006448183cb0f2a1634008842b002e0dbc1b981bf07d217dc016816102b605740af839d05c61f9488f88770976035c55988af16ce279c528826d0422012408180e5046521de00b805f0bee08a41b7815b02ba0d840af88968f2b017c2fb815b02ba057c3ca837306c2017c008801703f617dc481859f0b36080c00c83cb0a260fa428a858d02c205746018079139a018402f822906de005c1b082a51136240c008801904060fa42fb85130b3e) (ReplayFast.packedGroup 6 0x22940264049805633ac2fb802902ba05840a5801500da01240398065011a080c015866b02c2056c0ae836906e6057c1258105009a0a94054876103b208d40f08899016a220a039c02b0bee00a40ae81610296007c1b7836906e60d84157886080cb00ac2fb8015005205840ae814b00da0124046802902ba05840a5801500da057c015801f10ea1464157802b0bee342202fc4b71175013600f82ae809727fc0154049803e0abc5f7402b805200ac2c683690b2a0d8417880ef00e500ae026802b009630f425d802902ba0584675814b00be166c024858d098e007c4bf8697188100ae0268d25009a166c024858d0096131c675802b12fe19ac014815d02c2052c02f801f02b601944a482a309aa1e64202808903da004c3e88c8080cb012c667402b809a166c024858d0096131c675802902ba05840a5805f00ca01ec015866b003e26a4400807d198e128c3038454805719ac096801f094e0b8c0ad8161111e057c01588e280f719ac032812d005205740b08ceb029601342cd80490b1a012c263815b19b62f3403e8949011a223a032c66b005205740b08ceb0296017c026859b0092163402584c7003e2fac5ff84a7000625fc2ba8bee80bf010402f404b80ca0da41b08955005216342ca804b017901c60628692809701c42c680490b36013428984c300f60054014815d02c2052c1b4837303ce006c02540e5876246741ee407b8052167c1b985c3083a0ec41e083dd0c5a0e2c4d385a880e300a40f480658ec21634024859b009a040c261802906de0dcc1b088970c7e006c15581b700ca03ac03d80710cd6056c0af892e80f70dcc1b781b70cd601c403d80bb0172468203dc66b02b6057c48080b5141501961b7836100920aac01480e5008a019403d859b06de19540e18b411532174c68741c38b360dbc32a83610b1a19cc0ad81c3146a28cc33e8d2e8387166c1b786550cd6057c05b84d9127e23d42e98d1480cb19ac0ad815f00ca241446e40e58b3e0dcc314407b8cd601ec642404b978e3124642804b17ed01ee1438d2e80cb19ac0ad815f11ba02ec05c88e6809b00a403e82ef01ca18ec014804d097a0a9c0328c48809b0bbc2c68595009a01ec28d83ff1a0101ee02680e505de00a431d82a71a02019601480490b3616342cf8064809b0bbc072863b005201242cd858d0b3e12f41538041009a01962e087130de603140e18690809b00a4072863b05de12f4153801f0b3605840ad859f06e60d8402684f300ca07f403d801501120f5c1be83d3228608063f7838e80f7039417784bd00ca00a431d82a7009201ec8c9879c80f700a40ae8161029600a42da801f0e5a1e346428bc71a1e1f246344065805218ec15380490b3616341b785c90532031433f83030995013601480e50c760bbc25e82a7003e166c1b7837306c201cc026879d018a16d433f8065002a070410085d706fa450c4b0807b08ce20ec2654065805218ec153859b06de19fc026807300920da41b98361085a0194351404d8b8e007c3358cd30942013225ec2ef0b1a165428d8cf107ff00a41b485950e2615942d886928607006c26042ef86d20d8408188948547007c39641c3930e107426040e5838603920f4c07d05dd070e1b780290b6a0da42d889ec81df01f428e40e5805201f4072801f0cd60bbc38981c31892340464280ef1945070e66985c71445012e1b9836103fa19ac0b0815b02ba04b40f78885130a012c508410380fa00a2072c0290b9201f451140bd80fa146a03dc04906de0d841518065846a174200fc02902ba0584072801f000a01940038ba480cb00a41b7836906e60d8403e8761000a2ebc4308065027a01ec01480c708ce16b4335859b06de2f34329896906062eaa032c36106de00a403e836906e60014430866b07822ee41d9815d02be019203dc5bb0179007e002807b02c6040c5dc886f00362ebc335804906de0dcc1b08bab054606fc13e801e820700a403d836f06d20dcc1b0807d10c22efc1cb80290cd6166c2cf83d30772031c233879a81ff170488840bd83d200a4040c5b5237d01ee003836f06d20dcc1b080051751019630e87e5228602ac2338a06809f07bc03b4029809e00a465e899b0b3616342cf859500ca100a033c78d02c901861da880880bf00ec5cf404f805232f42ca859f02060ffa026c79507c100a601488931a52013c47b804d06d20dcc1b0804300be13cc039888903c1017e0148061192a0014014805f1a52013c47b8c3905b612f2030c02900be2f94694804f11ee30e401e804d03ae21b425e82d50ec21cec44f8c5680bf00a40278d2900be19aa026c0291a52013c47b8c390cd601340968be500bf0054507808107be1c54657840509e6259c65a404d805205840ae8067009a2ed2027ccb3005333ac014800d02c205740308d2900be00a4006800f152a13ec5d240298cd60da41b98ceb0052010c027807b025a01340f084fb1a521d8402f407b9a5233ac38a8d2919d623dc0278029006e19ac1b0836906de0dcc42f83dd07be13cc03d84a101fd01ee1b0836906de0dcc157885e809f00a46948ceb11ee19ac1b7836906e60d840278bd5002a0f7c01d8715187a13cc44e885e809f00a401c8d2919d61c541ee8405009e2fbc00a8cc700a3000c3f4865e809f33ac1ee804f002a10745fb404f99d619ac02784a117d6)) (q (ReplayFast.packedGroup 6 0x12fe2cb886f053e12fa44cc3b705c5225e212871885bb0c8c16e4895801e1b62449cf0104fe3b52268c3390d7e0baa159c4d10565223e4418e3881ef39346fd8e5b1cfa03dc709488b8ad224d2444c6d10ac61b3202cc33900b1221629c855f0111220e7048e311be2025c719461f8012187a43ac5c7096e0ec2030c00d00c1214e379833c898f157c263858f0a3d11fe281847f08bd17862f084608dc3097424280ac8cdf144c1ec466d8836104404484e90955187622488528507162443a42738b7a0f042d685f309d22882106c6e108010506464866e8067001c0d083b9094218740b587df050609cc11c91250dd200cc3b481670bb208340a083010cd921f620d841106c21ac40ad839490f3043c465487783ee185a43ac42113c51c2e7c981a11ee11496385852490e3068405a46c58d8a27f2437c5890b2e1302360c9f90d821efa220c3ef0111078648e887d229e11040f0486d91d609640af8a4a8933067424c404b8822012a430c2690bf6040446c867490bf0ed4171483b8b5a0da216fc25705bd11962328463104312cc23d8088903316d412c815f047d20262e183b1016e0f723f7c513045912f631986c509791fb62d185a70ce91f862d28659876a19643df47d1882a0f723e7c64106d115ae31e836880ef065c03b40bb8ad602ea3d9c34908c91e561c9848d8b4a1182213c197154d0eae213848c873f09745404363893e0eac1cf83630c96234a359c2591395030e096854b01861cac420429d8e020a744d6449d84ba1272054c7b10152475c359476ba30a093c132807c8ecb1aac5b6413b8d56129c140813a8ec30ed441f4757850e0f5a390c2ab035201f2128c28d04a10cd62d682b885f3165c8f742dd85f208ac19a872105b918a631688c90c510ace15980b901b50b5e18682d68e4b07f487b402784b21c92010c0250042009c438421f878216f42d684b70c720ec4510821f08c91d362d791ba82bf0cdc0bc81770586057a37fc4e913310e262dd894283c307841c4850f07bd1afe1ad836703f5183e2e086be842b168c1ee83e10f2614e430782150dfe1b2428e473b88ce1d320c8c08b0322229a255c63908c6118427f84ab01110bce24191750b4a0f7c17983928e5315bc29942f387120bcc22f41bf842e07ec1ae81be8c4b09fc40e42758de609d44f186250f251b5e16781be8bbb0ee42ee87688d630e441c9843f06c10b0605682c1062d1a4639480348cfb0edc1dd8f46862f0c5c0564679877619a233bc1070176042a339c11d0b3a005405d81068cd7184c1a3808e8cd309fc5064659892a22f41c2426b86ce0db4135461f8776068c36b4607833a048a301c7e707fa0e6c4a383828bff207441087990c9624a2267c4050e310afe28c88f70de61f3a067c1a30772059c3c391090e061c141ce8035006617642ed84cf057e036c06786790ed517962d285150bca11922fec479011117de24288da8bd323bc05545e18bc202aa2f2c5a50a2a0d3423145e3823a111211ac5a5046a19a22b0c56106a20e3c1ca84410b4a10ac23084ff01dd174e17b84e9130d174649c834d13a1088e11182c300f9167e0318128829f00440a74347868e190a2cdc47b072a169440c4595866e057a2c6c633123515f61e4857c85a70fec78e41b786ca06da0a7c2d309e21d2a05dc33b029d02de29f8447011102d62c680b5120202ec47a40b5816a02dc54c458d9416233c05c8a008ae31c443b2431d9f420c660ec8dc2836f0d9c18c831d02f206da2a9c67f037606fc10e85fa8a470c3419c807c8a3702f41ef44fb87ea052a240c47509de13ac2d283928667120419944df80721eca26cc4410111133676c8ec304923c4a25ec45b0ced12ee4d983b9077640aa246c417011111a62598088885b066c0038076883314141ef43ff9b660b6c6bf43fb83b235e204dc4cd01361b9a1b4c48306d1029e28b8321014e1d0a10fc5610a6e11d410f8089017a1f821ebc18722d2030a1e2c27f22610e2e86682491f5d0de631b87ec86af11841ab846486e70d9416489d886df137c25f40a9815202ac12284670bf90da61b4846084b7160c2828088803f007c12d4369803e23ca1b0c01f0d610d4e00f83fa869b007c4be4349803e17a2199c01f13110cc600f89808607007c49b42d7803e0b5a17ac01f0bfd0bce00f892485df007c2f142a5803e0f12151c01f06a5093e00f89968497007c1bc421f803e1062101c01f118907f600f855283d7007c29141e9803e15c20f0c01f0919070e00f8a488317007c1a44161803e1d5a0afc01f12e5057600f89be82b7007c199414b803e0cc202cc01f00b1041600f834c8207007c17a40ef803e093a05ec01f05e5022600f81ea80fb007c0c5407b803e14dc2d181eb13aa1584353806507620b1c2f28a7480e7002430f404d803e012c1ee83e1071224dc1d8402b803e012c015806c80970fbc1ee402b926e0f82014c00d0c05007e014801f00962a2c015404b805617dc67e801f005101262d880ec805b1724888401f8cd61284016801f08d2012a014c02909e6012a014c029005b00b40254029803e000c024804d100200a40ae815f00fa087c663404d809a33aa036c5bd22e101962e3869c809b005424a8d1d0052167c1b983610b8610741d8801b078207ec32c404980560384675804910ee00a40ae81610296) (ReplayFast.packedGroup 6 0x59e6ce8de10b5a36e40718170808f011c6ce8dc31bc216b46dc80e31bb201c46d585a502ce118c6f485131ba1059e0b3845b069a37420b3c5ad1b7225742338246808f36740388047006a09b4007819d0b4a0ac411f8daf1b460ed40e587870fae059c39e86c51b4e192c4d087e08563003c0ce824502461e1c3c681cb1b46372c19088f10e59072e883818303da1c1488485a50b460ed43df839b0bb6176424a84050d521a0430c86a30c2637aa023c26d102a067400380710b4a36ac11f8047048a1cb40b38787220e07440c140db8e5e208a05ccde10b5a36e2058c1cb221501c605880711ba102c605880b9019e000451640b181621ebc89280cf01b6209c6dc82490b5a059c0d18de081b702c439787b50e5a033c0208d791ba2179442a8dd88163033c8918027856a209c0138d9d002602e40588d52819f205401a8de480e316942d182d505b635e46f488f70a3225d4368810b063e151403884028173002441340b181720ad441380271b3a036c6ec80cf0161036e158803d01b63742158c827056a009c6ce85a500061fa44a9846708c2006c24a87bf1b8502e615a8827004e02e46ce40e39ba2038c6e18027056a003c01a8de5002a21544b58d5281c7083c01a8de508da009c15a800f01c610143238dd0808f16943c6879902ce0614122824904da011a107c0351bca083c6ec846d1ace091c448420f9ace242c01382b50b4a066c123846708c2226c24a8de70eee1b543f4827f041d091e1db8027056a066c01a8de50a4e1b1412487dd041f1a3c6d541719bb205b66e881fd1bd1036e2f28d78804f00d46f285a5034200241dd80270f321e443f383fd0dd205140ed85db08ce376435584610fc2379c25b8dc2804f00d41bd85cf0b6e207413680db02de05b40138daa82db00d41bd85cf0b6e036c0b8816f103a11441dd81a104fa359c00c8377038e29ca06dc81d04da169411f8dab04fa359c00c803501b611441dd81a106f6173c2db8377150605b40e38ad281b7114440e832b04da0eec00481a1006a37945e085a50b4609142ff82b11b56231c13e82471bce359c079881f0bb2176c2b886a90d5a04dc48c86a301b6370c24a8690831307bc2284047847e36aa01ac1891ba21db432286e5006a36746e18047080a0eec00783dd0c060f8c3cc8665038e1142023c0470bb906260c480151aa5062632286e5006a36743b681a301b3003c0274035806a02e600b8d66806b1914372803508ce05143eb9109090a376442c80b18036370a01ac6450172091437283bb0eda068c007801b1b860b1c3ef8239222a1ba401a89b70bb603641f186a90162083c18f81890a9223dc6e842c78c8a1b942d287bd10b2125442e41398b4a118c2d5824106260b1a067c3b509421a343c586c081731914372876d001e0eec09c84670dc237644628787221202e46e18859019d02e632280b90032359a05cc6e5102a1db400783bb0272119c3708dd9118a1e348a387870e06187c0d180350f16116405c84990f77006c6ce478b87c613cc1ef8dd08dc31db4462878b223e1e1c38191090346169423084950f7a370c48584b71bce00d406c86e10f7636aa40ac8151bc9242e6b388918032370a42ec4611bb1216e1db899e90af179407f4757825a1d5a428c49f0ae91e3e3a886e48393003c3c7872f000607248a84849849200fc1be910b223e2172191c6bf13490ad66f085af1b1d0a2e3288323056a0a2a372c45d109115760ec889088bb214422e88570dca003c2ae885b1067066c027455d8aba006c485455d8aba1f743f4885710661b92428c55d0fba1fa442b86e5002a242c419c3b70ddb1bb43d4455d90ae1b94007878f22b2157442d87670336060c0e280028abb1574009845c8d1f45643c785a5024621440c2455d90ae1b94007896a858f1904230899d041e0b1c347855c8a4716942d1812f053623d2272c4e511090b2616485228bff169412288330bfd245e01e87da858b169416282cb047d0f462d983d0920b00fc4884903877626d2027c03f009d24067d085af214903f627980fc91f7169441548f98b6216b432d8597130d23d637982fd0e26198c34f428f85be01f4129828f1495139e14a84e711e7108c04440c38946030a478c041007635d2477c3f5141d239e210808891c711bc01a475987ea23da0e9c1d3039a1d6246ec0c912250ab615688c48c5718ac8a1818c8e2f09fc38b48a584fa2292052c5b5014a097c06f83928be717e44c985f291b326542f948d79cbe07bc7f645e18bc202ba469c4ff011110e63548438919f092446241818772068438281808e2f001c38b48cb9a9e076471146b38482057c47443c38b5e09643598a7111d20f0c0bc48c58346001c0b346638cc614d215fc637057d01ee2d2807a82ab00f40aa478189161e02404c41d101109d62e082748e430b0c39045f1801217c22a9c2d10aa5156e14c855a916b02cc4e948b38b4e269a25fc589097d22c631d89c884b7143c12d48af84be23ea17ac5b505e922ae28a82f2871318bc1c444c98c7a13220c5c26903151b1600783848b2b16ac4a643c385861652189c3130d8902de27380b683d30f0c0f4443580fa070c0d984348d230ee40d086910f7922961408fee818321bc181402fa2120e7488391d7018200bc0c248a39c4e07646a944438886185a450c6f31359))) (q (q (ReplayFast.packedGroup 6 0xf741ef841301690f2623a83bf071d0cae195845f08c214342d282a311be02221e2c4830f290ebe00c8edc875310fc29f85fc865714e4195436b88ea02d218ac31503cd0da6241845e86ab05bc2d6834d87921ac21a3c5c70c7219b4435432b8a7e117a025c4a9096605bc02584b3095205bc20883a110420e3a025c04b016a0f6218fc3af12390c366ec81d91f750ac610e87528183136c1fa891d07be03bc060838e855f14f415842a587f2081a151c3bd072508d6415888b101d07860b7847b0cde13641c8415b813a056a0d8c5b103c1063e2de87fe82df0fcc22040f589e603d20adc4b7111505562da856a828f18e41b440b78a2a0cc2047c019004310742e1808f004218141514021883a023c1ee83e307c213cc00d891d0a5a027422680210b860054304851d0762158c0aa83b30c2e063c0f481ed13ae02dc377816f0c6a051a05bd0971e8a39947738ff109461d5a047c41d07c202742268021083a023c304841d0b860c3411a83dd02aa0fcc05b408f89e60274226841d0b860054288850700360f7405b815b054a100c1d885970892130c309808f0e021a2c0fd82170b95056e05b89fb0b86107404e80b7002a06c401083b1092a399401f82af000a36fa05bc41d0b86012c11a815b01120ec425780b6856302bc15880aa836310741ee83e307c213cc00d809d002a0c7c0d8832b111a00ec6a28d3f1aaa218c00f8d468657002404e841d07ba0f8c1f084f30b8614a218fc01b004200540d88d591c5e390c01d81d913e506c6004841d07c213cc1ee809d0b8600fc4b587dd06d606c41d8430d813a1134010841d0b860ec41ed83e107ba14e4201429582ea26c4127426784860c3411f409d813a0084870418f883a0f7429c801b0042170c00a86090a3a0ec42b18617011e188c2f588a90d4105562b18282816f008420e85c3016e112402d414988a21d6c1a640f98b0e157c1ea83b0816f008420e85c30c26023c1338346816b1424469409d883a0f74010841d0b8602741d8844707c2142415280b70956016e02d89e2813b008420e85c3096e12cc25483e1110a1124335405b868e190c309835f0f25008620e802107b9013600280071b09008620e85c3063e080c2c383e100360054026835d06da00840fd83b10c260a943c9404d816a008618f8203095e0ea424a841d0e320a5404e85c300320ac402680ab00b6043c00a83e109e6006c0fe83f507c605240aa832b031e03e43ea8ec708b207bc010854c81f303e47068f431e4a1cc43e940f988b21fe43fd91070ee203e40968e631c660084460432b855e063e76f8e5921023ce47f4880b0ead05560fe84f30292063c004832b1d0a3d5c0aa8f0086570914195835504b21e7412e806b1dfe05547aa43559daa3cc40aa8e4a86570cac71c813f1c210cae1958ecd02aa3c9a195c905027e3aa20c7c009055d0526163814704ba05ba0a3c03f0082063c4418e0b10c637b205ac41d0e32170c14a801905620c7c026801507c2052427982030b0e006c0fe83f50b060f8c12283b107660a944f182750df61b2436382ab0b52090c05a8147058f00fc0208e0c828f107438c85c3002a051c07b873f02df05bc0c7c03f0a0105be446803f0879051e0e6849a81ef00fc0208e06816b03dc13486ef058e02d48188f7f1fbe0d5400388dc816b06ec0c78147016a3b820a3c19b0e1503de122831702de051c377832b06aa063c0f78e611cc619a407b43559c8a07bc7ef434d834217620a3c6ef028e40c47ef88711da1051e195818f028e424c73089791e81063e4478ec71e4a063c7f74147869a3d0c73181471dc90d3633488ad07890cae817907f21023fa43349078863f170c20e829500320ac438c804d07c214142f442b1859611ca091c19b02450a5620e85c3052a0d9402680ad087600643a5404d8b8610740264295883a170c158804d91c200640fe83e1009a0f7414a850f0926202426188c904e90c4e003855c858f40bc7f48e59210225e479c42b1883a1c6405680af0876080c0948a7d0a8e0f62133c41d0ac60f8211ac3c10b5a08d41c9424f934a079c1108612846b107401541a9835206ac2d9824f04ce01f2107c7110e1a1c3c5c5416d8c621b8c3384139825a07bc1eb40fd89421a92072c63f05ca084c0dc8343046a2192071cf511dea410c04b90c0819f16944ad83550e1102e6242813880f31c840b94027806a009a038c5350d3d011e14384a700f21efa01ac0470b9e058c06786450b6e00d42d285a300e2354c6e88de91bc6012c20e80e513c6196c24a86eb1bce1a1442091590172359c00b89091b3902e63e987ba80e3005401a4047806a00546a9803f006a1eec01a80b9001e37440238d67002a354c0388dab0b4a038c0cd8dd90bca35e448b8803221e1e643b88245118209046f382d501fa03a20b3c46d094613e2023c0b90166005c1078d9c806b011c0b680351bb2370c37280b9002e01cc6b3403582da011c01a8dc31bb2059c00b8d6709420ac414c8de68563059c2d2823f048a2314150c2a10f7900d66e1816d006a20546ec81cb8d56127c0b8403582da011c01a800f076a072c123801704363592123c46d135d086e35584a702e1072e1da8ddd002e127c6b586c10d1a0f8c27983df1ba905c60d1873282cf01c46d540479b3a001c0b380472272441c10d81cd0d79) (ReplayFast.packedGroup 6 0x1e843da8495046608c4136827704de10e417d804103de013c0ea815304160c043d1443998da0bf463543bf877e002402643bf80d60b6c28d80390ba2000c396813f0f6a08cc13680390aea1254030c2b500c10bee71482fd1c59018617d82fd1b223e5c0308fc685f73e646ca80611f910ad615a863705fa04cc29188551fa90ad67cc8fd7119221547ed4203877e080a102c1a1120500e601c803d1a8501ae28d806b087208147c182b502723dfc1fa891d07be101400884f312ce3ad215ac51b040a3e0c21c806b1b06146c15a8f7f0072001400188511f1618dc1538f850772212c23842b580720ad40068f8500c30ed42c48060840b146c102806b0872113c7c8863f1f7a03ac7dc827503420ee47e0893108d5081628d806b0872113c10284190a8223bc1fa891d00220f7c202848909e60e3c1d9839b0fca450c17d8ec08a83146c7ca4205889e10e403582050022150428d80051b1a36446ae835904ea3652102c06b0872113c020897710a2150428d845d040a09d47e842058772212c10245a19f2e09d47cc45418c7e146c2a0804d01d6172a2a0c51b0c7e173c4bb88510bba148e7cb82a71fad11ae0088ebc88bb3f2413a8fc6889f04e421cc06b042300542d54091884a1502035c51b0422174403580911c36388c09c8e1d07ea247421b83df080a1e74279916312ce38b471485231bdd04e602080fa8123146c0488f8681f700242c8409180d61744108851b01223eec07d81ef0a3610e409c891d080a10ea21cc851060f45640c440fb8a363f12048c5d10422146c7dd863f0086146c00481ef007a1cb40018723009e1e643d087710f9609b42ba8887048611ac22782d503aa03ec1058307174e0242035c2110a3602f421c8e1b1c3a38a4464806b00dd10e610880bd0b9e146c21c8f7f0bba3e5a21cc5d10a363e1c21c80090a36173c01e800310a2215422e806f05723f5a2bdce1f011e38a214dc5b71f41084621c851b1f0e146c713851b1b1e174410885a082733e642bd826d05363adc25081388b430014020872d0f321f2c136863f0a3615345258fcd0ae23f422bdc63f1f2e15ec7cc42b58f5621447c581330b423e22108c439056a01042e8851b0bb2360c7bf85ad05723e2c10888508bb3146c2ec85cf0bbb199c03745d98a363f3215ac51b056a10e628d8fba856b3e1c71385cf087200346c882b500dd10e602082df0c7e173c001872d0fba20dc3cc89db0f96065c136824314960b94122825300fa3f3403786230dca11b40ed8651076610e22e8c5ab0a3616da2e5c0051b2116de0478fcc8b57146c7d045a1801a1eac42a459b808216461db85f10b13251c46a441988320f741f0850f03d5106621183a103d610622a7c40512f5078e2a785da83af13bc0f1836d062d036e06d885080c7020c1c780630766075c1cd880d0fbd080646a8801076608022bdc571047d15e62c1865a89631294258825a81af04ac06b457784fa12842bb823288ef0edc3b386030f1909d6507842504e9048e0cd83b70c061e343cc847702450d2e00586bd0e06066c1db892d069617c22b8c5c111e915a625085790d75115e28988c281eb03d422b456393221f0c41f455d83de10b22abc5691055154600388328a9b000c42840d9833603622a4c8cb125912b62e084ac8a8b137474943bf87ea0efc244838e805716b4510887d00550e460f7891308b90c9e0ec893d03de442c3d0832703a902f61fa891d07be16b405e83908a8311b4323453f90aa419a29ac249221514b64b588548a37001c020819b125a1cb40e388d089cf075c44f4477848a06141368a4a8237046c21bc5a3086e0fd428d891c8237168c21b914f123a046c27343ad833a013a125c5a70a2611dc1f08975075a106c1254477895211da294c5130ba1056e264897f0c7a144c07484b302b508d604790da82b708d42a086d102b61b2a1e4c1fd21410e361c6847b0791149e7ad85c31e8d149629285c70b823d2a292cf690b863d3a28fc1c10329144635581a30bb50a8615087688a0f12543de40b984ba02e216ec22b186a30c416e45019e660a0475644f985021e92274c4610cc20bda263c5b1021112b688391090de606140c1826d03da0bf43fb861686af0ccc25b863901d2118423a88ed0ac6104a07cc4b70c7203a41ab80f908c10c9e16a84ac81f303e4476412f848a0c9a038c12f053601c445844ad848a272a139c5510a49025604a8641090645d44ae84c7095a12d428f85910b420f4c1c740958c820abc24191750b422574259851e808b011404a82731025136612487168987127c3bb44b9894209f40b544af934620fa24dc5b51356126a255c49f0772268c3de449b8b6a0aec39d883e8933127c42d4247876e091a249c639022f16bc08b448d876e1b12243c26d073d057e12c815e88a305142ab845082bf26740af81b8829310140a444738b821bcc17b84e908250a5e82e8f0b21fa406c14b8f6288cb0f7c4ba891e88c70764005857a88b709fc13e8efa888344dc0c2443d83b236aa21dc3b91986114220ec5e70cc5104e34e875d0d4d10462d88487229d0fe631c84ab0a12118a1e4c3d9074f104c47340ef87b6120c077838e8743105447942af87b60f2424184b309720e3c1ca83bd07420e9c2d28465055e02221edc483091a0e5207cc58901f10f5e27f859a87ab)) (q (ReplayFast.packedGroup 6 0x40f44318eec80c3106c339404d804200bc47b83f50032419c00c819b001e013c734402f805e3c74010802f009a0fd448e840500c201fc20c848900c501fe017819b000e013c70a406f89e20b02030c2031e910136017804d1e7a003c23b81cd0b210136026802f002a3d22026c007005e3cf4017804d00c2211c301819b08ee16443cc81c50305018601f80fa809b013401a8061007e25ac35e8855220e26e41c88f6310d23d22026c033006a0134030ce0f011e385a026c63f007e07bc4b586bd10aa441c48983910b52149c03785bd1e9500d679b808f1e7d00ce797808f1e6900860108033009a01a401a8719112e00442e58d91080a00ec26a84a10f1101360108e27009a00d438c840501a200cc01081ef1f0e024c7e881531f990136010804d1a86361401f800900c1013601d8061001a0132030c021006600d438c8405072e135424a849f00c201fc716406180661cb43cc800300421f2c1368060806b00840178f1c806700cc28c8021006a430c7d0403580423f32019c021005e3c640478f1e804305ec0108069006a046438c88f7112e146407b8423082a0fcc0f2816f024600441b0857d010e021404181bb0c4e0434113810501ba02b41318829059a083c0a681651b522eb40198d5e82cb37842b48d66829b1014005803b09aa1cb424f84a10f1a1f243a783351e1d048e08c8021112e00548564119805e05346bc4035804200d438c88f7112e101408c81251b760044091412587c61a22091c00b007613542508ee2823300d40108719083e05346da800f01ee368c36c80111ac103de28c871905d2210a01ac021005e03dc6b9800f002a35d41db819b024635c434a80351afa1c4c6bd40f7805e03dc79e81d9001611da07bc021005e005408c407f91ee1c6421f8519080611942c28565085d0086010807f01ee1c640688405024a36ac0b280071aa60eb46f041658b5a0ae46a981ef0126379a0a9c4c7057d049607b88f707c61c64202807f0042054c092803f0d123522092c1250aba352432e8d5082a7003c026412b84fa128427e412589aa127c01a82b90d1236f207bc07f005e35e203fc02100fe03dc092803b0e321014005872d09aa1e3424f80db0f923a447448e9511920afa092c0f70e32146403f80210076101400580030e5a13543c6849f01b61f240928e8d1cb63a2c42a86e50e25049600580db024a04cc41284650492159474c41258696398a03fc0f70e32146420280d103b2002c03f8e4e81a3146438c80d1025503de0178e1500d7002c01d872d0f421e640ec81ef009e1f2c0ea819904da0b5441291c505b90086017802100d6001c07b8dc3011e00646a984291ad103de47b83e30e32146407b841b003219dc08781d900761fd439140f7863a0492035c06b000e03dc6ad84291a8101ae00c806a81ef01ac0478e1701b700ec0ec893d03de1e643d0818703aa08ac885406b81b635d2010c06b0e32146420280f7025640f40108007056903de38c840501a203da035c02f02a605940a9806b005e35d47078f2f1d4e002c01b86bd220e118c3e98f470a4a1f320a9c06b005e00646ba8e0f1e5e18fc2318f4701d63d2a035c17b02a601ac0eb820b0042235c02682111a9237cc01d83a4842310a4771420b9b6a395c76d800b0851075e0eb88f70e3210fc28c806b02a6003c36c820b08361b7c33b420b801e1c6420285191bea082c6b041d782a600bc0eb806b02a600bc00786d91d4e0084757406b82a601ac38c8519042204ac81580212069084638c84050a32003c095821100421c6428c812b080a0ad66d681d900fe3942108ce471b46082e0ec807e825718fc174820b0ada1b4a03fc03b127a07bc03f87a10256164c0ea420b86420ba41a0810c80d7054c017806b03af3cdc0108f3e80d700bc007806b02cb00847af406b9c1e3cbc4788ea70d7a27dc03540db9c1e036c7a5846304923d1c4648f4c82a7053400c8d4b007e0c64496414d83b2049601d892c80ff00fc0f7807e823335d4478831281ef00647238da3033602340f78165023224aa068c51906420ba4068810c81b720946ba406b9aea383c47883271e9d00be226851b01b601ac092820b01ee054c3ba827d094215d4017872b0e5e1fe443340f7802203da092c44d01b6053420c85870b2e163c035822901c20fd448e841106c21114041838f024a075c2cf4153889a004406d414d889a01ac06d851b029a054c16d8011000a15dc6ae4153829a1134035851b00820b6c09f89770e5a1ed4119826d02a5082e0a6844d00d6036c28d804105b604fc4bb872d0fba15d43da8495046609b415a85a108ba0ed42c489f8829b113410880da81ef00547c680971d71036e035851b0ba2036c07b83f5123a0f7c20284f322c6259c8b084951c4e146c07082db03de21ec1368ebf123a101421b80c5017a082c31b86a7029a132a105c43b1f9103de07b851b040300146c740f781b6174428d80e1041602f41fa891d07be101427982011c4a03dc4bd4201807a26a4100420b80d6146c01c80030e5a1ed409f806b05b608cc136851b0ba2054e2ba8fd10a5e3f3206dc5d100d6146c1df815304ee0b6c06d887b041609b417d80091f2d0bee38982fd0b02138c12d83df07ee0d2213bc0091c3909be38981330961082e0048f9882a7010c28d804105b6036c4bb872d0aea) (q (ReplayFast.packedGroup 6 0x1b6a032d0d12196017c0178755003201ec0328ed31df219e4779407b805e432c2e1850b00be058c36d8863208500be03d85b7005d020e24a8834805f01ec7db807b005e0dec7d885c30db6142a03dc171005e017c047804b12fe26f202fc01b200500be041807b005e023c74d402f805e01ec02f8021011e3f6202fc07b005e006c0fe8f7c805f01ec02f802f0147023c87b405f8146003c041807b011e017c1d690ec80bf036c051801b0106017c80a9029007e12dc4ae846712a5036e03d80830036028c06d808300f6043e04780191e21036e01f800f01b6023c81140a3810601ec0479090810701ec02f844d014608aa03dc05f0106043c7108fb71f1e006c03d8f7500323aec0538f51007a3ed43e987a70f31043e00d826080f701ec087426182e2400a041cfb1003605c4802405f80be0a940478f81003605c47f1405f854a023c02f801b0605017e152805f0036023c00c830080cb023c1d7405f81060a9404780651f6e023c02f8fb5007e098439687991372006c7ba426181760c22032c065000e10a2032c083054a023c130801b00ca402a130c007011e26ec047826100364022130c08f003600fc27c82490bee401a041c2a5011e020c7db82a5011e020c7a8801b1eea01944bc8fb4810705c4152808f1ea200f4152808f000e006c80580650106402424a8260854b0a9483182a51fb2006c152832b1cbe0d0400c8dfe8683225471e432ba0464244007801908523c42193c979212d08b628a822c86270b6c189431f80323bf2189c82d114d0a96152844d0992121411542a580360a92041c72d0f6a020c8048fe30b1a1ff480342a5854a3ec2184c8391b6e002c7c743039c6e05c471043019d7605c476542a58106401210fc3bd0549019600d85c70032019408741bb914a04b450c40f98b8e087c07c85c7096e0ccc10f8639003203a423085030a1a11d40dd8413077a21d41d5864910d60d7433f42dd801200146a44277800e09da168c0091dc904860028da8814b148424189590242175489080a501550b3631982c9890a071a160c0051b2d01e612c8079047d045e31e8117021d0a7647f829d12210ad60bb882f02f10abe320815f04b20af400c823f066e0aac1b282c505e2082419642a384de02ba14ec245084d0a6e3dc804e84df05dc18481788423097c546410f8b86142c31e84b709d2084203dc5c30a1612dc074810f12ba105c23c807a80cb18e42d484b70c7203a42308537021e469c1d586b70dfe01941a1860108f9043e0748639096e118429b810e81f30d5c07c412189060abc09088df054611a419542618502256a108c6390422118212ec5af0c6609a413084850f02241a115c08f02b5078623a81e0844f023c1a341cd8c5e0732090c58f0241015e01b8056840b0034102421788ea0e32108c63708e501c631d807081830c7c060420f8c6e15c2105c63b0d6507162e481c484070b3c1b9407b860601ea0f4c00d073101162de8044805f113401741d787e60f5a0eac009136d03de07b80d083a3085c16440f3801203ca0e6c5af1275071e2d98860838b0d7414e41218242162a0ddc0890a06117c2a186768337141c2c6417182e207440e689628333119c4934171925a071c2164169893e128477241658ad639f2041c5510105032601f80c91371058636c8df682a70b4434f40bb823a145c45d89330b3a034c05d414d8e7220f42ce412b848a17ba091c6370de6233404e41198d5605c205cc3b7000e000c17187dd092a22f424640a3845a163405c80a304ba12f2087c1e910e9037637985c10886183a06dc9f70d79036638984c7130e0be447c409d8de618dc1bc86cd0a761a4a049c979219d021e27b84f50862134c2064083804239da03fc0191ac500860fe8020805f02740c7815a804300840178fba80d7003442f4063800a25ea02bc005011a0ee40d0804d94121c6a017c021009a018c01780570a3223dc00883f50e3205841f1841f080a41ec34488951dd5015e01785190e3223dc0b0804d112e00846ed8021005e146438c88f702c201fc026889700d641f420a862703ca0c340bd81bb0076002c38c842311ee05bc28c83e3082a0d8404380850106089c0868107020a043c06e8057015a1c1c0b4407f80d600bc28c871911ee05840268423112e00841aa907c80d700bc28c871911ee05841f1804d083e101444b80210d12428a031c04d004200bc38c88f70a32225c07b816120a101360fe80211cfe008428d804d1eaa23dc1fa80d920f50136010804d0e3223dc28c816100c6353c01d854880c7008402685190e3223dc0b08dd90042013403185190e3223dc0b080d1209d0136010851b0099018e00580da809b07f46bb806b1c2100be28d802103fa3d52010c021005e1c6447b840507c60fd4026806300fe225c3448f9680ff018c1cb804d004200bc47b83f107ee0fd438c84050a32034403f8e1d1efe07bc049812b1f323adc31b843b1f2609bc099842f0ada20aa03fc02f00c6013438c84051c4e00fc1db800911a9018e14d804d804200bc47b83f5009a018c44b8061210d018e47b83f500c2066c003804f1cb9018647b83e30e321014344404d804200bc47b83f50e32013444b841f20d2004438c841f01ee225c81e88631ddd0136010802f11ee0fd428c8719009a018c030906680c7034438c851900c2) (ReplayFast.packedGroup 6 0x414c2bc81e9004d076682e8303209d06c682f8049110206c410b82a120a1066e40f819a825704ac02a9042825704ac02a81fd20bd04ae020805500ce09e40958e531c96211404d8e448257015413c8067050a413a029c71b0e8e08e404681d9104a014c0958030850b26a43ee9033046e416a13cc0551c9e01548278067008226a4428905d04f210f405e891d0a9e414a13cc0410626414c19a905e83370ee42884133876e1fa43ee86ec8137454c0ed4055800e015470a80551cee015404d81330fde3a5a099c09b00aa3a5c0998e7f012e005c6fe41339cba038e10b8e908137151402ac06700aa3d4404d80e30266066a131c6330171038e02a809b0336005c071419ba1a2432c10b9070813701547a8890d0f6a0b6c1c5823080ab019c02a809b03360e5c4b587dd04c63d9444082b707c61c52131c7ef06663d120cdc09b00aa019c0cd803f06fa447c13180b1849202c48914263807e17c41f187151ed9066e79e803f0e3644940cd81d51eda092451688cf104a3d7405e83fe833700fc7b38249016228b204dc05500ce066c099803d0be20f8c38a844d007a17c44d487dd091a14ac1db84dd0fd2197c1ce8d3b1a721024203809a833726a43f482630c661c942e285a903361aba131c4dd04c642240ea90fa84c7137487941338c6600f405c41118b8a16a202ac2631eaa098c02a8067007e25ac3f487dd002e09e41db84c303b60a1409a81111d5604cc759428582223ac213cc96b03e63a92131c05500ce005c131803d06fa459c26e859120fe201c76f907d02120a1c8404263802e00f42c882791dc108de236848c80ab08dc00b82630b62124402a839484c700fc1be911f1ec209243e2910b04da0fec2808f651ebe0bec7b14055a29e0f8c02a4237802e019c11b813d092216c48a7839507e617a406f836504c604a40574237865624343da803d09ba0b6c1188f09048a04b41428879046d0cae26e90dc80ab0fec02a8d7886331b9409a82e192f6420a054c281094602a411740678036019c85942ad89de0f4a0f4c037001607a2026c0370099019e00d80672079036637986370b9203ac00b80d90b52136c43788fb0cb60be40ac426b80364262033c01b00ce426210bc5c50189019e00d8e6900363e84033801b0791075618f8513042e132206dc01b2159019e00d80670c62191406d8007215a17142d4826b12d61f747a486e520ce23dc1f181d484d7419c04b8199802e3bb2026c08d0099036e440803f018a06c42e28dc503b21f6c3c68769214d019e00d80670332001c156896b01b614fc8358f4d110e1464233873904d60b8206dc00712d6036c124882510aa36d206dcf4d1b8e036c47b42ad800e13748574199807e02f400383190a6a42ba033c03f055a001c1a180670fb625ac3c6832b10aa221c7a6819906810d0e003803f135213743ee906b21520d040a281a3077609141a142ad868e019c1fa88f71e91019e01f806704920ab44128dc0868f00fc16d8a2d215d019e01f90a91b8e068c3ed80668687119c2aa88e28217146447b879f02150d0615690a883d311bc0f4432ba0ca233c835432589760e6a18fc5c50a150c4e8868768861323f46ec414da2860b54122814c8457143c11542a1a0aa41846d6849f03b20a820c6c49f03190c0e24f84c30f7a420a180c16f07b90ade33e8382855f068402742a987c60fd402a8d6c854b0fc43e8429d8a2a14cc4918975085e161439488ab124100e601c84df1ad90a1e140871c84c30f3446c4125880a0492125c03b0e5908ae1d083e081d300140744227902e0c941e381d7011202d425a836883ff005c75e41bb87ea178c48e417f8ab61b2437a83e112ea10ba0aac1551f5d056e0d084aa81f30dec07c4155822e3de20a4c8010ac5045e0108fd282070ee4081410f88f20fe2081c149073503e636d856a81d30ee417140e58e360b8c88a849507d20e1206dc3e3019f076402a407ba23e1de2032c3eb06ea1e9202fc72f109d012e4b688931d9900be00a802e806b028c868403380823d42017c0350036019401982af005d00ce019805f011e019474d403380be00cc025897f014500ce0198065021e017a019c033006b171c25b863900be0194074846109fe1424113887511c2040c1ee403380ca00cc02f808f220500ce1cb805f011e019400d80b300f600d40678009006610a479540cf8036017c047803d019e1cb43cc80db0fa63f9206dc03d0625033e1cb805f011e019400d80b300f6002401a407b80be1454491807b0a66117c20d83a880f7017c4918515095212cc33b8547069100d646b80b3055207fc0bf80350dba0adc4a78af715d61a0c579406580be019403d403583fe235c33d9035037600d203dc08f089a056a032c05f005e092c39f405f9cee017c00c80651df9017e017805f0b6a1f3c03d40a5800a0a7203dc05f00ca03e486b80652096017c032802f0b6a0064140801b014a402a032c05f02aa00ba02fc05f00ca0c7a02fc02f00be16bc0af807b00ca033c825803f03de00241d240cf80ca41da03dc01b20160196017805f0b5e16f4285405f80f6019402f907721ae18e425b846108ce07bc22890c880f7019401790cb022e433a032c05f02f600bc33d8065055e006477a90cb0b8601940538f510a16017c143817b0cf6006401780e5138a0b5406781630012))))) (q (q (q (ReplayFast.packedGroup 6 0x21e02980491d220144043800f12d6214407e4087801e25ac3f4880110b21eb4372879d0b7e438a029c04900a2014c00d8e6b003642e414c88e9048a17248df800f007e14b488781a30dc9014e029801b1cd5014e029801b2171014e024805100a6021a07ec0171e1d021e00d87f280a703dc0078053003642da029c03f02ce128c029826d12b63d7a029c39f003642d2024c053009241c2029c04920f60124029805101fa09dc0438e631cca08f472f408780a239945f18be701ee383416380171be621fc1b8884b010e0f3a07ec00700a204d402480fd047a423207ec05100a60124848801701ee3b8c07e8f3e826b001c0248053007e005c0b486968093001c0288053009204d487085c50f3a08f410b80170f9a05fc7428df91d06086c73e417f82fe0344860417fa1b2437c4038f55122e066a0a4c0171bf104d686d804980a601440248135029208f4868414980a6012409a80510b8a434486782170f9a43340e590c4826b01440a4823d1d2e014411e8017026a3c320a4c0510b8a05fc0a487cd1d2d052602881491d123a540e58e9282ff01442e2817f0b5a02f43e68de9006e02c487e417f80a2052400b80c11e063c2c0e58f08829318d42d88110826b128413880370afe37a2024c053026a432c02882990c760e5c02482a711d2090c0bf90f6826b432c87a8e9100a643dc02880f71ebe036e4d4885080a7014c00d8e6880a7006c859805304d5030e00d909a80a7014431f80f701b61714047879d002e0a2483380eb011e005c11e84c501ee085c85090a51e9242c48578eed0d56128c09680c314ca09b43268253149501460298f8700a6389c02980511fa50306250896b0ae9014602980511f5d019e3ee87e90cb101460fe806700a6030402881351f560524004814900ce014c0608051026a3f341db896b11921f740ed8fb28293019c02980c100a23e3c09acf951f7622047e68149026a00240c9852d1fb5064e4b5885082933c7404b81b0826b146415c84a508ca1592028c1350182019c029814903261c64202803f00a20b820c9c053018205240338f1d13521fa40c981b1802e3afa0c9cf951f8a21647dd414980123e52060c0c10292014c7db40c18182019c0298fcd072e064c1fa8583123a0f7c1b585608327030445580c100ce0e5c0c6c48303ae17a424182f30ac212042848300829303040298fcd01b307547d740c180a603047db80c101b2014c7e683f50b0624741ef8599084214f40dd851c8183036406080531f56019c0298fcd042e3efc1fa80f5017a12247dc838f002e0ee427084ed1d7a04ec17b8fc081830364060813580a63eba060c06700a63f341fa858301ea24741ef8587080a13cc1b0801722c60e3c06084ed05ee259c76140d981b2014c10040d981b2014c7e940d980ce014c7e68397042e04d47d58d89006e052406c8fb482930dec36d80b0826b019c029803f1f76000c7e68217026a214400b8149057e3f420a4c2d31d460aa4229889c826b3f3439687b50006085c16d8231046609b42a680170aea125425082fd099904ce32a816c8257002c6f440f584b60f7c1f0842103d5038e04f82d50319038623d851312fe155c0f040b1800602e202ac00311aa200407a4053800e014c727805500a602c482f904300ce1c6447b840507c6064c81940b180a602c482f40b98fd20522058c0b100a6085c82c40b180aa014c05888ab208502c6058805320bd02c6029805500ce02c4827817b0172410c82985190e3223dc4ba85ad08420fcc1a68088817300fc07083b90346212c821905b057e12bc14b40b1a0b2014e02980b100aa019c05c8e771d2e220438c88f7080a0f8c744865d1cb902e6058805301c63a5a029c0b100a601540338333045a17dc01f8633017241da093c5e5022103b632f907a80a7019c058805501da014c868805312d604cc8464053807e25ac3ee812720e217c41db848d07c6119c0298dd10e72139c3a441278c621914440871911ee10141f1812706320442093c5f1210d03b603380b101da438410b90da81db25ac07690f721a216c4084885121f903b610b90cb018a21442e490f4819f04d437240b7802e3812058c0b71cee00fc39687b50162433405bc05500ce033c07680b7025609240fe8e65024e07243ee412b83fa3a7a05bc03f0256092428a80b70e5a443c3d287b5032e09b48918195002e0b540868729068904ae0fe896b0fba4254093c3b70f520f8c4914125824a248a076c0cf00aa019c076812b02f63a7c73281271d0d04ae47b83e30256092472e83b703921f743d4412b91ee0f8c28c89750e320e5c7418e61076e17c43d4803b0fae355488483f7107e04ac74e40ed909203b2093c3b70492049c11b846d00e6091c47281a30fba1f6424b872f0e3e448c14587c481db03b403380cf12d604cc84a40ed909203b2095ca13094a103c47d40ed80aa23dc1f180cf00ce00fc2f89088819f015445580cf00aa03b474f8249104a06ec6ac40ed91ee0fd44518e930492074c88540cf80aa033c870803f11ee0fd4186853521b9033e0338055019e43ec1248825037637a2067c96b11ee21441f183f5019e379c15f8de280ab001c02a8f3300aa393c095805500ce03b4199804104c640ca076c0552086015482f806700aa04ac0d889a90fd222041cb8325080a0764076903320b2) (ReplayFast.packedGroup 6 0x8ec10482f081cb1e643da8804809708a4025404d800a0132071c0d105dd026604c802481b700fc45f40d984d207c2068c1b5042100b60b1802c819f004c01240678f56019a061ca21091e206c2d68713008a188420040c187fa451c1c3838508aa0f8c1d984950bc60ec205fc27f033e1d843d887f90fca038c89440b78fba1cf2059d1911371029e7e9809580423eba044c3ef07e60d842be8088810f0ee433440839352019a039d15900cd0146012815480733ea40108f9c804b00b47e68051007201cc012802d047a3f4a039c02d1f9a00e401680d91fa500e6016803900e6388c71781fd1c4101ce0168039010601cc62f408380e600b40178f9d03fa3ea2039c039005a01cc7c88f8f03fa3e6a039c02d007201cc0ff80171d7607f47624073805a01cc0288083010e002404a81fd1f5d025601f86411f9a3c8c4d486bd0fd2475c7ee85c501161c74202826d0486099c19e887705e1021e32080a71f9a049c7db4083805a01cc01c8fc1094e00fc004889880e700b402880731f9a08f47174073810600b401c807318be00bc7d1408380a208f40398039005a317c0178fa880e701440168fcd047a3e6c0288039005a3f341cb8073010602dc05f4083812a3f32039c03f1f9a08f403988571f8501ce7d583b70012039201cc02d00a200e400b80831c3a37bc00d8e1f00e6127471540839f9a08f47cd8087010600244b587e9100221643d680b2817f0a6431d8267048608f400b85c9067a0bc434f89c706ba0d7c0fb84e30bae13040e085670bda1852059c6e501fd025611e8fb6810f08f40434083847a006c7d44039805a014404180391c3a005c6f780b30c7e025471082770326044204ac02d012902ce01680391c5d02562bd8e208073020c2e2802d00a200e47cc809501663c8400b8ec31fba1e7400489a901f902ce028802d00723ed40688fdc812b006c7d34039889a00e40168fae8073025424f8039004a15d44b58009211902560168083011e3ea401cc083011e0094016805101ee005c3b98039012a3a8c01e8eb70eea226204ac051005a020c01280390b8a1e747ca8009032500e604780170ee603dc7c68f191d7200fc004816712b6121c7d24025804a00b47134025804a00b47dd4025804a00b47e84025804a00b40288fd301ee3eba012c0830b8a014401285ad0f3a00b47db80830b8a014401285ad0f3a006c01680bd00723ea416080b0804b00b401281b0810f005c7624025804a00b47e94025803602cc26280830b8a01443ce8217005a3ebc01680b3051222d478e802507ea24741ef840509e6259c7d04025825a079450b831d01b615d4043872b017e3f3c01284aa810f00146c640839f9a00b60418e97005a020c0fe8e768107014401680c1010608f405b90d08107014401680c10106190409380a721a1020e0168083002e3bd400b81fd1e19020e028802d010e020c04a8f510186129c86740c3800e25dc3f4877720e102560fe8095094e43f204ac1fd007e3d94846800f0185020e060808700a200b406780830c820252041c0830c82085c07590cf219a046486240cf80a200b432080c1022216b40ea85c5019e084c13382f106ba0d7c0fb851e819f014401680c103aa033c12b828d0526171400b864100fa07d4241895d03ae178434c81290c220fd411240cf80a200b406081d50372267414982f106224482060c0c12195030e320895b04da26741098267048a0b54178910f0e120ce40cb84f306620652060c051005a14a487b40b78532084c11e844b0cae1904093811105e2214c0fb89c7220a10742eb409590760252043c02d00a7014c01790b280a707f4024c02f213100b60168053218100b601680531ced00b605b804900a60144043801701823bf409a802c8183005c11e8ef7026a284a043c053010e02dc028804921ae05fc86940b7810e014c02880b7018608f400d909c810f00fc043849f0092003c44c408780a6021c05bc01b213d021e0298017010e006c774408780a218fc024800f010e0c84174826d007e0302043c051016e17140248053003600cc043879c8183128c35e862b06f902de06180538092014402980b70182033c742823d1d0d033e0478e67001e0edc0a481310fd225dc70880d11d0d03060288053016e0304870823d21bd030602480530182014487080171dfe03dc01f800f094e033c8e282d51eaa1c244a584d4819f129c07b800f04da256c7aa40c1816e014c04790a0816f02dc0298e80816f012405b803f001e164205bc0530036428a029c04900a6033c0b480c1016e014400785c512a201cc74788731d3d03060b480cf009203040cdc0171e19030600780c082d3033c029808f2165033e02985c50092014407b823d0f3a005c067817f0336380c6f6800f12ee1fa440081688337003c0c9c4a112a20e04372417f8b8a1e7409a800f12d61fa44008169002e08f47854169893e1d843c74135801e25ac07ec7e9100221643d686e4819f023c7348017011e3bb404780f70b8a00fc3ce80cf010f021c7a440cf811e08f48584087801e128c0b3895b0dca09b42e7839f149609141a040538092014402980871d3603f4067802c81fb03f400b8f1081fb003c4b588010fd221643d6819321d643fc2df8872810f014c024805101ee021c2e491bf019e003c2cd8e16819f003c4b5852d019d)) (q (ReplayFast.packedGroup 6 0x116c290407b814201d4042817b00ee024c031807b02960fcc1f7809506c2031c1d990b1215e19a485240a180f613ec03180750b6a028413f898b1b86019473440a199ba33647378dc9000a0a6c078408580ea05ec03b806300f602242c28095017a02848588e6912f23d2203dc063213101d603b80630b6a21a438990ac80c705c4053808500ee04c403a806300f6052c1f98011012a022482e8ed706b2414a04ac5870455021603b85b50e2604c403a905880f7035c03b407580ee05c404a807509f601ec05c407580ee05c40bd80750b62124409e83ed0126111c0108fcd041a131c0a0407581ee01dc0318075010a00440868dcd1de200ec052410d80ee018c03a80850022126c08681139df603bc6eb410d80ee16d43898dd31dee03be00286d8810b16d428c88f70e3225d41f98405084602141d086b106c204341d988af05aa0b9c09782f480eb01dc03a80ee81fb05c47d740f780ee03be0b8809480eb018c07780f7002201d40c18063002205ec025804105b608cc18487b480eb060c24d822905b604b40738f0b09e601d207bc0b901df16d41cb807700f6052c07e82b907e60fbc1b080c7055a17a203dc13500ed018e03b807b00c61d640b8805101af04c42da90cb0e260e5c08c90c080c705ec03b817100a2024c03181311c9e05ec03b817100a2024c031807b02620e5c06b80ef0e32028420281ef0876414a077c07702e201440bd809300c601dc0b880510262410a06bc17b00ee05c402880930b6a0e5c389812900ee05c402885b50e2604c482240938c6203bc049406382e201440a480d702ce01dc089814901ae05940b8805100f61c6420281470936355c01d806281af052403d807702e201442da839702f600fc0f780f711ee0fbc38c83f3080a05740b48421003a05bc35884ef0766182c39a826d01ad05a603b817102fe014207bc0f7029301dc0b880510b6a1c4c03d8397219604a647b83ef01fa10bc38c411380ee05c4028807b072e05ec09480a1022504860cb82948143034409885b50a32022438c801d0ace15bc086810705ce09bc0508a1c822704a407bc17101720142049c491038d01ee03b817100a204c4049807b09f6410a049c07702e2014403d80f7012613ec0b3409389f6024c7a840f782e201442da87132196046c8df40b981ee430203dc07b00ee044c0b88051026216d40bd80d9031a1c4c418812102d216d441881210172015c6d340b98b6a052418380b8831b394482a80571b5905fe098812c80f705ec03b817100a2044c06c807b02fe05940c68147828e3a120c6c17100a2126c74a416582e201442da816509363a320bfc17100a201ec0bf81839ec6126c7aa417f82e20144089807b02fe25e402b8de682ff439c24d89791ea503f631b85850a1e1bd4415407b80ee05c402885b50e263a4403b811302e201442da871321c63d7c16d817b03121e5c03d80fc82d3392c729815b1ca9052602b8db08243413482b81210161051e0438e828227051c089803300ee05c402881310b6a3d440a4809302cf39cc24d8e78829340fc6d281272091051e03b811302e2014409ac5b502571c4c865412980ee05c402885b5057104561ad826501c5044e0bd807702e2014409480890a1e161408985b5072e04ac0bc8aa705461d8c15881150d9e15b41ec412b82f601dc0b8805102520ecc08980d10b6a0ae404485870ca6143c2c28131048a0994414812b06be1bf40f389eb02ea0b5419d8197026a1f943f4911f22b2060c11881ef1c9d04d61ce839b092a10142b9412da1b643d424d90588253044c06885b5057202242c386530a1e04c41038129025904c631f80fe825b1ae4287858502561bf44f5882b09a2169c2f984210c2d04ae175807d0da206cc0ba82210b4e17d2094c35b04ca26c40db80e311121b3c2d386f90be5044e31880ef827a044c080407780ee03bc4ac812907ea4342094c07701de256424180c7088e434424181d7115617a40948147044e037a077d0d100ee120c095895d13a2157c32081d7115603bc2f4812d09d604c405a40ef83ae03ba096c077115600bc0c6412b80ee04ac868848303ae00444558135025203be1fa80ef123904a61b285e902520b2c057412ba1a201dc0968051090600bc0eb88ab02920fbc1c783db01de0ecc24a891d21660e743f48e971eca04ac4d441499156075c1998483028e0c5c05685e906da10cc1fa88b8828f120c01782ad078a0e4c1c785a509ca45d2096c077066616b40a3817b0292089c0964149805e007209ac33309060c5c240874a826305bc3e8412d80a2410c86684d9219d046684c904301ef126c867407780ee05c47e940e9802a036a03bc11900ee434407b80352166438482f8f0d21d213ec13e84a11bd2262c0744119a1a201dc01a90b300223a5c87484fb00ae37a203bc07721a203dc82f8f0d09f61b640028de880ef434400880890b6a43dc74b80bd0b72108401f81ef1bd20a540028076811302241038745078e0d8207bc17b21a203dc068812d00220462096c17b21a203dc12c8aa70b6a05e405e82b1047609b474b8de907961f2a093c005016103fe12c80fe80cb001403240fd8b6a03f455341198b6a09648c184fb04dd03fe40c824081fb080c15a40d98bf6040406c821d0dad03de2da825902f22a9c15a821d05860b3c1ae836503ce) (q (ReplayFast.packedGroup 6 0x3d44004837d121e0534488407fa0e2002403f8015012603240b0407fa0e203a400a80090e3608e443490c5004e081473b405f805616bc03f808f002a21a40c7908710c60284000803f1c02380c02f885481430024052407f80fe16f406880770142116c053800100823d4408e9183048a09a411787b5018211b477c80a921a9029e22d80d100121cb43d28799048a2a348c18197023a231c7a880971df502862d7886880ff16bc015807f002a21a404780a110c60024052803f007634fa052c72d0f323c3c4dc8dfe8143028401f803b1a9102860bd88d7211e09fc0c38799220e1cb416e83291b7501fe01580a1001201fc00a845b01b61cb43d28799048a25c454640a19dba03bc6db409580320112049d0c71cf200241574085838605d203fc5af025501d631b807e80c741d4043907280b30024306404f8f82012e31b85c11141011602580450c6216cc2fd810104d208740279099215a04243c080f503ce0d94099404f808a04040cb82690bf616cc318804b005601d402c808500c6013c86090df118e1e5c88f8781104603d47aa82b10215013e1da8631017e12e486787811e1603d40088de71d2a00340274063a1b2018c87340858c6201fc042405980b23a44004804e810b0424871407f876a1704379807f04da0bf434f84950d5226843df407f830a05ac3c884950dd2078a03ac5b3210e0424845907b00c716cc0314045809600ac02280752162419c8528679215d01d6025804500ea01fc86f90dd010e436203fc86300fe09fc24f8085076a067c06a87b1131902164318f0321ca00443a880b31d1101fe78590f921ce00442368e9500fb00fc4a94075808a012c015908b20f6420c0ad9088808b012c0228075213209d48564075808a012c015805904ea41c486090c5219a01d423687d7028901d62e09109220e1c1408140598056421c43180111e0d01160258045214200ac8529067215e39a402ac46d03de1142022c04b045205ec02a85a3008a016437980750c1e037430b80650c5a12941a8822480eb1afc04e84d10672047408f821903f50196379863701ba185c17c842b0ace104a02cc02b00b2432a022c0550096058c0158075008a015c013800d007601940018e7f1d2602dc74440658de6168c31b8037127a1af43cc87b500ca12b202bc0270cce015c72e4045808a421c86d8de31ebe00343d587dd122a1cf4871407b801a092a03ac16301b641c48608027001a000c3ee83a30e7a4312032c19700ca061c136820f135a05cc1b6836503cd01960cb81ed02fa183c06e822f0ebe1dea02ac02b00aa1c4c02cc045210e3a447af803d01f5015631b804b00aa432c2e086f300ea0b5402c87b1095a065c0bb817504be070c19b89ac80b308c4119824504da05dc0a989ac80ab05ec865807505aa01540cb82b1095a05e43d8877880ab05dc0ba831506460884307404b80aa012c08082690bf616bc02c86310ffe177c33a86710916106430d406384fe0aec24f805f08ce21043434055809600ac02a80651192018a02ac101036609a431880d10b5e16ec2ca86b500aa122c17b816d0de601f434f829f0316056419740658096016646490ca80ab18c42dd85950d6a122c0b6807d0dee0e2434f84bf04c1012e06885af005601942dc804b00aa283c21280e70b52141436388b30c2e188c31081f9080601f40e1877e8097012c015906700b239a400480c880b3012c03285b90b5e46fc8584055a132012e03285b901a216bc015817b00aa01648608a0f084a039c8df85a9002222cc29c86c70095016602a80650b7216bc02c91bf0056437c73f89b912f21e647aa87e70e3210140764059a182015603d80650b7216bc015805500b2218c50780e7237e004403683e309e63c4c16889ee80b3019403d85af04520164867805f0fd2130a02cc5b901a216bc3798075022a016430786170c4610140828033233e0bf424a800909a9015603d806500fe16e42d791bf00da43e474a846d007e0edc00485f107c6015203fc07b00ca16bc114807f219e0aec02f87e9107e0dfc0648e7680ff16e406885af0de601d408a80590c1e037430b8623085604142b3919f05f901ee032802b20f616e42d7802b00ee46fc036908a80ef00ac838404b8096188430b8521080607e40e140758de618dc432812302f1016606885af0672038c0e8805902e90196032807500ee218c3f54077805641a203ac07521b616bc865806d21e901d62d782b880cb16bc86582b900c901b602f885080cb00ac031c0451d2243d44bc8f5e808b146447b871912ea10bc2b78585124100ae03b81710056115c07c402b80ee05c401580510042018c298402b808a00ac03b813100ca023c82c406580ee04c4031802b2079011603b8131208600ae03d801500f601d42da802b09f6023c87a827f1316378c0328e90805701fc13f807700f600ac02285b5043e01b41a9407f80ea433a036c52121961d7c3be4045808a09fc03d80e9005616d4036817b00ee024c31281a10f321cb40028dd51b9a033403f406d9cea01946e7404580ea044c00c807a805701ec03a817b00ee024c022802b010901161e085bd01a2288424486530fe206cc00c874b103601142248361091e16d43c185f30d2610d41d586f900da270c18583390d9d021603d817b00ee024c03a80451036030c30e80190b6a) (ReplayFast.packedGroup 6 0xe2008c00f0022171424f8047076a1d843db87df08ce4494374804900020552024c607033a09142ed86a90fd9011e00785b9008e00040b880211f59011e00081711f9500d6007800100423e6a007c5c51fd600f40208045008e00442e085c5203616e42e29011093e17142d385a3006a1d8427987e901ce38ec01f896b00d6003c6ce807f00a1011e2e2901c808b171480140418b8617147fb4035893e457c3b04011806a004401ec5c52019004601a8011007a17147f5403d807a171480c403d8b721714808800902ae17042e2873d0fba4024048896b1c8100462e285b9006a170c2e085a31fce3fd47fe8ffb08da3ffc01e8f7310da3f843a08ec91fce004403e8e34807b3fec2368ffd069e3fd201ac0010b8a05c40aa403389f64232006c5b5001900be85090af0a5a39a2014c0352165005600a908a803f010401f8e14803b299c1b78392803300f47b2400d8666003200ac713210d003631e80e10991000600c800d057a09644ce833702be16bc000817b002a011400f401580020064006815f057a09644ce833702f616bc196801500660bc200ac367061e1c9a006c047002a0064000802b003a00a42d185af211a43dc8688425141e039c284800d1bd20a940f5810f00b500360068056805300a40178048805305ec00c801d005200540008f0d04fa148487b90d1084a283c0738583151e017428480b508f222bc05585e1015e053c06f85a70d3617e402d402f803a00bc00a40578db23c3202ac1250a6500be00c800121ee43447868de9084a039439b85331ec900a612e82cc803b004400ac001003a0054868401d80023a5a00ac055005216bc2d28019005e0004015817b002a00742ac90f70b060f5405a83f70f650056017908d1eca37a403d8799002a062485540159bd2005487440558052006400080338bca4342014c029000200ac81c8029003200bc000802b02f600cc1669091151e425c8369095010e4212019c02900320004015817b20ee124c0198f45064e3992014c04702f6006402a82cd0052000402b80591d363a3c74f8a8f0cf23a8202cc1ef007e25e402c90f1151e43b202bcf5d1eda3dac54786791edd015601480190002124c7b290fd12f23a5a014c01902f600a4019c02f0a2a0074176803307c20f541d3847f0a8e034c0834033805e0a7200cc0190091007e01982f08033015401480010146006400f80290002017c02b90b9217a10942054057803200a402f8011003e0964000806700c6004412c800114e20f0c02b81971e2229bc88140678022440478a80570012254487740639e1a1dbc874405f82f6007400090b30032273c00f800121f6126487e4057802216bc068817923060c6c50784250b72017412740198032015600090e080330064024c0010056423200cc019008f000482f401990c6000478680470b6600a4000817b00320124859806d21f9012613481010bf616cc31781cd0f02071c2a98142808f0004015908d0052000482f800110c63c3400890fb1d2e0024296404586ce0d9413281df0e4d00ce12c85a5047e047410480cb058a460a014d0d1000300040fe80010c7a00ac014815f04b241c40179099133a09b40b1884d001201cc40e40298066410c03b802902c6432c42683a3034219e403a90ce805300a4019c049000100a60bd80010c7a432c40887130592011402a9041208e4124019804711b622ec7698467092a004401480bb1b4900ce01988110e2641048239049008e3b4c02b80111c91015e82081ef00b101568658045005640b2022c05500022044389817b0c7a0b2446d88bb008a125423383b700121b0a02ac0010c7a204438980551ea2015c004813e80af1c4c867405582f60b24022c02b00c641ba00ac00d00cd00060bd800111d621b431f8259047e1d0c17285af008a005486d805f00aa015c86c405f884a09d4049405784da39fc3e5805f0f310156015907a808b00548604001802a0004827401580aa011402b863f04b221b411f826d002a16bc00f8095011e3a4487190f3007e11b44a94095803e058c42680952199015e02a800120b2023c8214055808a015402b863f04b208fc136886d003e058c48090af012b11b419f405780aa21b42d782590e86011400f80571eb23d841da824d133e3ab424f89cf1ec5015e436813902c60e8c426846d076a1e6c0a88ef5139e433a02ac055008a000482c9043112e40f409c8f3280ab011400080570b6616bc8298e4f00aa416a02bc045000205ec02b905920a640f41da871320ba127c4cf87b720b6119c31881c680ff09a43c080f480af011400090590b7240f43ff91bf20b6126482e4045808a00ac843808f20e1011602b8001008a058c015817b00fe16942d787c704b223ac11f874305ca421c83884250127004410a836d0555015e000804502c6024c3e3802b20ce422c24f85a504b208fc13688eb05ca0b7c84385af0b4605ec02b801d051e07740b98197037e088c2e6844080af058c0158056812700ac03fc86d20650116015807f008a16bc843827520e10116022903280ff058c015817b210e17048df87c7139e0072022c259041500060228001046a4302000c0450002025403f8863011e3c1a03fc001008a00ac047908680bf06841dd80f28003011404a805f005601fc0159071002a024c00086d9007e37da049cef5012e)))) (q (q (ReplayFast.packedGroup 5 0xcc6f4400d804e006c00980250b8a00441e88019001a16d487d8111151e190400790fd20be43a401b819a8033004c008801d211a006474b401d83fa009a00dc02721ee07f401390f70042405c00890db019e006c84384fb0b6a378c5098005007602c487a401b804e43dc008800900c2166c7af4011804e00a40108011215a006c80b4011804e023c02990a1005200847fb85c50026009439f90af1cd200bc83384fb0b6a370c5098099011a003c85890a500221aac00e91850c9a22dc2518198805f009c0478053005200847fb85c50026009439f8009005d0066013800900aa00642c840278062009c0098e76806300d4801402784d601a4012802d0062009c82190cb0b8a43441cb803f1ba200f4867804103ee005c37d86171dea1014253808b09aa06443f18023039e2502020d0cf2086432c02090c5109a005c0d7876a808301048668037002e3bd201ec5c5004a18dc3a6803d008201940fa8045002e010a022c0250356013a021c6370e9a00f402086f30b8a010c1b28291013a0bf434f82eb037a138c34985650a2e0562021c6f30c6e012c0e1817305ae2192020c5b30f0a06a4042403d8c6e0d7c0fb82d9038a03743144037877204ea013d0cb0b8a434431f823d04a2005c12a91c70f3a009c0e18078806300dc0028069004a432c8688031008241c2018c26b006e001400183b700623d4401b80050086432c2e28069005a009486887e90cbe0e7420284951176430404d804d07460482018c08d006e001401e904313520ca439687e90fba1c0c3da804520e2006c84c83b70be2197c1718031070a0f9c1f2840919da33a426b82db0dce08cc09b82b2808b00dc0028069004a432c86880418b6a0c7c38990c1219e02c4135403da1961714034802d004a434431f801b0f3a42642da9071076e00dc00283a3109a026c04190c0806b000407e402180020082008c6f90505003e2da84fb035a0c144d8824f08420222005c00f005617142e18ff7001e011408d80350b8a00442e085a320363674005803b016100d601a85c51ef100d6020800f0022170c2e085b90b8a169c2d180352012400463a849f0f7a1f7c3f286f1223e450c04f899108b2119c1c98395088e0ab407f8fe301b202b480382450956193c2a586850462069c0d282ff04f609ca01ac00f006a171401cc4fb1b3900d60078011008217142e085a3203600ec0934011807a00ac007c00f02e200440078001006a3e3a008c00f02e21704008800f00023f042dc8fb900a2170c7cf800903021f5c4db83e3141e3eaa008c011001e170401c80011f6a00040108fdc807305c40074011801e170c00881710002) (ReplayFast.packedGroup 3 0x5400880fb20f5007600c802700260094008803f0076007c6a9806109f6397200ac0270036004c01285c500321cfc006802d00220e5c00e8009000a008425081f30e56008c8448db91cba03d400a85af0cce0ddc1dc868d0f3613cc23384a5115e1314845864d0ec900563ce801520660a041438363099e3cf2011c0270036004c0128021000a171400c873f001a00441cb84fb0b6a354c6f28a1301324614011800f098a379c3268de10d5622da010c0050012009c6b384fb1dc10076013801104e2006400d8013004a171407d854d1dc202047854019801a004c0128e9721c200fc00b8f0d0022009c13880fb000a)) (q (ReplayFast.packedGroup 2 0x14006801b0022009c80e8d9d0eb223bc48e80bd003e10144bd9010800f00340138001001d00160068027000e00240028001001e3faa000c0270002045a007c0391ef1003600b801d004e006c00980250b8a006439f800d0022005477f90dd004216d4509879d001e437c827803721b100860068027003a) (q (ReplayFast.packedGroup 1 0x407400d802708ae002c062900d00220014003803b000609c42a685751d9e406c24a8637237e1bcc17b82fd130e174c07585b500e201ba003c00702e2) (ReplayFast.packedGroup 0 0xc0b8800080070034008901d004e000c7f5806102723ca2001c00d0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32681 : (runProg 6 (evenMask 217) (s32681,get4 s32681 0) p32681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s32681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R Z7606 u37 37),(R u1 Z4 1)⟩,⟨(R Z1198 u85 85),Z5196,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z1974 u118 118),Z6164,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2821,Z7065,Z2821,Z2821⟩⟩,⟨⟨(R u67 Z332 67),Z4763,Z7752,(R u67 Z332 67)⟩,⟨Z1376,Z5340,Z1376,Z1376⟩,⟨Z2170,(R (R Z6430 u54 54) u118 118),Z2170,Z2170⟩,⟨Z3009,(R Z7154 u55 55),Z3009,Z3009⟩⟩,⟨⟨Z648,Z4946,(R (R Z7850 u55 55) u61 61),Z648⟩,⟨(R u32 Z1530 32),Z5546,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2327,(R Z6638 u55 55),Z2327,Z2327⟩,⟨Z3255,Z7381,Z3255,Z3255⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5057,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1734 u33 33),Z5851,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2467 48),Z6946,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3462,(R Z7514 u37 37),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3800,(R Z7628 u55 55),(R u4 Z153 4)⟩,⟨(R u96 Z1242 96),Z5230,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2017,Z6282,Z2017,Z2017⟩,⟨Z2872,(R Z7087 u37 37),Z2872,Z2872⟩⟩,⟨⟨(R u74 Z497 74),Z4820,(R (R Z7777 u54 54) u118 118),(R u74 Z497 74)⟩,⟨Z1406,Z5362,Z1406,Z1406⟩,⟨Z2204,(R (R Z6516 u54 54) u118 118),Z2204,Z2204⟩,⟨Z3048,(R Z7172 u61 61),Z3048,Z3048⟩⟩,⟨⟨(R u74 Z704 74),Z4972,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1572,Z5649,Z1572,Z1572⟩,⟨Z2348,(R (R Z6678 u54 54) u118 118),Z2348,Z2348⟩,⟨Z3320,Z7409,Z3320,Z3320⟩⟩,⟨⟨(R u4 Z999 4),Z5074,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1796,Z6043,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6982,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3524,(R (R Z7534 u54 54) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3857,(R Z7706 u37 37),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5263,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z6322,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2939 113),Z7105,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4905,(R (R (R Z7798 u37 37) u54 54) u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z5394,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2237,Z6562,Z2237,Z2237⟩,⟨Z3135,(R Z7316 u55 55),Z3135,Z3135⟩⟩,⟨⟨Z748,Z4997,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5695,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6886,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3352,Z7450,Z3352,Z3352⟩⟩,⟨⟨(R Z1041 u68 68),Z5109,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1847,(R (R Z6081 u54 54) u118 118),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7003,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3589,Z7550,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3881,(R Z7728 u55 55),(R (R Z295 u66 66) u69 69)⟩,⟨Z1348,Z5298,Z1348,Z1348⟩,⟨(R (R Z2133 u73 73) u97 97),Z6374,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2986,Z7134,Z2986,Z2986⟩⟩,⟨⟨Z618,Z4930,(R (R (R Z7826 u54 54) u61 61) u118 118),Z618⟩,⟨Z1502,Z5470,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R Z6598 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3190,(R (R Z7357 u54 54) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5020,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5745,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z6923,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,(R (R Z7480 u54 54) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R Z1142 u85 85),Z5146,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6128,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2664,(R (R Z7022 u54 54) u118 118),Z2664,Z2664⟩,⟨Z3644,Z7579,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7610 u37 37),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1210 32),Z5201,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1995,Z6238,Z1995,Z1995⟩,⟨Z2831,Z7069,Z2831,Z2831⟩⟩,⟨⟨(R Z350 u69 69),Z4774,(R (R Z7760 u54 54) u118 118),(R Z350 u69 69)⟩,⟨Z1383,Z5346,Z1383,Z1383⟩,⟨(R u74 Z2177 74),Z6438,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7158 u54 54) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4950,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1534 32),Z5575,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,(R Z6650 u61 61),Z2332,Z2332⟩,⟨Z3264,(R (R Z7389 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z967,Z5061,Z967,Z967⟩,⟨Z1749,Z5865,Z1749,Z1749⟩,⟨(R u112 Z2474 112),(R Z6951 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3491,Z7519,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R Z7632 u61 61),(R u4 Z158 4)⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z2021,(R Z6290 u61 61),Z2021,Z2021⟩,⟨(R Z2890 u118 118),(R Z7091 u55 55),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4854,Z7784,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1410,Z5367,Z1410,Z1410⟩,⟨Z2217,Z6528,Z2217,Z2217⟩,⟨Z3052,Z7300,Z3052,Z3052⟩⟩,⟨⟨Z721,Z4977,Z721,Z721⟩,⟨(R u32 Z1576 32),Z5660,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3324,(R (R Z7418 u54 54) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z1016,Z5078,Z1016,Z1016⟩,⟨(R u67 Z1800 67),Z6048,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6986,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3533,(R Z7538 u61 61),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z258,Z3861,(R Z7710 u37 37),Z258⟩,⟨Z1316,Z5267,Z1316,Z1316⟩,⟨(R u112 Z2070 112),(R Z6334 u55 55),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R Z7120 u37 37),Z2959,Z2959⟩⟩,⟨⟨Z545,Z4913,(R (R Z7807 u37 37) u61 61),Z545⟩,⟨(R u96 Z1450 96),Z5405,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2241,Z6576,Z2241,Z2241⟩,⟨Z3147,Z7323,Z3147,Z3147⟩⟩,⟨⟨Z772,Z5001,Z772,Z772⟩,⟨(R u96 Z1608 96),Z5706,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6891,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3375,(R (R Z7456 u54 54) u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1050 21),Z5127,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1858,Z6090,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7007,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z7555,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z300,Z3885,(R Z7737 u55 55),Z300⟩,⟨(R u74 Z1353 74),Z5303,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2138,(R Z6386 u55 55),Z2138,Z2138⟩,⟨Z2990,(R (R Z7140 u54 54) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z626,Z4934,(R (R (R Z7836 u54 54) u61 61) u118 118),Z626⟩,⟨Z1511,Z5511,Z1511,Z1511⟩,⟨(R u112 Z2280 112),(R (R (R Z6609 u37 37) u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3210 u118 118),(R Z7362 u37 37),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5030,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5771,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z6928 u55 55),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R Z7484 u55 55),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5154,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z1946 u37 37),Z6132,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2670,(R (R (R Z7030 u54 54) u61 61) u118 118),Z2670,Z2670⟩,⟨Z3651,Z7590,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3760,(R (R Z7618 u54 54) u118 118),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1218 32),Z5208,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2004,Z6254,Z2004,Z2004⟩,⟨(R Z2835 u117 117),Z7075,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R u4 Z359 4),Z4779,(R (R Z7765 u55 55) u61 61),(R u4 Z359 4)⟩,⟨Z1395,Z5352,Z1395,Z1395⟩,⟨(R u74 Z2182 74),(R Z6446 u61 61),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3037,(R (R (R Z7163 u54 54) u55 55) u118 118),Z3037,Z3037⟩⟩,⟨⟨Z680,Z4958,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5585,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z6660 u55 55),Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7394 u55 55) u61 61),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u67 Z972 67),Z5065,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5872,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),(R Z6955 u55 55),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3498,Z7524,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3832,Z7691,(R u4 (R Z163 u3 3) 4)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5254,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z6305,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),Z7096,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4870,(R (R Z7789 u54 54) u118 118),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1414 32),Z5375,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,Z6536,Z2225,Z2225⟩,⟨Z3077,Z7304,Z3077,Z3077⟩⟩,⟨⟨Z737,Z4983,Z737,Z737⟩,⟨(R u32 Z1580 32),Z5668,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),(R Z6696 u55 55),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3328,Z7437,Z3328,Z3328⟩⟩,⟨⟨Z1024,Z5085,Z1024,Z1024⟩,⟨(R Z1812 u97 97),Z6059,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2556 113),Z6990,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3555,(R (R Z7542 u37 37) u55 55),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z267,Z3868,(R Z7714 u55 55),Z267⟩,⟨Z1335,Z5271,Z1335,Z1335⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6346 u61 61),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7124 u55 55),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u67 Z555 67),Z4922,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),(R u67 Z555 67)⟩,⟨(R u96 Z1457 96),Z5425,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R Z6584 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3156 u117 117),Z7343,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z777,Z5007,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5712,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),Z6895,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,(R (R (R Z7463 u37 37) u54 54) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5137,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨(R Z1868 u68 68),(R Z6098 u61 61),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2645,(R (R (R Z7011 u37 37) u54 54) u118 118),Z2645,Z2645⟩,⟨Z3619,(R (R Z7559 u54 54) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z309,Z4741,(R (R (R Z7743 u37 37) u54 54) u118 118),Z309⟩,⟨Z1363,Z5309,Z1363,Z1363⟩,⟨(R Z2159 u10 10),Z6410,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2994,(R Z7144 u61 61),Z2994,Z2994⟩⟩,⟨⟨Z633,Z4938,(R Z7842 u61 61),Z633⟩,⟨(R Z1516 u85 85),Z5529,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2287 112),(R (R Z6614 u37 37) u55 55),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3236 u55 55),(R Z7370 u37 37),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z927,Z5035,Z927,Z927⟩,⟨(R u96 Z1654 96),Z5785,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z6935,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3445,Z7491,Z3445,Z3445⟩⟩,⟨⟨(R u21 Z1162 21),Z5167,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1954,Z6146,Z1954,Z1954⟩,⟨Z2674,Z7055,Z2674,Z2674⟩,⟨Z3677,(R Z7596 u61 61),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3764,(R (R Z7624 u54 54) u118 118),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1235 96),Z5223,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6272,Z2010,Z2010⟩,⟨Z2840,Z7079,Z2840,Z2840⟩⟩,⟨⟨(R Z400 u68 68),Z4801,(R (R (R Z7771 u37 37) u54 54) u118 118),(R Z400 u68 68)⟩,⟨Z1401,Z5357,Z1401,Z1401⟩,⟨Z2193,(R Z6502 u37 37),Z2193,Z2193⟩,⟨Z3044,(R Z7167 u55 55),Z3044,Z3044⟩⟩,⟨⟨Z695,Z4968,Z695,Z695⟩,⟨(R u96 Z1558 96),Z5610,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2341,(R Z6670 u61 61),Z2341,Z2341⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7402,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z990,Z5069,Z990,Z990⟩,⟨(R (R Z1787 u3 3) u33 33),Z6032,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),Z6960,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,Z7529,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3852,(R Z7696 u61 61),(R u1 Z199 1)⟩,⟨Z1287,Z5259,Z1287,Z1287⟩,⟨(R u48 Z2047 48),Z6310,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z7100,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,Z4900,(R (R Z7793 u55 55) u61 61),Z522⟩,⟨(R u32 Z1426 32),Z5380,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨Z3100,Z7311,Z3100,Z3100⟩⟩,⟨⟨Z742,Z4993,Z742,Z742⟩,⟨(R u96 Z1600 96),Z5681,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),(R Z6705 u61 61),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,Z7446,Z3337,Z3337⟩⟩,⟨⟨Z1037,Z5097,Z1037,Z1037⟩,⟨(R u4 Z1828 4),Z6066,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2602 113),(R (R Z6996 u54 54) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,Z7546,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z287,Z3877,(R (R (R Z7723 u54 54) u55 55) u118 118),Z287⟩,⟨(R u74 Z1341 74),Z5280,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6363,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z7130,Z2982,Z2982⟩⟩,⟨⟨Z565,Z4926,(R (R Z7818 u54 54) u118 118),Z565⟩,⟨(R u21 Z1480 21),Z5459,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2259 48),Z6593,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7351,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5015,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5727,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R Z6900 u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3397,(R (R Z7474 u54 54) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u21 Z1101 21),Z5142,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6116,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7017 u54 54) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3637,(R (R Z7563 u55 55) u61 61),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z320,Z4751,Z7748,Z320⟩,⟨Z1372,Z5328,Z1372,Z1372⟩,⟨(R u74 Z2166 74),(R Z6420 u37 37),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2998,(R Z7150 u37 37),Z2998,Z2998⟩⟩,⟨⟨(R Z640 u9 9),Z4942,(R (R Z7846 u54 54) u118 118),(R Z640 u9 9)⟩,⟨(R u32 Z1520 32),Z5542,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2316 u37 37) u61 61),Z6630,(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,⟨Z3251,(R Z7374 u37 37),Z3251,Z3251⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5044,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5815,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2461 48),(R (R Z6941 u54 54) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,(R (R Z7496 u54 54) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z1194,Z5186,Z1194,Z1194⟩,⟨Z1963,(R Z6156 u55 55),Z1963,Z1963⟩,⟨Z2678,Z7061,Z2678,Z2678⟩,⟨Z3699,(R Z7601 u55 55),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3708,(R (R (R Z7607 u37 37) u54 54) u118 118),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1199,Z5197,Z1199,Z1199⟩,⟨(R Z1976 u118 118),(R Z6166 u61 61),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2822,Z7066,Z2822,Z2822⟩⟩,⟨⟨(R u67 Z333 67),Z4769,(R (R Z7754 u54 54) u118 118),(R u67 Z333 67)⟩,⟨Z1377,Z5342,Z1377,Z1377⟩,⟨(R u74 Z2171 74),(R (R Z6432 u54 54) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3018,Z7155,Z3018,Z3018⟩⟩,⟨⟨Z654,Z4947,(R (R Z7851 u55 55) u61 61),Z654⟩,⟨(R u32 Z1531 32),Z5547,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2328,(R Z6640 u55 55),Z2328,Z2328⟩,⟨Z3260,(R (R Z7383 u54 54) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5058,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5857,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6948,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3465,Z7515,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R (R Z7629 u55 55) u61 61),(R u4 Z154 4)⟩,⟨(R u96 Z1245 96),Z5236,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z6284,Z2018,Z2018⟩,⟨Z2873,Z7088,Z2873,Z2873⟩⟩,⟨⟨(R u74 Z498 74),Z4839,(R Z7778 u55 55),(R u74 Z498 74)⟩,⟨Z1407,Z5363,Z1407,Z1407⟩,⟨Z2205,(R Z6518 u55 55),Z2205,Z2205⟩,⟨Z3049,Z7293,Z3049,Z3049⟩⟩,⟨⟨Z706,Z4973,Z706,Z706⟩,⟨(R u32 Z1573 32),Z5653,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R (R Z6680 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3321,(R Z7410 u61 61),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z1005 4),Z5075,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1797,Z6044,Z1797,Z1797⟩,⟨(R u113 Z2506 113),Z6983,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R Z7535 u55 55),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z247,Z3858,(R (R (R Z7707 u37 37) u54 54) u118 118),Z247⟩,⟨(R (R Z1306 u73 73) u81 81),Z5264,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6324,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2942,(R Z7106 u61 61),Z2942,Z2942⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4907,(R (R Z7802 u37 37) u61 61),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1444 96),Z5397,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,⟨Z3138,Z7318,Z3138,Z3138⟩⟩,⟨⟨Z749,Z4998,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5697,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6887,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3357,Z7451,Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1044 21),Z5110,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1850,(R (R Z6082 u54 54) u118 118),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R (R Z7004 u54 54) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R Z7551 u61 61),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3882,(R (R Z7729 u55 55) u61 61),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1349 74),Z5299,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6378,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2987,Z7135,Z2987,Z2987⟩⟩,⟨⟨Z620,Z4931,(R (R (R Z7833 u54 54) u55 55) u118 118),Z620⟩,⟨Z1504,Z5480,Z1504,Z1504⟩,⟨(R u112 Z2274 112),(R Z6600 u61 61),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R Z7358 u55 55),Z3191,Z3191⟩⟩,⟨⟨Z883,Z5021,Z883,Z883⟩,⟨(R u96 Z1647 96),Z5746,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R Z6924 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,(R (R Z7481 u54 54) u118 118),Z3428,Z3428⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5147,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1924,Z6129,Z1924,Z1924⟩,⟨Z2666,(R (R (R Z7027 u54 54) u55 55) u118 118),Z2666,Z2666⟩,⟨Z3645,(R Z7580 u37 37),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3756,(R (R Z7611 u37 37) u61 61),(R u1 Z41 1)⟩,⟨(R u32 Z1212 32),Z5202,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1999 u37 37),Z6242,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2832,Z7071,Z2832,Z2832⟩⟩,⟨⟨Z353,Z4775,(R (R Z7761 u54 54) u118 118),Z353⟩,⟨Z1385,Z5347,Z1385,Z1385⟩,⟨(R u74 Z2178 74),Z6440,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3031,(R Z7159 u55 55),Z3031,Z3031⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4951,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5576,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,(R Z6652 u61 61),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7390 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u67 Z968 67),Z5062,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1750,Z5869,Z1750,Z1750⟩,⟨(R u112 Z2475 112),Z6952,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,Z7520,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3829,Z7688,(R u4 Z159 4)⟩,⟨Z1255,Z5248,Z1255,Z1255⟩,⟨Z2025,Z6294,Z2025,Z2025⟩,⟨Z2891,Z7092,Z2891,Z2891⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4859,(R Z7786 u61 61),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1411,Z5368,Z1411,Z1411⟩,⟨Z2218,(R Z6530 u61 61),Z2218,Z2218⟩,⟨Z3054,Z7301,Z3054,Z3054⟩⟩,⟨⟨Z724,Z4978,Z724,Z724⟩,⟨(R u32 Z1577 32),Z5665,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3325,(R Z7422 u61 61),Z3325,Z3325⟩⟩,⟨⟨Z1017,Z5080,Z1017,Z1017⟩,⟨(R u67 Z1801 67),Z6050,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2550 113),(R (R Z6987 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,(R Z7539 u37 37),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z261,Z3863,(R (R Z7711 u37 37) u61 61),Z261⟩,⟨(R Z1328 u10 10),Z5268,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2071 112),Z6340,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,Z7121,Z2962,Z2962⟩⟩,⟨⟨(R u67 Z546 67),Z4915,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),(R u67 Z546 67)⟩,⟨(R u96 Z1451 96),Z5414,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2242,Z6578,Z2242,Z2242⟩,⟨(R Z3152 u117 117),(R Z7324 u37 37),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z773,Z5002,Z773,Z773⟩,⟨Z1624,Z5707,Z1624,Z1624⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,⟨Z3384,(R Z7457 u55 55),Z3384,Z3384⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5128,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z1865,Z6092,Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R Z7008 u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,(R Z7556 u61 61),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z303,Z3886,Z7738,Z303⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨Z2141,(R Z6387 u55 55),Z2141,Z2141⟩,⟨Z2991,(R Z7141 u55 55),Z2991,Z2991⟩⟩,⟨⟨Z627,Z4935,(R Z7838 u55 55),Z627⟩,⟨(R Z1513 u85 85),Z5521,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2281 112),(R (R (R Z6610 u37 37) u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,Z7363,Z3211,Z3211⟩⟩,⟨⟨Z920,Z5031,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5775,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6929,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3436,(R (R Z7485 u55 55) u61 61),Z3436,Z3436⟩⟩,⟨⟨(R Z1147 u118 118),Z5156,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6134,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2671,(R Z7032 u55 55),Z2671,Z2671⟩,⟨Z3671,(R (R Z7592 u54 54) u118 118),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3761,Z7620,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1221 32),Z5212,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z6258,Z2006,Z2006⟩,⟨(R Z2836 u117 117),Z7076,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R u4 Z360 4),Z4785,Z7766,(R u4 Z360 4)⟩,⟨Z1397,Z5353,Z1397,Z1397⟩,⟨Z2183,(R Z6448 u61 61),Z2183,Z2183⟩,⟨Z3041,(R (R Z7164 u54 54) u118 118),Z3041,Z3041⟩⟩,⟨⟨(R Z692 u10 10),Z4960,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1549 96),Z5588,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,Z6664,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7395,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u67 Z979 67),Z5066,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1762 u66 66) u97 97),(R (R Z5934 u54 54) u118 118),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),Z6956,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3500,Z7525,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3842,(R (R Z7692 u54 54) u118 118),(R u4 (R Z164 u3 3) 4)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5255,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6306,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z7097,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z4875,(R (R (R Z7790 u54 54) u61 61) u118 118),Z512⟩,⟨(R u32 Z1419 32),Z5376,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R Z6538 u37 37),Z2226,Z2226⟩,⟨Z3078,Z7305,Z3078,Z3078⟩⟩,⟨⟨Z738,Z4985,Z738,Z738⟩,⟨(R u32 Z1581 32),Z5669,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),(R (R Z6700 u55 55) u61 61),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3331,(R (R Z7439 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z1028,Z5087,Z1028,Z1028⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6991 u61 61),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3559,(R Z7543 u37 37),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z268,Z3873,(R (R Z7718 u54 54) u118 118),Z268⟩,⟨(R u74 Z1336 74),Z5272,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6348 u61 61),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2976,Z7125,Z2976,Z2976⟩⟩,⟨⟨(R u67 Z556 67),Z4923,(R (R Z7813 u37 37) u55 55),(R u67 Z556 67)⟩,⟨(R u96 Z1458 96),Z5433,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R Z6586 u55 55),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3157 u117 117),(R Z7345 u37 37),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5012,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z5714,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R (R Z6896 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,Z7468,Z3393,Z3393⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5138,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R Z1869 u68 68),Z6108,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2646,(R (R Z7012 u37 37) u55 55),Z2646,Z2646⟩,⟨Z3620,(R (R (R Z7560 u54 54) u61 61) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z310,Z4745,(R Z7745 u37 37),Z310⟩,⟨Z1368,Z5317,Z1368,Z1368⟩,⟨(R Z2162 u10 10),Z6414,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2995,(R Z7145 u37 37),Z2995,Z2995⟩⟩,⟨⟨Z634,Z4939,(R (R (R Z7843 u54 54) u55 55) u118 118),Z634⟩,⟨(R Z1517 u85 85),Z5536,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2295,(R (R Z6616 u37 37) u55 55),Z2295,Z2295⟩,⟨Z3248,(R Z7371 u37 37),Z3248,Z3248⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5036,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5787,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2453,Z6936,Z2453,Z2453⟩,⟨Z3446,Z7492,Z3446,Z3446⟩⟩,⟨⟨(R Z1173 u55 55),Z5183,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1955,(R (R Z6150 u54 54) u118 118),Z1955,Z1955⟩,⟨Z2675,Z7058,Z2675,Z2675⟩,⟨Z3680,(R Z7597 u37 37),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3793,(R (R Z7625 u54 54) u118 118),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u96 Z1236 96),Z5224,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2014,(R (R Z6274 u54 54) u118 118),Z2014,Z2014⟩,⟨(R (R Z2864 u54 54) u55 55),Z7084,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z403,Z4803,(R (R Z7772 u37 37) u55 55),Z403⟩,⟨Z1402,Z5358,Z1402,Z1402⟩,⟨Z2198,Z6506,Z2198,Z2198⟩,⟨Z3045,(R (R Z7169 u55 55) u61 61),Z3045,Z3045⟩⟩,⟨⟨(R Z697 u10 10),Z4969,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1559 96),Z5611,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,(R Z6672 u61 61),Z2343,Z2343⟩,⟨Z3317,Z7404,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z992 4),Z5070,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6038,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6961,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3506,(R Z7530 u61 61),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3854,Z7699,(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5260,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z6312,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2934 113),(R (R Z7102 u54 54) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4902,Z7794,Z531⟩,⟨(R u32 Z1430 32),Z5381,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2231,Z6548,Z2231,Z2231⟩,⟨Z3101,(R Z7312 u37 37),Z3101,Z3101⟩⟩,⟨⟨Z743,Z4994,Z743,Z743⟩,⟨(R u96 Z1601 96),Z5686,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R Z6707 u61 61),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,Z7447,Z3339,Z3339⟩⟩,⟨⟨(R Z1038 u68 68),Z5100,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u4 Z1834 4),Z6074,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2603 113),(R Z6997 u55 55),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,(R (R Z7547 u54 54) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z288,Z3878,(R (R Z7724 u54 54) u118 118),Z288⟩,⟨Z1342,Z5284,Z1342,Z1342⟩,⟨Z2110,Z6364,Z2110,Z2110⟩,⟨Z2983,Z7131,Z2983,Z2983⟩⟩,⟨⟨(R Z588 u10 10),Z4927,(R (R (R Z7823 u54 54) u55 55) u118 118),(R Z588 u10 10)⟩,⟨(R u21 Z1483 21),Z5464,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2260 48),Z6594,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3181 u61 61),Z7353,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5016,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5733,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6917,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,(R Z7475 u55 55),Z3399,Z3399⟩⟩,⟨⟨(R Z1121 u54 54),Z5143,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6118,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7018 u55 55),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3639,Z7564,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4757,(R (R Z7749 u54 54) u118 118),(R Z321 u3 3)⟩,⟨Z1373,Z5330,Z1373,Z1373⟩,⟨Z2167,Z6422,Z2167,Z2167⟩,⟨Z2999,(R (R Z7151 u37 37) u61 61),Z2999,Z2999⟩⟩,⟨⟨(R Z643 u9 9),Z4943,(R (R (R Z7847 u54 54) u61 61) u118 118),(R Z643 u9 9)⟩,⟨(R u32 Z1521 32),Z5543,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2318 u61 61),Z6632,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3252,(R Z7375 u37 37),Z3252,Z3252⟩⟩,⟨⟨Z936,Z5046,Z936,Z936⟩,⟨Z1712,Z5816,Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z6942 u55 55),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3455,(R Z7497 u55 55),Z3455,Z3455⟩⟩,⟨⟨(R Z1195 u85 85),Z5189,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1968,Z6158,Z1968,Z1968⟩,⟨Z2679,Z7062,Z2679,Z2679⟩,⟨Z3701,Z7602,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,(R (R Z7608 u37 37) u55 55),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1200 u85 85),Z5198,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1977,(R Z6168 u61 61),Z1977,Z1977⟩,⟨Z2823,(R Z7067 u61 61),Z2823,Z2823⟩⟩,⟨⟨(R u67 Z344 67),Z4770,(R Z7758 u61 61),(R u67 Z344 67)⟩,⟨Z1379,Z5344,Z1379,Z1379⟩,⟨(R u74 Z2172 74),(R Z6434 u55 55),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7156,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4948,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5548,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,Z6646,Z2329,Z2329⟩,⟨Z3261,(R Z7384 u55 55),Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5059,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5859,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),Z6949,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,Z7516,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3826,Z7630,(R u4 Z155 4)⟩,⟨(R u96 Z1247 96),Z5237,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z6286,Z2019,Z2019⟩,⟨Z2876,Z7089,Z2876,Z2876⟩⟩,⟨⟨(R u74 Z501 74),Z4843,(R (R Z7782 u54 54) u118 118),(R u74 Z501 74)⟩,⟨Z1408,Z5365,Z1408,Z1408⟩,⟨Z2208,(R Z6520 u55 55),Z2208,Z2208⟩,⟨Z3050,Z7297,Z3050,Z3050⟩⟩,⟨⟨(R u74 Z714 74),Z4974,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1574 32),Z5658,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R (R Z6682 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3322,Z7413,Z3322,Z3322⟩⟩,⟨⟨(R u4 Z1008 4),Z5076,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u67 Z1798 67),Z6046,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2508 113),(R Z6984 u37 37),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3530,Z7536,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z249,Z3859,(R (R Z7708 u37 37) u55 55),Z249⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6326,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z7118,Z2946,Z2946⟩⟩,⟨⟨(R u67 Z543 67),Z4910,(R (R (R Z7803 u37 37) u54 54) u118 118),(R u67 Z543 67)⟩,⟨(R u96 Z1445 96),Z5403,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2239,(R Z6566 u61 61),Z2239,Z2239⟩,⟨Z3141,(R Z7319 u61 61),Z3141,Z3141⟩⟩,⟨⟨Z766,Z4999,Z766,Z766⟩,⟨(R u96 Z1606 96),Z5702,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6888,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3359,(R Z7452 u61 61),Z3359,Z3359⟩⟩,⟨⟨(R u21 Z1045 21),Z5116,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1852,(R (R Z6084 u54 54) u118 118),Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R Z7005 u55 55),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,(R (R Z7552 u54 54) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3883,Z7735,(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1350 74),Z5300,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6380,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2988,(R Z7136 u61 61),Z2988,Z2988⟩⟩,⟨⟨Z621,Z4932,(R (R Z7834 u54 54) u118 118),Z621⟩,⟨Z1505,Z5505,Z1505,Z1505⟩,⟨(R u112 Z2275 112),(R Z6602 u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,Z7360,Z3207,Z3207⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5028,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5749,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z6925,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,(R (R (R Z7482 u54 54) u61 61) u118 118),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5148,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1937,Z6130,Z1937,Z1937⟩,⟨Z2668,(R (R Z7028 u54 54) u118 118),Z2668,Z2668⟩,⟨Z3647,(R Z7584 u55 55),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3758,(R (R Z7613 u54 54) u118 118),(R u1 Z42 1)⟩,⟨(R u32 Z1215 32),Z5203,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2001 u37 37) u55 55),Z6244,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2833,Z7072,Z2833,Z2833⟩⟩,⟨⟨(R u4 Z354 4),Z4776,(R (R (R Z7762 u54 54) u61 61) u118 118),(R u4 Z354 4)⟩,⟨Z1388,Z5349,Z1388,Z1388⟩,⟨Z2179,Z6442,Z2179,Z2179⟩,⟨Z3032,Z7161,Z3032,Z3032⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4952,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5581,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,(R (R Z6656 u54 54) u118 118),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7391 u54 54) u61 61) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z969,Z5063,Z969,Z969⟩,⟨Z1755,Z5870,Z1755,Z1755⟩,⟨(R u112 Z2476 112),Z6953,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,Z7522,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3830,(R Z7689 u37 37),(R u4 Z160 4)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5252,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2027,Z6296,Z2027,Z2027⟩,⟨(R Z2892 u118 118),Z7093,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4860,(R (R (R Z7787 u54 54) u55 55) u118 118),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1412,Z5373,Z1412,Z1412⟩,⟨Z2219,(R Z6532 u61 61),Z2219,Z2219⟩,⟨Z3066,(R (R Z7302 u54 54) u118 118),Z3066,Z3066⟩⟩,⟨⟨Z735,Z4979,Z735,Z735⟩,⟨(R u32 Z1578 32),Z5666,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R Z6692 u55 55),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,Z7434,Z3326,Z3326⟩⟩,⟨⟨Z1019,Z5082,Z1019,Z1019⟩,⟨Z1808,Z6057,Z1808,Z1808⟩,⟨(R u113 Z2551 113),(R Z6988 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,(R Z7540 u37 37),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z262,Z3864,Z7712,Z262⟩,⟨(R Z1330 u10 10),Z5269,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨Z2965,Z7122,Z2965,Z2965⟩⟩,⟨⟨(R u67 Z547 67),Z4916,(R (R (R Z7809 u37 37) u54 54) u118 118),(R u67 Z547 67)⟩,⟨(R u96 Z1452 96),Z5416,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),Z6580,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3153 u117 117),Z7325,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z774,Z5004,Z774,Z774⟩,⟨(R u32 Z1627 32),Z5710,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),(R Z6893 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5132,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R Z1866 u68 68),Z6094,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2626,(R Z7009 u37 37),Z2626,Z2626⟩,⟨Z3617,(R (R (R Z7557 u54 54) u55 55) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z304,Z4737,(R Z7740 u61 61),Z304⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2144,Z6395,Z2144,Z2144⟩,⟨Z2992,Z7142,Z2992,Z2992⟩⟩,⟨⟨Z628,Z4936,(R (R Z7839 u55 55) u61 61),Z628⟩,⟨(R Z1514 u85 85),Z5522,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2285 112),(R (R (R Z6611 u37 37) u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u61 61),(R (R Z7365 u54 54) u118 118),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z922,Z5033,Z922,Z922⟩,⟨(R u96 Z1652 96),Z5776,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6932,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3437,(R Z7487 u61 61),Z3437,Z3437⟩⟩,⟨⟨Z1148,Z5160,Z1148,Z1148⟩,⟨(R Z1950 u54 54),(R Z6140 u37 37),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2672,Z7053,Z2672,Z2672⟩,⟨Z3672,(R Z7593 u55 55),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3762,(R Z7622 u61 61),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1229 96),Z5213,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z6260,Z2007,Z2007⟩,⟨(R Z2837 u117 117),(R (R Z7077 u54 54) u118 118),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u4 Z372 4),Z4787,(R Z7767 u61 61),(R u4 Z372 4)⟩,⟨Z1399,Z5355,Z1399,Z1399⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨Z3042,(R (R Z7165 u54 54) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R Z693 u10 10),Z4966,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1556 96),Z5597,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2339,Z6666,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7396 u61 61),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z5067,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5951 u61 61),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z6957,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3501,(R (R Z7526 u54 54) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3847,(R Z7693 u55 55),(R u4 (R Z165 u3 3) 4)⟩,⟨Z1281,Z5257,Z1281,Z1281⟩,⟨(R u48 Z2044 48),Z6307,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2928 113),Z7098,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z518,Z4877,(R Z7791 u55 55),Z518⟩,⟨(R u32 Z1420 32),Z5377,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,Z6542,Z2228,Z2228⟩,⟨Z3080,Z7309,Z3080,Z3080⟩⟩,⟨⟨Z740,Z4991,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5671,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6702,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3333,(R Z7440 u55 55),Z3333,Z3333⟩⟩,⟨⟨Z1030,Z5091,Z1030,Z1030⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6992,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3560,(R Z7544 u37 37),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z270,Z3874,(R Z7719 u55 55),Z270⟩,⟨Z1338,Z5274,Z1338,Z1338⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6350,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z7126,Z2978,Z2978⟩⟩,⟨⟨(R u67 Z558 67),Z4924,(R Z7815 u37 37),(R u67 Z558 67)⟩,⟨Z1466,Z5453,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z6588 u55 55),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z7346,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5013,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1635 32),Z5715,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2407 48),Z6898,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3394,(R (R Z7469 u54 54) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5140,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1870 u68 68),Z6110,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2647,(R Z7013 u37 37),Z2647,Z2647⟩,⟨Z3632,(R Z7561 u55 55),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z314,Z4746,(R Z7746 u37 37),Z314⟩,⟨Z1370,Z5319,Z1370,Z1370⟩,⟨Z2164,(R Z6417 u37 37),Z2164,Z2164⟩,⟨Z2996,(R Z7146 u37 37),Z2996,Z2996⟩⟩,⟨⟨Z638,Z4940,(R (R (R Z7844 u54 54) u55 55) u118 118),Z638⟩,⟨(R Z1518 u85 85),Z5537,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2302,(R (R Z6626 u37 37) u61 61),Z2302,Z2302⟩,⟨Z3249,(R (R (R Z7372 u37 37) u54 54) u118 118),Z3249,Z3249⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5042,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5801,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z6937,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,(R Z7493 u37 37),Z3451,Z3451⟩⟩,⟨⟨Z1181,Z5184,Z1181,Z1181⟩,⟨Z1957,(R (R Z6152 u54 54) u118 118),Z1957,Z1957⟩,⟨Z2676,Z7059,Z2676,Z2676⟩,⟨Z3688,Z7599,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3794,(R (R (R Z7626 u54 54) u61 61) u118 118),(R (R u67 Z139 67) u68 68)⟩,⟨(R u96 Z1238 96),Z5225,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2015,(R (R Z6276 u54 54) u118 118),Z2015,Z2015⟩,⟨(R Z2865 u55 55),Z7085,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z404 u68 68),Z4807,(R Z7774 u37 37),(R Z404 u68 68)⟩,⟨Z1404,Z5359,Z1404,Z1404⟩,⟨Z2202,Z6508,Z2202,Z2202⟩,⟨Z3046,Z7170,Z3046,Z3046⟩⟩,⟨⟨(R u74 Z702 74),Z4970,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1560 96),Z5612,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R (R (R Z6674 u54 54) u55 55) u118 118),Z2344,Z2344⟩,⟨Z3318,(R (R Z7406 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z993,Z5071,Z993,Z993⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6040,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),(R (R Z6966 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3519,(R Z7531 u37 37),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3855,(R (R Z7700 u54 54) u118 118),(R u1 Z205 1)⟩,⟨(R Z1302 u81 81),Z5261,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2050 48),Z6314,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),(R Z7103 u55 55),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4903,(R Z7795 u61 61),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5389,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2235,(R (R Z6550 u54 54) u118 118),Z2235,Z2235⟩,⟨Z3103,Z7313,Z3103,Z3103⟩⟩,⟨⟨Z746,Z4995,Z746,Z746⟩,⟨(R u96 Z1602 96),Z5692,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R Z6712 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3341,(R (R Z7448 u54 54) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R Z1039 u68 68),Z5104,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1845,Z6076,Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6999,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,(R Z7548 u55 55),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z293,Z3879,(R (R Z7725 u54 54) u118 118),Z293⟩,⟨(R u74 Z1343 74),Z5287,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2130 u97 97),Z6366,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2984,(R (R Z7132 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z607 74),Z4928,(R (R Z7824 u54 54) u118 118),(R u74 Z607 74)⟩,⟨(R Z1489 u61 61),Z5466,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2261 48),Z6595,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7354 u37 37),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5018,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5743,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6918,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3424,(R Z7478 u61 61),Z3424,Z3424⟩⟩,⟨⟨Z1133,Z5144,Z1133,Z1133⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6120,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2660,Z7019,Z2660,Z2660⟩,⟨Z3641,(R Z7566 u61 61),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4758,(R Z7750 u55 55),(R Z323 u3 3)⟩,⟨Z1374,Z5336,Z1374,Z1374⟩,⟨Z2168,Z6426,Z2168,Z2168⟩,⟨Z3005,Z7152,Z3005,Z3005⟩⟩,⟨⟨(R Z644 u9 9),Z4944,(R (R (R Z7848 u54 54) u61 61) u118 118),(R Z644 u9 9)⟩,⟨(R u32 Z1522 32),Z5544,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z6634 u54 54) u118 118),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3253,(R (R Z7376 u37 37) u61 61),Z3253,Z3253⟩⟩,⟨⟨Z941,Z5053,Z941,Z941⟩,⟨Z1723,Z5834,Z1723,Z1723⟩,⟨(R u48 Z2463 48),Z6944,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3456,(R Z7500 u61 61),Z3456,Z3456⟩⟩,⟨⟨(R Z1196 u85 85),Z5193,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z1971 u118 118),Z6160,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2680,(R (R Z7063 u54 54) u118 118),Z2680,Z2680⟩,⟨Z3703,Z7603,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3715,(R Z7609 u37 37),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1209 32),Z5199,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1984,Z6234,Z1984,Z1984⟩,⟨Z2830,Z7068,Z2830,Z2830⟩⟩,⟨⟨(R u67 Z345 67),Z4773,(R (R (R Z7759 u54 54) u55 55) u118 118),(R u67 Z345 67)⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨Z2176,(R Z6436 u55 55),Z2176,Z2176⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7157 u61 61),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4949,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5574,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2330,Z6648,Z2330,Z2330⟩,⟨Z3262,(R (R (R Z7388 u54 54) u55 55) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5060,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5860,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6950,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R (R Z7517 u54 54) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R Z7631 u61 61),(R u4 Z157 4)⟩,⟨Z1250,Z5242,Z1250,Z1250⟩,⟨Z2020,Z6288,Z2020,Z2020⟩,⟨(R Z2887 u118 118),(R (R Z7090 u54 54) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R u74 Z504 74),Z4848,(R Z7783 u55 55),(R u74 Z504 74)⟩,⟨Z1409,Z5366,Z1409,Z1409⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,⟨Z3051,Z7298,Z3051,Z3051⟩⟩,⟨⟨(R u74 Z715 74),Z4976,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1575 32),Z5659,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3323,Z7416,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z1009 4),Z5077,(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1799,Z6047,Z1799,Z1799⟩,⟨(R u113 Z2512 113),Z6985,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3531,Z7537,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z257,Z3860,(R Z7709 u37 37),Z257⟩,⟨Z1314,Z5266,Z1314,Z1314⟩,⟨(R u112 Z2067 112),(R (R Z6330 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,Z7119,Z2958,Z2958⟩⟩,⟨⟨Z544,Z4911,(R Z7806 u37 37),Z544⟩,⟨(R u96 Z1446 96),Z5404,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2240,Z6574,Z2240,Z2240⟩,⟨Z3143,Z7322,Z3143,Z3143⟩⟩,⟨⟨Z771,Z5000,Z771,Z771⟩,⟨(R u96 Z1607 96),Z5704,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6890,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3372,Z7455,Z3372,Z3372⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5122,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1856,(R Z6086 u55 55),Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z7006,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,(R Z7553 u55 55),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3884,(R (R Z7736 u54 54) u118 118),(R Z299 u66 66)⟩,⟨Z1351,Z5302,Z1351,Z1351⟩,⟨Z2136,(R (R Z6384 u54 54) u118 118),Z2136,Z2136⟩,⟨Z2989,Z7138,Z2989,Z2989⟩⟩,⟨⟨Z622,Z4933,(R (R Z7835 u54 54) u118 118),Z622⟩,⟨Z1508,Z5508,Z1508,Z1508⟩,⟨(R u112 Z2279 112),(R Z6606 u37 37),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3208 u118 118),(R Z7361 u61 61),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5029,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5762,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R Z6927 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,(R Z7483 u55 55),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5151,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1942,Z6131,Z1942,Z1942⟩,⟨Z2669,(R (R Z7029 u54 54) u118 118),Z2669,Z2669⟩,⟨Z3649,Z7588,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3759,Z7616,(R u1 Z45 1)⟩,⟨(R u32 Z1216 32),Z5205,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2002 u55 55),Z6252,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2834 u117 117),Z7073,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z356,Z4778,(R Z7764 u55 55),Z356⟩,⟨Z1389,Z5351,Z1389,Z1389⟩,⟨(R u74 Z2180 74),Z6444,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3035,(R Z7162 u61 61),Z3035,Z3035⟩⟩,⟨⟨Z671,Z4956,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5583,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6658 u55 55),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7393 u55 55),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u67 Z970 67),Z5064,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5871,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2477 112),(R (R Z6954 u54 54) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3496,(R Z7523 u37 37),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3831,Z7690,(R u4 Z161 4)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5253,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2028,Z6298,Z2028,Z2028⟩,⟨(R u113 Z2921 113),(R Z7094 u61 61),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4862,(R (R Z7788 u54 54) u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1413,Z5374,Z1413,Z1413⟩,⟨Z2223,Z6534,Z2223,Z2223⟩,⟨Z3075,(R Z7303 u55 55),Z3075,Z3075⟩⟩,⟨⟨Z736,Z4981,Z736,Z736⟩,⟨(R u32 Z1579 32),Z5667,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R Z6694 u55 55),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3327,Z7435,Z3327,Z3327⟩⟩,⟨⟨Z1022,Z5083,Z1022,Z1022⟩,⟨(R u67 Z1809 67),Z6058,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2552 113),Z6989,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,(R (R (R Z7541 u37 37) u54 54) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z263,Z3866,(R (R Z7713 u54 54) u118 118),Z263⟩,⟨(R Z1333 u10 10),Z5270,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z6344,Z2084,Z2084⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7123 u54 54) u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z548,Z4921,(R (R (R Z7810 u37 37) u54 54) u118 118),Z548⟩,⟨(R u96 Z1456 96),Z5417,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R Z6582 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3155 u117 117),(R (R Z7327 u54 54) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z775,Z5006,Z775,Z775⟩,⟨(R u32 Z1628 32),Z5711,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z6894,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,Z7459,Z3388,Z3388⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5133,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨(R Z1867 u68 68),Z6096,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2628,(R Z7010 u37 37),Z2628,Z2628⟩,⟨Z3618,(R (R Z7558 u54 54) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z308,Z4739,(R Z7742 u37 37),Z308⟩,⟨Z1362,Z5306,Z1362,Z1362⟩,⟨(R Z2158 u10 10),Z6408,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2993,Z7143,Z2993,Z2993⟩⟩,⟨⟨Z632,Z4937,(R Z7841 u61 61),Z632⟩,⟨Z1515,Z5526,Z1515,Z1515⟩,⟨(R u112 Z2286 112),(R (R (R Z6612 u37 37) u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7366 u55 55),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z924,Z5034,Z924,Z924⟩,⟨(R u96 Z1653 96),Z5778,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6933,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3443,(R Z7488 u61 61),Z3443,Z3443⟩⟩,⟨⟨(R u21 Z1160 21),Z5164,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1951,Z6142,Z1951,Z1951⟩,⟨Z2673,Z7054,Z2673,Z2673⟩,⟨Z3675,Z7595,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3763,(R (R (R Z7623 u54 54) u55 55) u118 118),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1232 96),Z5216,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z6268,Z2009,Z2009⟩,⟨(R Z2839 u117 117),(R Z7078 u55 55),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z377,Z4789,(R Z7768 u61 61),Z377⟩,⟨Z1400,Z5356,Z1400,Z1400⟩,⟨Z2191,Z6500,Z2191,Z2191⟩,⟨Z3043,(R (R (R Z7166 u54 54) u61 61) u118 118),Z3043,Z3043⟩⟩,⟨⟨(R Z694 u10 10),Z4967,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1557 96),Z5603,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2340,Z6668,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7401,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z5068,Z989,Z989⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u112 Z2481 112),(R Z6958 u61 61),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3503,(R Z7527 u55 55),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3849,Z7695,(R u1 Z195 1)⟩,⟨Z1284,Z5258,Z1284,Z1284⟩,⟨(R u48 Z2045 48),Z6308,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2930 113),(R Z7099 u37 37),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z519,Z4891,(R Z7792 u55 55),Z519⟩,⟨(R u32 Z1425 32),Z5379,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z6544,Z2229,Z2229⟩,⟨Z3086,Z7310,Z3086,Z3086⟩⟩,⟨⟨Z741,Z4992,Z741,Z741⟩,⟨(R u96 Z1599 96),Z5679,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6704,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3335,Z7444,Z3335,Z3335⟩⟩,⟨⟨(R Z1036 u68 68),Z5092,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1822 4),Z6063,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2574 u118 118),(R Z6993 u37 37),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3561,(R (R Z7545 u37 37) u61 61),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z272,Z3875,Z7721,Z272⟩,⟨(R u74 Z1339 74),Z5275,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6362,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2979,Z7128,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u73 73),Z4925,(R (R Z7817 u37 37) u61 61),(R Z561 u73 73)⟩,⟨(R u21 Z1471 21),Z5454,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2255 48),Z6590,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3177,(R (R Z7348 u54 54) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5014,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5720,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z6899,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3395,Z7472,Z3395,Z3395⟩⟩,⟨⟨Z1095,Z5141,Z1095,Z1095⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨Z2648,(R Z7014 u37 37),Z2648,Z2648⟩,⟨Z3633,(R Z7562 u55 55),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z316,Z4750,(R (R Z7747 u37 37) u61 61),Z316⟩,⟨Z1371,Z5327,Z1371,Z1371⟩,⟨Z2165,(R Z6418 u37 37),Z2165,Z2165⟩,⟨Z2997,(R (R (R Z7147 u37 37) u54 54) u118 118),Z2997,Z2997⟩⟩,⟨⟨(R Z639 u9 9),Z4941,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),(R Z639 u9 9)⟩,⟨Z1519,Z5541,Z1519,Z1519⟩,⟨Z2308,(R (R Z6628 u37 37) u61 61),Z2308,Z2308⟩,⟨Z3250,(R (R Z7373 u37 37) u55 55),Z3250,Z3250⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5043,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5813,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z6939,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩,⟨⟨Z1192,Z5185,Z1192,Z1192⟩,⟨Z1959,(R Z6154 u55 55),Z1959,Z1959⟩,⟨Z2677,(R Z7060 u37 37),Z2677,Z2677⟩,⟨Z3697,(R (R Z7600 u54 54) u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3799,(R Z7627 u55 55),(R u4 Z152 4)⟩,⟨(R u96 Z1241 96),Z5229,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,(R Z6278 u55 55),Z2016,Z2016⟩,⟨(R Z2866 u54 54),Z7086,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z405 u68 68),Z4816,(R (R Z7775 u37 37) u61 61),(R Z405 u68 68)⟩,⟨Z1405,Z5360,Z1405,Z1405⟩,⟨Z2203,Z6512,Z2203,Z2203⟩,⟨Z3047,(R Z7171 u61 61),Z3047,Z3047⟩⟩,⟨⟨(R u74 Z703 74),Z4971,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,(R (R (R Z6676 u54 54) u55 55) u118 118),Z2345,Z2345⟩,⟨Z3319,(R Z7407 u55 55),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z995 4),Z5072,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6042,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6969,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3521,Z7532,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3856,(R Z7705 u37 37),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5262,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),(R Z6318 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2937 113),Z7104,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4904,(R Z7796 u61 61),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5390,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2236,(R (R Z6552 u54 54) u118 118),Z2236,Z2236⟩,⟨Z3104,(R (R Z7315 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z747,Z4996,Z747,Z747⟩,⟨(R u96 Z1603 96),Z5694,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6885,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3351,(R Z7449 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R Z1040 u68 68),Z5105,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1846,Z6078,Z1846,Z1846⟩,⟨(R u113 Z2605 113),(R Z7000 u61 61),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3579,Z7549,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3880,(R (R (R Z7726 u54 54) u61 61) u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z5293,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6371 u37 37),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2985,(R Z7133 u55 55),Z2985,Z2985⟩⟩,⟨⟨(R Z616 u68 68),Z4929,(R (R Z7825 u54 54) u118 118),(R Z616 u68 68)⟩,⟨Z1499,Z5467,Z1499,Z1499⟩,⟨(R u112 Z2269 112),Z6596,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3184 u54 54),Z7355,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5019,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5744,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6921,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3425,(R (R (R Z7479 u54 54) u55 55) u118 118),Z3425,Z3425⟩⟩,⟨⟨Z1138,Z5145,Z1138,Z1138⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6126,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2663,Z7020,Z2663,Z2663⟩,⟨Z3642,Z7578,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4762,Z7751,(R Z326 u3 3)⟩,⟨Z1375,Z5337,Z1375,Z1375⟩,⟨(R u74 Z2169 74),Z6428,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3006,(R (R Z7153 u54 54) u118 118),Z3006,Z3006⟩⟩,⟨⟨Z647,Z4945,(R Z7849 u55 55),Z647⟩,⟨(R u32 Z1523 32),Z5545,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2326,(R (R Z6636 u54 54) u118 118),Z2326,Z2326⟩,⟨Z3254,(R (R Z7378 u54 54) u118 118),Z3254,Z3254⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5055,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1727,Z5849,Z1727,Z1727⟩,⟨(R u48 Z2466 48),(R Z6945 u61 61),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3460,Z7512,Z3460,Z3460⟩⟩,⟨⟨(R Z1197 u85 85),Z5195,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1972,Z6162,Z1972,Z1972⟩,⟨Z2818,(R Z7064 u55 55),Z2818,Z2818⟩,⟨Z3704,(R Z7604 u61 61),Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32681 ok32681)
