import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s29868 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3350935) (lf 8781397861293667696666) (lf 1597579)) (node (lf 61026049777679) (lf 9372062965723380514840) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 9298077857433082495048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 141303082745898) (lf 1941613) (lf 1941613))) (node (node (lf 927837190414786698) (lf 3252619) (lf 882796790993469478) (lf 927837190414786698)) (node (lf 2023607) (lf 7527046288075924013086) (lf 2023607) (lf 2023607)) (node (lf 64327403610181) (lf 725160912994074632) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 134151224066152) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822190145161560200) (lf 981891933633462330) (lf 1098989367538040874) (lf 7969822190145161560200)) (node (lf 4228243487) (lf 8043564134837543878696) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195859) (lf 88520216346638) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827243499579) (lf 1071933684510441484) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 9297933711458680799248) (lf 9076861049233799479378) (lf 270365)) (node (lf 117661167575234) (lf 9371765740242601426990) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587295) (lf 91270269943844) (lf 17114587295) (lf 17114587295)) (node (lf 2105585) (lf 909805197034340366) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3457353) (lf 9076707896060143026202) (lf 9597722763)) (node (lf 3288702993) (lf 6346436651858344083484) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 8855365009061525962828) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091597) (lf 141300398358596) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316510998665) (lf 3441021) (lf 9076680881059448520742) (lf 97316510998665)) (node (lf 12416622745) (lf 7379508364282998194206) (lf 12416622745) (lf 12416622745)) (node (lf 134704470204565) (lf 1098966828892192776) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205973) (lf 9076491713382424199176) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120407060603019) (lf 1144052856904466556) (lf 8781541999571487998020) (lf 120407060603019)) (node (lf 516129) (lf 9371864816135868874792) (lf 516129) (lf 516129)) (node (lf 138003407855819) (lf 141297176625172) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 8707809035685718540300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 100067236446375) (lf 9371864802941729341456) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614601) (lf 9298239972726016966702) (lf 114912455614601) (lf 114912455614601)) (node (lf 1826977) (lf 129749620129825) (lf 1826977) (lf 1826977)) (node (lf 3211535) (lf 945837291111481364) (lf 3211535) (lf 3211535)))) (node (node (node (lf 95117487743115) (lf 3293523) (lf 1071947978161569828) (lf 95117487743115)) (node (lf 12550856885) (lf 9371729701549977747484) (lf 12550856885) (lf 12550856885)) (node (lf 5436465225) (lf 9150666037728258162766) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 1062958370958917665) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 8781596026274342125606) (lf 46731190542357)) (node (lf 12819325083) (lf 9150422816960100646942) (lf 12819325083) (lf 12819325083)) (node (lf 135804116164807) (lf 882782497342234636) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440148023) (lf 639588115316588556) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280084) (lf 6198808649475800924176) (lf 7748542346939895201862) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 7527109346167288709164) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 84664811528218) (lf 8389369933) (lf 8389369933)) (node (lf 139105067180221) (lf 693632414920163342) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 96768366002312) (lf 7600761203478323494936) (lf 96768366002312) (lf 96768366002312)) (node (lf 129206375243915) (lf 9371864823832450269238) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990851) (lf 891803996489564198) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 81370840121364) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43432789811215) (lf 3178861) (lf 1107994367903711268) (lf 43432789811215)) (node (lf 16443220149) (lf 8855419025868775440412) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 9298276025712291807322) (lf 14027399313) (lf 14027399313)) (node (lf 1144045712696787118) (lf 1157559258209747018) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12215107736) (lf 1135014318951071772) (lf 891820483057057834) (lf 12215107736)) (node (lf 12685107381) (lf 8043744273325080887326) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 1157562552583929868) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393817) (lf 747674506507878412) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8117414157133615890572) (lf 7822131135164449013776) (lf 9003083073541012045894) (lf 8117414157133615890572)) (node (lf 178126521466949) (lf 9298086849239174463532) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604059) (lf 1157536165243994138) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889919) (lf 747675610448707598) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 90673421238059478307602444) (lf 9297870665461944008728) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 8043708259921224646714) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121098345) (lf 1157559255793827878) (lf 8121098345) (lf 8121098345)) (node (lf 3506473) (lf 9076743921558627172372) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 40133852274697) (lf 3473729) (lf 1062934181702877210) (lf 40133852274697)) (node (lf 131404458746023) (lf 6420178592157042720796) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534087) (lf 9371873840927309676616) (lf 52232104534087) (lf 52232104534087)) (node (lf 68726792233005) (lf 141303619682346) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 3473785) (lf 1062940778772643878) (lf 9346855575561)) (node (lf 8120639543) (lf 8043555122140730982430) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 88519813136392) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990867) (lf 141304022384744) (lf 1990867) (lf 1990867))) (node (node (lf 50029859676187) (lf 1135017070347386952) (lf 1062964968028782634) (lf 50029859676187)) (node (lf 12819325103) (lf 9371756729744811786280) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 1071945231530573838) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204713140459) (lf 882782499758440460) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1319069) (lf 7527055287578597376016) (lf 1108015258624950376) (lf 1319069)) (node (lf 57729259987013) (lf 7600959373956556062766) (lf 57729259987013) (lf 57729259987013)) (node (lf 778273) (lf 17247322148) (lf 778273) (lf 778273)) (node (lf 3350935) (lf 1062927584633618446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624270987) (lf 3195211) (lf 9076743924857162055706) (lf 13624270987)) (node (lf 7583703057) (lf 6420241642551826022428) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 8855419052257054507084) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 1098986069003108385) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 891803992664358950) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 8043591150937750011934) (lf 16711622809) (lf 16711622809)) (node (lf 9002984002601856041108) (lf 1157503178955145228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 7231871349203642138632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120409073901723) (lf 6346364587667236257808) (lf 945863680867319876) (lf 120409073901723)) (node (lf 466977) (lf 9298140890235679752232) (lf 466977) (lf 466977)) (node (lf 9224371956933029675210) (lf 1157533965818052628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 1062926485121990668) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1384489) (lf 9371927853336512643088) (lf 1384489) (lf 1384489)) (node (lf 972891882211803272) (lf 9372080992216517935150) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1810593) (lf 141303216980004) (lf 1810593) (lf 1810593)) (node (lf 3440913) (lf 747678904822841364) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552835723) (lf 3490133) (lf 111055640805412) (lf 112711552835723)) (node (lf 12483739828) (lf 8043618171436002656284) (lf 12483739828) (lf 12483739828)) (node (lf 5436448785) (lf 9372062995410194464846) (lf 5436448785) (lf 5436448785)) (node (lf 8523735087) (lf 1107994370789785670) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525703317) (lf 878304192119652376) (lf 1062940778773151782) (lf 117108525703317)) (node (lf 1126004373065261210) (lf 8043681222930297585694) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577716439) (lf 891801246301208588) (lf 16577716439) (lf 16577716439)) (node (lf 136905775538359) (lf 5682263784414951669772) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 103914386186389) (lf 7600761199080276983824) (lf 945864780378947654) (lf 103914386186389)) (node (lf 1450145) (lf 9371783753541599313964) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1157516374034399258) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 891790796242845710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 32438747504683) (lf 9297861658262689251352) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 9298140897932261146678) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443547845) (lf 909818394999078950) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 7748515297854340235284) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1216014783430656015) (lf 3285391) (lf 1107996566926999588) (lf 1216014783430656015)) (node (lf 1396149973103861798) (lf 9150666010240467468316) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 6107603027) (lf 9372063014101892137072) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279995991730552880) (lf 141301337882706) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14362787998) (lf 878304192522305566) (lf 1071964470836232234) (lf 14362787998)) (node (lf 12685058221) (lf 9371927861033094037534) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 88520215789582) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950812216) (lf 1107962482066227212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52231030431771) (lf 9297870661063897497616) (lf 945866979402203210) (lf 52231030431771)) (node (lf 125908377247941) (lf 9298122878036193493036) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054815) (lf 141297579786266) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099734106334) (lf 9076545759876487626766) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 129754989985965) (lf 7527046284777389129752) (lf 129754989985965) (lf 129754989985965)) (node (lf 130305886871749) (lf 8855419042361449857082) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032745) (lf 107756703268897) (lf 8121032745) (lf 8121032745)) (node (lf 3244331) (lf 747682203089272858) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 92919001391241) (lf 3178821) (lf 9076680874462378754074) (lf 92919001391241)) (node (lf 1071953480082833550) (lf 7600770212876601507868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 61028197556239) (lf 9150566955237920948296) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057873101) (lf 141304022384682) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898505) (lf 3219847) (lf 1125991174495354918) (lf 44531361898505)) (node (lf 3825541145) (lf 9371720695450234617886) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 1157532865501102088) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305913909) (lf 1157562559026380908) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676955) (lf 981901280086278228) (lf 130849266532394) (lf 3959676955)) (node (lf 12819292319) (lf 8855274917277769089064) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 1157560353694859278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578791643) (lf 8707754992490189996044) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1315079681447624741) (lf 8043618164838932889616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 7600977388355065577518) (lf 57729259970569) (lf 57729259970569)) (node (lf 729169) (lf 108856349065249) (lf 729169) (lf 729169)) (node (lf 3514795) (lf 693635709294297108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 3342667) (lf 1107970178648178714) (lf 24740957921293)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 16174686383) (lf 16174686383)) (node (lf 131405532684431) (lf 9150666036628746534988) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855504637150434525356) (lf 1157562556342026308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 221205) (lf 3506559) (lf 9076689888258703278118) (lf 221205)) (node (lf 34638576050203) (lf 9297978755151535980574) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470535) (lf 725164211797442572) (lf 52232641470535) (lf 52232641470535)) (node (lf 9298276040563618513076) (lf 909801896485928968) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 981886983952629915) (lf 7600743184681767469072) (lf 9076743947946906239044) (lf 981886983952629915)) (node (lf 1564861) (lf 9372062974519473537064) (lf 1564861) (lf 1564861)) (node (lf 9224362949183415074970) (lf 88520618999828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672658419772) (lf 9224434963340837355532) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112224777) (lf 5829873772398985314328) (lf 57727112224777) (lf 57727112224777)) (node (lf 181424653697099) (lf 9150539922645040398388) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105553) (lf 141304022384676) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 7748380189865518874644) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552966797) (lf 3318163) (lf 107759119400996) (lf 112711552966797)) (node (lf 1482805) (lf 9371783744745506291740) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 945866977925742625) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558702772373) (lf 1135014318682636312) (lf 1125991174495862822) (lf 116558702772373)) (node (lf 4094124061) (lf 8855355976573503766558) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 945844441829752844) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 8707529812508821061644) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121508719730843) (lf 6198817656675055681552) (lf 9224317901636362715206) (lf 121508719730843)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 882790193923629082) (lf 16980353237) (lf 16980353237)) (node (lf 69827243728991) (lf 1098956382188896270) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 163831125229611) (lf 6420178589958019465240) (lf 163831125229611) (lf 163831125229611)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (node (lf 860231) (lf 1157540564095877158) (lf 860231) (lf 860231)) (node (lf 3195173) (lf 891794097059708948) (lf 3195173) (lf 3195173)))) (node (node (node (lf 113809185431691) (lf 3457393) (lf 1126015363751493668) (lf 113809185431691)) (node (lf 1515703) (lf 6346436652957855711262) (lf 1515703) (lf 1515703)) (node (lf 981902380739748034) (lf 88521021857818) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507191877809) (lf 1098993765584617505) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028833030774804) (lf 981891931754414110) (lf 108858631045162) (lf 10330573028833030774804)) (node (lf 16980091053) (lf 9298275992726942973982) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 141296773971982) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315284664) (lf 7748380185467472363532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86441664369572614550798350) (lf 8043537100045640073232) (lf 1098989367538286666) (lf 86441664369572614550798350)) (node (lf 1026937276964839618) (lf 9371927868729675431980) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14967070927) (lf 1071945232335880218) (lf 14967070927) (lf 14967070927)) (node (lf 2105473) (lf 78072305238030) (lf 2105473) (lf 2105473))) (node (node (lf 1062952877965025420) (lf 9371783742546483036184) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886871693) (lf 9150666026733141884986) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 108862456250410) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 1062934181702828058) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 92369178460297) (lf 3342661) (lf 8781541976481743814682) (lf 92369178460297)) (node (lf 3288719405) (lf 8855148809891132719132) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929432590) (lf 9372026963314640552008) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 1157536168062566468) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 79724190736521) (lf 3342715) (lf 882796793409601574) (lf 79724190736521)) (node (lf 12416639145) (lf 7822203200455068467230) (lf 12416639145) (lf 12416639145)) (node (lf 117112149942421) (lf 88519813693448) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1157560360539963508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87421711769739) (lf 1135026965952036954) (lf 1108019656671526954) (lf 87421711769739)) (node (lf 17114325151) (lf 7600959370658021179432) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139035) (lf 747686058761961492) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372081034555501134042) (lf 9224263826554996965388) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1368103) (lf 9150485859658302554128) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 9371900848231422787630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827037) (lf 115454224138273) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8707556838504631844884) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1206988891270283277) (lf 3457359) (lf 882796790993436708) (lf 1206988891270283277)) (node (lf 11879653521) (lf 6862972507520915324956) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 9372062994310682837068) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 945864782056669254) (lf 1957999) (lf 1957999))) (node (node (lf 1946361877) (lf 900827137522073616) (lf 8781559997477323096102) (lf 1946361877)) (node (lf 11585104751533025091610) (lf 7600896314765679738910) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415315) (lf 141296639705100) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 945830695518486536) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 8855121781696298680336) (lf 1098986069003403332) (lf 15944730714125)) (node (lf 2105535) (lf 8855220876281263800364) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 1098966829697499156) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245805) (lf 6124985643284297842702) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121824393) (lf 6641530511643681980440) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206509478091) (lf 9372080995515052818484) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990885) (lf 882796790993436705) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 9076545763175022510100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828892453707914) (lf 3473761) (lf 108858631045156) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 8855355975473992138780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 9372081014206750490710) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788374734) (lf 1062960569982205985) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282224793) (lf 927848736091652124) (lf 9224434977634488516646) (lf 12282224793)) (node (lf 8389107765) (lf 8855364983772758523934) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 1157555955514064908) (lf 8120901717) (lf 8120901717)) (node (lf 1117028513516011702) (lf 693631311247785996) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 6936696433977169445004) (lf 6862900443329807499280) (lf 1107994367903989830) (lf 6936696433977169445004)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 891801247240732698) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634616894) (lf 7231871352502177021966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 59926403964965) (lf 7822131139562495524888) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 8043699252721969889338) (lf 42336231399437) (lf 42336231399437)) (node (lf 909351) (lf 1062940782329954342) (lf 909351) (lf 909351)) (node (lf 3211559) (lf 7748542319452104507412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 113810124955787) (lf 3178869) (lf 135247849914404) (lf 113810124955787)) (node (lf 12819292327) (lf 9297915704756752678942) (lf 12819292327) (lf 12819292327)) (node (lf 1744981) (lf 141303216980001) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1126015363751493665) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563877013) (lf 1135014320024813612) (lf 1126008766681628714) (lf 14563877013)) (node (lf 4228341791) (lf 8043555127638289121320) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 1157533965415399438) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 891789696731267084) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 7527046280379342618640) (lf 1098993765584797778) (lf 122606218076303)) (node (lf 5839069255) (lf 9298276000423524368428) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 1107974029354909722) (lf 17114587351) (lf 17114587351)) (node (lf 1056881) (lf 7453376396575170412558) (lf 1056881) (lf 1056881))) (node (node (lf 25841409253391) (lf 9150566928849641881624) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 9372062984415078187066) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 141301337702442) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 7305658335394219212826) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1589386) (lf 3375425) (lf 9076545766473557393434) (lf 1589386)) (node (lf 97318524477583) (lf 9372080980121890029592) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 9371864833728054919240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 130852689133610) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837191354318991) (lf 3408249) (lf 891803990382428198) (lf 927837191354318991)) (node (lf 12819292327) (lf 7600833264370896437278) (lf 12819292327) (lf 12819292327)) (node (lf 64327135043605) (lf 1157506477221642248) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 141303619682408) (lf 2023667) (lf 2023667))) (node (node (lf 1269787) (lf 1144021520219095098) (lf 1107996566926999594) (lf 1269787)) (node (lf 8523341871) (lf 9371729708147047514152) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 141296774479886) (lf 52232909840411) (lf 52232909840411)) (node (lf 1702428837122097210) (lf 1107962482066276364) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270361) (lf 9371720687753653223440) (lf 9076870056433054236754) (lf 270361)) (node (lf 117661570228418) (lf 8043618181331607306286) (lf 117661570228418) (lf 117661570228418)) (node (lf 778333) (lf 141298384551972) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 9076707889463073259534) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3490121) (lf 945840591123136538) (lf 10403029131)) (node (lf 7583703085) (lf 6641584557038233780252) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 9298086866831360507980) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 1157554859760517188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697043081) (lf 3473789) (lf 9224254833649393369126) (lf 114908697043081)) (node (lf 16711622837) (lf 7600869293167915466782) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 1157559253780561928) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205941) (lf 882780298319003656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073885339) (lf 5756068777307456864272) (lf 9076689904751377694788) (lf 120409073885339)) (node (lf 1056831) (lf 8855364989270316662824) (lf 1056831) (lf 1056831)) (node (lf 120410684874907) (lf 882786895388745748) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372076526007534436538) (lf 9002956940865608237068) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 11678318759) (lf 8855364976076177129488) (lf 11678318759) (lf 11678318759)) (node (lf 972891882211819716) (lf 9372026949020989390894) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1810649) (lf 141303082745892) (lf 1810649) (lf 1810649)) (node (lf 3293455) (lf 81370840072212) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112709673787531) (lf 3391829) (lf 1107976775717404708) (lf 112709673787531)) (node (lf 16308953269) (lf 9371765730346996776988) (lf 16308953269) (lf 16308953269)) (node (lf 7583965263) (lf 9298239990318203011150) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 1157554859894734918) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 878288798956634136) (lf 9002956955159259398182) (lf 46732801155093)) (node (lf 16845889723) (lf 9297996769550045495326) (lf 16845889723) (lf 16845889723)) (node (lf 14430134471) (lf 882794047046451212) (lf 14430134471) (lf 14430134471)) (node (lf 8523800663) (lf 6124958620587021942796) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736280076) (lf 6346382602065745772560) (lf 909835983359918150) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 7600896322462261133356) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 88521021095962) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 8781343811501069385742) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101166412513416) (lf 7895909108658213191704) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314800843) (lf 9371873831031705026614) (lf 129207314800843) (lf 129207314800843)) (node (lf 133056612303042) (lf 891803994342080550) (lf 133056612303042) (lf 133056612303042)) (node (lf 3490077) (lf 1062930883167993876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863553039) (lf 3244397) (lf 1126008766681628708) (lf 43433863553039)) (node (lf 16443154581) (lf 9150566931048665137180) (lf 16443154581) (lf 16443154581)) (node (lf 16174948497) (lf 9372063002007264231514) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 1107996569813041226) (lf 1974385) (lf 1974385))) (node (node (lf 14362591384) (lf 878294296917508126) (lf 909834881834975274) (lf 14362591384)) (node (lf 12685107373) (lf 8855419026968287068190) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 725160913396727822) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393785) (lf 76968632811532) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302559) (lf 7895918111459421437968) (lf 9076870049835984470086) (lf 1302559)) (node (lf 117111747322053) (lf 9371873825534146887724) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087583) (lf 945844442769276954) (lf 6376087583) (lf 6376087583)) (node (lf 140204578824415) (lf 8707610878401625505806) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 130304007577741) (lf 9371657641756916432920) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323595) (lf 9298086856935755857978) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161865) (lf 1107976778603741222) (lf 7584161865) (lf 7584161865)) (node (lf 3522857) (lf 9224317874148572020756) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 40134926016521) (lf 3506497) (lf 1071941381091835930) (lf 40134926016521)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 8855392028460266979400) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868396) (lf 135247849406497) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 26939175854093) (lf 3506553) (lf 1071947978161602598) (lf 26939175854093)) (node (lf 3825639465) (lf 8855211861385427648542) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 747686057956655112) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1157555961956515948) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 1144026468625399884) (lf 1071972167417741354) (lf 3959660571)) (node (lf 12819325087) (lf 9371765736944066543656) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 1157555955648282638) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204713140443) (lf 9076680866765797359628) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1319065) (lf 9297942718657935556624) (lf 1108016358136594536) (lf 1319065)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 107756703219745) (lf 761945) (lf 761945)) (node (lf 3416479) (lf 1071934784022577166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624369291) (lf 3244363) (lf 1062934181703385114) (lf 13624369291)) (node (lf 11879702701) (lf 6862963500321660567580) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491851) (lf 9150566957436944203852) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104127393965) (lf 1098986072023400516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850316) (lf 3383707) (lf 8707755006783841157158) (lf 7674638256168252850316)) (node (lf 1531963) (lf 8855247890182446678046) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 725160913262510092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 7748380183268449107976) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073868939) (lf 6420151563962208682000) (lf 8707809066472044118084) (lf 120409073868939)) (node (lf 1056825) (lf 9371927866530652176424) (lf 1056825) (lf 1056825)) (node (lf 8191345281055680184474) (lf 1157536164841340948) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 1071933684510949388) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 22542605918217) (lf 9372026932528314974224) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 141303619682340) (lf 1777873) (lf 1777873)) (node (lf 3457297) (lf 7231871355800711905300) (lf 3457297) (lf 3457297)))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 115454224187428) (lf 95118293082253)) (node (lf 16241836212) (lf 8855274910680699322396) (lf 16241836212) (lf 16241836212)) (node (lf 7583965257) (lf 9372081009808703979598) (lf 7583965257) (lf 7583965257)) (node (lf 69826438094895) (lf 1157560357452955718) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136316053) (lf 918841536568459288) (lf 1071947978162110502) (lf 117110136316053)) (node (lf 1548349) (lf 9150485867354883948574) (lf 1548349) (lf 1548349)) (node (lf 16577650887) (lf 1157533965281181708) (lf 16577650887) (lf 16577650887)) (node (lf 140204444672215) (lf 666609713080860684) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121506572230805) (lf 7822122127965194256400) (lf 8707809067571555745862) (lf 121506572230805)) (node (lf 2105521) (lf 7527172396562072010796) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 84665214181402) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 909805195020763150) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1342104577880981547) (lf 9371648634557661675544) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634004080183119200394) (lf 9371927874227233570870) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 134156258156740) (lf 1157536166049300518) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440927) (lf 882786897804951572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1216014783430770703) (lf 3375473) (lf 115455700910116) (lf 1216014783430770703)) (node (lf 11437512784544570728486) (lf 9372026939125384740892) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1522266157846528083) (lf 9372081028500401651824) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 111225898279994892218925104) (lf 1062964968028782625) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1107993268392067114) (lf 1253401)) (node (lf 12685058205) (lf 9150666011339979096094) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 747686058359308302) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445145505848) (lf 747674506776330252) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10551816850933027127310) (lf 6346436645261274316816) (lf 9076743951245441122378) (lf 10551816850933027127310)) (node (lf 954875284611965122) (lf 9371909854331165917228) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6375989279) (lf 1062934181702803482) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099733975230) (lf 9224119712466432475150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 129754184654988) (lf 7822230218754297856024) (lf 129754184654988) (lf 129754184654988)) (node (lf 112713566560397) (lf 9150566947541339553850) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 107762944606250) (lf 7047028777) (lf 7047028777)) (node (lf 3260715) (lf 84665214205978) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 110511187435657) (lf 3227973) (lf 7453376403172240179226) (lf 110511187435657)) (node (lf 1071961176731410574) (lf 7822131141761518780444) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104501263) (lf 9298140907827865796680) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057873069) (lf 891820489163980868) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 82209907429036952849072140) (lf 3244411) (lf 7305793449980110340134) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 6641611579735509680158) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 891801246032773128) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 1157559260625666158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107160603) (lf 1135023667417153620) (lf 134148204068906) (lf 6107160603)) (node (lf 17114325175) (lf 9150422822457658785832) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 1157562552718147598) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578791611) (lf 8781541968785162420236) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 160531650773029) (lf 9297996761853464100880) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485877828) (lf 9371864819434403758126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 729121) (lf 108862456250404) (lf 729121) (lf 729121)) (node (lf 3547567) (lf 7231817312605183361044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3457357) (lf 9076870025646728658970) (lf 42333143965709)) (node (lf 11879686313) (lf 8855211860285916020764) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491791) (lf 9298239989218691383372) (lf 131406606491791) (lf 131406606491791)) (node (lf 9298240007368015970476) (lf 909835981346619425) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 679957) (lf 3539327) (lf 9224263840848648126502) (lf 679957)) (node (lf 67624193450027) (lf 9371765731446508404766) (lf 67624193450027) (lf 67624193450027)) (node (lf 65427317907539) (lf 1157509776025010188) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298276040563618382004) (lf 74773770354696) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 981886983818403978) (lf 7822104113566684741648) (lf 9224317900536851087428) (lf 981886983818403978)) (node (lf 1564857) (lf 9372080988917983051816) (lf 1564857) (lf 1564857)) (node (lf 9224371956382669815962) (lf 141297177133076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 9076870017950147264524) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89462576903014139050622984) (lf 6198808653873847435288) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 181425459003467) (lf 9372026952319524274228) (lf 181425459003467) (lf 181425459003467)) (node (lf 1712289) (lf 91262283989025) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 747678908983590932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 774704907479523466) (lf 3375457) (lf 1107993268392067108) (lf 774704907479523466)) (node (lf 64325524299813) (lf 9371846795140289593372) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 9372026971011221946454) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 1157540566511796298) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087519273109) (lf 878288799225069596) (lf 8781713119864653971494) (lf 954862087519273109)) (node (lf 8389107771) (lf 9298077834343338311710) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 1157540562351046668) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 9076464693983683182604) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 6346391609265000529936) (lf 1062958370959196230) (lf 103914386137229)) (node (lf 1630403) (lf 8043699245025388494892) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 882794047985975322) (lf 14832803997) (lf 14832803997)) (node (lf 69827243728959) (lf 1107963581577854990) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9372080996614564446262) (lf 44535388921925) (lf 44535388921925)) (node (lf 860199) (lf 91270270484518) (lf 860199) (lf 860199)) (node (lf 3227941) (lf 8707754996888236507156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 96217938927759) (lf 3482023) (lf 129749620686884) (lf 96217938927759)) (node (lf 16577405111) (lf 6862945487022662680606) (lf 16577405111) (lf 16577405111)) (node (lf 1089988771796639938) (lf 10805583914) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1153054011731607728) (lf 1157559258746617938) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10330573028833030774792) (lf 1080971123556745246) (lf 1071965570347876394) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 9372062969021915398174) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 882783596853862414) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812229816) (lf 747674510937079820) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960982613844549646) (lf 9150341744470226436112) (lf 1107996566927245386) (lf 10551960982613844549646)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1157555956453589018) (lf 17114587355) (lf 17114587355)) (node (lf 1056895) (lf 1098956382188945422) (lf 1056895) (lf 1056895))) (node (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9298239979323086733370) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500509225) (lf 141300532297770) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 1071941381091786778) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 109961364504713) (lf 3375433) (lf 9076689881661633511450) (lf 109961364504713)) (node (lf 3288719401) (lf 9150296715071022415900) (lf 3288719401) (lf 3288719401)) (node (lf 114912858300615) (lf 9298276015816687157320) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 945863679390810145) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97316511015053) (lf 3375485) (lf 8707745999584586399782) (lf 97316511015053)) (node (lf 12416639129) (lf 8043564129339985739806) (lf 12416639129) (lf 12416639129)) (node (lf 134704470319253) (lf 141296371826696) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576181) (lf 1157562559563251828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102815008792731) (lf 1144034165206794330) (lf 1126035154961088554) (lf 102815008792731)) (node (lf 516157) (lf 8855337967672552390696) (lf 516157) (lf 516157)) (node (lf 138003676356819) (lf 1157516373631746068) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134010) (lf 909804097522712588) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 3154452519) (lf 9371846788543219826704) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614661) (lf 8855419035764380090414) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 115459526115364) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 9002704743684521541652) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1207006484530069517) (lf 3162451) (lf 891803990382395428) (lf 1207006484530069517)) (node (lf 16174686377) (lf 7527055294175667142684) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 9372081008709192351820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751535) (lf 1157540566243360838) (lf 8523751535) (lf 8523751535))) (node (node (lf 5704491029) (lf 963877532305375248) (lf 9076707902657212792870) (lf 5704491029)) (node (lf 12685107355) (lf 7822257243650597011486) (lf 12685107355) (lf 12685107355)) (node (lf 14564384967) (lf 747686058225090572) (lf 14564384967) (lf 14564384967)) (node (lf 8523817079) (lf 8707809033486695284744) (lf 8523817079) (lf 8523817079))) (node (node (lf 51129237069845) (lf 9150269686876188377104) (lf 1107993268392362052) (lf 51129237069845)) (node (lf 1548473) (lf 9297942734051098345516) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 1157559254585868308) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 693632410356760590) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101716168335497) (lf 6862891440528599253016) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813212455051) (lf 8043618185729653817398) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876163) (lf 882796797234806822) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 891794094777778196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 918828892453732493) (lf 3490145) (lf 1062958370958917668) (lf 918828892453732493)) (node (lf 12416622741) (lf 9298077833243826683932) (lf 12416622741) (lf 12416622741)) (node (lf 16174948557) (lf 9150666044325327929434) (lf 16174948557) (lf 16174948557)) (node (lf 1144046262788374702) (lf 1157554860163170378) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429708441) (lf 954870333855924252) (lf 9076870032243798425638) (lf 14429708441)) (node (lf 4094009373) (lf 9298086841542593069086) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 1157559254048997388) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371592886) (lf 7748326142271943819276) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117288054694580748428) (lf 7379409277394614468624) (lf 1126008766681907270) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1157533966220705818) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186097745982) (lf 7305658328797149446158) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 59926403964941) (lf 8043492068447412797464) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 8855355991966666555450) (lf 59928551710733) (lf 59928551710733)) (node (lf 974919) (lf 1157554857747251238) (lf 974919) (lf 974919)) (node (lf 3408169) (lf 945837292588253204) (lf 3408169) (lf 3408169)))) (node (node (node (lf 113811198697611) (lf 3277173) (lf 1108016358136594468) (lf 113811198697611)) (node (lf 1564855) (lf 6420241643651337650206) (lf 1564855) (lf 1564855)) (node (lf 64327135158341) (lf 141303619682337) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 1157562557281550418) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563877001) (lf 927848737299611694) (lf 945866977925742634) (lf 14563877001)) (node (lf 8523341883) (lf 9371720700947792756776) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278219) (lf 909805195020738574) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979483) (lf 945832893065019404) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 7600833256674315042832) (lf 1108000964973756498) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 9372062976718496792620) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038111) (lf 1157560354500165658) (lf 14967038111) (lf 14967038111)) (node (lf 2105599) (lf 891790798524825614) (lf 2105599) (lf 2105599))) (node (node (lf 61026049810471) (lf 9298140881439586730008) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 9372080998813587701818) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 6979665953) (lf 16846282987) (lf 16846282987)) (node (lf 3424567) (lf 7453232287984164061210) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1122313) (lf 3408193) (lf 891797393312661530) (lf 1122313)) (node (lf 131403519221927) (lf 6198817663272125448220) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 8855365006862502707272) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 141303216980010) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354310794) (lf 3424633) (lf 945847186716180518) (lf 927837191354310794)) (node (lf 16577388711) (lf 7822194193255813709854) (lf 16577388711) (lf 16577388711)) (node (lf 102762089264516544363790356) (lf 725164211529007112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315731) (lf 135250735710312) (lf 16846315731) (lf 16846315731))) (node (node (lf 2080612379) (lf 927851487487967304) (lf 1126010965704917034) (lf 2080612379)) (node (lf 8523341855) (lf 7379508369780556333096) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 1062927584633036814) (lf 67626341195803) (lf 67626341195803)) (node (lf 1702429936633724986) (lf 1125976880844193804) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 270353) (lf 6862972500923845558288) (lf 1071986461069115496) (lf 270353)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 2818867233) (lf 778329) (lf 778329)) (node (lf 3252619) (lf 945833994053369870) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624254603) (lf 3539273) (lf 8707809043382299934746) (lf 13624254603)) (node (lf 3288670225) (lf 7822176177757792567324) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 9371873843126332932172) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057627309) (lf 1071964474259128388) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114910844559501) (lf 3506557) (lf 7453376409769309945894) (lf 114910844559501)) (node (lf 12416524441) (lf 7822230222052832739358) (lf 12416524441) (lf 12416524441)) (node (lf 8117540287063797563540) (lf 1107974028146950152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641074869) (lf 945830694041714696) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102815008776331) (lf 5829855753602429288464) (lf 909834883848290372) (lf 102815008776331)) (node (lf 499745) (lf 9150512894450206359592) (lf 499745) (lf 499745)) (node (lf 138003407855771) (lf 882794047583322132) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 9076743917160580661260) (lf 2072701) (lf 2072701))) (node (node (lf 12215189671) (lf 8043735258429244735504) (lf 12215189671) (lf 12215189671)) (node (lf 7969930299079227113608) (lf 9298276001523035996206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810641) (lf 130849265975329) (lf 1810641) (lf 1810641)) (node (lf 3375377) (lf 1062930883167944724) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95118293049483) (lf 3424597) (lf 107756703268900) (lf 95118293049483)) (node (lf 16308986037) (lf 7527109337371195686940) (lf 16308986037) (lf 16308986037)) (node (lf 5436465169) (lf 9372026966613175435342) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 1157555959406379078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46732801187861) (lf 878296495538143256) (lf 9076743931454231822374) (lf 46732801187861)) (node (lf 138001528610971) (lf 9371783745845017919518) (lf 138001528610971) (lf 138001528610971)) (node (lf 16577650899) (lf 1157532865769537548) (lf 16577650899) (lf 16577650899)) (node (lf 8523800631) (lf 639588119879991308) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663781805736230924) (lf 6420169578360718196752) (lf 9076707920249398837318) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 8043618180232095678508) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 141297579229210) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 9076491716680959082510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828759099802173576) (lf 8043483061248158040088) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416439435) (lf 9371900852629469298742) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443613413) (lf 1157533967026012198) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 1107966880112787476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43433863667727) (lf 3309933) (lf 945866977925742628) (lf 43433863667727)) (node (lf 1098981675520925844) (lf 9298140883638609985564) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1728595) (lf 9372081016405773746266) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1157560357721391178) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117659959279768) (lf 878296495940796446) (lf 945863679390810154) (lf 117659959279768)) (node (lf 12685107357) (lf 9150566932148176764958) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 725164211931660302) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950943320) (lf 891789696731217932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 34636696870927) (lf 8043492064049366286352) (lf 9076897071433748742214) (lf 34636696870927)) (node (lf 125907840344261) (lf 8043744281021662281772) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 1157540563290570778) (lf 6376054863) (lf 6376054863)) (node (lf 140204578824383) (lf 8781397854696597929998) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 130304812884109) (lf 6346436649659320827928) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 9371873833230728282170) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161833) (lf 1157560355305472038) (lf 7584161833) (lf 7584161833)) (node (lf 3162411) (lf 1107966880113295380) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 40134926082057) (lf 3522881) (lf 1107970178647670810) (lf 40134926082057)) (node (lf 855780697969049742) (lf 6862900449926877265948) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 9150539933640156676168) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639371844329504812) (lf 141303753916458) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 44531361898509) (lf 3539321) (lf 1098969576328478758) (lf 44531361898509)) (node (lf 3825639449) (lf 9150359766565317345310) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 88519813185544) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 1157559260491448428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 1108000964973576234) (lf 6107144219)) (node (lf 17114325179) (lf 7379535391378320605224) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 1157559254183215118) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204713140411) (lf 7748524300655548481548) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1319057) (lf 9371729694952907980816) (lf 9224480053213180903534) (lf 1319057)) (node (lf 57729259986953) (lf 9150485876150976970798) (lf 57729259986953) (lf 57729259986953)) (node (lf 761937) (lf 107762944606244) (lf 761937) (lf 761937)) (node (lf 3449251) (lf 1098956382189453326) (lf 3449251) (lf 3449251)))) (node (node (node (lf 909811796654784651) (lf 3260747) (lf 1071941381092343834) (lf 909811796654784651)) (node (lf 11879702697) (lf 7527046286976412385308) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 9298140910026889052236) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 1157559257807093828) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 8781541983078813581350) (lf 7674638256168252850312)) (node (lf 67624059232299) (lf 9297969747952281223198) (lf 67624059232299) (lf 67624059232299)) (node (lf 9003002018649834291348) (lf 1157506477490077708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 747672311913824264) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 837756402579759242) (lf 6862873421732043227152) (lf 8781596042767016542276) (lf 837756402579759242)) (node (lf 401441) (lf 9150666016837537234984) (lf 401441) (lf 401441)) (node (lf 9224371956933029675162) (lf 945837291111456788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 1098955282677825548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727112241189) (lf 9372062961325334003728) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 8043618184630142189620) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 141303753916452) (lf 2105561) (lf 2105561)) (node (lf 3490065) (lf 7305658332095684329492) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112710479126669) (lf 3391835) (lf 6979665956) (lf 112710479126669)) (node (lf 16241868980) (lf 9150422815860589019164) (lf 16241868980) (lf 16241868980)) (node (lf 5436416017) (lf 9150666041026793046100) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090831) (lf 1126008766681628705) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117110136348821) (lf 927848735823216664) (lf 1098969576328986662) (lf 117110136348821)) (node (lf 4094124085) (lf 7600977379558972555294) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 1157536164304470028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 666609713483513868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 103914386186381) (lf 8043483056850111528976) (lf 8781596043866528170054) (lf 103914386186381)) (node (lf 2105505) (lf 7600977387255553949740) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 88521021145114) (lf 14832853149) (lf 14832853149)) (node (lf 2089087) (lf 78072305188878) (lf 2089087) (lf 2089087))) (node (node (lf 163830319906859) (lf 6198817661073102192664) (lf 163830319906859) (lf 163830319906859)) (node (lf 8634058123378647646346) (lf 9372026953419035902006) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909417) (lf 945847186716147745) (lf 909417) (lf 909417)) (node (lf 3490079) (lf 9076680871163843870740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 87420906365067) (lf 3408241) (lf 1062964968028782628) (lf 87420906365067)) (node (lf 1396180759832092710) (lf 9372062967922403770396) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 120410953392339) (lf 9372081032898448162936) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107217) (lf 1157554860700041298) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 918841536971112478) (lf 909835981346619434) (lf 31337759285257)) (node (lf 16980091061) (lf 9298239963929923944478) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 1157516373229092878) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955257345633878072) (lf 7231871351402665394188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551960966121102983182) (lf 6420223621556246741008) (lf 1062960569982451786) (lf 10551960966121102983182)) (node (lf 1026932878649893058) (lf 8855419034664868462636) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523603999) (lf 1062938033081122842) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 882783596853936142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1062952877965025420) (lf 9371765728147973521432) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306960629963) (lf 9298140900131284402234) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528037642313) (lf 141300398063658) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 891797393312612378) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 110512261177481) (lf 3260741) (lf 7748524308352129875994) (lf 110512261177481)) (node (lf 8781505959783715618958) (lf 7895918118056491204636) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197523471) (lf 9371927884122838220872) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 1157533969039278148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82209907429036952849072136) (lf 3277179) (lf 7453367402570055188518) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 7379481342685233922078) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785941) (lf 1157533965012746248) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407239156768852) (lf 1157560360137310318) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50031738740763) (lf 1135024766928781398) (lf 135247849914410) (lf 50031738740763)) (node (lf 12819226783) (lf 9297996775047603634216) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 725164212334313492) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578660539) (lf 9002902897670079692812) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 160532187643941) (lf 9371783738148436525072) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135164195684672269221896) (lf 8855364992568851546158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 663585) (lf 141300532297764) (lf 663585) (lf 663585)) (node (lf 3383707) (lf 7305604288900155785236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42334217707533) (lf 3490125) (lf 9076897047244492931098) (lf 42334217707533)) (node (lf 11879686289) (lf 9297933718055750565916) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 9372026965513663807564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 909835987185123398) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 679963) (lf 878285499884830736) (lf 7748542329347709157414) (lf 679963)) (node (lf 67624193450011) (lf 7379535385880762466334) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 76968230133772) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298262528114529304756) (lf 882780300735184904) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 981886983952621706) (lf 7895891089861657165840) (lf 1062957271447568452) (lf 981886983952621706)) (node (lf 1564849) (lf 7527055302971760164908) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 1157554856539291668) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 9076897039547911536652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678582280) (lf 6346382606463792283672) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 181425459019851) (lf 9298276004821570879540) (lf 181425459019851) (lf 181425459019851)) (node (lf 9445732885817342951584) (lf 91270269976614) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473689) (lf 8707610881700160389140) (lf 3473689) (lf 3473689)))) (node (node (node (lf 918820095555379338) (lf 3408225) (lf 909835981346619428) (lf 918820095555379338)) (node (lf 64324987297813) (lf 7822338307344378200092) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948559) (lf 9298276023513268551766) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 111061479784522) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 116560313385109) (lf 878296495806578716) (lf 9003074048749571244070) (lf 116560313385109)) (node (lf 4094074925) (lf 9371864810638310735902) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 141296640262156) (lf 5973401625) (lf 5973401625)) (node (lf 1144050661371822294) (lf 9224038646573628030988) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 121508719730837) (lf 6420178585559972954128) (lf 1071965570348154950) (lf 121508719730837)) (node (lf 1663171) (lf 8855355984270085161004) (lf 1663171) (lf 1663171)) (node (lf 16980353229) (lf 1157532866709061658) (lf 16980353229) (lf 16980353229)) (node (lf 69827243663455) (lf 1125977980355772430) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 26941055131685) (lf 6862900447727854010392) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 8043681238323460374586) (lf 51132458688581) (lf 51132458688581)) (node (lf 974959) (lf 141298385092646) (lf 974959) (lf 974959)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 113811198713999) (lf 3506545) (lf 130849266532388) (lf 113811198713999)) (node (lf 12416639143) (lf 7379454321087469649950) (lf 12416639143) (lf 12416639143)) (node (lf 1089990970819895490) (lf 17247830049) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1153054011597390000) (lf 1108000967859552338) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84628054252200188107194376) (lf 1135014319756378152) (lf 1098987168514752554) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 9372080983420424912926) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 882794047180668942) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315055288) (lf 8707610877302113878028) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10671579279) (lf 6420241635954756255760) (lf 1062964968028962898) (lf 10671579279)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1098966830100152346) (lf 14967070879) (lf 14967070879)) (node (lf 1056893) (lf 1107963581577904142) (lf 1056893) (lf 1056893))) (node (node (lf 26941189349415) (lf 7896161310237346398232) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629957) (lf 9372026955618059157562) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 141300800765994) (lf 16040960235) (lf 16040960235)) (node (lf 3506477) (lf 1107970178647621658) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 109962438246537) (lf 3408201) (lf 9224263834251578359834) (lf 109962438246537)) (node (lf 3288719377) (lf 9297870667660967264284) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967755) (lf 9372062992111659581512) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 945863684692525124) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 97316511015049) (lf 3391869) (lf 8781532975879558823974) (lf 97316511015049)) (node (lf 16711622839) (lf 9297942726354516951070) (lf 16711622839) (lf 16711622839)) (node (lf 119311307415701) (lf 1071945231127920648) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104933028053) (lf 1126035155430883446) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194837147) (lf 1144046259834699888) (lf 7748524331441874059332) (lf 120407194837147)) (node (lf 516153) (lf 9150485872852442087464) (lf 516153) (lf 516153)) (node (lf 122610245066907) (lf 81366679298068) (lf 122610245066907) (lf 122610245066907)) (node (lf 9372081034555501002938) (lf 9076707888363561631756) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1324087980348211239) (lf 7600977371862391160848) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 9298140893534214635566) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 10805379108) (lf 1827025) (lf 1827025)) (node (lf 3293453) (lf 9076491719979493965844) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1207006484530167821) (lf 3227987) (lf 945847186716147748) (lf 1207006484530167821)) (node (lf 16174686353) (lf 7600842270470639566876) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 9298140911126400680014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 108862456528966) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704687637) (lf 981891930814890000) (lf 945847188192903206) (lf 5704687637)) (node (lf 16845873339) (lf 8043618172535514284062) (lf 16845873339) (lf 16845873339)) (node (lf 122609976631495) (lf 88520081621004) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827109511255) (lf 1071931485487693832) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 51129237069837) (lf 9371630615761105649680) (lf 1126007667170279492) (lf 51129237069837)) (node (lf 1548465) (lf 9371729710346070769708) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 1157560354097512468) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 6125012664882062114830) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828759099802173576) (lf 7379400274593406222360) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129207314784459) (lf 9371783759039157452854) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990891) (lf 1157532867514368038) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 909808493555695636) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171471) (lf 3514795) (lf 1071965570347876388) (lf 1171471)) (node (lf 16443187381) (lf 9371864809538799108124) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 9298239996915272777818) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913600174) (lf 1071967769371164705) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14429905049) (lf 963877533110681628) (lf 9076897053841562697766) (lf 14429905049)) (node (lf 8389107757) (lf 8043735266125826129950) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 1107974028415385612) (lf 8120901705) (lf 8120901705)) (node (lf 1144050111280234678) (lf 8707556834106585333772) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8117414157133615939732) (lf 7526983229984559317008) (lf 9003074066341757288518) (lf 8117414157133615939732)) (node (lf 178125984563269) (lf 8043708252224643252268) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087639) (lf 909811792090505242) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711701987074490430) (lf 7453232281387094294542) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 59926403915789) (lf 8855148807692109463576) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9298077849736501100602) (lf 59928551661581) (lf 59928551661581)) (node (lf 974887) (lf 1071947981584711718) (lf 974887) (lf 974887)) (node (lf 3424553) (lf 8707809040083765051412) (lf 3424553) (lf 3424553)))) (node (node (node (lf 783713206245908618) (lf 3309941) (lf 1108019656671526948) (lf 783713206245908618)) (node (lf 1499303) (lf 6862963501421172195358) (lf 1499303) (lf 1499303)) (node (lf 46734814781461) (lf 1157502079175065608) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007283) (lf 141303082745960) (lf 2007283) (lf 2007283))) (node (node (lf 101715094446217) (lf 981891932828155950) (lf 111057654333482) (lf 101715094446217)) (node (lf 4228309039) (lf 7379481348182792060968) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 1157536164438687758) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979451) (lf 76972793610252) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 7822194185559232315408) (lf 1126015363751673938) (lf 1318945)) (node (lf 963883583378350274) (lf 9372080991117006307372) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587343) (lf 1125988427864424474) (lf 17114587343) (lf 17114587343)) (node (lf 2105597) (lf 8781541969884674048014) (lf 2105597) (lf 2105597))) (node (node (lf 61026049810447) (lf 9372026936926361485336) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898132676) (lf 7600977402648716738632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 10805379114) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 747682207518474266) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 22541666230281) (lf 3440961) (lf 945840589646413850) (lf 22541666230281)) (node (lf 131403519221903) (lf 6346391615862070296604) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523139655) (lf 9150512912042392404040) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 134148203560993) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 3449251) (lf 91266444771366) (lf 1187857)) (node (lf 3825655833) (lf 7895981169550786134046) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 1157509775756574728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 141303753916520) (lf 2056435) (lf 2056435))) (node (node (lf 32437673631771) (lf 1080973874818842696) (lf 115455700910122) (lf 32437673631771)) (node (lf 12819325111) (lf 7822230227550390878248) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 1157554856136638478) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140467) (lf 7748515293456293724172) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319071) (lf 7379481334988652527632) (lf 1099008059235991656) (lf 1319071)) (node (lf 48933166964805) (lf 9371783754641110941742) (lf 48933166964805) (lf 48933166964805)) (node (lf 778321) (lf 10804871204) (lf 778321) (lf 778321)) (node (lf 3318163) (lf 8707809036785230168078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403045515) (lf 3162443) (lf 8781596019677272358938) (lf 10403045515)) (node (lf 7583703081) (lf 9371702679952213475356) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 9371900864724097204300) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590605) (lf 1157555959272161348) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559497) (lf 3539325) (lf 7748524314949199642662) (lf 114910844559497)) (node (lf 16711622825) (lf 7896017198347805163550) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406036) (lf 639588115115261964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 1107960283042971656) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407194820747) (lf 6198790635077291409424) (lf 9076707919149887209540) (lf 120407194820747)) (node (lf 466993) (lf 8043735271623384268840) (lf 466993) (lf 466993)) (node (lf 138003407790235) (lf 891794094777704468) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 9224317869750525509644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12215238823) (lf 9298140877041540218896) (lf 12215238823) (lf 12215238823)) (node (lf 972891882211819656) (lf 9372062977818008420398) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105565) (lf 130852689133604) (lf 2105565) (lf 2105565)) (node (lf 3408145) (lf 1107966880112738324) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479093899) (lf 3473749) (lf 108856349114404) (lf 112710479093899)) (node (lf 16308986039) (lf 7600896313666168111132) (lf 16308986039) (lf 16308986039)) (node (lf 7583965261) (lf 9298276019115222040654) (lf 7583965261) (lf 7583965261)) (node (lf 8523735119) (lf 1157559257941311558) (lf 8523735119) (lf 8523735119))) (node (node (lf 99516339658901) (lf 878297595049787416) (lf 9224317884044176670758) (lf 99516339658901)) (node (lf 16845856923) (lf 7600959365160463040542) (lf 16845856923) (lf 16845856923)) (node (lf 14967038151) (lf 891789696731193356) (lf 14967038151) (lf 14967038151)) (node (lf 7986667575) (lf 9076437672385918910476) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 6862891436130552741904) (lf 9224281872839343685702) (lf 86322065875085)) (node (lf 2105529) (lf 9297996777246626889772) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 747686059164614682) (lf 14832853205) (lf 14832853205)) (node (lf 9445872513900345000124) (lf 882783596853886990) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101166882300040) (lf 8855139800492854706200) (lf 101166882300040) (lf 101166882300040)) (node (lf 8634058124478226456770) (lf 9150566945342316298294) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906676933) (lf 909818389160312865) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 1125981278890704916) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1216014782356914191) (lf 3342701) (lf 111057654333476) (lf 1216014782356914191)) (node (lf 1499191) (lf 9371927859933582409756) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 9298276037806919712880) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 1157562556744679498) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14362787992) (lf 878297595452440606) (lf 107759119401002) (lf 14362787992)) (node (lf 16980091067) (lf 9298140884738121613342) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 1157509776159227918) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943288) (lf 945832893064970252) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915343) (lf 8855148803294062952464) (lf 9224480031222948347974) (lf 52228882915343)) (node (lf 125908377215173) (lf 8855401020266358947884) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604055) (lf 88521021653018) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 9002758783581515202574) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103365905588364) (lf 6641584554839210524696) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793849541) (lf 8043735281518988918842) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121032777) (lf 1157562554328760358) (lf 8121032777) (lf 8121032777)) (node (lf 3195179) (lf 9076870022348193775636) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1188989886728896521) (lf 3547567) (lf 7748515301152875118618) (lf 1188989886728896521)) (node (lf 1071961176731410598) (lf 7379409283991684235292) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 52232104534031) (lf 9371909869724328706120) (lf 52232104534031) (lf 52232104534031)) (node (lf 1639378441399271468) (lf 137447141097505) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 26939175854089) (lf 3187075) (lf 1107976775717437478) (lf 26939175854089)) (node (lf 8120639541) (lf 9297933719155262193694) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530389) (lf 882794046778015752) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867061) (lf 1157560360003092588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 1135020368882270286) (lf 129749620686890) (lf 50031738724379)) (node (lf 12819292335) (lf 8043618178033072422952) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 1107974028549603342) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578857179) (lf 891789699013197836) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 29140078370853) (lf 9371765723749927010320) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120437257) (lf 9371846805035894243374) (lf 44535120437257) (lf 44535120437257)) (node (lf 761889) (lf 141300398063652) (lf 761889) (lf 761889)) (node (lf 3482023) (lf 1107963581578412046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 3293515) (lf 1098962979259219994) (lf 1155085)) (node (lf 11879702673) (lf 7822194192156302082076) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 9371927886321861476428) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007368016167084) (lf 1157560357318737988) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 9002902911963730853926) (lf 7674638256168252833928)) (node (lf 67624059232283) (lf 8043600158137004769310) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 693631310643806220) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 9076545756577952743432) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 981871590655615114) (lf 7526956208386795044880) (lf 9002956971651933814852) (lf 981871590655615114)) (node (lf 96718788214909369626001440) (lf 9372026945722454507560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029609626) (lf 1157540562887917588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 1107962482066784268) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241161) (lf 9372080975723843518480) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 9371864822732938641460) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 137449758998564) (lf 1777825) (lf 1777825)) (node (lf 3522833) (lf 7453232284685629177876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112711552868493) (lf 3539291) (lf 130849266024484) (lf 112711552868493)) (node (lf 16241868982) (lf 9297996768450533867548) (lf 16241868982) (lf 16241868982)) (node (lf 7583965201) (lf 9372026969911710318676) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 1157562556476244038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 98966516727957) (lf 981891931351760920) (lf 1107976775717945382) (lf 98966516727957)) (node (lf 4094124077) (lf 8043699237328807100446) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 945832893064945676) (lf 1777753) (lf 1777753)) (node (lf 136905775308983) (lf 7748299120674179547148) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121506572230797) (lf 9371648630159615164432) (lf 9076743949046417866822) (lf 121506572230797)) (node (lf 9445588753034933305504) (lf 7822338316140471222316) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832804045) (lf 141297579278362) (lf 14832804045) (lf 14832804045)) (node (lf 69827243729007) (lf 1071934784022020110) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 163831125213227) (lf 6346391613663047041048) (lf 163831125213227) (lf 163831125213227)) (node (lf 8634058124478159274122) (lf 9298276005921082507318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974953) (lf 945847192018108454) (lf 974953) (lf 974953)) (node (lf 3178789) (lf 7748524305053594992660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 96216999387275) (lf 3441009) (lf 1108000964973576228) (lf 96216999387275)) (node (lf 12416639143) (lf 9372080982320913285148) (lf 12416639143) (lf 12416639143)) (node (lf 8929206034056162730178) (lf 88520082333708) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107185) (lf 1157555960211685458) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48932092846101) (lf 954870333990141982) (lf 945864778902454314) (lf 48932092846101)) (node (lf 12684992669) (lf 9372026940224896368670) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 88520215838734) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554777) (lf 7305658327697637818380) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10551960982613844549658) (lf 7379454313390888255504) (lf 1071967769371410506) (lf 10551960982613844549658)) (node (lf 1026937276696404162) (lf 9298140892434703007788) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14967070935) (lf 1157554856941944858) (lf 14967070935) (lf 14967070935)) (node (lf 9445881518900173848766) (lf 891790796242894862) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 129754989961356) (lf 8043618169236979400728) (lf 129754989961356) (lf 129754989961356)) (node (lf 121509793849485) (lf 9371927876426256826426) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 108856349114401) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 945840589646364698) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 110512261243017) (lf 3293509) (lf 891797395594592282) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 8043492070646436053020) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61029271330831) (lf 9150666034429723279432) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104127639725) (lf 909834887673495620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82209907429036952849055752) (lf 3309947) (lf 7748515307749944885286) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7527055295275178770462) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 909815644542287880) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955171892) (lf 1157562559160598638) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 6107389979) (lf 1080983770423492698) (lf 137447141605418) (lf 6107389979)) (node (lf 17114325167) (lf 9371783751342576058408) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139083) (lf 88520618442772) (lf 138003542139083) (lf 138003542139083)) (node (lf 138004481663163) (lf 9076689873965052117004) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 160532187676709) (lf 7600959357463881646096) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877768) (lf 9298086850338686091310) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 111061479538724) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211529) (lf 693635713455046676) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217805837) (lf 3440975) (lf 9224480007033692536858) (lf 42334217805837)) (node (lf 16174686381) (lf 9371720694350722990108) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 9298276018015710412876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007367613317292) (lf 1157536168196784198) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 878288798419763216) (lf 909818391173873702) (lf 1220629)) (node (lf 67623924883483) (lf 7527109338470707314718) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441748167) (lf 88520081571852) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298276040562678857908) (lf 891787499989942280) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1286173) (lf 8043465042451602014224) (lf 1071964470836527172) (lf 1286173)) (node (lf 1564833) (lf 7600842279266732589100) (lf 1564833) (lf 1564833)) (node (lf 6241869909) (lf 1098959680723755028) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792886373586534460) (lf 9224479999337111142412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89464347826477860678565896) (lf 6420169582758764707864) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416455883) (lf 9372062981116543303732) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925349) (lf 141298384584742) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 9002758786880050085908) (lf 3490073) (lf 3490073)))) (node (node (node (lf 918828891648401546) (lf 3440993) (lf 945864778902454308) (lf 918828891648401546)) (node (lf 11363716799950966136852) (lf 8043699236229295472668) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 9372062999808240975958) (lf 14027448465) (lf 14027448465)) (node (lf 140203773255855) (lf 141300801011786) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 116560313417877) (lf 900827138327379996) (lf 9076861025044543668262) (lf 116560313417877)) (node (lf 4094074909) (lf 8043708244528061857822) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157554856002420748) (lf 5973385289) (lf 5973385289)) (node (lf 1144050661371822262) (lf 693631310845132812) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 121508719730829) (lf 6641539514444890226704) (lf 1098987168515031110) (lf 121508719730829)) (node (lf 1728707) (lf 9150503889449974857772) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 891797393312587802) (lf 14832738461) (lf 14832738461)) (node (lf 69827243663423) (lf 747675606287958030) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 24741897609229) (lf 7379409281792660979736) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 9150485882748046737466) (lf 59928551710789) (lf 59928551710789)) (node (lf 909383) (lf 1062940778772611105) (lf 909383) (lf 909383)) (node (lf 3326245) (lf 9076689878363098628116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 96217938911371) (lf 3539313) (lf 134148204068900) (lf 96217938911371)) (node (lf 16577405111) (lf 8043537107742221467678) (lf 16577405111) (lf 16577405111)) (node (lf 1089990970954113218) (lf 141303082745889) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 1157560358258262098) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876937) (lf 963877534184423468) (lf 1107994367903711274) (lf 10268876937)) (node (lf 4228341807) (lf 6420241649148895789096) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 891801246435426318) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153058410180837560) (lf 9076545758776975998988) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14966579355) (lf 6862963493724590800912) (lf 1071972167417921618) (lf 14966579355)) (node (lf 5302198343) (lf 9372026947921477763116) (lf 5302198343) (lf 5302198343)) (node (lf 14967038159) (lf 1157559254988521498) (lf 14967038159) (lf 14967038159)) (node (lf 1056889) (lf 8781532962685419290638) (lf 1056889) (lf 1056889))) (node (node (lf 34637770743847) (lf 9150548914451132366872) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793800333) (lf 9298276008120105762874) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 115454224187425) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 747682203357724698) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 109962438312073) (lf 3424585) (lf 909811794104107034) (lf 109962438312073)) (node (lf 7583703087) (lf 9371657643955939688476) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 9372081006510169096264) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057823917) (lf 107762944901188) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 3416479) (lf 9002893904764476096550) (lf 114908697059465)) (node (lf 12416622761) (lf 6862999530218191224862) (lf 12416622761) (lf 12416622761)) (node (lf 121510330671253) (lf 1157555955245629448) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 1157562559697469558) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102814874558603) (lf 1144050657881211000) (lf 891820485338775620) (lf 102814874558603)) (node (lf 516145) (lf 9371846801737359360040) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 88520618491924) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034554964132026) (lf 945832894541742092) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 100617059377319) (lf 7822338300747308433424) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 9371927869829187059758) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105567) (lf 17247830052) (lf 2105567) (lf 2105567)) (node (lf 3326221) (lf 891794094777729044) (lf 3326221) (lf 3326221)))) (node (node (node (lf 86321394720907) (lf 3277139) (lf 91266444738596) (lf 86321394720907)) (node (lf 8855234388183685070992) (lf 8043564128240474112028) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092016033906830) (lf 9371927887421373104206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 141300532576326) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 1135014318145765392) (lf 8707809049979369701414) (lf 29139004497941)) (node (lf 138001394393243) (lf 8855274911780210950174) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038163) (lf 141296639754252) (lf 14967038163) (lf 14967038163)) (node (lf 8121147479) (lf 1107960283043528712) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 5829873768000938803216) (lf 9224480030123436720196) (lf 85835946946058649289785356)) (node (lf 1548449) (lf 9371765739143089799212) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 1157562553120800788) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180253) (lf 7305604285601620901902) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101166882300070) (lf 7526974227183351070744) (lf 101166882300070) (lf 101166882300070)) (node (lf 120410282221707) (lf 9371846809433940754486) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925315) (lf 891803990382395425) (lf 1925315) (lf 1925315)) (node (lf 3440925) (lf 945837291111530516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 25840603766799) (lf 3539297) (lf 1098987168514752548) (lf 25840603766799)) (node (lf 12685058197) (lf 9371873816738053865500) (lf 12685058197) (lf 12685058197)) (node (lf 16174948553) (lf 9372026973210245202010) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788145326) (lf 1157555959674814538) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14429905055) (lf 981891931620196380) (lf 9224480013630762303526) (lf 14429905055)) (node (lf 8389107741) (lf 9298113863140357341214) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1157560353560641548) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393833) (lf 8781343810401557757964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8117414157133615939724) (lf 7600770206279531741200) (lf 9076861042636729712710) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 8855364991469339918380) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087631) (lf 909815645750247450) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889967) (lf 7748380186566983991310) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 90673421238059478307651596) (lf 9150296712871999160344) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 9371864826031473524794) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 581671) (lf 1157555957258895398) (lf 581671) (lf 581671)) (node (lf 3457321) (lf 8781596016378737475604) (lf 3457321) (lf 3457321)))) (node (node (node (lf 927828394321764490) (lf 3342709) (lf 1126035154961088548) (lf 927828394321764490)) (node (lf 16577388711) (lf 7379472335485979164702) (lf 16577388711) (lf 16577388711)) (node (lf 64327135158293) (lf 725157614459142152) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846348531) (lf 141303216980072) (lf 16846348531) (lf 16846348531))) (node (node (lf 119309428007049) (lf 1144021519950659638) (lf 1062960569982205994) (lf 119309428007049)) (node (lf 4228309023) (lf 7600842277067709333544) (lf 4228309023) (lf 4228309023)) (node (lf 52232909905995) (lf 945844441963970574) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731871803) (lf 1062926485121482764) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 8043555114444149587984) (lf 9003074072938827055186) (lf 270367)) (node (lf 113263121064130) (lf 9371756733043346669614) (lf 113263121064130) (lf 113263121064130)) (node (lf 14966972575) (lf 1157562553523453978) (lf 14966972575) (lf 14966972575)) (node (lf 2105593) (lf 9076689875064563744782) (lf 2105593) (lf 2105593))) (node (node (lf 34637770711055) (lf 9298275989428408090648) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 8855355999663247949896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250187) (lf 17247830058) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 8707610884998695272474) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p29868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c3de889d02821cd4081852b1796142c92fc50d1ca549763bd877f17a20a540c187b101e1496692b80b7177a18043bd877f17a21e045e6877d17a61dc42d8834d0696496452181810a8a0b7c92a8737064e0a4c14a889d114a2c2c4f6878b0f2221b43e1866b028a112c227802f177e263c00b80aea4b3495c05b87810efa2e04316862f177a18043bd877f17a22f343b892590dda220c442888b0f161e343c8889d10de1edc92e89ed030603d40029251131e08a4227866aa4bb1df43bd8bd30ee203240638bc5175614f492dc2d90e6d496614a828f13da031c5d55257a48a1e043be8b810c5a18bc3bd85a7069a0d0492b9259148601440b05259977a18043bd877f17a21e045e6877d17a61dc42d6834d068e151416f873724aa22741938293052a1e2c58589ed10da0404335801708962efa92bc77b0efe2f443be8bd30b5a169c345868d094e2f1292ac2df0a8a1bb439b888324a7227c44e52518b620d341a5804f015d493e92683608f9f1e0c3e78196a49b20643eb8196a4971f5440bc851102d49165c0877b11fe1a242e147f78fee490e44388a0a47f1e4c3dc4bbd8ef61dfc5e887810bc22f325c0c77b0efe2f443c08bcd06960d1c19c85f5177a2e042f78b0b037e069c91dd1a104252e065de85f90bea2e0473f4bbd8b6e1dfc2de877d0bee2ef491f86af0bf21dec5e88781179a16c42d3859f06960d040f3863707fe485c24b8bbf0a5217b45e58dab9d12395c2838e689a7b34f436f8d32970346845c04bbd8ef61dfc5e8877d17a636ac5de8bab0d1e16dc2de86b10dae17d491d4dab8bf216f42db87810efe1df42d885a706960d040f3863707fe36ac25086ae9b5749146d54bbd8bf217d42de85b70ef623fc3bf877d177a1abc9228e93233a2e025dec5f70bf21df43bd8bd30b4e167c1a08339019a290c92182c90a5e2ef45e59249821e491e37f8d7ea48b02dc2fb85bd0ef61dfc5e8877d17a616c41a6834b068e0d0419c868d0d1e2f145d580cb019a093c4f68a430592060c14a84e10a8a0b7c08181410f7a1e2c3d880f5000a490c05781c7131e001c58552438ef623fc66252418752071c5df800d161548fe1a38341247b0994125523b9d32175474952399c02335c0eb8da297031dec3c08bcd0b62167c1a583390c72084c21d8b810c8a2f0a6d5ce0919b61dec1a583411b56079c0eb8b3ea4571a1491552378d0e0b1c12752358b72093a09ac027026948ce3c0877d0bea18b2918c7810ef617ec32c522f858e04b2916c175025d48ae3be877b0e3214943c3522989860e0a913c0270005489612a8196a4471534090815e94570c2c092817a859f28ac16982cf146928ae51582dd149d15763bb84d30aba165a1c1c353070548868fe8144a413167c3bd9208a43f0ce42cf817aa43b047c001521b8046015a90cc18905ca0c1c1a74cc58046000a33ac78108be19d2661ccc3198a0d3a90bc3630a9e0ffa90ac7810ce9484e402832ea41b114c90685b4958f2b1c031806115292b1e563805f171148461a8836e9007200c197520f8cee1b5a906c39d086d482e1a98002a41310dc21e85fd0cb5481e341824ca40b170400152038046014a900c79310bd47fe3c68884a3fb165c3de889f10a9134629b84d08fe3227c3f844d18aba13428fdc1890aae01440af44d189a2119c2cb848510aa227c421485b8f22216c2cb483590ba20d2401c803115322ac45451f989e21bd26c7cd8f1b1a0d3a8fbc5a3075147d62fb863484f30b0c13c91f38d0e093a8f8c9e10d1e277a65bccb9196e0d3a8f7c2331b630ba40f34daf9b5e36c41a751ed828a09643df91eb910e1fda8f4c67f0b85479e1748233069d47961b183a8a3c717dc2e151e18f22202a68dcd191a360d3a8efcdb51b6e0d3a8e7c351239d348668f8d21069d46e61d891b9039d477634385c2912f214444b51d785be475a8edc75f0db91ff645587fca3b317ec2e1437d86a60df23aec7730eb9475e3ba8545065e051440291d5913e1ef28e9c7790cd24746197887110e62022588cb11104d473e24c84749127220444951cd8d06170a305c60b0fca21864478860a32b46e41d94b138fca2c463c188610c1d2c362d8834d0696013c05547e98f021dfc5898b0d0bda2c423c3c1990f021df43bd834b067246542fd86870e321c6c27c82ab0cb2196c20281f3041a10c421687870bbe37ca3c3c1d10fda1e1c41783b50bbe38da3c2c7850fd1472e07b80d08f131e243f751c9876a46e40e847a191221e828e3c5b10b3e148421b84c301d120ae440882aa32b46542ec8d73016a39ba3ebc7890fad47160ec91c3832e47068df87e49077204441d484190a2210241fc869107d46563429194a37f223c3e751a5813200840404b3b8f021df48d28b3aa37b0f5c1d991bba35a0d728dcc7ed236f214441751b59b5606b474151b38ba639fa8cac5d90bbe46548d58e44a3630f5c8d7c3b306c246b64138811911e20428d5c77f0ef6130436a51a98b62167c261838301d210ec8d3c079000546963c0877d0c0e18245d04b3b9676180c59c51a3827200f28d0c5bf2339467e0ec8da8a33b0084001519b87ae0d823f4c7e9039d466644087e89cbf35cc72f85091cdd465e2df85bd098611da8cac5dd0bb23a528c9c6070c1231723ecc8910fb1464622582270be219a28c7c37b0745) (ReplayFast.packedGroup 6 0x376c6d181ad16622ccc5848afb0a820b54147873704af1fdc12b52658006498e011921ea4b3132c36a525181ee039a63bc9ed072231da648c1c7163d30d63c0877d0ef630d46488c6aa4971dfc3be867d04c61ac2922ca4316f949062f98b2ea3db38bc1eb8e64a3af17bc58f51a18efe1df406480c70d6532563be877b0efe31b43c08c6b0b6216b41d48c1f0bda002464d4c918c0e2df261ac7810ef630d263bc38b1c7d30e614a9254986b180c3048b76980739842838e9a977b2c841ae4b5b86c22c8692581948f271e4c3d749a183563752451c007193518de4518a4311461dec3bf8c390efa30ec3c08c3506960d1c5ad86051cfa17b42f78c031642071c002801524721e043bd8c351342113c451877d18762d6c3028c7705ba088c3b8802f00ae2ef404b802500461e9c31b878b113a1cc2613d19d042530963bf877d0b5a169c35886b30cf612925efccc502b92f362d8834d0696016c02c802101592f160c091ec9783134c3764bbf8bde3a0a451c8a317252ebe04492271a192e4e3be878115ab18cc52ec34b0682079a4f9c35d1217492c0c948a38efa1e04300877b12161dfc61c8c3b186a1dc42d3834d068200bc4518005177a2b545d782d9051e2cfc7048e8318f617b42f78c031642005400b89a113e608a422784e1012e1e9c3d487ab0f161e343c7889d0f66202439b873101ea0cbc2a280b7056629740ae921d17bd2cfe3c0877f0efa171435885bd0c592b56017877d0f0218cc4518005177a18043bd8c350ee216c42cf834b06722b542e2862d246617dc2fc8b3f14ba012c4d081850452113c04b91a10f5a084c21d87911726309443a86450ccd2b56017877d0f0218cc4518005177a1dec485877f187230ec61a834d068e0d047418c7b04ca17b42f780b718062c8400a8017000626844f98023004201141148295243e35dc6868a5d23ae059456a4bbd8efe1dec61c877d18760d1c1a0868b0d1e1a345d78c2704ca02dc06680cb14ba27cc0c0854505be0514270829501ea2c2e3de889f0f61228e3bf877b18721df461d88a30d1e2c2c5d748a38efa1e043bf877b187230d41a58347038e2c842f78e830b8a18b42de85f70bf21ac474488a3004618da59fc77b0efa30ec3b885a70b3e0d0419c81810a8a0b7c39b88a50f221f0c0a18103059214bc5ef810f185d228e3be87810c6618043bf877b187230ec61a87710526089c2f78b3f009629742a282df24aa1cdc2c888a30cd62eae3c78870967f1dfc3bd8c390f0230d42f78227052618043b885ad069a0d1c4d08055089e19ac437878d110a1bb426c84e1184e27cc066810096171df43c08633005e1dec485877f187230ec1a383410d161a341328c27016e03340658a5d13e606042a282df028a138414a87bd0f161ec407a8b811642001c4d08ab38082000a31bc6f90ef61df461d85a70b3e0d0419c82c90a5e2f7c37f8c2e8c6718dc2db863294870d2c1a081e893db3254648838919351ade3768399111221cc41046b38d6e16e435948ff8f261f8a371c77b0f022f343be8bd30dc61dfc5e888ff177e17b49208e7c91ff16c452180050b5a23fc1d3498fa33a02b247fc9ed0ef623fc5e08a43000a16c41a6834b015e49944c749eda48a1dec3c08bcd0efa2f4c47f8bc10c06290c00286e30b620d341a580230042487c0568d071566263c0308bc306f603a247fca43000a16c42d691e50ef61e045e6877f17a22eac58585ef0526290c00286e30efa2f4c47f87710b6216b42d3834d068e2f1434684d90a7a1bb4441878b10862ef43028b3f24a2263c00389ed020202dc244835924b12ef63bd877f17a21e045e68bab161617bc5de52458ef623fc0014bab948600145c0c34b068e071a521c77b0efe2f443c08bcd06960d1c92285ef1616071c3bd8781179a1dfc5e892450bde2c2c5c08bab002e00544f6898f030613842278a431782498c932c77b0f022f343be8bd30c061b8c1a5834119ae00d49334a438ef61e045e6877f17a249142f78b0b002a263c00b89ed17562e0437188ff0b62169c1a6834124ca1004934926b167e00c4521926f82be49b60158002a4d71b8c1a5834103e149a63be877b17a61b8c3c08bcd06960d0466b860524cf07c459f52658ef61e045e6844f0efe2f44270818324c700bc930c0970f521e343d980f2a4bb011c0015245a48a2ef292cc3fd0806495e0128002a48b1dec3c08bcd0efa2f4c920c6031782181459f86e311fe0d2c1a081f1179701240014bbd8dc639f25d5c293052a2c2c00b89ec9703089c1148b0b002a263a371c77b0efe2f443be8bd30ee216b42d38341067218045de8b810b72171c2e286d718ea3a1c74186e30d1a1a3c3708bc5175612b406680b70196290c12789ed0a8a0b7c5e580f50f621e2c3de889d02821cd408186f905912f2e3bd877d17a61dfc5e88b81177a1714741868d178a1a3c5d585c70b5a169c25680cb13da16c41a58347000a49025c0cbbd170218043bd877f17a21e045e6877d17a61dc42d685a70c5e18b49228bcb0b16164426c84dd09c22f145df89ed06c6128c252868b0192290c16f8737113a03dc3c5925110da263c114866a979749143c0877d170218b4300877b0efe2f445e987710b5a169c2cf9257016e4964345868d0d1e2f145d584a3019603341f489ed1486060c2a282df24ba)) (q (ReplayFast.packedGroup 6 0xd2c19c805d03f208345d14d0d8f021dec2d892090cbd31ee0c180f5012e21263d988870f511efe62780cd17651e463c888488f2b00bc3c0877b0efa31ac48e877f18d21dc42d885a7069a000c3ca80210046009463d80b7243e29ac57781810a8a0b7c4f687bf0f861e343c88845114a339c1348c910e6e1b8c16a860101ba0ff462983590942134c2448c4e99cf1df43bd878118d61dfc634868d0d1e313c0658bb28f2b00bc3c0877b123a169c2cf834d06960d1c1a0833900060084011802518f6487c5358aef190e09a437180dd18a615a43ca8109020e317c5fa852f0f0e1c5c13e820d19da477c5d1865b0ff307f46ef47958efa1dec3c08c6b05be15140c0877106820ce40a187bb0f861e543c887c7114a05bc39982f90df20b245fa42698efa1dec3c08c6b05be15140c087710b4e167c17f826902861eec3e187950f221f1c452816f0e66158c37c852f18bd09a617f877b0efe1e0463482890efa31ac16f85450ee2169c2cf810918be14bc37c87870e6609a444d88ab0ff132463be877b0f0231ac16f8545069a487c577877f18d21dc42d3859f1aee3434084816518be14bc37c87870e66378444d827d0f2a1b8c3fc828904d1321e3bd8781069a487c577877d18d624743bf8c690b5a169c2cf868b0d1a1a3c6278bb3094e1a2464380e908ee09f4120852f17ea1e1c0838d48990f1dec3c0834d243e2bbc2d8859f08da130c62f8437021231146738d61081a356a63dc77d0ef61e04635877f18d2169c1a683410046011c022815d0c6e18cc16a8b7701921824627868d1d1931de3048e8c989347f40a14c0f8f021dec2d885a7069a0d2c1a083ff077e00a401583bb18be02ac0af921f188a26ac5358aef00c204246734bbf90ba1eda5dbc02900052c363c0877b0416196a57dc5f50cb12bce71f8e57081639fa500c2850dad27b616f81448f331a3c92d440798ee27b470a838d1c410b4e3bf877d0ef616c42d6859f08f20b4c203868d0f320e9450085c50d5e19dc33d8b81099a214c71f8e2119363a1c734838b096a303a500c5ad0b620e943c0877b06960d1c6518e2d1c8e0e2c60c8bbf19211e66203868d05a6389c23c85b10b5a0e8c3cc8e83123f174472347998b62169c57d88a301ee006c58680990f31228e3c0877f0efa171435785bd0c5d214e3c0877b10a617b492048538f021dec8eb8c188a0317bc451440785a6101c71385010ef61dfc48f84790b62169c3ccc3ff0b0f169c1a6834124de0342280c77f0ef6247c713925d08f20342203c4070efe1dec48f82d31c4e14f405b85b10b4e0d342808a6d05be000c2c38af301ee1e641ff80490086480c010921e8b0f1dfc3bd85b10b4e0d341a58853000a28041ff802b0b0e0eec0148ce7189202ac03089ac94031dec3bf878118d200bc0248043028a2dec4d687c10446113c04b878f8f1e1eaa429c77b0efe1e0463487710b6216b42d3859f074a307426b844b0f320ffc0178021244210dc2b58c488f331dfc3bd85ad0b620e9460e802b0b0e35546ad838b190d161e081877f0ef60d341df802918c6487c0848af28a031dfc3bd891f0b62169c1a683410006011c1ff802b02bd101e3bf877b0302060c5368a012342031c63d8693176d0b4e71384790efe1dec2d8834d06960d442e383f906de101c1698183030a28044d68013015d0b4e3bd84070efe0b4c26d8a0106a211e42e3836f0b6216b407b83a689a322ac3e342d38efe1dec203878118d2389c1f4835906a214f43b885b10b3e0b4c28084d10f32165a268ce2706a20d641f4840705a60fe42d3834d0682161c429815f09a1214e3bf877b0b62167c4298c6318ae2bcc2b58c49244e10da62bc1270005214e3bf877b0b62167c2af856318922bcc8d3843689a314f405b877f0ef61dc42d3859f09a2318c295852f08ca1be424287351087490c42244d188f202dc3bf877b0ee213442b18c5715e6036c06847998886113c62489ad086e1e0e03880028a0314f405b877f0ef61dc42d3859f10a6215442b87950f161e343e387bd108622743d98489090a1cd434984650df22edc2948c630dfe142c283850117f205046b08a6d0236031c5798a0102de0c7407842d38efe1dec1a082df05a60b745368bf916f648748fd440788f2171c71383f907d20d641e8853d016e1e043bf877d0ee20d2c1a0868d09b2122442188450f161e3442a88a10e6e0c9416f82dd080e1abc2de840983ce18ba203c7711c8e398466d84070762209c3c187990079101e20384090b2d389e23c8e2724b30d449334e27a4d21df43c0863305aa18dc3bd85b10b5a167c1a583411c4e16ec1d192590d1a391c716835b03ce000c01280211cc2343421b840d181149662d885ad07461dfc3bd9259183a178c7104e2785aa1df43c086370efe1dec2d8859f0c5a48cc2fc843524d61a3462492591c2a389c2058e18a4e30114001526b8b62167c21a877b0b5a391c7168e931cc20d6c20583a3181149a616a863708f21e043bf877b0b6216b448e8c690d1a499c716835b07463062933c5c706e149663bf877b0b6216b41ac835b074630726d1c5d11c852cc62618472961303d4585814495f71dfc3be85bb0b821aba3fbc77f0ef6496216ac2d50cfa098c2a0c27d04950b5634580b70c6e1dfc3be877b0ee20d2c1a38263167e290c61a81bf1cfa) (ReplayFast.packedGroup 6 0xcba048c341067217fc164408f8ef61e04134834b068231dc3be877b0f0231ac2a28181011e1e2c3de83470ee21dfc634889d09a618043cc8bb306820b7c39b868b04ca02dc4f6868d189e0e54134891d0b620d341a581d3006226ac055800301220da460744d384d21e043bd834b068e0d0419c81f116ee134c2ae8cb703b232fa2aec4d30ef61e041348341069607c45bb81db03ba3622269c77b0f0209a41a0834b03e248e45bb439584d21e043bd834b068218dc1ca81f116ee30d401b8cd6872b1df43c0826915a905ae6078002818b18042d885a706960d0401581ed080230d431b40918efa1dec3c08c6b05be151413487710b62169c2cf83410672009c01484010c0218bc39a85f70a5e0b246ad408f8ef61e040c082690efe31a42d8834d06961ec404789fd09c20a540798005015e26ac0038394811f220c134877b0efe1e0463487710b620d341a5816b18a6134c04789ab015e2f1407b8011165e0a4c66a8d330dd604e4585408f8ef61dfc3c08c6902d6314c269808f176621543e4877d18d615140c082690ee20314360831d05260a2459786e30aba036407b8aef0ad2165c0b98091011a31f2360c8830ef61e040478bb30efe31a40b58c5309a60314402877d18d60b7c0c08771065e1e5467386e90d821b8c06c8aef05f209045fa4795900a06043be877b0f0231ac16f8771018a0cbc42a855d069a0d1c2d68101010e1dec3c0891d003a000c3bd877f0f0231a4269877d18d615140c082690ee216c42cf879515de15a41808597174611242228637188a303c03d83bb073e10da3cac7810ef6167c1a680d90dc60bd417e8bf5174601dc515455d869a0d1c2d68101000a1dec3bf878118d2134c42a87a70efa31ac2a28181123a1dc400b8c19089a165c2ae80950ad2317c02e8aef18ae487a0b5c77b0f0220143be8c6b05be0604134877f18d21dc42d8834d0696036c06e8aef0dc60a2417f832f02d603dc05789ab044a0e565c08b2e82d71dec3c0808f17661f240c082690efe31a42d885ad069a0d2c1a38101018a26ac0558bc500ba34cc66a813902d5031613487810ef608941108b2f23de2dda047c8050f921ec43be877b0f0231ac16f818104d21dfc63487710b620d341a5828f0f2a27f4062858509a6314c06d80dd15de1b8c17f832f02e6017405589ab011e1e043bd831f011605cc06d8aee811f1dec3c0877f18d2031426e8c1909a6314c2c287b10f2a27f414788050f921df463582df030209a43b880db01ba2bbc37182ff065e05cc112808f165e005c63e40c58ef61e043bf8c690f621e544fe828f0efa31ac34788830f4e060448e87710b5a0d341a386ed072a02dc0628101189e0014001881d178a26ac6568c91012d32b613487810ef61124226863718320d8c6074c9184d21e043bd834b0682088463bc1e716ed2f16008801310a520761a6877b0f021dfc63487b10f2a27f41ca828f0efa31ac347877111061ba440287c905be060413485b1069604e45858c5301b6037457786e305fe05ac197805d01162072585c8550f921df43bd878118d615140c082690efe31a43b885b1069a0d2c36086e301b22bbc2b4859702da0174046881d815626aa1cac77b0efe1e04634828f0efa31ac347877111061ba437687b10f2a27f41288b0b178a34ec3be877f0d660d341a385ad0202001435c8855103a1dec3c08c6b0a8a060448e8c690ee2167c0018c7706b2172424b8d2f19220d8c60c8853002226ac2268597072a12cc1b984cd18a532463bd8781123a18dc1b68033002626aa63bc269184a303c2e28637148630d469a4bc596161dec3bf878118d2094409b82690b620d341a5834701ee02bc4d580330c6e2f140e38852978b16c42d683a906c6035a585c77b0efe1e04634828f0efa31ac34782df0a8a09a41a58347195a2f1407b8c7d038e06c45974795851e060427080bf01e109a63be877b0f0231ac3bf8c69005e1e544fe818309c20a541348bb31616169c1a6834118ee32440ae4c778ef61e0448e8c7699231dec3c0891d1989321e0c18545017e27b263bc0030efa1dec3c08c6b0efe31a41348bb30d1e01140238b770c6618dc16a8c768f1b042492342698ef61e041a0878d0b4e0d3448e8d13190e000c011815d14d600943458e4715de00bc134827d0dc5321e3c6877b0f02247464380030ef61e042d3834d06820084011802502ba32445354c878f1a1dec3c0891d0b4e0d341a08003233a008c012815d190e29aa69ecd3d1a7548263bf877b04fe1a0c36b478d8ef61dfc3c08c690f2a27f414a84e1030600bc3be8c6b123a02dc90480030042483c07a87b10f661e2c3c687bd0f5227b45358045007e011c5bb89ab0c6e08842248096a41f1e043bd85b1069a0d2c1a38005038e02b4597800713552c260c18b08a4131df43bd878118d6151429e8a6b019a313a8fec77f0ef6483a8fdc77f0efa125c33d86aea3af221c3d951a78b620d341a580750159391e6a487810ef624740014b0b94d6151405f89ed161603c2713c807065d35261a6802124c5344e3c0877b123a000c3c0877d0ef60d341a583390042008c689820d243e2e8c577805f1356010c02086370c6630d47008d491bb5344e3be877b0f0231ac2d3859f06820ce40108023004a33b43c382c90a5e344c6adcbf50dfe317a6a4c7810ef6))) (q (q (ReplayFast.packedGroup 6 0x14373c1810d161dc4376888b10ba1edc07946e3873e00143e1818105fa1a2c3be877b0efe31b404787710026005c4d78b330452113c2f78e691c7e136474386e70cee2214357888706c61ea461d8033012d13663be877b0b5a167c35c84b5099a3162147c77d0ef629bc17e82d50d161dfc636808f0ee20d342d6834704a20a3c61286b306b213645018101000a1adc60f8363167e1b8a35bc44b0bda137435b46e385fa0b54612834d068e16b4080877d0efe1acc3bd8a6f06c6004c61d89af0066290c02d855c89b31dfc3be82d50ef631b404780bf0bc234ca17ec77d0ef61714922877b0efa13643568bb905fa172416a8921069a169c1a0878b17be1b8a3c5c77d0ef61dfc63685b10b5a0d2c1a381c707522ccc429878a8dc70bf40e985c50b9216c42d386e307fa0094029877d0ef629bc26c86ad17720b543bf8c6d011e263460f85ed1b3e34cc0c780bf16660044501498d8efa1dec3bf8c6d011e005426c8b330d5a17bc5dc878b831e367a371c1d30efa1dec3bf8c6d011e30ec5e6805b0c0e39f42f685ef183e005459942fd8b920b543be877b069a169c1a082fd0f1605845be8c3b0aba00dc53744d98efa1dfc2e285c90ef631b404785b10b5a290c5be84d90746307c2f68d9f1cfa07646ff44d98b7213643be877b12422cc226cc5c905aa1df43bd877f18da023c2d885ad0b4e1294628831b0bda17bc60f8b3307460ea400b8015000a280c4d78229011e113c3be877b0efe31b414a84d905aa24841a685a7068205ac0178c7b01822f7c537431b9a66388423e8e6885ab1df43bd89210b62169c16a831b249616dc2dc85c90b8a1b8c4c1d25707f90c6e18d8a5c929f1df43bd893d9242000a18dc2d50efa1dec4908bca827f0614030856b01261e943d588ab10e61f1c3e08171063604fa48ec06115e9228e0ec8d9e913b15144f687990e6d05ae0b5920a9107130c071455d8f021df42ae8636900b0d4c1cf836c8f1716c42d383ff080617e43c547c38b9247ea3dfc54505be1cdc0a08799914a1e3642e87c28e630e7c00f46e38b62169c3c585c30b92100a360c5c90b850f061e08a6714a2045450f43c18f7e2b140848bee85fb0d2c1a085c503e10b3e1a985c284d333546b481391a6505ae1a5834103ce0f04014816b00ba169c1a0834d04d2057c34583530f021dfc3be877b0b62167c19c87310b6e16f435786c10c0218cc2fb83ff242e14bc16491fb06fe0e04038807900f61e6416786e305fa333465f8cb319a607242848bee85fb023c3bf877d0ef61dc42d6834d068e0bf40808031135a26bc4cd893d0bda137461c46e38efa1dec5be8a9116e21e345a442fd8302023c10f877f0efa1dec3b88005003603743718805089e00c404a8b7d16f61eb416f91e105f92016047877f0efa1dec3b889ad135e266c14485ed09ba4952360c02906a616c42d3834d0696100431b86c1186a02bc0388e5b19ae0dfc1ec839f1c451cc6014816b0b4e0d041a6815f0ef616c43c584010c6e1b0461a873100e201bc520808f0ef61e9c745864514bd1e2e3c0877d10d90f062d38341069a09a40af87810efa16c41a583390156297401686c1077e0eec1e087a7042620143c5886d8b8a18ba402c5a706820d340af808f0efa1dec4028a6f0c0a28da402c34d243e16c41a580ab011e1df43bd88050c0a26bc5d48c4b0062018c6544805811e1dec5b18b3d15222dc432281091ae51e2e1a58339042616c41a680ab0ef6380466b8d071d1607f44c68a4100622cf2360c7810efa18dc3198c350d811cc66b78cd7027234d2167c08f0efe1df43bd877106960d1c5368a6f129e28dc5288a1f059e061422782290c0a0be44418a270e6222743c5880510da0cbc33582950bda272c0e3801714a51cc63be877b14de1dc42d3859f0e6e1cc429c86f90a5e299a441c5ef05264744335481d811e1dfc3bd8bf90bde2c5a3dfc10f020e2ba23dec39f038d1e663bd879914811ec615b81ce8f4f1e043bd86588f331df43bd8ba9173e49245c342698b62169c1a6834b068203140158027015605ac0b082690c6e2e4c360c77b06960d0466b81ed05a70b4c4a7803713050b4e0198035146d09a61a085a7005616c41a580270f021df420085c504d2485c20483530b62167c2fa843b06fd09a62d385b1080217143bf877d0cfa1aba0b5c5b10b4e0d2c1a082d508020ffc25087a6811f1e043bd85b10b4e0d341a58341123a09a40478a6b02c2057c0b586c123420b541698003004e303c0558795873e006a169c34104d2169c1a6877b0f02023c53581610d820b540af877d18d624742d88003018a00ac607840109420b4c62746c1868209a42d3834d0ef61e040478a6b0f2a057c3be8c6b123a000c90e80c524462fd47468c5f0dfe3a6c2fb871e82d71e5413486c10f3209a43bd8781011e29ac1a085a7069a05843be891d0efe1ec435984a102d51ec63bd8781011e29ac1a082690b4e0d340b091a10f3224742d8834b019a161c20087a783ce228a3ccc34104d2169c1a6877b0f02023c535816105aa1e54360c6c119b51e561a082690b4e0d343bd8781011e29ac0b0877d18d61dfc634868d0d1e1efa360c77b0f0216c41a5834d04d202bc4d585a70682023c535815f123a2ebc651455d8c6630d466b44d39ac20f6c659439580c2341a17ec28905fa) (ReplayFast.packedGroup 6 0xd2c1a380ad038e0a221cac77d0ef61dfc636829518ea023c3b88c9b01ea089c3db885d111621d437585d50cd104fe02283730efa1dec3bf8c6d011e307c22585ed09ba04fc1cb882110e61ed463a8327016e0e54501829501e90e563bd877d011e1dfc6368c1f0bda04fc19380f719350c9e0b58e831b3e1df43bd834706820c9a09fc77d0ef6307c1a685b106960d1c00280ad135e002c0e38b32818b00bc3be877b124216c42d38601018a100c5378033187503ae34091aa808b16c407585ad074e01143bd877d0b620d2c1a680eb015a26bc3bf8c6d011e307c2f68d031936022466a40458efa1dec490834d0b3e0ce4022839515e901163be877b1242495c1cc80b70efa1dec0228a6f005e023c2d8834b069a03ac05689af089e08a43c085a70b3e10dc6258061027e33f40818109020e31945fd852f19f2102c38b86591a150fae1f5802500a90e663be877b008a29bc01785b106960d3407580ad135e1dfc636808f0b5a0d1c0808a03088e0d641cc83a7183d0e66270844f045206142f68009012e0e643d7880f1049111e3bd877d069a0d1c2d68101140605ac2d885a7074a12b460f8c510012030464140458efa1dec490844715ea011400144478efa1dec490834d24c90e56662817a808b1dec3be85b106960d3407580ad135e023c3c0859f004a0114023843716fa18cc61d8c4b0c0e0e52075c77d0ef61dfc636808f000a03ac2f685ef183e2ccc1138017002a280c4d78183052a1384227844724c103161a685a70682057c0628002888f00bc047877b0efa1dfc63680eb0bda307c2f78b33002a26bc22780171406138414a81830b6216b41d18227000a24841a685a70b3e0d2c1a38341037e0a4c07a87b3110e1ea404a8413088e000c068858702be10dc08c891d1895111e017877d0ef60d2c1a08363187600d40f38b7c882705ac3be877b0efe31b49048d3c852705ac3be877b069a169c1a38341016e05841328a6f017e2ee2079c0c10a7e2c22027c00502d61df43bd877f18da023c1a685b10b5a169c1a585910b1a113c22389af187602ac00a8013009e01340178b3314062df4537829305b62c2406084b281d703ac113808f0efa1dec3b8834d0b6216b42cf834b1a060e8c71f841301e619a42278443088e26bc6258c3b01560fac21b40f381d605ac7418227000a1df43bd877f18da0d1c1a0887110ee21cc40787e301e6280c00b8b33052606dc07b83279a66099412a8bb881e71ed463a877d0ef61dfc636829509c203ca113c08f0efa1dec1138229166600544d740eb800a05ac3be877b0efe31b40478771183e112c26e80eb140603dc7418d031c7e34cc19383991046217443a84130cd246441148b33002226ba209c77d0ef616c42cf8639082a10f4625432782d61df43bd85ad0b4e0d64241832681d71df43bd877f18da1dc414a8c1f09ba00140c180f30f6e217444586eb0d72023c22587b9101e20941cb885f12420d342d8859f0672340c075859709b2104c57a8c4b02f649b421b44d99a061df43bd85b10b5a167c2b585690ac6059c6258c5918ca35a421b8523099903ae047877d0ef6307c22580050efe31b426e8183052a03cc3dc880f104a0e640758921069a16c41a5801b000602ac021802518760f5472b44b3816e0c9e2568c50863721d417ec85d0f590b56114844f01250a3e0c180f282d70d0416a85a7069a05ac0b0815d0046253a144c9af0a022cca0b5c77b0efa0b54490834d0b6216b41a5834705120a3c08083a91406307c64a8407135e263c0b5428f85121dec3be8a6f03021dfc636808f0b6216b4002828f052a138417e85ed0bde307c59983a3002a05ac4d7802f0452113c93042fd8efa1dec3bf8c6d051e138414a80050dce29ba147c00505121df43bd8a6f03020b54345877f18da023c3b885b10b5a280c14783a30026005c0b589af166600bc114844f0bde0a4c04b82fd0f5a130c42e8c5911162f02147c2d50ef61df40028289051e29bc345877f18da248404787710b62169c60f844b0bda137418d8b33044e0a4c37688851112221c439886f0fbe19ac0db860114862df461a81dd1876260c66a431b9a661dec3be8a03177224840088003135e0c6c0588d6886371df43bd802319aa47bc0188b7c85fb1df43bd85ad0b4e129418d8c5085131dec3be8a6f03020b54345877f18da023c3b883590f860bf460f844b0bda13746998e6909b2001435b8399063a0c9c1448293052a206c411881f17a62ccc50188ab10ba221c00887c711161ea44d780dd01b21b9404b8c5915ea04e4259816e89b3023c3be877b0efe31b42f68921069a16c42d6834b068e040464d8a03001226bc4c780ae85fb1dec3be8a6f05aa1dfc6368921011e0d342d885ad068e136408083a7140605ac17e8bcd17022ccc2808ab3135d0bf63e182fd05aa1dfc3be877b0b4e167c1b183eb18a21abc06086791a5e34fc69585290a0e319226cc77d0ef61dfc63684d905260a5459986e3802e280a26cc39f000a1f0c16a868b0efa1dec3bf8c6d011e1dc43718a0309c21e2c2f78b33002a26bc114844f10a61ba44c68c3b06c631440608d2f09b234a24c6c18100664982429c08f089e08a43be877b0efe31b42708181110a222c443885d0f521edc04b80f50066030461d836318a11e2e3be877b0efe31b43718a0309c2)) (q (ReplayFast.packedGroup 6 0x1cce3ba87328e6f1dd439b472f8eea1cba39ac7750e69199e3bc86668fff203c3ff47c5901e1f12400c85d10451f3642e87cc8f3f20043cf479d90a21e7241cc873107120ce43988328fe721cc3f94845910e211240fc887103d1fee44387fa909b227c426484b9156212a431c86910f5216644088628f3722043cd479791221e5a42bc88f10f1165e42c859690ab215c2cb480b90aa165a197c80b065d2026404832e95230d448ce416d82fe05b20b7c17f02dd05c60bf8170812b061404a417382fe05ca26cc77b09b10e563be839489bb1dfc8fc4399831a13721b7c18d07310c9e1ab836e85b30d44193413f86aa04fa113c2d9044d0b560c282d4852714ec1494a6f8312488a515c187145502be0c680ae8153063405440ad831a02b20aec18902b90db61a8836c81570634055415b8312056a0acc18902b1057e0c4815e87970d541e546738f0219ca1b5c35106d50dc61a8837088e70d5c239447186ae11c2237c35708dd29b63bc919087030d4c1c0437f86a60dfa23ac35708e90f1e1aa83c6879f0d541e74101831604021e4c35507910f361aa83cc8e971df43a546f78efe1bda3b7c77b0edd1bd63bf86f48de71dfc37946f18efe1bc20bdc18702f51db63bd876c8ed71dec3b547698ef61da23a4c77d0e911d1e3be87468e8b1df43a24447831a111a403c1b5065e201c3eec8870fb929ae392872094bf198c202865c901b0cbc2cb92011019294e197880f101929460ba807e8fbf10c41c1443f804e1f7a21cc20103fa420a10bc43f0b3a10e2108c211066a085a520c3d706b928de23c835e944f176c74a49fd9c8a225e2e68e3e88ef0d5c23b482f876a1c1444b882e8f6b39fc2e78e948f671ecc3db87b493431dfc3bd89a093db1c9c74147b58efa1dec3da49ad82ea04d24d5c47b06bd1e8e42887a293470d2c1a381be93431a0c4cec2810dad266e8cf8e04933337cc6ff83891bd9265e3bf877d18361bec60847e38f021f8c4cb85f30bde30124cbc7810efe31042f88c06931f148c1e7498d8d1a2e624c4c77d0ef6148438c489590d22252423c91d1d291f8e3c0877f0fc51fa63bf88470fd1260e71f8e87096a39a24a7c34106721e1c164493d8f021df45ca8605172d1fe63fc81f9040238123fcc7f91b6d24860ec81ce923b391425a8e6e92172b2c5c6805f1331226644c925f1ac9226628585071ac122263bf877b011e318c2f78b2a910b1e043be808f18ba1bf45f448718f021dec2b4485f8e9e1c12429cd691cae14341da48478bde2f5a410c27d01d11fbe3f787051002226240dc6fd0df647223f1cb23164a17b458c47df82ea02123e3c40507691ee674c8e770f8638ba3dbc7010dfe01123dac7b3187e1bf461e47b38efa1dec5f08be50df62f8a3d7c1ad15f11eb63be863717ba1bec5ec47ab87ae35523d4c77b008a2e7c37f8b868f172ce43208b368ddb1dec5b185b10756169c2008781169a2d7c59b86430dc91b9e66c81db1d151b9666c83db1d151b8e5a286fd16dd1b8667083db1d211ade8ca81ce8d4f192c322808e8d3335cc15b8e968cd326244ce806512b916460308063153516366168c290c0a2d4a2c3c6370f021df46108641169a1814611456b9a921e043be8b9515b2310c02f89a300860104610860916bd15a65c48c090c8630122aecac7132d140e0c080c1052203d2280c6990d4e170a26ec235015513662b9876e896715e4266448584f6093c18580e0888f118c11e80ac882711642a485b488171de4334439988c202aa1cac6ab0aa21d1a1c9c77d05461a7c3794161831205821b7c68308ed0d3616f8734864f171c1b6429383020b440878140828b0614019854302890a260c082db00620512113c7750a7a1a4c39b416b8cf60d5c24d8474827f00941e44045827e1dec3be8045004224f209fc5a70b6204fc0b583ff008a00a44a7416b808a1df43bd8921069a169c1a5834118762e4c0f68b7d0aba00dc537922702bd04fe4a7816b008a01743be877b0efe31b4047834d0b6216b42d383410042009c0af8a6f030204fc2f685ef183e2ccc1d38015000a089c00b89af1406113c14a84e1012a1eac43987b5052603d209fc77d0ef601140108341069633546ff8d9f03ce04fa134c36b06de171c200416b86b201143be877b0efe31b4490808f0ee20d342d3859f06820dcc0b58c1f089617b426e839318ea207c410888710e6215c423919d0006335401380291ad2057c72b8a6f04d204f409c85970a063194295846509321214628416b873e01143be877b0efe31b4490808f06960d1c1a081c7166617bc6cf919d19aa079c6ff813f83ae2df2062c90b06bd013e0f383ff0c65011609f804502d61df43bd877f18da023c2d685a706960d1c1a0804f04ca0c9c5dc85ef1666071c0df839f002e104c2568a0301863142027c13f0efa1dec3bf8c6d011e0a242f78b33011e0d2c1a381c7008a0e7c3bd877d002a26bc05b8227009e00143bf8c6d002e280c270829518f603143b8818501ea1edc42e88750cce18e40df833904fa084c0d34289816e04fc3be877b06960d1c6cf8289140603dc64d81c7072a268459942898efa1dec3bf8c6d09c20a221cac16b1d061df43bd877f18da0d2c1a3920904fa3a1c0d286e1038e1b8c144c045051200141cf804f07290a263be877b0efe31b4047834d0b62) (ReplayFast.packedGroup 6 0xd2c1a3834106723354665838919851a9e35387810ef62d7c3218b62971717e401283f1079521c63c0877b10e21a9c5c58641171d36de6aa8db7112f175c44b4db79c8a174473f4d658bbe38fa6b1c5d51d0d327e64f8e7f035e377a6aac7810ef617d432d4d4986a606a48da8de1034635546a4807b000535260d181f306960ce46a48e61084e084a6a4c4050f021df41e8863303a61dec2d8859f0756352421d8cdb0bea48cc2dc8e09039a1fb48db83b509f21c6474d850d0a0e35dc65b8e729aab06a48da8de103460d4c3c0877b06960ce46aa8afb0425356e2fc83ca9aab35248ce8cda9a931e043be83d10c660d2c1a0802f03cd34f614e86f49a7708bc69accc5015534ce0ad815f05d60352697c55305ca057a569c5470a5d296e569810714b534ae1088213045a0692694c31502f5344e27584e306f911be342846e810b021403f8d07845e02ba67ec5bb000533e65c4803c99cf076c62781ce99a714948cb4ccd8a4a30d265bc357198932b6013813299470ba4115834e96ef1c8c38d854b16ed326e0ed81cc992b334c668834e992335946b1834e990719e4355872098fb11ec34b4c7b88b6485263bc39f038931d623d8fb698d703dc06a4c69881a0ec262cc0f70035314622a837e9877177461d4bf581663eb2520c8271022466a43dc1db007512361c284af07010d9e5fa8830859b17541b382cd0b9e41d21b3c367059a176c1c7c5cf20b10d9e2e7887b0d0a0d5c2fd85c3059a18046cf8d9d06ce41442e5838f09261234628841f24510e3e1eb8d9d1b3e1a1423a8c5909f2107c1d9837f104e0e144088a4086cf173c6ce8d9f18a631a41b48367071d31a62e78d9d1b3e3166342847508e612dc28d4c53883e1c7a628c51b0b6a12f461a4be38e421c6c18984d897a71c8c38c82e70e952dde176874a94bf0a7437948ab898611ca166c491059921ee166849110f621a62e7906a900f0e140d489f28f23173c8bb47858f0a1f4a248c1d9091709f45be42cd8bba0b34455446f8a4a11d2225c49508e90e3e1bf842f06d60dfc248848b083e16d2166c87b03b211bc1eb85db0bba173c3c88be31b8636fc2fd8a5f17a61f4c409819703260d8426b82cd0fda1f948db886107620ecc30684410abe14dc4348a6c859b135c14583d703b2073c0e682cd05ee112c10d8827100e0ec41d9838f0abe14dc40647918df207641eb87910faa1f4c40b91b7233221641ae836107620ecc0e781cd0c1a11042af8537043e102c435884b022e143a3c8c1d907ae065c0c98b770fda1f9440b91b710c20d741b083b30c1e183426b80bd0a6e1a4c53684870f2221d25bbc1d9039e065c155825116ee1a141264b7783b207340e783d7218237342fd844b17a6209c5bb4c4f8fda312e40b91b706ba2dde5bb83b0988b1a1423a4c438bb61774853446f8bba11bc61d451b8a26146c2da4c4183d2016a61dc5db0b9e42a2237c46f098630ea61fc5dd0b9e426261dc87b187317742e790bc88df21ec1d5846e986b1a1423b446f8bba173c1c18381219642f46ea8dd3213210bc2188685241a144c248846e90f7175443d4c2588d20d82611c09b00a521ee13c887a983f05340964c1b8f3a00f260cc2c7113d304605a8fec981f04bc0c4814f0b69301e3d187ec8f3f1e7c40c444b85ee46fc4088861032e064c1ae860d059a0a2c10d844b23a521ee2ee887a97eb1e240e6471f87360dfa38ec71f0b7a1c725f2c1ab03252f8e2ed8be290f7180443d4be38baa42b243dc5d510f52f863e6832e97bf47040e64bd781ee007a5e9c3d706ba297c4094b8d83b22e325e6c46907652f160fc81cc978305d403e42bf857e2f0239ec6790bf61c8c39087650e7a0d3a5e0c2c5069d1c1e38385c297731564179816097671d8c32c4baf87b6022401d4ba384c62aca5ccc455047648525cac1b1032509e62e78279165e02d48164b9384c6172a13ccb2f0b9e09e25c6c1cf110f065c155888684f302d46b48d6704fa1a1c13c81a704960694127820505c20a7c1a74b898f3a1fb25c0c20b0345297e8cc882b10b207341d8860d03e6297a5bec1a7034a07cc0d48b4896ef0e14202837e9693073459fd1c103251cee33c873b0e412c2e3ea87ed16152ce613e81a6966f09f41274b31a3760ec2597c27d246d2c961d88b23904e20c48df8b198f122c2e0c981cd161306a40f981a295df008c56cc35100051b061a886790d812b5605a8ff89597076c1ed860e95671a1c163824c931f02cc7d9487b90f622ae2e7903e913f008c0a38132913b0d4c662489187b60ec2447c65d0cc6183243dc87b0b9e43223e3c66109f21f1a440c687049921ee0ec85db0b9e432c854887b1102073a43dc68703b21f948df80b51ffa0b1c43d488186a61a1c2fd85c303b20aac440888f09f214243908ffd246e093414b82ed0d5209943a5814b0aa2034406c8130911f0d4c1d983db1de602d46628ffc910f094412648818d0e209c8df887b849a21e6128819690e7051c06b48699756165a42ec357235121460c0922084d30d44134482383022272079c4db01e51efe0c087be901f00ac4c7450389b6140a1a6c77506991dce14f91e68dd71ddc37541438302050a0a0c18102811d663b987588eb71dcc3ad46e98eee1ba204bc185012d024e0c280928cd71de433540f5830603d2078c18301e1)))) (q (q (q (ReplayFast.packedGroup 6 0x2c96122834b06722bec91d4a378ba233523f1c5bd15f610241c282450efe1dec6cf8d3518261f8a4cccdbf0b62167c21a84370bea2c3244bc409048a07cc3c0877d06960ce4107820d0bea2bec919862f080a01ec1e881d306ce2b644cc45e58bb63a7a204cb25146e171c3c0877d06960d0444b85e50bea2ca420445e58bca2c94122834b0672084c013807b1ad202d49148e68912f17945928c0915f6225a604cdbf048a16c42cf807b086d29769198a5d0c5d225e44b8e7e980b075c9124b2595b228de6028353146e101457d8003048a0d2c19c82131b7e305a51bca37164a36fc2f28e571bfe253c4098c051c421ed4075919506bd28de6df85e51cae37fc4a78813180a0d4c710877f0efa171460485bd146e1aba604c5c50cfa170a592cdbf0bca395c6ff894f10261f4c60288891c421e043bf877d0bea367c1ae835f07a211e431981d3032e094445586b31a9122ae23c8d9f1b7e395c3458b250b7222ac8ca494f848a07cc3c0877d233220ac0e6894f076130162f28dbf048a16c42cf8e3f180a10d421b820b0bbe3752602c5e5236a16b42d883a30f021dec57d8c09180a18ec73f51b59b7e101457d8af29d3318bc52e862c9ac716e43fb4c0b8bde302a609c19f0dad17964d08d630bca17a42fb84651b7e09140f9877d0ef61ed47258c1d15f616e42e385c5080a1c6c38c82ab09f2074460987ec8bcb17947304d638bca358c730c5cf1d3d2bee3c0877b15f5358e6b185cf1ced358e2fb877d0ef61a1438d8719055613e46b14e5b961a05ec13e91c69ac7358c12281f30bd2472420287a70f6938662e285c29ac736fc6b145e58bd238642f24e538bea170a70cc5c7183b36fc12281f30f021df43bd87b50b9e17d432c92331cca18bc2028a5d87a2074c1b3c36707612266344824e8bcb17a444c85e4903b297440e48998b5a16c41d1824506a636fc1a58339000622642fa8213182f008402748998b5a16c41d18353048a000c37c8dbf03e61e043bd85a70b3e0d2c19c8b030042008c109852f0cb210141bd8b290b72171423b889918261fb40e882b70b9e35ea609d1b7076a398470c848d1ca52ca63c0877d0c5e01243164889848a1e043bd834b0672083c10685f50862196240ec81d0f6e222252ec7810efe1df452e87b70df62fcc5fb85ef162929763be8885132e17bc59486fd161d265e3bf877d0c93318437e8bea8bcb17942f4c5cf1c19179652e8e4b0f021df41bf8405132e173c7178dad0bca19240e9863307a22cc22f2c7810efe17a42f28c16964b1e043be862f0c5a074c1e88b24960736fc02749979c96297460983530df236fc3bf877b0b4e167c73286df183a265c2978cc5009d29763c0877d0b8e2c0c2fa8a5d0c5d358e2e78e6494bb0b641fc8a5c9827304c2e78e989a931e043be835d07a235246b186329827392c1a98c130cf617142e185f50f69305672d8e049827392c12283530b8a1be46df85a70b3e0d2c1a083390a5230545ea8c13059130562e28dbf048a0d2c19c8899182719f42e185f5244e084a5eac77d0ef62f5460a86fd1825392e2e785d11c9546ce73f83891c8946ae3c0877b06960ce4107820d085a19628d4ca011b8936fe6df91a91c7e176c2ef8e87241237528d4c5cf0ba6174472592091b89467e6f985d11bfd262634289889ce7130c23b4e2d86aa000a69acd351b513796926835c9b7f17e46d58db7980648243da4c03980646cc6ef4dab8f021dec21386589ac7074c0c947ef8fde07426aac8950fd534d62ea8dac891b210440b848c98ef11ec235448d88f60d7c246846a980717342ec8dd4967f2cfc0e7464983261f5432487d2979703ac294494f83a6253a5d3c3530b620d2c69a4b8fa4a6202a5bfc5c50d612c0e2e785cd1d2909166db82450fee35543dac7b5131b17346b147bd8c822e82324d1b723320ed43db81ce848b36fc122863f8c9218fc04747a986960d1c3de424596722f2c2dc877d0f0216f43168db70efe1dec2d685a7233e01145d38de5048a03ac33b898d1b6e1dec2d3859f07d214a45cf8dab0efe1dec5d3808f06960d1c3d442458efe1dec8cf8ba7011e2f2c6db834b068e091471787a91d0d09166f2919f179616e43be87810b7a18b471683e904891ea62f785ed160631dc5c742458ef6169c2cf867d0d1214a45cf8245180639ca122c77f0ef62e9c022868f0dbe2dfc74482450f5138b63bf877b174e01142d685a70cfa1a244c6ce2d094626328cfd19f1bcb19fc6df85d90baa37928cfcdbf233e36fc341874f0bb237928d0cb830dfa2e728cfc5d91bcd466e1db8528a32b39a423d8e82a323132c1c1506b89960e025e5cbcb068216e43be87810b7a18b41f8862f0696079a7dbce770e9e39ea72dce110e9e38325e5c3590f021df42dc85bd0c5e18b46db83530b62169c5e583fe9c8f0eec0014de19d121d3c7434dcd9672377a6e1c4cb0db521ae43588a90eb936fe3418d551d2a35542e78e7e9b1f037c0414ced83fa07ec676478b8f021dec3c54c9f8ba239124a7c3d10c651fa673f8e050f02068c6ef8c9f0f0e253c58d86990fd12d8e0958002967b393c71883891d11013e3c0877d0b62169c1a58341009d21c61a0834b03ce16b42d883a30f021dec438899916c6363c0eb878b8d4e1e2c59e4d8f86960d1c1a083391b3e363c1c48d9496c7) (ReplayFast.packedGroup 6 0x330c1eb886b809e388c1ec8cd6908f09f407047b38b62167c1a583390876084c3c546bda36e1f52356c3b7009e16c42d3836507f91796011814700b10ede3d983b68963176c74343b7876e16dc2588dab1be61dec3c085b90cb646ac50085db1c1912c64f68e05076f16dc1db8dab0f6a358c1dbc3b70b7216dc3c0877b13da391432d91ab1402392c71f43b7934227b42db87810ef60edc32d8a26876f16e42db91ab1402013c42383b70b7216dc8d58a0103b2176c6d643b78b7216dc8d58a0113da289c2cf85ad0d5a16e42db91ab140213340f986bd14d21e043bd8659085a10141db84b5096234440e687e70f4201ac43585e5011d21ae356877f0ef617945bd85e11305179653489ed060a1d7445887cd016a05ba1dbc77b0b6e1e0432c85b90efa2d9c5b5886b0c062d441db871916ca1bec2f2486b809e211e2ed8e8e8d7b27b435685b70f021dec57588470d7a196a423c9a10efa16b42cf84cd108e2da235ec77d0f022bac5ba877f16f201144f686ad0b7216dc3bd85ad0b3e07cc8d58a01099a2da442386bd0cb210b4688840510d52bae2e888a294031dfc3bd8a009147013c4518e7c94d31ab42db89ed1cde36ac71d85d11cd121ae022877f0efa07345bc87e70f4201ac03485db0bc20c142b68229089e21ac20547bd808a1e043be87bd172d27b64f6898c9487216430649ed8b7226224d1c08f0c0601124cec08f008a19944f649898efe1dec4ce493d83a2301c03547e98df62b123d3c5bb176d1ab62dd86ad176e1e9a356c6ad0fd1203e303860517b91fa62dd85b908ee0f1400146ad8b7616e41a38341127a1ab42e48a4304ca032c40746ad927a13142db89890b721e043bd834106721fa435684750a460b2491a827d2356196c3da493d8b6e26242dc8341067209341648871805638b2407c003078a11d23f4c04f0b951e9e2db89890b7616e42cf83410672203c914817b0592093491a893d04fa0374521834b067216dc3d38213134616b42d883a30b6e1e9c2dd8003003e009420388710fd1290e2dd85b9068e0d042e482650932000c23a80d1004a29ba49ec5b9068e0d0423980e30d5a032c13246ed8b9a16c41a583390426167c21d86ed0c7e24f2376c3d10dda247e1b38dfe8ddb07f46ff4587809e16c42d3834b068207b420086ed127a161c66c81fd197d161e1ed81db0b0e3812373c34b0682013c0f684111c0a1b9c4bc8063166909e62e88b03148609e402785b10b5a167c1a58341123e0f441b683a714d210dc010809903d2015a48fc279123e29a63bd87810cb216f43bf85d32352392a48fcdf304f2247c57d8b250b62167c20284370762209c4308a691c9e1c9c30781d91b2929a62fd8b0d14d1290e13c891f164a2bec02787810ef616c42d38401165210142e88df31996290c1ed81db0bf62bac1b34b298f021dec32c85fb0ba2290e1a58341009e07b43be8df31996393c0ed83db0e4e2d6248fca43123d2c0e1228b250b62169c02783fd0b5a0e8c57d8b0307ae174470a4b03809e0d2c1a08b0303d22d2a592c04f1b452c0e3c0877d17fe18146004aeb83e6196a521c5d10ba6392c6e2828523f909e62e68c9e848b1e043bd85b10b3e09e41228a430bf6196421b8b0d15d52bee2e88e3695d71744534c5d31b89290e2e68279193d091613c82450ba2393a13cc279048a174c52e92091bcd09e613c8a378d0e253a4fec0b31a3509e64fe85cd1cde300c13c88891d2927f634280eb0f6a253e1a991d88ff31fe468548ab816a2cbc6b748898cfe1fda3f1c04f06960d1c1a083391d2236bc0ec8e108e5b48e43968d8903b632e2396c1d903ba32fa395c5a706820084013815e8813399c1eb8e30848b1be42f1808f048a102437e86fb0e561cb43f185e7011e013c3c0877f0b62169c2cf8c5b17e230c42978123025210040818a6915d600bc182856d0f77050c36bc6d70f751f8e12284090bc61e043bf86090bce2dcc3d9c04f14851eae3d58d608813178c3c0877f0efa102236bc4d102dd09162f187810efe1df412284098bce319a122c5e3011e1be437d804f0f021dfc2d3859f0ba2173c2f38e431d1e2f2c62d404f9b7e013c72b8409048a1e043bf877b0b9e179c2f185eb0ba61b5c7328b2d1826372a36bc5b91b7e013c6fa8e570d063072027c04f1bfe013c20487810efe17a42f385e30bd62cb41a58347241206fa027c2450f661f8c4fe85f5080a0d4c6df81f30f021df44a78889102628dc2dc85c70b8a266402786d71c42367c7448e8311560d841e8863303a62c8c66288528daf1ecc3f18405146e09140f989fd0bea16e44cc888908121e043bf877d0ef6173c2f385e30bd6023c5968c67033e206c36b8e9e94bb39847444a3793fa17d43d987e3080a09140f987810efa29724ccc77d0ef626624fec7b308120e141c084cb0f69266638c871b09f20aac8e448979d12173474b47e388120e141bf47b3881209141a583390f6616ec2e3840716061f8c57d8c268fc710241c28dbf048a16c42cf834b068e10dc03a8999037e00723d9c89713322bec4fe840906ee09140f987810efa467c74c919f112e09141a5833913322bec1098409070a07cc1a085bf0bee1f8c0e98619039a0b643f68b3d236e0ed427c87b3244e0b223f1d19f112e266412281f30f021df431983d106ce2c9451b81d70fc5)) (q (ReplayFast.packedGroup 6 0xf6c8f68aef19bd1ee6027827901d6119409182450bc60ecc413881110c2173c747835d0f7238bc3938aef1596337a382c407009e1e043bf85b10b4e1c141fe86e10e0a101c2f1885307ae174c2e78dbd241238ba382c40704f2178c48f870501d61fe444983db0b9e337a48fc6f9009e0d2c1a083391126260c1d786e3123e07b24c1c04f0b62169c3fc84009147331416447f99146101c37c834106721fe448fcaef0591228e203877f0ef6228a382c4070efe1dec38288a3811e1784631470582460f4420388930e0a11e41b84893880e214e02785d30b9e206e6ed92091d1d1c1638285d30b9e1f0e6e892091ced1c162f182790f8611ac2578383080a0ed44168831112a1e243fc82ab0e091f0e41e87c305561fe644285e1132d1f0e44991990e0b073c3048702880f178c13c8123009e39f42038405070612bc38288a30f860f441ed8cd506e211e44298e690ff211ac41e91991035214e91482788f87228c382804f1cfa178c37c85a70b3e0ecc4138861123e260c29487c31d061c9c56588529307178c38283b310621e2402785b10b4e206c4c187f90801247e41887891ad20adc40d48a38e0a09e4203840506fe0e140278e7d0bc646f4710470584f2101c202837f009e39f42f184f9075a141c28687b71cd235a407587051c42339c429ccb719a91c16743804f1cfa1be43c0877f0efa1dec3e18e830e4e01146f08e7f0cb216f423a83630d7630da203c04f1cfa178c20383b1076a214c1ed850719aa32dc7344407904e20b44188861112a1e24203881b0bc639a4283804f1cfa1c1437e87f91596335240dc8a3039d1fe613c8353056e1fe2382c04f1cfa09e41a985b10b4e268c3828637056e10043fcccc51ad1101e4188789104e215c0278e7d04f21dfc3be80eb1d0e1fe43e184071d061c9c02286bb188d1fe60278e7d0bc61e043bf877d0b62169c1fe8e2107ae18dc35d8c3718621bf430281ce880f09e40758e87009e39f4091877f0efa1f0c7418727008a1aec3618c550d2a0dec23c921084f3048c13c8d65080e048c13c8dd50b62167c21a84370d4f082c59c4407824609e46ea87f910361a9c027812304f239f46ff85e30f0216c42d685a706960d041fe83a31c420f5c31b8b4d06ce30845fe81ed03e6190c8d98407234a3432353c81b0ff2013c09182791cfa37fc2f187810efa16c42d3834b068207a45b08b5f0c062d341b3840103e61a9c5488d0d1cfd206e09182791c7e178c3c0877b15e6103432f820b1a051fe60918279114637fa3f1cced0ff11eb60278e8f03b6337a2f1c5e31cae173c9048e648f5707645be46ad804e2942204c7810efa023c5d086fb17350ede3bf877b1b8507c65f6810714c9048e09183b70b7207c473287f7076e048c2db87810ef636dc32c85b10b3e102421b41f1876e048c0f845e39cae174c6e54409961a38dc2ef8dca83e3173c72b412383e216dc3c0877b1b6e196c0f98659080a16e4091899908120f44356836707621eb43f1883111461e240e882ab0f6e22142f18bd48813048c2db877b0f0236dc32c84050b72196c0f9899903e210241b383b10fc620c43c481d10f5a260a204c1230b6e1dec3c08db70cb210142dc865b03e626640f883b706960d1c1a083390f5636bc3f18409039a172440d87ed0fca3a6c3d68d7f236e46fc1da92250a1234fc8e78e7a8f57048c0f885b70f021dec6db865b03e6196420283b713da247c2e48a010e5a1eaa500c77b0b6e1e046db8659080a196c0f9812313da07c4027872d1add247e3bd85b70f0236dc32c84050cb607cc09189ed06820d2c02781e903e21dfc3be85cb103635bc6a28d771ad20764393891e93db143415b91c8934331842f08c5c8813013c2048e9093070aac3db86e28f5b0edc2dd85a70b3e3314297412383e2048c396c5bb1989048e09183b70b4e167c1a083390e5a353c708852f0592143444286e30d5a2f542f18dfe8dc71df431b8c2d0dfa1eb2091c04f1c0207c41db87810efa169c2cf834b06820ce41e883d7134637b42e481e91c12048c7088727103614bc1648d4f0a1a317430386e290370d041a5804f03d217242db87810ef636dc32d8659076e16c42d685a70b3e486c01191a700ea016421b8147073e32dc253836a824716e42db877d0ef61c6438d872d0046048c02c41f18b6e1dec3c08db70cb210142dc865b03e607c44cc877d0e360b1c396c77b0efa16dc2dc87190f0236dc32c83b70b4e167c1a5834706820ce43c3852b1cb6477a370cc2b0bc230a22c6c6fb1866178461b43af8f021df42c641f1809e0ebc370886b0b9207c474683db19b507c602781f11cfa380439685b70f021dec6db865b03e61964202804f039a1fb42e885cf236e390c74783b501d6141c73641f1809e0d041a581f10f021dfc3be872707b6335440d891f96ea17845bc481b809e1cb21d7c04f0b6e1e043bd8db70cb607cc32c8405075e39f46cf8cd503ba247a1d7c04f076e16c42d3840110360ebc4c1481b809e0d041a581f10efa1cb45ac43af876e013c2d885a7080218dc2db87810ef636dc32d81f30cb2101437d881b075e209c8df804f06820d2c0f883b70b62169c20087810efe36243968b5516ae17bc0c949838b6e1e043bd8db70cb607cc32c8405009e3a447088ce103b60d9a435c34b068e0d0419c886b07b6) (ReplayFast.packedGroup 6 0x117c1d346ed9a8e04e468c46e5830e062c42346e18d1211ca2aac62f0c620bb42aa87468db715dc02746d58ebe1b5234dc65b0cc22e640d1469987ae0ec2323c687049518fe01485ff079918ee3678a5e8447181411145e389ce1bd22dac4c50d0211ca2d8c2a70ded16b62a2925323aa1fc439a8143056e077a111c2230ccd169e2bc83130da61daa2cfc3e91ab5163627a82a9020102be11e80ae8b0f13d427486da8ad7187c90a415382a6033a28dc57b1455134e0ed887b17120732258c4f50ded104e4f38b070182288a204c69b05da170c2fd8748880f148462243c387f20db21dec05900aa08d4056402d805a328a1a7c02d0e790ce60168c0e857f00b428d41f5805a0afa091c02d082503ae0168772811f00b490c404f805a16d2022c34f005b00b402285ff06aa048c8ee4045811e16f401680451b561a0c72584b11c7d011604780450cee1ed2022c0eb03ea011419c804f080e3a2a1a5c1fb170d0ce60478683131907d60478683131a3a5435d898d011e07d433e8e9283eb07d44c68e95009e3a2c075808f0efe1df43938bf7048e0ce20fac0eb131a3a543a88753182a1dfc3be86fd055a0adc35d81f506731b145e741f59d2a0ef4232808f005a1dfc3be834b0672090c5da81f518aa247413e8383041e10a43f18ba483eb31e43bf877d0ee20d2c19c80df01ba09f457889ff041e377c0b7828d174a07d45f043bd811e1a241e1808f0d060ef2203c7271d250f0e04780eb009e1a2433e8e6d133a39ba1decfb71cdd0ebe0f88ae6868f0424527408f805a0d54091808f068317f42e14091970a2e1c37d8b82811f023c0278e8b009e17642ea881a811f03ac016835502461dfc3be808f0b8617f4702834701221c9c74986b104a20ebc6d48785032d02461a3808f005a048c1aa85c3009e0d2c1a081e9075e00b43be8b47012221c401643b986c2205c43e43b786aa495a1a3c08f005a048c1aa85c30bfa3814016812306aa170c2fe926d0d31023e01683550246170c0758347076e1bec0478605005a101c1dc83bd241226321dec639009e0d2c1a08339041e07a43c543b78c7e03ac1a387b709f218e41db80eb005a0d543c0877d06960ce42048bf30426489c04843b78c7601121a3c63906960ce44c69209041e048c01683550b860edc027834103d20d1c3c581d90bb2360a1dbc123005a0d542e18639009e1dec1a58341131230540478045080e07a430283bd16e10ebe01685fd13350d1e01683b907860eba13ccb2106bd03ae0758e4f112e00b42fe8daa81d7174474440798d1211da016c02d01d63a2413c8a5d0ba60edc1428de6805b1b842c6827906a6178c091804f0b4e167c1a5834706820ce4001802d0042009c0f6856b07b6134c435880506e201e42958c950a120eba03cc2790b5a0d1c2619229093201e408080e28ad7048c13c8353000600b401386870b861eb41a58341009e00840f6872b0b1a1b8420385e30f0215ac914919700f21c5c3e18cb31ae6353c0ed85b08ad709e41a98003005a009c34387f70f5a0d2c1a0804f004207b42c686e1080e178c3c085a70b3e14ac1d78e5f0b0e16c40ed856a8b631fe45aa45879bf214246a7402d8f5a00b22b5c5e30b1a32fc1668cde805b09e41a980030dc216342d8859f06960ce421d82130ad61e1c0168dcd080e190c3208b910c061ef22b5c34b0672084c2c682790bc6013c1a0889d174e07b42c383db16761b9465f81fd195100b61a5833904261b843c38dcd005a0ce42cf834b042616c421d858d080e191c2b587a88dc31ecc37082790b62178c2c6859f08761bb41c18cf109960b3468847b38b62169c02783fd08021ecc91846ed84f216c42f1858d0b3e10ec37683831c0a132c1668e948ddb104437647f98c82190c1b347b38b62167c54887ad08751b9e52b8acf020e2f622c3c34b0682013c0f6858d0b62167c19c843b0426161c6548d0b0f66076c6784587809e16c42d384010b1a178c37385868f871e043be87c10f86203c5ed47c38f021df452d860515a2041c52c47c1968228b40838a808f73281c544810f14f91eb613c8123146d1ea62e68d028e0b018402f83668dc7180c51946e1809e16c42d3840115220ff231bc14305aa17a63c787c08b1b013c0758e9104f2163473685e9009e376c3c38cd3245517a609180eb009e3a4413c858d1cda1a144a7827904fa21722c6c04f01d63a44455804f1bb616342ee8e8e8b1b03ac0278e91111209e2203c9a30c6d0ebe3c0877d075e2d4c5b7860316d90ebe0e987810efa464c1d742458d120932075c279080e091407585e90b190916122858d880e37fa122c407009e380409182450b1a169c37c859f0a52101c2f18279009e16c46fc85070f7220744428bd50dc2180c37187a907f91b863c0877f0efa26822c6c5a70df2167c2948407009e163470084071bfe013c2d885a70802178c3c0877f197e0f6c370458d809e16c42d384010bc61e043bf877d06960d1c1a083390a0e39a47368c9507b6163431b44078bc6101c38285070ba6173c3e184070b9e178c382850d04f2013c3be85b10b4e0d2c1a080eb1af61fe4429840103da1eb431b86fb16b1214e2f187050a1a101c2e7827901d632dc6bd47b984f20d4c1a0833911451c1620386f904f2169c2cf87050a5e14a407587b90ff3178c02785cf1d1e))) (q (q (ReplayFast.packedGroup 6 0x30e2d4833f0e9217ec3a58189030e234c0c589b101ca14045058a1301a6030c68a4165830e062450b8a0d026202542d783450e4a1bfc6be871d0ebe17ec3908d790cf21bcc6ba8a1b02171b7c6b340e58d52102204ac0e5022e0252072c095030e0624072810d141903c619f85a90bf61ef2072c113012b042c2d983490a06062c08589ef01ca2fac27082950dd20624524818d1322061c55e817d067e0d24114844f012a03c416d81e9168902560c589ef031a26440c38abd02ca0c0417f809517062eec0028007110a2c3a078c167089e08a4406832f02762efc0784167845205a40b3832f05fa2efc44640e58dd2042c0c589ef031206344c88187157a03942d7850509be0a44143828d161e2eec5d68b4d089a2fa41e0844f0ada16c40c589ef031229240c38abd02fa1a2c352869f17ce07c429f84db0f151ba608585b306921de4281d21517d1137e08588770a0a1ba40c589ef031229240c68991030e2af407285af068a05f41979213177e494c26f8b0f000e140c5f387930ded137e08588770a0a1ba407284de90ef061c55e8189060a0bfc1e0844d177514160c4810b1492061c55e833f0b520b5c16f8bad0a0a07c226fc18b13de06245248187157a16bc0be832f24262efc92985b10f262f9c26d80c101e100265df82fd09be00223c9c68b0d3a07c42a287328dd306344c88229169a2fa2369c5af030e0a441468a7715521a942d843478b5e0d140c388b3114e1d6435c86f30d161a741a343238b5e0d1436586f4863f061c0c482f505f62abc22683c0844b0a441128007065e0c8c17e831e8a0b1a7c3a544fd8b5e0d1437a444d8b5e0d1436686f4868f1ccc57340098012113407a831f8272025a085c10b063d0c8e0038225131a03d218fc187031204460888a16855f1a0c08ac24f0da60c9a072c5a1030e0cdc0c586f9168e1dac08a86cd0d96039208acb470b520cfc37c8749030e0624157831f022a043c37f8a1c863f1be42d083370ed61ae43b6818d031228e418f83230f2604244a3844f088a292c3278a4686470c8c27082950b520cfc37c8749068e1dd428284fd031a05f40c485b30692216c44592150dd21ca440688770212251c1148a4a90ef06340c3895904522afa18fc5a9067e1be43a483470646168419b876d0c721dac35c8877063d28e60c38189158204245264347830e06241a34877831a06243c981090602251c51c844f0ca2292a3c9c18d030e25642278445157e193c55c4323830e06240c589bb0212275218fc31f063a0c8c28284fd030e05f40c485b30692138442d888b10ea485437487270cce2afc0848a4a855f1be42d08337168e1db431c876b0d7216a419f8749031a061c0be85b30692062c90a8a63055e2af44c88bed13de2fac5f4877505be0a542708229089e21dc3c9923f14a60594446c2d5027203c2157c18d030e05f415782b513b6041c5728ae712ca22345714a63831a05f40c4818b14922994531894d138a298415782b5111b1dd414a84e10452113c5298877911a21dc37487270ccd2d56531810715c92d46083854515cd276e0c381890316276c08389c4969b16cc1a49214968f061c0c483c10b520cfc37c874916962d1c0c38abd031204145244173850e2f840b94b4b830e062438086fd075d2d1e0c381890df60d1e1a38ac2967b357c65883db1ad92cee13f8b2d8d06093a594c0b1016a3e82592c5490e752c8615d824c961b075c0c94b078bb2177c2e99154941f06040c2817f127e004c50740398302061401c4b038a9a057a57dc0510f0d2bce15186a50ded2bae1c0845307052b4633b8e1894d319fc2fb872294bb0f3422883ce94b717dc33c87390e4129660ed83db0d6d295e1cf838094a316043b54a4f849a0a5c1274a338bfe2f4a513c39d2421288e2cf8571079928066f185d31d0927fe0ee819293db06340c4805493cf1d7c32c49a3831a062c00d483b88f620ec63b49a1831a061c03f499d831a062c00c499b831a061c214807e933306ac4f94883830e062c44149979be20e2c64646d78dae05024c6d1d71c4d262616f873293071774652494f8162321248fc1d3032d247633e824a9157030405f82788e271c4c3b6438987220e24649407588ae01d2451c29f052e069244bc5b90b7a0ba417686349127009c0ba89ad025a21262a6816083df092c170824e83d707ac19e81ee88ab0d4c1aa864f08aa10d204ac29509c20a3c4248094911313942664885853208b40cf81c4897f1a24444824f061605ec25f888491131a2418880df02f622162ba847690d7069c0d2824b049e0c24116829f04c2011242ec4eb09c60e0241dc83b06bd214e18985790da61dba423c2ed0729207601484290795206e1c1865d0cbe17ec2d3480f8cea314490a480586fe0e0c27283a88fb7494c3ed47f98bfa10b41e542838506069a3fbc29b03491fc618c858102f51f8e22c91f7080501d6117807501551f0e2b987150ed51ef638e87230cf21d2a3dbc6590f6b198411892148f670dfc1c1873d8ade1cf23d6c3d906b91ea62bd8d288f172e3c39947878aae05823c0c55302c1003e044800e8eff117c339477d89e21bda3bdc20b034d1dce2a7804e8ee315f43b64753854a03823a8c52118691cf627281228d9310441da429d853a34f437b86c91c311cae2a483fe87cf0f9c1ce804e8e2f) (ReplayFast.packedGroup 6 0xd541ab850085af240c7298d4706920cdc6b8820f069505a60c38189026235f433e808b0b8a0d1419f8349066e05a40c38189026235f437f87010522351c33e8345067e0d2404a82d59a86359c0df81ad16650a4633e8b3683db17e401283f10799059e0e9818d0312016c6588035006229120b2c187031204c46be818d067e16a40b381650e8e19f40f641f185ae1b5a0f6c08b067e16a40c38189026235f40c6816702ca1d1c2e2834506920cdc04a81699922141c6af83550bf2170a0b3c187031204c46be818d067e16a40c5894d126e26444d486fd134e1d1c33e824d072a098c28189a4812b09341ca8474811b19ec23a408b830e062409880951ada3534046833f069207a4045416582ca1bfc37d899482cb264c38089ae817f061c0c6807c81170594017808b012a062405f818d12ee25fc4a182f90ac614ec16887ba82cb022c04a8187031204c46a68d6d031a0cfc2d985a9069232c40f681db02ca100459e897882cb061c0c48131012a022c1a4833f03da35b46a68cb103b606344bb897f02ca1be44a182d10a7602fc2b182f90756144442787ff057105960c6833f0b521d246be86ff1301022e04a8187031204c46b6818d0316022c0b28d5f02d200940b38cb1190a0f746a987951ace05b62e88d5882d30f4419f85a9066e0f341e485ff0bfa1d246be877113da35346b6818d03120cfc1a48cb103da00cc0ed82d314621bec51a4167804a00a4658808919c905961e8818d03120cfc1a483ab18822cf2045c187031204c404a8d6d1a9a022c046c1d91a85022e04a8187031204c46a680bf1ada16cc2d4808b011a357c2008705005e33940108d4d0e0a33940c6818702ca0ecc418878902d207320b2cd4d02ce1c142b181650c19059e4328867236e1e241d881670399059616a87a509a205b2046c349067e07a404640e58bd2025a046c3550116061c0c48131012a02fc072808d01e233940308e471685039607280f1805238b2072c35519ca01847238b5c817b02f40cb408d817e158c17c83ab030e062409880951ada35340468ce502e21f2442680e501de2c4c0e640ef805206340c3816881cb14e437f8510811b02540c381890262353405f8d6d00be07343f288610c1e1bfc04685ff1af902360c38189026207c46be408b812a061c0c481311a9a02fc638817d067e0d240c580e5196207b451689e916a62d0429d856305f20b440788d5f02ca1be431f851119ca213c426808b011a1f14529880b01de05020b2c33f0b521d246be86ff16b103c638281710f92475405c814081cb35344f68021004a33943828d5e818717546bc40bf812a061c0c481310186039405f80f102ca0a4428287090b520cfc3a58d6d031a06246a683eb03a6076c658802500a50fae2d7875f068a1bd46b3818d030e0cfc1a48d4303d2254c54685ed0bde29fc1f58cb100661b044f98d528523061c0c48131012a039405f80f10522353227fc1f906cd0a466b68d5f0a0a1d7c1668d7882cb030c0b282d101e202fc0728187031204c404a8d6d0b42063419b82911ae21dbc33f87210bfe357c6a684ff0bc2180c3028ce50c6e00844d0840502d20d9a31bc187067e16cc2d48349080207b45404605882207f41b345e18b4206340c3833f0b660d245738969151e14ec0f6802f0c6e0174208843b15b513fe168818d030e0d2419b86050392076c5738969153a14ec31b805d04250a4614880be82cb03c405f8187031204c404a85af068a05943af85fb1af213fc39086790de635d40858ac089ff13fc05f81650bf603c43af8187031a256407280c3012a062409885af068a0cfc2d4874b1ace1bd456085ed156a0fac65880330bc22ada1f5c5af031a06242d9802507d60f3c21383a28bc316cc2d4802f0b631b0420144ff817e05940c38189026202546b6833f0b52357c27f874b0bc216c455b45e18bf60f5c3608d528b6317ec2d985a90d820ff227fc095030e06240988d5f017e05942fd80f10ebe03940c68959089e030c55e853b031627546b68c710b5e0d140be833f0b6616a41a4833715861c8416f86030d0a19e455b8c910de6100427f8ac1005e13846244165830e03940c48131012a1412078c187031204c404a8d6d01ca02fc07881648a0b05946b642ff85fe1bfc37e8ae885ff1fa455e40bf830e062409880951afa35b405f80e50c0a0cfc1a482ff0dfe07a454442ff830e062409880951ada02fc0728605067e0d240f48a7c817f061c0c48131012a35f42d4833f0e9203940618c710b420cdc5738ac30a761c041688af50eda18e417f80bf05663532280cc910a0e357a05fc187031a25a42278229031627842d7817d23a60cbc3c68141018202fc56f8aad15e6178457842ff8316061c4f08287052a2ac42268af082cf07cc0c68187080a059a072c3490b66061c2d4833f01ca1d2404a8189026235f490a8abf15c61bfc57640e5818602540c3818902620cfc2d4818b0a0217ec17f8b4d13ba23cc57680e50e95140e0608d1483e31c940f84501812a061c0c4813109bf35c42e68d668813016c65841678106059a072c0e50a022aac06980bf1a290bfe39282918bf607c634387208187061c0c485b30692030c90a8a1882d307cc03e40c3830e062409880951ada030c0b2cd710cca359a061c189030e02540988165018628720b3c06319c9)) (q (ReplayFast.packedGroup 6 0x62419b813d0126160c01880330f721b9c31586250216059439a81690df20bfc31c876c82cf06340c38091020a041c4b282d1011618040c48449089e1b9c0b286210c4a042c3dc80310b5904f6404880d0f1e04f404941058122061c0828abc82cb061c0c48a61020e2b8a08ac5f515a10256048809517d5042e048818703120eba04ac18703122d52048c08b030e06240988091012a042c5344095830e0624098809482171d7c26f40ef8746006a061c5f70c4e1c1a04acd790b9e359a048c187031204c46a68187031204c404585a1066e042c06185f5012203bc04a816d02cd02560c381890262042c04880ef1afa16bc2d08345067e16a419b87471aea02546bc876b0de6359c36f864918c503be0c68187000223c447e88bd00fa03ba04ac0c30d72061c0c481311aea0cfc2d48747012235f4085808b0bea18e463885af068a0d2404a811502ca196c10e8d670dee05c40e486831676170c6a381bf1a86187c3d74171830e05f40c58abd13de2fb45f78beb060a15b4394875d052a200a08ac187031204c46ba808b0bea16bc1a2833f0b520d2419b8683167604542e18d471922350c6b381bf0b8e06b46a984a308f62c9a04ac187031204c41a283491676351c6a18d67037e06b45804091867e16a404a8747012102560c38189026235f417c808b018617d42d08337012a05b6568876a8123061c0c481311afa030c08585a1031a0cdc04881650ed605b44c286ff13150246061810b030e06240988d7d0b420cdc048876b1ace2cec2e98d4682db061c0c4813102da33940fc826a82db061c0c481311ace0634041843102d903be02f8ce4812318e40488187031204c46ba8c710b5e0d1414886f7043a061c0be818b02e60acc15686ff14062bd4636856300be03bc0b84173843a061c0be818b158a27c45fd8bf90ac6017c18081710e5203be14a8be08123061c0c481311aea16bc1a2874d0e02158437d809115860c0c02f81710f9a22c43ae86b90de60d2a061c10b030e06240988d7d0b420cfc2d483370eda05940b38747018605cc07780910e020a42077cd710b420d140c68187067e16cc1a4833703fa339404180ef1abe10d42838c910d02130423b4173830e06240988d711af21d3c0b9829181221bfc5d44173830e06240988d710b420d140c6833f0b660d2419b81fd19ca020c0778d5f086a141c4418c908187061c0c481311ae2030c0c38189026235d40c38189026235c43418173173e07ec127827f1a8d05ce0c38189026235c40b981fd234105ce0c38189026235c43aa875718e205f40c5829101222af44f78bed043a07ec39481731a8e09fc5dd4291830e06240988d710dfa2e740fd826b9676351a085c187031204c46be833f0b520d2419b82d302ce1d1c148810b0e020b546b882130e9e017413542d5867e16a416981670e8e0a440c38189026235f408587010dfa16bc1a282d50dee318216ac639067e16a416981670e8e0a440c38189026235f40b2810b0e02062c37e89fb055a0acc638808b0c0205f414a82d518ba08a422791d102d10b560c3833f0b520b4c0b38747052206240988d7d02ca042c38086fd15ce35d43298c3d1ace018436f826b84d635e2085c187031204c46ba85af068a0b546bc86f305ae1bfc0858c6285af061c0c481311af2042c63642d5830e062409882d716760d141a482d51a8d0b5e3418187031204c41a283490dfe093c13f8d471ace06fc6a181ad16550a460c3818902620b4c0b3829105ae0d141a48b3b1ace06fc6a38d43035a2c5a16bcd750b5e0d146bc86f302162fe2148c187031204c46be82d302ce35d419f85a90e8e16bc1a282d71af21bcc1a586fb05210d2e0c381890262042c5fb42d7830e06240988d7d05a6059c19f85a90e8e0b5c37d834506922cec6b381bf1a86351c0d68b1485af0d2419b826b00ba0b5a169c5a106920cdc3b582d305af2cec10642d38b420cdc3b68187031204c41058d470ba6359a135c6b9030e06240988d7d067e16a41a4833703161d340b3874705a60acc37e89fb15ce15b40b887cb0f9a1fec458875d0c72083c0cc827f17920a1c13542d3830e1ae41a48337157a0c142b681710f9a22c43ae86391676083a148c6bb17d5059e33e816682d308a43334167812a022c2e28165030e06240988291120205a42e186110c26059c5a24291812a022c2e28165030e06240988d7d067e062c15682d30dfa0a442fa85c3119e237c48c824d04c60e5468a80c112210a4615682d3011617142d983490ce60a42169c08b0b8a1a2c0c48601067e0d2448d8a670b860b4c63285450e6e22943c68143005e00c40f38b7085a7022c0c381890262063430a8617185e016c1698cb08523061c0c481311ae205a42d085b30dfa1d3c6bc82910b860d541a98917086a19044864291830e06240988d7101160b5c14881c90c862db430b8c5c85af061c0c48131011617e46af818d07660ed41e8864118ba298430b803308110a461a4833710621e240e68291041e09fc127429183a6022c0c38189026206345ce8a3f0c2a00c420441698116061c0c4813117de2fa448085c30bf217d46af8d710c8619048e44095811617140c38189026235f41a2833f06920cdc33e82911a8e05a416b86fb05f2170c2fc85f51abe35c4107850703f62e1404a8c9085f30d1419f8349066e) (ReplayFast.packedGroup 6 0x312c3ea463f8a2e1cea31dc5d90ba645ba31bc1dd07ba04e42c883608c5718ac2e985cd200118ae81685d91ff9188e82e85d92075187e2708360879b026402a42d1879a147c28b82d08a031f7c218820b0ef62e0421285011b1d10963ef843104161dec5c08d8f002a0dfa1e6c3cf084a0f3230dd1110bb2421a182c30f041907860f083048c2f17342e99040885317342e990ac860b207421483048c2b0a3c26d86710ce9184e2ef85d1219914ce29985c90b8e461a308d0730b8a41da2f7d0c90b8a43322f6d1750b8a45e22f4d16d0b8a45c22f0c03d0f3a1f522d6c1db039d16463cf803c8b1717147964585a05e171481545838ebe1c8a2b6c1ad161915ae11c81648acf00641b7801e8a4f149c1e745618bbe175c865454383b22c2a29cca6b0d2d14ce89c85c52269140611c85008a63026400c451b8132014a288c72718f914162db87b68a0706a400c45018346069c14c81c689fb006c403801889d3177c2e8903e89c3290c40944df845e011226dc5b70ebe1ed414744d589c612921fdc3fb009d1346260831f8bba0c7a260cf610b9e3da225bc14701a10b4601282d1009e106c1e54425884a0b42258c2e903d112ae13f87aa88930bac1748449067a0bac17480ad00a512a6393870285fb0bd417e8f5a88af0a0491b445587a22d6a227c38b04f111362db841f0cda1964385863286ef0ddc1d8444980b2117402943e5860e0112168c3e505a110061838400882f16e420b443d85ca057220bc4b710ba11ca207c3cf14ba1b6a204c2750ea60692200c309034d0fbe2cc859b09590fae2d285ab09590f9e3af871887c306ec0d243df8b7216dc32c861b0e310f2620f866d10350f0e0c58189019d0f0611780ac875f08d402a439587263dfc2e78f7a8727176c2e88f8e83cb07940f18044869f14241d9434d84fe092a1a5c0b51e750d1e1a38f650b9a3d821a3c5d90ba63e2a19cc5470a9e0f32191c35f235a0ed218fc5d31f1d0c762ed8f688637109c1e583058f660f3a181c29d09da11ca17fc547009d0bf62e98f7a85f712ac2d184a885f317447a642f58bbe17447b042d78a0e46c216ac1d923862482069c18b0312034c67142d3884e4642168c3ef009d0ad6274837c8567008c19c42b187360f9a114c009069d087e16f88228277114409d40938452024a061c21f01850ab61f48a22852b17ec8f442918eea1efa0e1c545131107060e1834303810a3e2fd89e6851b19fc8ed42878cfe1b52135c45f0ad508962a2834c81230c34048421d85de2bea0f0c0291335077e2be8454833f0c645284173855212c20b8c4e70c7502be23180ae82db171c1e14169861a1f0a0b3c39106bd059622b80aa827b09f409e81459146092a09ec27d0496093c1708264827716942d5845306da0dac2e484a68127113c049831b02d1045e29985990a61044610281a6821b03dc928851b01c1042e34182810495041e2a58746820b08ac10640f589da1bda061c64508150256116830f033e0832048c7150ae61db2045c33f0b521c343a440098122002408b8009012204340488009030e06240898a0c801306240048a490122061c08840098122022c3008187020a276c08380c301ea002418e82b5063e0254270813b02162d441a688a123ae0a3c0488105020e061c0c6896513b6030c07a800905ee2a6c17a813d155d04ee048810513b6041c06180f500120c7c04a84e1030e062417d83c105ee2a6c17a8aaf056206344b282d1011618042d0817d0b6604ec0b2844f028a1ee43158acf0066150c0b3887505fa20d442d809307be103c02e83ab15ae195c21d4167831a061c4b2844f06920cdc33581690bde18e453b819f041d0516227803103be1fd417e8097027b0014003888514ed04ee0c3818d12ca06243108623159e016c0198cbc81eb06340c38091020a041c4b2808b03121de43ba816515ce18843118acf00b600cc63740c3831a061c0488105020e259404585a103120cdc110821d04521ee454d81650c26188c06186510eda1dbc33f8720818706340c38091020a041c4b2822902ca022c0c482210f72189456780330c462d44085861f0c2623c416889db0c020d1419f82ff069a22943c68145190e170c05b8aa90cfa0992004c1870122041408382d113b605f40c4833f0b5200242c2858b09aa136c2708ae115ba025419186d30782294c1a386f916961a743a34009830e0244082810713b6022c300818900120a1c14a828d155e0254554844d0782030c0858b5116960d3444d88a901ea159c57086cf09f903d63ac86b909f9030e04585af067e16a41c9869f14d21d1a004c18d030e0244082810712ca0b444ed85af02fa06242d9880914a6484c19787f310662eac45391d5177e00245648167044a04f4061880d0a8604ec29f86e701ea2b7400291e4818702440828107030e2b240c6896505a2022c30085b30692160c061866702ca19cc0b6810b0e6a0bfc32786510b222b5a0b6c18d030e0244082810712ca0b444ed808b0c02062431186210f722b3c01881e1051222ac1f040c38b0601740c38091020a041c478818d12ca022c30085a1031216cc19b8639082e2b5c21d843d075617e41bd8ae10ace0f043b6876f0cfe1c840618acf00660f7a09ec17d020a0b44909816714a6229c4048bab0f1e06340c38091020e259404586010b42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145613e820c82bb05fc0c2896307a2254c0be87bb02ba259c2a9854d0ab2181c4b0847112ca0e6631984671cd50916111818502fe0bbc12288b724e2095a183cdd703f2341212bc58f06520c940c2817f02b22c0c0af80b7018e03244b2855912ae25844b486930732256418382c90df2095a1ccc6930b1e0ca419286ff04af095c3994223830606140bf892504460916177804b073216940af4223830a05fc0c18925014e16541968329064216240be8005139e09144ea81c913a20254187822f042608344e68639033209bc02282f305d627844e9818f03661f746a088ad10de0adc3ad822313c619444ee424582fe060c0c2892511860b941208245094d0e660258398894f129c0ac44b580320a6407d44a79a5e035223fc559243a057a231c4630f790fee69380b11aad09e61ad84671c3505ae06e815b0a9a11c20a9c1531c3634b42418e7082a7054c691847f1c51054e23d847d1a6d041e27a8d3c814f041c6fb8153014e19f40838df7030605fc05980b51a3a352c13180cf049a046c092c8c3243903ee177804504660492053ce07020e37dc053847908fe11ec68e8de901ee03540688351052e0bac6fd80fb0502382a07dc0f7030606140bf86b90de21b7c4ef893b01be000c4fb803f14de119c4fc40a784fa36cc0838df7030606040be817f050209c413d8e0b01f6029c0b580b31a3a097c6c280450472007c1c2827901be276406689b084f309440c1818104f237bc25a89c3019a27d213cc7311bf637a40d6827882d7041c6fb815381ee129a07dc107030206140bf815301ee036407d893f02d625820a9c2811c16041c6fb8183030206140bf801b1246249449984eb01be154c25189350f2a12d46f740a7850209ec1388e07020e37dc0be8d8507f61a3406a80cf02a6154c347804502be029c11c8ab3003e1d1c2758a5f009e05dc28a468f829202d46a5468d9bee129e0598d1c87f7381c083818102fe03dc06c80fb1a3a09545058aa502d7154c253415382a60fea092c2350031041e092810702d6096c12f868d01ee1a3c0668b03081d1a3e0c1818102fa06140bf89b112460c4425f809d00891a361ab8183030205fc8ce84bf0d1a03dc4d8468d86ae060c0c2817f018e2494122c03f000505ae0928c6b024a041c0b58245060e06040bf849b1c0e1a3c03c81710d1a0b9c37e818302fe1e0406487bf13a51e060c0817d030a05fc067893f01fa0fea347c2450f021a3c247818302fa06140bf82e501920b2449280a3057d1a3e0c0817f0d1d1e060bf8181048a1bf6697868f8f7e282a0b5c2450d120d5c06f84bf08e6467469780f7019d041e092868906ae041c1228b2115662d8c0b58079081e112c70381710e8e037c346c18102fe14540648a0b143a1a3c50d4515830605fc8f889d2820f04943448357030605fc12f82630482381c0958525020e383c62b8515019a031c23989d913c205c434689de8a2b060c0c0817f1362283450e80cb0dfa11cc2d38a1e8257090403c840f019a037c098412586ae347409282410162352c662851500f204ac207451584f60a0412086890306060428e85150a4a383c3b584930f02037c06c84731376272c42386fd13911e061208689030606040bf89b1143e283406e86fd08e6211c50e449385d60582095c0df02620bac3c041259a3a04940588d4a824b0494122408d89260232092c357030606040bf8003243a049409589b101ba01e23dfc2510f7e042c13e8e0b0bba36ca1f2c29707c917d633e886a8aab17d43378554900709cc12d824a8507082414147ff8b82092c1268299011d1fd606780d50aa6057a3f9c67d0499103e344847486730ce420747e9898a0a0407447c98f92425c84f847f1f551f263e48c751f611f26241847d21851f1613882a101c11f0e0968311049d1efe344824a8f7b08f405547bb861e08c402247b9885e2eca178c6310c5a0bc42a88746881f138c20743e78bf60f9a3dac54709c615bc027473d8e7a48423d7c5d1210d1eae1ec83b28f4b117c316479f828e04ba39ec3710e7a11d23b9d21106da138c3b94793a1d20804840475983f207f486047018b8a1c023a4c1990eb11a5e1aa86968da70d54369421f8eea087a2b0c5df0e9110a62e88428888717442b040c38886030a156c5f90559149e01585268f17062c0c480d11a311de60158ff6856b13cc15a4771828e04b23b6c35323391a7e012831a87931a7c5c083c90476203a38cc7390e311d662e9861a8eaf17348454755884e0e0a0f0c02903c11d4e39c91f48e0317fc33c87008a4f17fc293474d89c61b623a4c5d90bba458a285c50b228d1cde39c862c8e5308e405644258af21da21e4c4310fbe1dec105842506fe13941e483a88e1b1d3c3f747018e721c02384c86920dd1c1e18c876e8e031ad435883390e011a9639c86a514b51c0e39c86b48e0313b425246fb8df617642ea90028df740cc2ee90008dd307f449e46178c2e40fa373c14f07791b6e34391d88dab17748bd46d38bfe4772354c8a300591a9638c830d0edd1a7e218820b10361dea34ec2a30bc50b462ff82d0863717f418d46978bfe1a142e146718b72132c36c464f84ea0f821fdc0a100890fce1f983fa8a87193c2a1466783b20732332ca410d31196e88785c52225195e7c485c51f19193e1eb8c4a8c93454c2e291568c87) (ReplayFast.packedGroup 6 0x12c01f807b062205f417780fb0686079a025c0d900f500fe03d80d90306061401f8099004222d4001403f80f60c440be80c7009600fc050804d011e01140a682f302f633f42ba857f027e000c0c185bf1196233c46288d1119a18d430483ad1cb1023e053807b018e0284047803f00960c440c181210006049413a820c824b23140e488c682432324001408f84e2023a063c07b0622029c0c1817d030a22d425a801912520a6404a892b039224b408d808f0fe205ec001823b0aea15fc02380251272197c49b8931125e19141d68e5c80f7060c063817f024201ec011815c824306140bf8183018e2494461807b014e049411489cf02d604d417282f305d627544e981c913a204840d989cc8243048404a413580f6031c0bf818311864874053807b018e05fc0c181250452273c0c28925118605f44ea81c913a2054414c815313ae0dbc090c1210269054e1c2801e824b06140bf8183018e24940538235045e273c4e881c913aa01ec0bf8183024a031e07b80c682a30c3c26f411f88ba0ffa063c0c71772055c00980c700f6047c0a880dd02fe154c0b0833d05de1a3c5438a8f14fe009c055846302ca1174545863315060df4540860306ea39020a8c21d023e055c00980c700f605441b592110f0e16e4590415181ba05fc0a8816105de0b944728a87151e2a1453e812108e22a24111815308ce1bfc22e83ff080639e4015870082a303742ab854d02a211c41118227846a079a111c17f150e29fc5408a8904f22a1210ec11f02ae031c14d807b014e05f40bf82eb0f0e09ec120827d008a224c11a822f047a2a3c5408a7b151618cc3018306823f055c00980c70536029c08f82eb09261e1c2a9836b02fa05fc12b827b048201141178226823f055c0098011018e037403d80a702fe047c172821d15422a9c54f81c9152601d4551837d0445047e0ab8013018e01ec053817f02c21e1c2d2855306d6095c1348001023e009c69d822784b2089c1ad8244843b074c0b5817f043a06cc53c421d85ca074c0b5817f043a29cc0d9c18f036508760b581030b1e0c94190821d0e6a226c3fe82b884470dd466381d71b2108760e9816b02fe1bfc0d9818f11c6048453b41b385ca368459085bd0b7217043178121026a118a0abc0c701ba0a6c03d80a7030a05fc002815712aa087419e82ef05ca0bcc175895912d205fc0c2895712a60c3c45b858f065a0ca41928121244e259404a820d0dfe25440cc818f02d606cc3ed873482430484001421d861e05fc0c2896302fa05843c388490f7601142a9855912ba25944b3822b12c211c44b486030731055e063807b014e05fc0c280dd12c622dc081858f064a162490e8959039210f44a9802b02420bbc10e896502c225742a9855912c211c44b484670dfe333c728850f07b6212c44d8734818f01ec011843d00f60a6c0638157029a029c0be817f0142023c022830f198a23a40e488e682af008c30340c780f606140bf804b116e331203dc07b018e05fc347843d05de08d402581e6818f01ec0ab80c7013210f2063c22307ca031a21ec18502fe10f21f2c5570aa6088c03d80a7030a05fc21e826982fe004c1b5825704d21a341ad88ed000509a64758002844701ec0bf818302bb230c001407b82ae029c0c1817d030a05fc010815d00f6249404e806f13a207244ea82e507ca129a03dc15d02ae00a401080a702fe0a6c03d809d013e01bc009808f0446089c07b815b0aa60dac122825706b6096655a81c91529095e66081d71b15091655d81c91531089e54b81c9156d05ae0ec81db196901ee0ab8021030a05fc03d895d0aae031e07b815a80f705fc0c2815702ba029c01080c705ca25640e4895500f6257c01480f701ba056c4b185530a9a25840b5896508ce0eb472840c78b26163c1948325030a05fc0ac815f016e031c06485570ab2255c4b0895d12d218243498227114247ac42282590912063c1ad8951002e256a0aec1570042060c0c2817f02ba24944a982ef04ad05760ab8021013a0574114c2ef03cd05760ab8071013e02740148021030605fc4e7829b0026023c0ae82238aae056c1ff80c904d105760bf8a7d14fe2a0c0c189cf02ae00a401080a71502057415b80f701ba0564543837d05d60dd44408e4c82bb32bc6ae83d907b6354416c8d6a82af088c07b822302ba09140538229007e02840ab829b011e05fc30381c911d2000a303c17f0d1d055e0ae8229014200fc111860705d6055a347c8e50005055e0ae8229044600fc05081570c0f0a6c0be817f008a0c3c347415784460574114804d007e004c17981570c0d1a3e47380028c0f181c2778cfd00060db41ab84a48c0f05fc1b586070ca2054c346c8ef000519461ab80028c0f33f400185c10d6908a60ac815b067a1694055415d848a088c14d80a7030a05fc4a9815d0d1a03740ac815b12c60cc419e82e505e60bac2a9854d12b225a44ab896102d625940e4869308ce1bfc4aa8e791ce208a4109415d830a05fc0ae895d008e10f645b800282bb06140bf824512a6088c14d80a70c0e2564172808f0482255c34680dd087a258c0ae85530a9a25544b0847112ca19442338951031e3662346c0f7044519460c2817f12c20f4400b81b912b60dac1ad8cf303f236e2303c2450446029c07b817f030a254c0e48955061e0a6c06e815d067a)) (q (ReplayFast.packedGroup 6 0x2c46a640c3801216bc2d08187067e16cc19b80c6817f0e2464c838b1c7902ae56380ab130e01944ad40ab831a061c2ae40938092024c1e8833f069207a41f880c281270d640e983d10b4216cc2d483ab07fa0ffc30086190c4a012405f920b0126361c6c980ab020e33a421b840d06ce07cc32e40ab8b4206340c385b300fa01fc10584348127482c017818d030e000c05580fb0126082c03e40938c7216cc1ac85af074a0eac2d0818d030e10dc32e81f3023223ac45c8907120a01840494119932e0e241b38d01081a38f207dc3ab0b4216cc1a48337086a268410981a30352064c4f987d50fa6265c8db91990766073c27c82ab0011037e2d785a1030e0cfc2d985a9066e1a1c34485290012031e15982c8817f16a42d9835907560ffc02483fd0c4a18640e983d1066e03ec05f81050cba10140638d811b0e13fc67440c783a60d1419f8349066e031c06f91df191a26641c88dfc81bf0d9c1d88827237e20440c9835d0bd6066c6e940bf8b5216cc1ac83ab07fe01240c6818700fe0f442d985a906b20eac1ff804901f6074c2028431017e07cc1b38d87018e037a07dc18d030e0d2419b820f00fa074c1a28349020e031c0de80fa820f361c6d3860519d103ee2d085b3075610ec1a48337041e0d1419f80fb1c0632348ef8cef082208040d58afe81f703ec3028c9d1bba2f948e08bc481f7342463f8ceb03f62f7c5f240df868a0cfc1a48337191a477c4cb8998818f074c05540c383a6365c0558d972416325c71a838b13e606c472a40ab831a062c27e40a7893a127c02740a38d06092a04ec30d0591025603a81a7062a0112047c3d9235d01ee13f807480ef1d143a585130aa2103a03ac1a5045a069a039c205034608ec40d406f8ede13642bc807880bb1a0c1a6404d89ca463a025c6f70ce6045490a404389c615440274041861e0c24199833104ca19f4127403f857a220200fc01f2026142c8a0401f803e45442869014803f1424283901c8023007c06c8041007e06040c2817f127e234c008806f000500460c0803f02fe007c0c2893f00222814020809f013a283c469805d014e16542c9832d065216240028a0900ea286403b8837009601cc026804280e7234c02e8397104a23fc0da81fb0832010a025c29b009601cc3398a15142218e41ba841880ef05fc0c0803f000a007c0208a0f030a24fc0088a050b2a164c19491ff103e023c508807b00ee287c35c86cd143617cc375408f830205fc46981850f0624fa039c8d30be601ca03dc81f23fe00fc0c0817f1412007c0c2893f002228140208a0f00ba0a6c2ca859306520c842c480050c9601dc35c875d115e20e420c8375142a012c36786eb143501de02683970be6041c50d4075830205fc50488d3030a24fc2ca8593065a0ca42f88075036a07ec205800300e201dc50840758be2234c3ee886f0186010e3c18a108083007c01f80a70b2a0cb40c0818502fe00140208043127e283c0088463140a28642f8807b1422059403a82351412281c04787dd10de29b433581fd03b6329a047c32d065206d40db81f903ae329a03dc5f1030a05fc0c0893f0b2a164c03d8a1f062601dc0618a6d141218e4117821280f717c40bf81810b2a164c1968641081601de43a8801072e01361ba804c80db08bc32f4041803e0364020801f007e06040c2817f127e234c507801101460284502806d0be217cc50c8073943619cc90a84f50c9a0a72036c181007e05fc00f8185127e004450280a1141e01b4002807303320c140cd8a0880e706040bf8a050b2a164c1968329036a1f844008379072d0106020806d830205fc01f801f01b2013606e8a14809717cc50d86cf0bc501062578041003e00fc0c0817f0086283c5088375003e00fc0bf818111a603dc66283fa8087036400f4041803e00fc1be838501b2283a00fc03f009606040c1817f1362037c4e18311030a248c4608003003e26d411a8041015605941b7859d08ba27041be89bd02f626fc1ba802b024e38cc1d689c4803f060c0c0803f118205fc4d880a70096000c0c28923003e005423089b30086118c05589c7045e26dc0e489bb145616042bf82411396197c4e089b90c82063c6d240438302060c0c2803f1246007c00a88c102fe26c4053804b00060c440508cc5008600940bd89bf0aea15fc4e289c1075a33ec0268515136d01360f981f90346371a00fc183030200fc460817f1362029c02580df1386000c0c28923137a007c11c8095136e07244dd8a2b0b3a15d42bf80ab138a27041be8043004a0dd44df83ad1c65012e0c08183007e0614491817f136223040368002807f012c01f807b0622029c0c1817d009a0a5c1758045048201cc11a809d018e05ec2cc815e80e7012c03d82eb030606140538241062205f414b804502a603ec047404d809601ec0538183030a013409082e5023201dc08c812105ca01ca08cc12105ca0cf4026804b007e01ec18880a703060614092809502310496025803f0acd01de45a808f00ee000a039c04d009601ec053818300e601b40924119811e02ac2ce817b02320492090c07b02a20134025803f0622029c0c1817d026a04fc02280c782320484063822f02a708b400c4151809600fc03d834306760a642b38175027f1fd40ac41358236129a092c121018f0494001408f925624a40e4892c809b) (ReplayFast.packedGroup 6 0x6341a4818b00321b940df404d801a1b946e485d31ca901260fc8118801b1b9407d80610012061c0c5806501c6038412082471c5a00ac01283c300be02ac00680490099003619f8009066e0b242ff83c7001a1b4a026cceb0ba63402024c349067e079c1a281bd031a05ac6da8dd9191636046e98cbb03b20484044896a801b16bc1a286f5069206f419b820d0b4216cc2d485c50b8e12b4026809308ea034c2668167084e01244c185af0b5212b40c78afd018a0032055c06100120cdc19f8e2d00560b242ff805f078e061c0c580e30dca268c1bd813480bf062c3728345031a0d2409f805e8117253c640405f80c201940c5818701c6002407082471c5a0cdc19f802b0592017c1c283bb0bfe0d541bf808a809301240a9408b8b5e168426680bf081e0da42e1405f9c5a0eec0308009066e0cfc01582c9030e062c0708241078600941238065069203ec372820d0bfe061c0c580e101c600242d783450dea017c055808b0e722dfa045c5b30b52100c33085c901161ac2055c5a10b6616a435285b080bf16bc2d085b30b520cdc02f876f02b228cc1f483a880bf0d141a481c50b5e16cc0d983e9242a206c1d380ab020e017c67541b38b5e16842d985a9095a0ea423a837f0999017e0c68187031e177c4b78afd14ea017c67b418f835606bc6ce41838366177473a40fb831a061c1a48337005201f403f842d0dca083a030c18d030e0d2419b86e5031e0184014807d01f601fa030c6e500c2061c3f48883030606720daca2f006625f208cc08903ae25d2030c18f06aa495c08c8060836702cc05a8d1482cf0d1419f8349066e059a030c349066e1b94106818f06aa21c400183bf078a018467f80b519c901860308cd1016a32c2030c18d030e0624030866903662cd40188a3a8367017c0318acc831f1b9427c85a1030e06242d48349066e062c00d818f0a5614a49179237004e008c14080e3041a12bc0d981c908f208042ee8e751a1e33740da882d107e11aa0dac4f9036908061a48337041a373c6758cbb08d620f441581b4839305ac6e780b30f1506de0598cd0836b0ecc1da840500c106ce73185dd1b91063e44181870fd21b940c781831b81063e44181870fd2177c0c7419d9b82063e2ee8e488307176c2ef8de282ff0fa416c416588f6113a09ac5af068a16cc1a48135074d05662d983490ce60d140e28337042a02ac6758d0918fe34042b481af1636190458f40ef8dc628d2032c18703160592030c18d030e03bc0308159006e254c032897482b306340c38189128a019449f4061830e062401a80610066281a077c159006603ba0acc18d031225ec01b8948817f056405f8e1282d71774500416793fa373a0b2c28101c1058668d80b11a8d05761e886b682b302fc70f838d191d054e0fc8e02824f177c6f840ef830e062451e805f1421037e3f387d90339031e0c68187086201fa061c0c71a3d01261a2833f06920cdc06f401b831a062419f834903d2079c024801b06a2171c061805481bf07f410091de803701241a4833f03ce07a40c681890036015400080c38046030c2fb80df0b8500366988d9d0b5e0d140c4833f0b52062c2568265001a3a0200dc04906920cfc0f3818d0312006c02a400d84aa120c4f5800d082503161a2833f04ca06240c5839119123284640815d04aa2ec42f9841280370d2419f81e90b8a03bc0f381d3068a062419b818b0046054c0ac8d4d003603440588d20803737f40c6818b08f2049c06287d50036205c0b38c8c82b3074c1a4833f03ce03bc0f485c50046054c2d7818d031216a40c581591ace058406884790946049c06287d50036205c1af8883017d05860588d3082b3074c1a4833f03ce03bc0f485c50046054c06185af068a06340c485b30316056423c80d104ca05841d480190352064c3e99199039e0aac4404161868a0cfc13285af0dee06341a4818b0036071c0ae8d75016234e20aec483190206c41c88b050d222c72062c5af031a16cc0c583850752140c062415983a60d2419f81e701de07a42e2802302a616bc0c681870b66062c0718159110613141d1801b017e03140d885cf1949056637285d31a8e02d46e741539a86054c05a8d9a82a7350c0c4818b02a603440abc0b11a2d054e2d781870b52062c25683c301c2038c120846d001103be0248349067e079c0f481d31b1a385c6f589ed0002008c0108d53018617dc07780090556037c0e787e5237e054c2848e1d08ea170c093c5af0b5217140cb81270959054e6f581d3039e1fb48db8cf5030e0d2419b818b076a1014208840d0dca03847128e13020a0dfc40d826b0b8503be6a985a10b5214ac0c38189031602c469280e308da0342061c5a10b5214bc06140939a4a323c6c685af068a062419f85a90692062c2e28e2b095a09940e38e1f04aa06c4209404986920cfc0f381e903a60f4404986190c5201241fc8d8d01be03bc64786e51b7606ac16780df1c2e054c1558009049a13e412883b30d7a06420a9ce131bd6385c8dc8405081a268467a40ef8b5e06342d9818b059e03ba0a8c345031a0d240c5813f837e006209ac1bf1339049e12883c2824b19fc1f34121836206bc6c040d381a602cc67f4093812604661a4833f03cd02ae0c681870155041e2d783450dee06340c38c7f1932329465086df121503ee216820e818f))) (q (q (ReplayFast.packedGroup 6 0x171c1f4859f055a0e221c6c029020d0e261b8836d08a6029a1bec3d901890da62ce85fd06d10dee0a3920286f31ce4436437786ae1a04729413f8b9204fa1bac1dd175d0dbe2cd85a323350dae1e383cb005614b21b4c42b0f6d06be7519051035e40e21adc1ab035a3aca1a6c17301cd06ee0dd814286731a2413e833904950d2633c85c50e0505c61ab8287022a394c0b8828c868b1d0c35788970d650cfe33c85f70e3104861e3812107050ce619788988607106c38f41718b7616e42db817106050cbe170840100ea0cba19bc25f007d08860a380ce81cb0884072432f91460112196cb1107650ca62dc85b715660b1c1288538864b16e436c86a30495080607b80e080f7494407b807b040207d44449210839310bc0e4432394ae0b6c1bf4321893e03520aac15500890c6e131810a862f098c48e420984121a6c18981a6815b111c056845d0c610c560108c2284e308ac0f48b8b03cd081e138825b0491026e01081750136011406f8c1e81370084103809b00f901ee341880300ba09fc03d824f0432069a188c47708e60e0c57585710a8e217402743098b7a0e0c36e857d061a195438943078e66210c2434113804a044a182c57108a2013a17fc4ed0e99068610181a085e70cc419e820c85b715dc16d42e78cfa172435a83510fe6035c173847e8417075c0e640af8862082c057881a848709041218be283ef0dfc1c1839d03ed0bbe04483db09a50b7e1ec8b3085b70db49088451014d0b662e7914285a3174c78742cf987642c215fc5d322b10af640b91b706ee0d7215cc39103622ef205fc5b9098a02fc2da42b19a660342154c5cf22bd0a762e78f248533174480a4289805633f2100c0f70b7208042a0412380f2048c2074279831a12fc3f4426b849a293c01641b7862a15ec0db40e5851200c4072426985861c8c189824e8287151416f814284270cc419e821284cf0c5c3b54259866a1daa12bc4c7024d064621383cf078e06441f683e30c3a0e0c1bf87b909ca013a123c35706aa15cc294424584761dfa036c23d00d906de662817a836706cc0db404d8b8a0134357422f8a9e08a622c804e844713d415486f2843b3d7c3ac908484330b841848044800f09f400342158d06394a105c4311b1e1f7a100c8a304fa097c04a80e083ff0dc492c850483ef131c02741f58af603820f8c5d1222907962ef90f68393107c02741b7836e3b5a0e2cfa503b63b2a0e1c0b51f2106f62e985d920e906de01781b70366076c7f541bb8f32070a0a0c32f0f1a05020dcc175025906de7f881b3836607740eb900883673b740ec8ed8833b0ba4316823703cd04ae292923702562aca0c8c00123b1063e0ba80e2831b1fa426280ab025201e20c5c38b081a0c8a0c4c1d7032d061e2ba857b00f1060e07b80e282fb0adc3f7416b837206ec02241678cfe17ec2c141618aee0db42288126827f19ec24b813e82b34814127415789c6133209fc13f08e5054e28b804e82a3093c125840105c20112061c5b9018639ca003c0070be904fe003873c826b001c3544127800e1dca053c007014d010e00380428247001c19c4121800e1ed204ac0070129046600383f28227001c1684109800e1a7a083c007063503ee00381e481eb001c3d940ed800e0ac2016c007005903ae00382be81bf001c0fa40d3800e048a063c00701d5013e003804e808b001c02240c588f646ba061c4c3000e0e0c2b88aeb08e6105c17f40bf850a069436c82a70d4203d205cc3e924b102ae1408b2c810b009c0bc80848127141c1d9408b8bfa4732032c5c50ea5018601487f880bf1f3c413404d8b7a18d2019c5c51ca5006e41883b0801b3014004c1d70f09001e00385b30b4201842d78187056600240c580e104820f0c3728345067e0d2419b8161000e16cc2d080610b5e061c15980090316038412083c300ca1b940c188830bbe0672003c0610012061c0c580e104820f0c3728007197632ac2ef8cc9110606da003c6e502a2001c64580651305001e045800703e6018400482ab001a36040eb81d10fca46fc5ca8dd2801b022c1a48337000e083c0f98345037a061c0c5804d01c2099c03080090556003401382410786017c0eb81ab01be072a006c187001a013400d8061031204bc4d080c70bbe10146c981d7035600ca045c349066e001c107818703160134070806100120d1419f91df0482022c06381268117009c1e180c2800f061c0c5800d009a038400d80610012063403e802704820f0c061818d030e020c2028349068a06f4003805f82ae350a003c1d70066022c0c68189031606ac3768943000e26d2019c009055606340c3818915f229c4510896b006604248dc8d5e809b003400d806100120aac1a2818703120d2419b818b00be013463f8ce919de1b940eb820d037a33ac0e781ab0fca2be45388a2113ca2bdc8df8563022614ec0fb80b903e20642026c05f001a006c0308345031a061c0be8189067e0d2419b818b0dca08340de804d18e6477c6468d87035602244b88941124e25444b6896b0a760b6c0848563043207fc36b816f01da2f82026c349068a017c37281bd066e0834026800d0036018400482ab031a024c6c08c8903f202240c7896c812706340c3818903ae073c3f291bf0126322c0fc897514f628a401987048127075c0c68119172a07e46e9405f868a) (ReplayFast.packedGroup 6 0x1b4c2dc842706fe1d5427281070bfa172c0c8851f077e145c027845f089a197413882e9007d03d687291092096401c31b8fbe81ab109c2fe838d06aa035407a83c70a3e145c1bf875509ca013c22f839b0cba19643b2870b0e1e170c0828633172504d62e99106820b04d4082412d835606ba07ac0f5084e0dfc1c184c70976116407683a881eb035421385270bfa04241bf875501ea139422c839f01ba04b40278557239504b62cc821f025a15e415884030cde188438e82a10431035601f80d482270dfc1c184c7045103761bf83630389035606a84271a26044c3aa85270fea037432341c586fe344c22c80f5038a153c25e857908060cfc25140d5884e149c2fe80d501ae0ad4089815f1606155c1e343918bfa04a43aa438ba2fa0e1c2e990c6870f075c245422583ae1f5c58c414384c61fca01bc2250f32050a01ac0f7038d00c6018894b006a2952018c031006e267a195c38b06550dbe1b78ef70bb63bba1b7c5df0bba3c5a0b8c17106de1714147838680e301c45eb417182e205141c5c5cf0ba63bda038c37f24163164038856a86df05c40a2836e870f05140b885d30ba23bba1b7c5d31de90d9e343824f0e421c742fd885280ef01dc176803e8477098c11d434584be2c82195cef30bba3cba0b8c0c30d1605c478781451de61774797828f85020b2a0b8c5df028a3bca075c1710ebe0a3c25c83df0cda03aa191c38b13550a26240838706bd066e3ba87770d29030e1a2832b0186066c39683228337196c0a285ef0336195c0fc82890bd214cc1ec819b0cae18440eb820b06ce1fb42068c4b0c91066e0cd8344869b2c24105419b8b764674191834d0cb61fb43ea8611161a066c105434d851217a42dd919d064614cc1ec85b9102e46dc1b08479076613e461284750bd90d261ec86431619030e2c280b5018617b21a2c1450bdd0a260a285ef0512161405a85ed01860cae2ef86488647162c794414584fa051218cc2c304950c3614f8218805b0a84016416b82d6068a0aec0230ee1014e029805503a6057216dc4990936172a0a8c27f028b01d42dc814502a101ce213807285230dfc16d838084af0a4412b4309807e191c1378044860f17fc36043058856013a173c2a50fed0b7621884da8597132c1a6867083fb0ccc0e340f383fa03cc7ac41fd8f2607e40fe909c858b0d4c33c803280bb017413f82c3865e093a025c33b067a012c26e425794ae0e7c12b813b0e3d06462ff8190810b167404242a38b8a0d12148c39f064509a6343826884771284173423185821f0a117c1bd0c2d089e1b781de81170d54045421f8bf61ee20fdc43106fd077e2a48304838b13ac117401588c2005439441bb84fa039a0c7c45d24220ff20bdc5df21e104b62bb85790cc104a62bb85790cb103ce0798f76823b1394230804e81e707ec7b640ad80fe10cc05640e581663e9a071c0b31da5037e2e8918a818307140eb81d91da102b6211804e80cb15d4185812902f5004639085730e35002e1848349001619e42e287390d5e0a8c2fb835506a60d441ab8011015a019406040c78b4616ac1ff40c18bee1c8438d85730a56168c2d285490dea18b43af82370ce502b61c884590f49019633c87390692171435782a300160d5c1a9835505d217dc032830b018e03ec0228227046e0904131801d0c5a16341dd80e709ce0e9a032c6790e720d242e286af0016019415180ad23de0ba41208227003a163407040ad858603ea032c263069101461a8835308b20e92008c6790b8a1ce435783490546002c17485f7002218b403280ad06a20d5402880fb07fe0b1c592405180020cd4186831903ce014409640ad86a20d542fb87390cf21c6c19f82c50a9203ec1ff40658e7217dc2e286790d5e0d2403282c70e3501962d582a30dea1b3491b40118bee1ce433c823701be011438d87650ec219cc2d586f4801719e42e287390d5e0d2415185f70c021a2c37c80650c5e116c184835500020d4c1a883570732038c1dd81df0b020c640058721164a0ffc027852b005e133c27a84f10dde040c0c7811d01ce1364029866f015a01140028011059603940dd89091226243c48a88d101e614fc2b2844101820cac42840e591b6238446e88d711b21dd429e872f0aca11045c7400b81c60194184835506ae0eec18c85810bee171439c862f03be19e4357845b06a60e641a8800106920a8c300868b0df20b8438a80450cde08ec118823d07221c1c040801d0dde1b340bd804f01ce040c08d85350b1a02dc10f800b11be236c46a88e111ae119c26b82dd060d002e1488909121e23e447a88bf088a002c072421f91ee245445d821f11b90eee2fb87390cf21c6c19f85490aea04a429540e38cf2171439c86af00ca17dc317845b06120d4c1ab8399069217dc39c867901d2038c27a83bb04821c6a1ddc6cd1a790e662738399067e0e9e36584b2873315242b7804e872313c41d1421f8062087a184c5f70b8a19e42e14239835e3ad40d68ea883431a244188789104e46fc5c64091850202ac26280910d121b720acc75f013905261a982810d0602ac18485c280fb09f40138175081205240ac82c1008a0684101823900f905260a482bb02590abe12e8261008901be292846f15660b1c91b86ab19061c7418985fb055e01ba1c4c5ff0a420f1a0bfc3e90b8e05fc2758370855b)) (q (ReplayFast.packedGroup 6 0x1f1413242098292035a0ffc4990b6907be0a981ef01ae079a0f7c15303ce05262658281064a05220f3c5df039b174c80b41c5899641ac165828704ee1df2075c67f01d501e6262807883870aac12441b386a2171c729416194ae0e7c0b0837e835f0d442e391e2835b1744818415987b2312a0a9c15302b105e62e88ff882d3176c80a415f81663e5a0adc5cf2045056680185d3206104e6342813882a717742e78ffc81c303843d480e681df054c077827f0d0603bc16180a280bb1a0c02e4153a042173c80f4143855602aa077c1531ff5035e265828f0291011e1a885c904c6050c25080d705ca0dc40238002817f1a041ab85b5050a02fc19386dd0b8615cc3888ad280f301e4370809105021fa414680ee82a7174c80f413d8d1204e62618310825b00342ec8ff2808f155c023815e8243177c7eb407f82f201fa08ec57d0ed1044e2ec900a82133d142069020820f150419791f281df061c56940ed9d563ae40d68ea481bb17f41e3841d060902e62e385f905e1013622e83c0809711641d1403f807e3c840eb906c807f076c07a8ee6801b17f4213800d06fe0b4c076803f0706131c22f880f04b21eda006c427070612ec263837f05a603b422f804f020e00ac00685fd07da0f1c090854d01720ea48e58229084e0e0c25d84c706fe0b4c076845f009e17f41f683c70a9a048405c83a92396152c27c866f021212bc083802b070a00341aa883b009a012c05980b51f35012e22f85c50d6618d402581e6809b109c1c184bb098e0dfc16980ed08be013c2fe83ed078e152c090866f02121a7406e804d0546079a06ec427070612ec263837f05a603b422f804f0bfa0fb41e3854d024202e41d491cb0a9619bc084803f071a054c1988897027a037205ec239035e04b40d89098801b109c006837f0eaa13942fe83c708b200fc16984c701aa01ca046c0b11fc1003601f81070056023405e87550ade14b42a3854d084e0dfc1c280250bfa047409c800d0cc6196407685a70da21d9c12781ef05910036077800d22123bec07a815a801b05641c581d702b640948bf82b70f6200343f28fdd237e21e406b40efa0da3b9c825811303b603ba0adc3dd01dd05667938f231e423b6c39380f50c161ec209cc08d017a041c012802b077e1d542b7803f0a5a15342a3854b023a16941ac842706fe13941d4813902a700fc21385fd071a0b4c8e580ed0cde079c31a85b9028a0374199827b247904e601f8107005602f43aa856f0a5a109c2a583bf0bfa0e3409c86350b7207bc2d38661028a0bca09cc03f0eaa15bc21385fd071a0ba4171833d0662481c124827d01b9047601f8107005602f43aa856f0a5a152c2a385a5084e0dfc27283bf004a17f41aa811d0b8a18b431a866f03ce012c151411d817a041c01f802b0eaa15bc29685a5084e17f43db85a70cfa2474127826102b205a200bc01701c1044e83683dd1dcd03d60ee81d91df503be270835c81db00fc21385fd0cba19641c8826681bb1dac1068660811b023405ec4272451023601f84270bfa02341e583c700560dfc3aa84e50ade0dac2d2854d0a8e02f405c83a9201e472c0588fc8817b109c2fe808d078e00fc1e587550ade0dac2a3854d0b4a13e4015802505a602f489591331e0e439480781db056e073c3f58895016212a47e4912f04c6035a05ec4270bfa0f1c3aa856f06fe00fc0ff82670ed6197419a8674811b109c1c180dd07a200fc21385fd06fe041c16984c702121164046802b21ca44ac8998f07201e076c15b81cf0fca218405e40dd884e0fb41c184bb022503561f683e3009d01ce03987b6817b1edc133888e811b03b42bc836880e7099c3b5865d066a31ea01fc0d5084e149c084837f0eaa0e1401f82c5011a037403980bd01de030408e87ed102e0d741ee8ecf016a3b22077c1c31f7d02f61c2852701de11f405e904b1df6401c1ee81dd01e902f623e83850a4e04e40ec811d0fca46fc05e41399dce3fbc1ee81db01eb04e40e240ef860e0e14293835f1026466407a80ef023b0c1c27285fd039e073415581f30cba117c31f815281eb02cc07a407381ba00fc162811d00e602cc884411d807e0b1406a80dd084e149c7cc80b51fb903763aa8109084e101c06e838880e704241aa85fd007e19e42e18171011a0b140f58307084e0dfc3aa84e501aa149c1c6807307a20e241e3851f0a2e13540ad804f023a0e840d981b508fa3aec8128f87011204e44a141b383ae00c423e906c80e7042401f82c5084e149c03980ef816206ca039c3550bfa00fc33c85c302120b14213837f070a02341ae88190fae204c3cd868b018605c429391a31fe237944f9856d04a206a47ff81a5041201cc184408d884e0dfc1aa803f058a17f433c85c30c2a0424183875509ca035429380ef0742054c28b808d0e760f1c15583d104e202cc10c8fcc84e344ac783900f1f9243940ed813919f2073a077c42706fe0d5401f82c50bfa19e42e18615021207ac183875509ca0354293838d07521f8c2d2845f07120f1c0ad865d0cb205a438587a9045244ac783900f1f9243940ed813901de1f02114c0b501663e4a07ac0f51df5087e0588fdc82a7013c201856f078d00fe213837f0eaa13942fe86d3007e0c0c1b285c70f6e0f1c3b181528433173c7e541c58b220d720c8c5cf225104162e78f1e807f) (ReplayFast.packedGroup 6 0x17348ac43a781663f1a13ac6390bae09d409e8623067209d613a8639074d09d631c8275041202cc1e543a784ea08241d342ed84fa2ce46958401008209220fec27d03fa2ce20f0c1e10b7a05a206ec2ed01b909d607b83c681cf0b9c25d827501cd0f0e1e1843e879717547d342af86ae2eda11dc74f0a1a08ea0fac5db2085055e157891c81ef175c1e5805d0bb641ea03dc27d00ba03dc03d925103ea055a11dc2b7105d011e250804704c621cc11d43cb8bbe41021e4c5db20dd0f1e82b83c581663e7a139c355176e09e212ec27304b90f0e68386ac805700ac56c40918d12131404884768783008c1fb86e6877f3b146628f4087773314165439187223eca1d3c5d520dd0b7e83582df23210e9609e8eb8874704f478f43a1804e482a038c39f00e10e6e2e791688733331401a43918b9e3ee21c6c5cf21890e2e0eb81ce862f0c5c77e429d853a3c7a1c4c0210a9215341e6437786ee42742e69098851b0a3485f4379a11e173c84343778bb2174c89b4371987245ec2e990c486d7446c2e7911686d343ac2e790e686cf0cbc81f85cf20850cfe19f85d506cb17348bd4363a0a6173c8284191832244c219fc79123050c9e193833e86bf449c2e7912486bb143415b8a5884bb0974125434da1c6003487443278baa0c9c865411d884a04741c143498b9e3e0219fd0cf0b9a436a091c5230056048a19dc5cf20cd0cce2e790b68663173c87e41fd80ea06940fe8d2a8193099419982c880b7032402d42df880a0e1416f432f8bba174c83c42338466068a0b5c045040a05aa193c5cd0b9e436a192cc3f2141063644883db1936018c43d40b987d202e2077c5df01dd01e60c68078861b08b418641818d06200a03dc27d00f505060c08140863f0f641a48c4f06990a1e34382868533108438f40eb81d60dda096c0b1006901de2ef812d027a01dc14c412d825a02fc06b412d817e04b218bc5cf1e050c461a98e52817f177c05f4309804e2b6209cd227059502fe05f813885a7082487840bf817e115c165413982720b4c013920b01dd0c1e2ee85d322e503562ef80d4860b075c1ec924e85e308c4172c0fb062a011216dc54f094909ee1638ab3004e05d444982eb245d026e91b8ab3052e09ec04d42d3817e0b2e05a8034858b03dc11041c58bbe43b209cc1c50271059e2fd875f0f8e059a09cc2c50ba602fc09c8035058e3e047b88f89059a02ac7c742c5817e04e401a8ab304a2174c1638687058607e42ef82b10bb2454c8c28a370bf6030c3458b770bba1d7c8c442c3817e04e401a85d3058e17740559114838b02fc09c8035058e02ac0e2831f0bbe02fc09c8035058e02ac09c80bf006a174c34385dd01de06bc88a913b03f20d4c6628f2f04160afe1ec8c4e838b02fc2ef85d3228618ec51b82c50bba07148b942b581663eea158d1c50ccd01de666852500de2acc91b82c702560d9c14b82650e8201da151c0b31f790a862ee9144829346dc36441398bbe052409c814902060a6605f807901dd0a3e2e98fd0821b0d44055810d000505262ef8148839717dc0e54149816a04b406bc5d301ae052436a428d8ba645d2143cb77049903b60cc81ab01d90a1633f81ae81af035c36a427f8ba63f6a13bc0b501623f3a138d10b0bae43ba133c5df21dd05462e985d922ed04b62e9914882270d741b0838508f213da05fc3b70bbe21c408980bf025a3fb2089c11302a20d5491341cd8bb243ca0a8c5df022602fc2ec85d3202e0e3481641138bbe02fc716802b0226073400681510bb23d0a0a8c1510bb23b7a0a8c1f90332075c0a886fa822700ac802800d022508e67a4800d1e9d07be05a905683970abc3378378831707640a8410d850204320afc1d702a1056e88681538b9e441a05fc5df017d054608580ab04a20aac0cb91c1039502fe05a80be825317742ec85d3231504260fc866680c30f4403040ef8bba0afa06ec73904c902fe2ec80be81ab17748a740bf8ba617fc05f91552292148434286970ea2101c27180d50c020b6c0588fd081ab454c0588fd10896037406a861d025102fe006813922ed00d60ad81ef02a603bc05f815f006a403480d90370a0e175c81980ef04fa0a0c0d380750ef607cc08480e1016647241738f9d0556054201ac153006a176c0598f94806b176c01a416984fa0c620afc15302be0ce4814415f817e054c19c8168817f07bc05f815302be0ce481482390166099c7ce415f8316057c0a980bf03de05140b0826784fa069403a81c706660cec16482068317062c0a94239828a05820c5c5cf0672408a0afc5cf02bd02fe05f815b80ba054a05fc0bf02b6062c2ed90108317054c07781ef0bb640dc28380b30bae3e74819827d062e069c3bd90351e8a038423d80f703163a820f7c10702a5056e05f815302b6406c0598f95006b09f40d381a500ea175480c877b0069056e05f815302b608e405981ef1f3908e62e780b31f2e07be13e8b39034a01d401ac0e105ce00d20adc3c90472099c8184151808a097c12440bf82b602fc8078153204603bc803829920463fbc2a1902506a6054410a85cd204d02fe0ad8153098a02fa0adc1ef02b640a2083c68704fa041a133c5cd206508e62e785d5205907be19c815382a607bc13382391ff9099e7fe814902f109660e78d55095108e62e880d71ff108a60e282948433)))) (q (q (q (ReplayFast.packedGroup 6 0x6c0468097063e0d4c05a85cf077d025e02e801b02b63dd2046cf7904120d247c1401b80ba023403e80d1002a038c05a8035081a175c0aa8b2f01ce09f41418111034a2df400d8319034e055c0d481d50b8207cc0b080b901821e8c40b91b7057a01a40358289076a0f541e98185012e158c283878f1d3a165a073d18d02d209bc2e08cc51e65038e02e82250119034602e808d00fa0342046c05d002a01f40aa811d01c6041c04680e722ce09f405a826f063200d478b81498b823312073c353063e02d401a80e70a0e09f459c8283022206940f981570352058424680c0811b0554046801500fa055408e80e3020e0d4c18f80b5006a039c283827d167206940f98cc503523ccc0a480c082c3331479a40e7913a3cda071c11d02aa005403e8095020e017407390f70a0e09f4141811106a6055c071847b011e02d41cc8f02823b055403e8161023a0d4c02e827d16fa075c1dd8f1c82c3055403e805d220505562ed86b9002a01f404a810702c205940aa82cb04fa0a0c0888319034a069c5be81570b8206a40f981d7018221040b6817f0a0e31dc25786bf0d861b1c0dd88210446067c5e8417f998a3c620b6ccc51e290596003801500fa0254083816102ca150c165831f02da09f40a28b3902d206945be81f30b7a06a40e980c10f46205c4208c4b13560f441c2838106fe12bc26384bb080a107c3298c7700d618c427c850702c60acc798416d863e05b2060c7d50fda065406081d082db0d4c2e78cc51e5905960b0807d02ca0d4c13e8b7d0b9e075c6628f1a82cb01f41654161802a01f404a810702b643b487c827d05060444283831902ae170487a847b011e0eec77c415b80fa041c0ad80b5006a001c1a986b9002a058423d8cc506d6141c047831682c3173c889415b80fa0cc2046c05d0119047602e914481eb017413b407d80fa047413e805d16fa075c1db80f481730c8c0b2881304a2466405c411d80fa176c02e81f081cf017488d40e380ba446203ec095001a01f4071827d00ba2df40eb83b71e2d038e006827d16fa075c2e783b71e1d030612881c280fb0254006805d0489005602e807d05b2005203ec05d002a01f415440b98386074203ec015017201f406081b30d06038c1658aef06e602cc2ed80e704fa01ec5be81d71da5038e06081b30d0621c41b985db016a02cc03d8f9c8183017407180b5006a2bbc1b980b30bb6039c13e807b01822df2073c07b1f89038e43885db035902e602e801500fa02e411280b5006a09f45778b7d03ae03d205cc05d01c60dcc11281070172176c2e88491231102e62e383e924b20db40bf87170171038e33e85c904e901f602e807d002901960a2825680b701741ca4015812a019400a911d023a1a0c0d990ef0956452a00ac05d00ca005489185cf223d005613e81a7034a09145be81d303ae0764101805b0b9e3c5c0598aef02da0fe400a8fd680b73c3c0598aef02da0fe47e88015a4b2038400a805a80cb017404a80650322056c6298b3904fa051410281a516fa05840e381d701ce0b9c0e480e107820a72053c3210391019604a80a704260194006835304fa0da45be81d701c60eec78540e386a6173c1dd8f0880cb0a8c6298065167209f40a28205034a2df40b081c703ae039c17388a30392038419083c101c501962838b3904fa05140f98205034a05840e388a308120a9c124806505561fbc176c6c50d762f1a151cc5305462ce413e8145040a06940b081c701ce0b9c45180b303920c847e242a398a6003405a80b3006a2bbc2e78fc1167209f40a28071052208140d2839d038e072417388a30641084e04a800d06be084c006835305462ce413e8145040a06945be8161038e075c1738f1d198a0382151c00d016a00d457785cf070e3c6a109cc53001a2ce413e8145040a06940b081c701ce0b9c45181c906420a8a053c095020e029c89e85cf227d029e6298b3904fa05141418205034a05840e380e705ce10240e480e102ee029c57783a716fa075c0598ed483fb01748a7409583fa2ce413e83e104260bb404a820085b3176c2e8913a81eb176c2e88f2e807f03d401f91088553176c13bc5d122f509d61aa834084e30dd41ed87270f3a2194096426f8a0e1eac0eb8b22848b43dc2e790f084770d4c1dd41f787ea127c92c41c9839207da119c54f07f908962ed81f084070aa48a941e184ea41720aac0d105b24512068c5db0ba245ca00fc107003d029e053832101a2228c0aa412d83b2183a08ed14f01bf173c8a4401b844a0f6400d408d878e458a03ec5d701bd007e046801f0a02017419f401f823a01f404680f1006a1a9c138812d04660adc02e8203229a3c3400f81e1229d04b602e812c84670f348ce411d811a1a9c08e420380ba0f2a0f0c38b1aaa217a046c07d01e20b2a03ec07d0119068e0138cc5028e17041188319068a09bc022820304660c52096c3cb22a1047607b9056810b15c4042408d811a140413b805d03c204740968fe31f7e3f7c7f08fd9074200d408b81a2825b02340f083a10259068e28682b70e9e08ec38684050c8a07cc1bf8c5f048a068a13bc08d03c20b2c1d0808d81e202341e782770069023602e80f1079e0f7401a85db01190f7607882cb079f489c1e6c5c102d106b605a81ac81bf176c06f43cb8bb6175c8c140c181823f0c0ee8ecc878f) (ReplayFast.packedGroup 6 0xe2a020c017028e179402a80a100f1005e00b825b01fa0882010c0210d06051c118817c80270384009809d004a177c2e980910bfa048c0208fd08027004c0704017868a051c118804501f6005a009c0130bbe020c04ec02502ad020e0128083013a09e4090409d80b604fc2ee81f9013a1a2404881b30221006e00d8f12813b0ac4128825502164592041c5dd04f23dfa009c01301c101e60f484b105c60932014c117071201fc294401380f2004c0788028808302c480b402981aa0c241654013802600a456c401380f20324067807701821724341802502160a04055830904a20984155809d05920104242830b0b0e03a408084c90026020c09d8035016a0d4401282d50229004e04f8013024d045608a821f0069033e54885c906a200940678295022a0c2401a8025016a41c483281451dcd032603c802502fe060c03b810b01560b840644183806a0094594417f804a05fa03dc5fb0ebe01ea0bfc10b015605d41708218815b013c04f80ac80f303bc157807882fb06041a2814705c901fe0118099086601fa0bdc0210a3505b628380c482d702c413f41698bbe174c3a48a3721e1055e2ef85d302ae45220b2c50706f904ee09d84348243177409041518bba17640a841619e063c0477c86830621056e104814a82af02cc0aac5df051d05461049182829717742e98fe4828b0d7410f412d8ba63f02094c2c1049d024609e80910ac1044603c811c821b01e40774109818e0b6a07bc3c308ba1ab207ac40d08224482076c507011d02164d6802702ea06e40a585290ade060c04240e18ba6177c88f40d787ae0f640b84025804a01dc1a8805b01ee0cbc0de8299050a0b7414a4095946e413a012c025027a03bc0ff8024811b174c2ef914280c3177c1504025804a04a41048b06804b0184012408b8b8e07dc08840618b8e0d4410a81f70b8e0444077403f8bbe0732012c03f004a012201fc0250ba6177c8a9803f004a03d40ec85df0ba6011c0778b0701ce455c39380610fa62f9475b80f1021901860cc919910b204240968061020d01f67bf808b1ef900fe012803f0093174c0bd403f804a174c2ef91532286174c2ef914901ce141c07a81d901de011c8ab8259056e079c18480951ef5009601f83ab01ca066401f80f1001a084418180f5004a07ac03880a90ba617640838f2b00923af2012c02515b100fe07a80d7007e04d402385d301ca443c88b91131dfa141c39383db03ba0cb201fc0d701ea011c0cc807d007e02341cf828d02a207ec0aa408d833203b40c987d50fa646dc42c85d3051a45a48be8f1f07b6023203ec0d700e20d4409c807d0412051203ec0d70bba174c0cc820909a20384195807d1d7d035e11d80d682ab0dcc0cc85d306e202547c2415384120dc20a2c5d30bba462208ec5dd0bbe457a088cc5303922174513410785fa00341a341058ba6177c8a440f586a2016c5db80f481ef174c2ef9058805706642ee802b20c103d603280f5006a177c0f740f58612016a073c5d30bbe456a072c1990ba6186c00690fc81c717740f240e1860e04a400680ee81bf17742ef916681a317dc39b40cf81ee0782060c67704b902e61398078814f04a41934097a07a007e00f8006812b016c16981f90315023609683b30e4e141c8bc407588f646c202dc05b000e01d481d820906cd01f60fc82ee80f70b1c143407580b6174c032905880d708c407d406584120cba02dc00709d100ae2ef81f4800f001c19c805d0055001e02e805b000e0ce4384405b80ba001c02d834b000e016c7a985db000e016c7a38095050609f403a81571ea211ec18c85c1165e3d5431c82391e96141c0478cc51d81016e003809500ca016c2e8907880b7016c8309053001a41a41a98b2f050609f483f80750a0e055c83e847b011e331477440658bb6019404a800700d60d8c03d807d0b9e413203ec38f00fa12bc0dd8aeb070213cc1d4407d86760a0c13e807502ae09f40d381f3034a01d40e388a3081209240b182ab03a224f43f68c4f0b9e21041d68c7720ed01ee141827d0c9e05ac15d824904be01f2035c2cb00cb176c0038095001a0e3a015c007005601947a4800705f100ae003806500560f2482b402b80ca001c03d9061011a00ac834840d020e41fc28383b510521e8413e8aef034e3ba40f9806900d602cc04481631f4e0804753408d800e016c03dc065012a001c04680a700f6025a053c27d022206940e3829f054a1024124811b019e025e2ed83c4811b019400385db182101960038709000e02540328097011a039204bc007012a019403e808d98a609f40a28111034a0a440e3839d053e0a94053407d8166173c7d1405b816a3fd200dcf1102e2394a00ac4110dd1001e19c801b000e005407a401781420dea00ac5db000f006c00381fd0036001c03e8015011a016c02e835306b209f40a28b39034a0c640f9910d035216f42a1831f16fa03048c08f2503a6312c1e886310cda194c1bf8383100a06dc00b408d80ba006c00383652305016e02e916a800f006c06f800700fa006c083839b011a025c00d815306a6331402d4097967207cc13e807d0d7200d408b80e10a1a088c04b82ed02f9025e00d8152811b173c8be405b802a0c7c082801b80ba016c00d839280b7006c02d801500fa006c046835300ba025c18f80b907763b1a05cc01500fa)) (q (ReplayFast.packedGroup 6 0x141c114909080eb01d484280b306363ea203ad0892102421403e809d00ae02d403a8ff70a0e01ec848409d86aa421405a87790005002634181d70146093c12882ab0012065a04cc4f91dde42ac60c81ed013242ca048c09108f60d8440a88630336040c05b887100ae03b427d809f013a420c84885db08ae423a04fc4e9207502761b088190fae204c8cc879b03ae0e2c5868305041600f410d828b04a60bdc0a040998a0e015a040cc3b01010246062887100ad0206858807f8ba2433a03ec613215e082486e85cf2199017e0ac807880af015c104805e80c30064662405f866642ea02bd0a50ba242da029c053189a17c460640538be6302a025c0010f3d010621c90ac803b007485284112159007620a840d2171006e108835306aa085c0478351212a03cc07a88fa8033006c002835706a60064133401b80320d5c00f8353004100661aa82cb00960d541ab801f0b82006400d8351216a00040598faf028e010418d91cb0502153c17f84a280370d5c00f835506a6020200cc357003e0074025808f00b60d441a98019212e4204849840d0036426c2ed81d92142014c1da88310f12050c0e740538a0e115c851401b86ae007c02583510032425c2e08001002e01f200cc357003e17042df801d0096023c02d801906a6000400d90a700a642ac00b8bf480a7420c1eb81d90c0a42b402984050cba198c306861f10ca46dc5e640538cca015c23c847d04a221cc7d6401b86ae007c02580530036176c030908f08ae424428385d10166017c7d4908904c601d4846406180960d5c00f801d011e016c00d85db0b82014c128840d0002015c05985d100be435c7da845704c6010486c90d507a205b202fc5c106ae007c00080171f65006e1ab801f0096006a02bc69903b2017a029c357003e012c1a9805302160272029c357003e170412585db01660a041628fb88097012c1a980050216038a025c04b000a17041ab835106a600041aa85df21de02cc7dd814706f6010400b91cb08ba08ca025c2510b82001400e805b000200a41e880410bbe0d5c1a982b521dd00a6046800503a6012c02b835706a600a420690f9032e1af40294029800a00a4025405786a60262025c35306aa0712014c1d300be0ec200ec0190002018200cc5c106ae007c0008355012200641a18a4f041a083c1638029245a17040488357003e0d0c106820f00fe293c000814f023602b407f8531061a1ffa00cc5c101220d5c00f8019041a011415d814d04d605ea00cc35106a6000411680a10456006400e805709e6012a04ecc432189024e84185db211d02461878128811f023c7ac81071eba027c04980911ed6027417e4091811e3d640488f5f013e024c23d81071eba016c05a8f3d1566115c1288f571ed20c142ed8ec3113a3d6a04fc0911ebe02cc04f8f38811f02bc0478f5b0d06016c055810b055609447ab85d705aa3d940d98f62815f0824260409d81223d7c23d80ed1d862274048809d1ebd027e18d84d0813b02d479e40998bbe3dba049c0071ece00147b94091827a0bd47ad408f863a3d6a046c07700b5021623c800b0f91020e19c801e810342ec2ed90a480fb02cc7d540438d0a010c1f5847480871a1423a8c3507de010a018c031036a2d3a035c3d107710196013808080a7024c63490ee8073411c03b90f88043429c00dc5d12179004e21484432151001600285d30bb217748c582090025001600280210026006c01c800d0475006e00d800d0ba617741048f2f03ae174c2ee819909a245cc15f8bc4803700e405985d30bba056c0128209227500160098353176e008400d80130eda001201cc1990057082409e8370800b06ac2ec85dd00ee04f4002802b0072075c59f80b501660aac01a8209010a3f9a01cc5d30bb23caa015c13d02a100160d5800506a604e42e9813d03320e8c0eb802b167e07cc15580af049e1a0c1b8401b81e2004c01c80b5003500e600980210eda174c2ec819900720e8c09e837122d205643418078807304f41d28053007244b2029c13d03f60e7c8944039827a00941a980f1244e05ac01a402180ca004a00dc3a10069004e01085df0026014c1db80b506aa00e40fc801b0bba0d54936901a803717640cc868302be006a01cc0b50bb217745838355007216e45db807c807317f41aa85c306aa49b401c40538bbe174c8a480b901dd00e63d38f3e8027004c2ef80210072014c05980ef06360552030c0991781014e08681048073174c8a185d30bb2177401c810d00ee041405a80b3006a008c035850700c245948b08fd50d06042c0558181028e0d1411882510556011416a805322ba030c11a855480d701dc073406188f602cc28382d7018a0f4403080ef00461a0c1478181028e01ac2f24061804604747e9810b028e17941d784b08073043403b819900721a0c2ee836f00c2037c8a7816522c900e608685d305a201e43ce8817236e02340eb80390f5a1eac1ec8361076200f461284d70a6e11042af80bb1c72202c42a91d5103e0a4c1cb81ab167d00ae0eb8b4880370dbc0c5801a8043177c009805b0106415c078805b20aa008405a80b31fda3e7c1638175174626b40ae905f09f20df4772402181663e7c010905f063600aa010c05b016a3fb40598f9f20c6141c23d8075011e416c77280210055020e05c802a80f31fb43ea81d7110e) (ReplayFast.packedGroup 6 0x2acc12883d901ae3bc400b8725002a31f200bc6870bee1c840ce802c802b002c095801f174601f4001887100ae00041ec8ef11dc22acc128887d10fe205c3eb89ab032a17ac7794001801604ac163801f00062e8c03e887100ae2acc12886870bee180400b8001002a05c427c87210e4a00648428097217a0c1400d82b908f204dc8e58eaa802f007c81c90811dda06240eb87d50fa61e748db919900760ec41058087080a018c0f980651eb1000600f887100ae2acc1288687058e005427c87230e4209a40008725026e006404b801b1de100460088017000a05a200bcab3246e0a5c0058ba310e2000c06386f7058e00441e8812b003e094434385f700ae01f400a84f90e461c8413480010e4a1cfc3108137019a0ffc22c8017003a025c00c9038803b006c840818903ae178200dc019210a075c60d8078803311ec1dc8c7c802f007c7798ef11dda3b8423d805316b5005600f83b3104e46fc00a801703123bc40628eec802f007c04b80c52071005684280c521010046438800b0006031c16386870bee18040b886290c4e1874390871b002213e428c81df01a6047c62c8ab3246e0a5c19b8313008a21c4001811f0256007c0e0823f03e6005400b808c802b21c408f83d1058e015c1d988310f1202ac356805b04160de2005cab3246e0a5c1288871058e17dc37c81030c02006400585c505f6099400f80dd067a0bac174801b037e13e400a802f0046009c31983d100c206e40468057010a01f400e91af006e02f451240278046187402c4015956648dc14b800b0bee171413282e905d6006400f82fb058e18040b880150c3a00a401381b8805302342318085006100562fb80190016007c00d8ab3246e0a5c2e2826501ba0ba443882c70c66031c0ef80ab048609ec1798014801717dc00c8ab3246e0a5c438801b01ba00a401682e91b6208dc13280d10212002a016c6350c5e116c3954029a46e17dc163868715660a5c06e871b0626115c1218061156648dc14b80fb0046026c0e5844904c900761d991af212e209c42b80b318fa3eaa00dc5f7156648dc14b8687058e296c390874104c900061638133026200042c086db01561dba00cc687058e01bc29280430e41005e00180f6802b17ec32e4013960e004a001ccb7000601d40a38023002a006400d825104b6097c13183b700ae05240028231002e412487190fb22020114758847b00aa06ac22a401b876e01d400180a100ad006601282ad00ad0056577800300ea051c01183b700ae052400283450462412487f90e321f601dc050910504a2096c131804522020154288847b00d5000e0a48003002a08840a38023068a08c4125829b0089000e011865102920eac00a887300aa153c1e88343066a08842778479156600a403a814700462b64001809d009613e40ef8529048e16741fe80fb06f60c5403691af003500560a3802304b6097c0a48231008a015400c80f9028e008c00e812f02ea01d401482630032032c1d5801d1832008c0a3812f113e09040b182ab04a2016c06d8061113a05dc00181190b7e00b42d283ab086e023c0b986d9012601cc16a801521a500b602885bb0b7e046419a804f031e114422d9203005a1974009401d87a20eac65b801909f2077c01f855b0aea15cc0ae8241009a01d40148251028e040c548889d00b60ecc41488270f4246fc00e891f2405007604783ab010e01b400e806700d20c040b780410f961f342ed87fb1162175c136875d178501361d58019196e00fc2b9859d03be152427c833507a201d4014826300fa096c0a383fd01f60dec18a889d010e01b4047801d076620a43d0806901e6031410e403f8a9214a405192368033097c12d8147004612dc00c8689091e08c40228055007e04640c3851d025d00fe12f825b0046051c00c86890462011402a83d1096e125424c835708f201d4014825107560ff4052920303a6467409e808f00b6493c840909b212606846344019896e008c026803f0032000a026c25f04b6051c011854f0292179402a823101f607a201fc4b704be096c1d58147004600fc577814905e2098c12f825b028e008c0a484a3046216ac02283fd00a900fe25b8263007e2bbc251403f80ea00a41d584b7028e008c2d5849d077a0f441fe8601007e42642e8889d212500fe25b84ed09c600a403a808f08f200bc08991af102620ac634889d0132429a014c3ab028e008c0028025196e01ec0a4834504620284128825b04c6011402a83d1005212dc23c854f094616ac1fe801701f60c5402d835b16b500a665b8005075602840a38149068a008c118825b008a00a418a808d06f608f402a8061009a22740568549044e14a42b9865f007d02b6014806102920d1401181470462096c022837b014a22740028315047a0154026812f02ee10dc00185bf0cba00fa014c149068a008c0a3823104b6011402a83d104a2078c0519237015a152401440ad87a2008c0a3802507fa16742948029825e05d402d80290005028e12080d902b901560a3802300aa08d42f240a18046051c0128149013a04bc4398547044213bc251889d000a0c6c071409d84960364110407b804a00142ef889d21c101d60d1800680670de4843805707b201ec1a986770066421c2328074806700cc3ab407586b2173403a908a80f70d4c03e85cd06f2422c0068057018a))) (q (q (ReplayFast.packedGroup 5 0x401085d1001d000601680572126429c000800a802b004c00380b70bbe001400a4019863600a200ac03121d9004e0148013003200544388ad48033004c00c84e9001200ba00cc5d1002a004c007c0b7001d00560108013800a00461d5801c801f02d400c400b80223bba003c083004a002c0079083000e3bbc61d90b10012004a007c00f000e01c2009c00b001e020c012903b00b60e7c0fd822e801717441b98083000e0094274800b005e0024779400f805a007c0098025001e008c02d83a10079004e0078025013d003e0118007004a0704009802906560de405381d7002a173c757804703622e5459f87d105561e5c1038c53016a1bc401c83a1011e02a4044800f0bce25ca00ac01300520094053800d00ae0de4003832b00463ab4867804700fa02d401c83a1011e005404590c8802b0b341388016802700541048012802b001c01280151de617441048eee802b00240128359006e00540174023805a00941b882090041001e01680250006001c01c803b0046001c0128003007b02d401c403b800e02d4010c02d004100e601a862b1ffa00340bc4037816e00dc0168025003e421c1bc85d10412420a01bc3ab007600ca018c031006604b42e985dd06364452018c033006e00c40968003007200ee2ef85dd21c2082487540398072177c2ee90f50412446201cc47b00723b8c03b8f0505ae05c477f85d90bbe17740b0403988f60f641be80ed06c213e42ec85df0bba205401c8863007602fc194809480770b7c88d4033805a00cc00f9080806700dc018803301063ea2019c02d0006007c3d78eeb0066420a01bc02d006e007c8424037805a04d2018c083005a0b2c09a9084805f1ebc841402d817200b2003ca91000d00b609e8083005303bc0404027a0720014822401980323eca011d0bd04120e32000c47b0001006677980031ff9005e00b8018803b0394024401b82960e42005c5df00150066859820921be173c86840178ba2434200ac00d00ad000607683d9216600540008827237e20443d690a9207617ac5869082800300047fc83b1069e10148538013187603ac8584015a1660f648558015076613e484181db002e2194433879d0f12063401e85ad1eb604dc08782ab195a3fe200bd08303b60f641d883b309f22b2c30687250c7a42b409282ce802b209c40887ad237e42ac85485eb13fe40ea008c0b51ff2000c5fa400985020022005c373187601fa000c687035e000400282c28003002c09582c7003e000c559825110e2015c000903921023bb40c487d50fa646dc8cc820b03e630fc1bb816721410006000800b02560b1c00f8ba300fa21c402b80110006) (ReplayFast.packedGroup 3 0x2dc01882092205000e00380b7000600cc0018001001a422c2e6861a8007003c0058009000202d4104803500060caa004c00b00ae003c00483d90026005402d8079102e46dc1b084690f550056004800f0016015c009800100be02d41d08fe880271a1c33e801702ca01f2005c001001a002c053400f805a054c0004009800e0024192800b84120002004c0070002176400480050699002600280368003006400a80b70026001c0198029001600040048026800300b400580070026005403e8001016e015c01980290d060f640078097057a01e2007c00b0026005402b83d900fa02d404880348017001c009801500fa)) (q (ReplayFast.packedGroup 2 0xc0028209001200040034009800600ac00240078166006a002c02d000a007c0034005800a0022003c007214d002601690ef00020ad2003c00117e9000e00185d10bbe00044c785d10bb60004003805d1fc9001e0598003805a177c1b9802100ba0aa2000c02d003e000c00280030022000c2ee8001000e) (ReplayFast.packedGroup 0 0x2d003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29868 : (runProg 6 (evenMask 217) (s29868,get4 s29868 0) p29868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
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
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h75 h82 h85 h89 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29868 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3613,Z7419,(R u65 Z30 65)⟩,⟨Z1167,Z5055,Z1167,Z1167⟩,⟨Z1974,Z5759,Z1974,Z1974⟩,⟨Z2734,(R Z6476 u85 85),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u67 67),Z3854,(R Z7568 u85 85),(R Z349 u67 67)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5213,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2150,Z5962,Z2150,Z2150⟩,⟨(R u113 Z2933 113),(R Z6662 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z617,Z4536,(R Z7664 u85 85),Z617⟩,⟨(R u32 Z1580 32),Z5335,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2307,(R Z6146 u116 116),Z2307,Z2307⟩,⟨Z3121,(R Z6978 u85 85),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4811,Z7825,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5531,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),(R Z6350 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7146 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3656,Z7466,(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z5073,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5792,Z2010,Z2010⟩,⟨Z2774,(R Z6548 u116 116),Z2774,Z2774⟩⟩,⟨⟨Z391,Z3876,Z7595,Z391⟩,⟨(R u96 Z1451 96),Z5237,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2182,Z6018,Z2182,Z2182⟩,⟨Z2986,Z6791,Z2986,Z2986⟩⟩,⟨⟨Z653,Z4732,Z7737,Z653⟩,⟨(R u32 Z1630 32),Z5389,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2338,(R Z6188 u85 85),Z2338,Z2338⟩,⟨Z3156,Z7017,Z3156,Z3156⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4875,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1851,Z5582,Z1851,Z1851⟩,⟨(R u112 Z2476 112),(R Z6381 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3384,(R Z7208 u82 82),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z276,Z3704,(R Z7497 u82 82),Z276⟩,⟨(R u89 Z1281 89),Z5114,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2035 48),Z5832,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2795,Z6581,Z2795,Z2795⟩⟩,⟨⟨Z472,Z4052,Z7614,Z472⟩,⟨(R u89 Z1504 89),Z5265,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2229,Z6061,Z2229,Z2229⟩,⟨Z3009,(R Z6887 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z694,Z4752,Z7769,Z694⟩,⟨(R u96 Z1651 96),Z5455,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),(R Z6293 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3193,(R Z7076 u116 116),Z3193,Z3193⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4913,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1907,Z5679,Z1907,Z1907⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3455,(R (R Z7232 u85 85) u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z309,Z3810,(R Z7537 u82 82),Z309⟩,⟨(R u89 Z1340 89),Z5183,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2074 112),Z5866,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2839 u115 115),Z6620,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4184,(R Z7643 u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5298,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z6100,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3055,(R Z6946 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z723,Z4777,Z7791,Z723⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5486,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2404 48),Z6320,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3250,(R Z7101 u116 116),Z3250,Z3250⟩⟩,⟨⟨Z1121,Z4935,Z1121,Z1121⟩,⟨Z1950,Z5727,Z1950,Z1950⟩,⟨(R u51 Z2633 51),Z6440,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3514,Z7276,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3617,(R Z7429 u85 85),Z159⟩,⟨Z1192,Z5059,Z1192,Z1192⟩,⟨Z1988,Z5767,Z1988,Z1988⟩,⟨Z2754,(R Z6484 u85 85),Z2754,Z2754⟩⟩,⟨⟨Z354,Z3862,(R Z7573 u85 85),Z354⟩,⟨(R u32 Z1420 32),Z5217,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,(R Z5974 u82 82),Z2162,Z2162⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6672 u116 116),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z622,Z4584,(R Z7668 u85 85),Z622⟩,⟨(R u96 Z1600 96),Z5351,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z6154,Z2313,Z2313⟩,⟨Z3133,(R Z6995 u116 116),Z3133,Z3133⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4817,(R Z7835 u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,Z5543,Z1821,Z1821⟩,⟨(R u48 Z2460 48),(R (R Z6356 u82 82) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3328,(R Z7158 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3663,Z7472,(R u65 Z233 65)⟩,⟨(R u32 Z1221 32),Z5088,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z5807,Z2016,Z2016⟩,⟨Z2779,Z6557,Z2779,Z2779⟩⟩,⟨⟨Z401,Z3880,(R Z7599 u116 116),Z401⟩,⟨(R u96 Z1458 96),Z5242,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2186,Z6032,Z2186,Z2186⟩,⟨Z2990,Z6808,Z2990,Z2990⟩⟩,⟨⟨Z660,Z4736,(R Z7748 u116 116),Z660⟩,⟨(R u32 Z1637 32),Z5410,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2342,Z6200,Z2342,Z2342⟩,⟨Z3165,(R Z7022 u116 116),Z3165,Z3165⟩⟩,⟨⟨Z989,Z4897,Z989,Z989⟩,⟨(R Z1870 u116 116),Z5586,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2480 112),(R Z6388 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3394,(R Z7215 u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z283,Z3713,(R (R Z7504 u82 82) u85 85),Z283⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5143,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2045 48),Z5836,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2805 51),Z6594,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z498,Z4080,(R Z7618 u116 116),Z498⟩,⟨(R Z1516 u85 85),Z5272,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2234 75),Z6066,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3029,Z6902,Z3029,Z3029⟩⟩,⟨⟨Z703,Z4760,(R Z7776 u116 116),Z703⟩,⟨(R u96 Z1655 96),Z5463,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6300,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3208,(R Z7086 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z1044,Z4919,Z1044,Z1044⟩,⟨Z1919,Z5700,Z1919,Z1919⟩,⟨(R u113 Z2556 113),Z6418,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7250,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3823,(R Z7544 u82 82),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5187,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u9 Z2090 9),Z5870,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2865,(R Z6632 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4212,(R Z7648 u85 85),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1556 96),Z5306,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R Z6114 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3075,(R Z6957 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z740,Z4782,(R Z7797 u116 116),Z740⟩,⟨Z1755,Z5497,Z1755,Z1755⟩,⟨(R u48 Z2408 48),(R Z6328 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3258,Z7105,Z3258,Z3258⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4957,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1956,Z5743,Z1956,Z1956⟩,⟨(R u51 Z2637 51),(R Z6453 u85 85),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3521,(R Z7398 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3632,Z7451,Z184⟩,⟨(R Z1197 u85 85),Z5065,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1993,Z5780,Z1993,Z1993⟩,⟨Z2763,(R Z6492 u85 85),Z2763,Z2763⟩⟩,⟨⟨Z360,Z3868,(R Z7577 u85 85),Z360⟩,⟨(R u32 Z1430 32),Z5221,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z5992,Z2167,Z2167⟩,⟨Z2962,Z6688,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z630 9),Z4656,(R (R Z7674 u85 85) u116 116),(R u9 Z630 9)⟩,⟨(R u96 Z1604 96),Z5369,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,Z6164,Z2319,Z2319⟩,⟨Z3145,Z7004,Z3145,Z3145⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4854,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1834,Z5551,Z1834,Z1834⟩,⟨(R u48 Z2465 48),(R Z6365 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3337,(R Z7190 u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z261,Z3670,(R Z7477 u116 116),Z261⟩,⟨(R u96 Z1236 96),Z5097,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2022,Z5811,Z2022,Z2022⟩,⟨Z2783,Z6568,Z2783,Z2783⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3885,Z7603,(R u9 (R u1 Z411 1) 9)⟩,⟨Z1480,Z5256,Z1480,Z1480⟩,⟨Z2200,Z6042,Z2200,Z2200⟩,⟨Z2994,(R Z6821 u85 85),Z2994,Z2994⟩⟩,⟨⟨(R Z667 u73 73),Z4743,Z7752,(R Z667 u73 73)⟩,⟨(R u96 Z1643 96),Z5416,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2346,(R Z6210 u116 116),Z2346,Z2346⟩,⟨Z3180,Z7030,Z3180,Z3180⟩⟩,⟨⟨Z1005,Z4904,Z1005,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5635,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),(R Z6400 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,Z7220,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z293,Z3756,(R (R Z7525 u82 82) u116 116),Z293⟩,⟨Z1307,Z5147,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,Z6601,Z2822,Z2822⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4116,(R Z7622 u116 116),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1522 32),Z5281,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z6074,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,Z6912,Z3037,Z3037⟩⟩,⟨⟨Z707,Z4768,Z7781,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2386 112),Z6309,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3223,(R Z7092 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4923,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6424,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3489,(R Z7259 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z330,Z3829,(R Z7551 u82 82),Z330⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5193,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2131 u73 73),Z5895,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2876,Z6641,Z2876,Z2876⟩⟩,⟨⟨(R Z588 u11 11),Z4236,(R (R Z7654 u85 85) u116 116),(R Z588 u11 11)⟩,⟨(R u96 Z1560 96),Z5310,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R Z6124 u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3100 u116 116),Z6964,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z748,Z4794,(R Z7805 u116 116),Z748⟩,⟨(R Z1763 u66 66),Z5502,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2429 112),Z6334,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3264,(R (R Z7112 u85 85) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R Z1147 u82 82),Z5011,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1960,Z5747,Z1960,Z1960⟩,⟨Z2647,(R Z6458 u85 85),Z2647,Z2647⟩,⟨Z3528,(R Z7406 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3641,Z7457,(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5069,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2002,Z5785,Z2002,Z2002⟩,⟨Z2770,Z6540,Z2770,Z2770⟩⟩,⟨⟨Z380,Z3872,(R Z7591 u116 116),Z380⟩,⟨(R u96 Z1444 96),Z5228,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2171,(R Z6006 u116 116),Z2171,Z2171⟩,⟨Z2978,Z6704,Z2978,Z2978⟩⟩,⟨⟨Z646,Z4704,(R Z7685 u85 85),Z646⟩,⟨(R u96 Z1608 96),Z5374,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2331,Z6182,Z2331,Z2331⟩,⟨Z3152,Z7008,Z3152,Z3152⟩⟩,⟨⟨Z936,Z4865,Z936,Z936⟩,⟨Z1844,Z5571,Z1844,Z1844⟩,⟨(R u112 Z2472 112),(R Z6373 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3372,Z7197,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3684,(R Z7491 u82 82),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5104,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,Z5815,Z2026,Z2026⟩,⟨Z2787,Z6575,Z2787,Z2787⟩⟩,⟨⟨(R u9 Z460 9),Z4012,Z7608,(R u9 Z460 9)⟩,⟨(R Z1489 u25 25),Z5260,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2218,(R Z6048 u82 82),Z2218,Z2218⟩,⟨Z2999,(R Z6863 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z676,Z4747,(R Z7756 u116 116),Z676⟩,⟨(R u96 Z1647 96),Z5427,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),Z6222,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3189,Z7040,Z3189,Z3189⟩⟩,⟨⟨Z1021,Z4908,Z1021,Z1021⟩,⟨Z1900,Z5652,Z1900,Z1900⟩,⟨(R u113 Z2508 113),Z6409,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3439,Z7225,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3761,(R (R Z7533 u82 82) u116 116),(R Z298 u66 66)⟩,⟨Z1333,Z5161,Z1333,Z1333⟩,⟨(R u112 Z2067 112),Z5862,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2834 u115 115),Z6609,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u75 Z544 75),Z4160,Z7626,(R u75 Z544 75)⟩,⟨(R u32 Z1532 32),Z5288,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z6088,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3049 u115 115),(R Z6934 u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z718,Z4773,(R Z7785 u116 116),Z718⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u112 Z2390 112),Z6314,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3234,Z7097,Z3234,Z3234⟩⟩,⟨⟨Z1102,Z4930,Z1102,Z1102⟩,⟨Z1931,Z5720,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6430,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3500,Z7265,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z341,Z3842,(R (R Z7555 u82 82) u116 116),Z341⟩,⟨(R u89 Z1397 89),Z5206,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2136,Z5938,Z2136,Z2136⟩,⟨(R u113 Z2924 113),Z6649,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z595 75),Z4364,(R Z7659 u85 85),(R u75 Z595 75)⟩,⟨(R u32 Z1575 32),Z5322,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨Z3105,(R Z6973 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z765,Z4804,(R Z7820 u116 116),Z765⟩,⟨(R u51 Z1773 51),Z5506,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2433 112),Z6342,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7137,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1160,Z5048,Z1160,Z1160⟩,⟨Z1969,Z5751,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6468 u85 85),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3572,Z7414,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3614,Z7421,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨Z1180,Z5056,Z1180,Z1180⟩,⟨Z1976,Z5760,Z1976,Z1976⟩,⟨Z2748,(R Z6478 u85 85),Z2748,Z2748⟩⟩,⟨⟨(R Z351 u67 67),Z3859,(R Z7569 u85 85),(R Z351 u67 67)⟩,⟨(R u75 Z1403 75),Z5214,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2156,Z5964,Z2156,Z2156⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6664 u116 116),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z618,Z4552,(R Z7665 u85 85),Z618⟩,⟨(R u32 Z1581 32),Z5339,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,(R Z6148 u116 116),Z2310,Z2310⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6980 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4812,Z7828,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5537,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),(R Z6352 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3318,Z7150,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3658,(R Z7468 u116 116),(R u65 Z225 65)⟩,⟨(R u32 Z1216 32),Z5075,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2013,Z5794,Z2013,Z2013⟩,⟨Z2775,Z6552,Z2775,Z2775⟩⟩,⟨⟨Z392,Z3877,Z7596,Z392⟩,⟨(R u96 Z1452 96),Z5239,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z6020,Z2183,Z2183⟩,⟨Z2987,(R Z6796 u82 82),Z2987,Z2987⟩⟩,⟨⟨Z654,Z4733,Z7739,Z654⟩,⟨(R u32 Z1631 32),Z5393,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2339,Z6193,Z2339,Z2339⟩,⟨Z3157,Z7019,Z3157,Z3157⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4879,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1865 u116 116),Z5583,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2477 112),(R Z6384 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3388,(R (R Z7209 u82 82) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z277,Z3708,(R Z7499 u82 82),Z277⟩,⟨(R u89 Z1284 89),Z5137,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2038 48),Z5833,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,Z6584,Z2796,Z2796⟩⟩,⟨⟨Z475,Z4056,Z7615,Z475⟩,⟨(R u89 Z1505 89),Z5266,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u75 Z2230 75),Z6062,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u51 Z3016 51),Z6888,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z695,Z4753,(R Z7770 u116 116),Z695⟩,⟨(R u96 Z1652 96),Z5456,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),(R Z6294 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3202,Z7078,Z3202,Z3202⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4915,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1911,Z5686,Z1911,Z1911⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6415,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3456,(R Z7233 u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z310,Z3813,(R Z7538 u82 82),Z310⟩,⟨(R u89 Z1343 89),Z5184,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u112 Z2076 112),Z5867,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,Z6622,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4192,(R Z7644 u85 85),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1547 96),Z5303,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z6102,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3056,(R (R Z6947 u82 82) u85 85),Z3056,Z3056⟩⟩,⟨⟨Z724,Z4778,Z7792,Z724⟩,⟨Z1749,Z5487,Z1749,Z1749⟩,⟨(R u48 Z2405 48),Z6322,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3251,Z7102,Z3251,Z3251⟩⟩,⟨⟨Z1137,Z4936,Z1137,Z1137⟩,⟨Z1953,Z5730,Z1953,Z1953⟩,⟨(R u51 Z2634 51),Z6442,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3515,Z7277,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3618,(R Z7430 u85 85),Z160⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨Z1989,Z5770,Z1989,Z1989⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6485 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z356,Z3863,(R Z7574 u85 85),Z356⟩,⟨(R u32 Z1424 32),Z5218,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,Z5978,Z2164,Z2164⟩,⟨Z2946,Z6676,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z624 9),Z4620,(R Z7669 u85 85),(R u9 Z624 9)⟩,⟨(R u96 Z1601 96),Z5362,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6156,Z2314,Z2314⟩,⟨Z3134,Z6999,Z3134,Z3134⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4824,(R Z7838 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,Z5547,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z6361 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3331,(R Z7159 u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3665,(R Z7474 u116 116),(R u65 Z238 65)⟩,⟨(R u96 Z1229 96),Z5091,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2017,Z5808,Z2017,Z2017⟩,⟨Z2780,Z6558,Z2780,Z2780⟩⟩,⟨⟨Z403,Z3881,Z7600,Z403⟩,⟨Z1466,Z5243,Z1466,Z1466⟩,⟨Z2187,Z6034,Z2187,Z2187⟩,⟨Z2991,Z6811,Z2991,Z2991⟩⟩,⟨⟨Z664,Z4737,Z7749,Z664⟩,⟨(R u32 Z1638 32),Z5411,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2343,Z6204,Z2343,Z2343⟩,⟨Z3166,(R Z7023 u116 116),Z3166,Z3166⟩⟩,⟨⟨Z992,Z4900,Z992,Z992⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨(R u112 Z2481 112),(R Z6392 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3395,Z7217,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z287,Z3733,(R (R Z7505 u82 82) u85 85),Z287⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5144,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),Z5837,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2807,Z6596,Z2807,Z2807⟩⟩,⟨⟨Z501,Z4088,(R Z7619 u116 116),Z501⟩,⟨Z1519,Z5274,Z1519,Z1519⟩,⟨(R u75 Z2235 75),Z6068,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3031,(R Z6903 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z704,Z4761,Z7777,Z704⟩,⟨(R u96 Z1656 96),Z5464,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),(R Z6301 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,(R Z7087 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4920,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1920,Z5701,Z1920,Z1920⟩,⟨(R (R Z2574 u82 82) u116 116),Z6420,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3463,(R Z7251 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3826,(R (R Z7546 u82 82) u116 116),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1382 u25 25),Z5189,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5871,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2866,Z6633,Z2866,Z2866⟩⟩,⟨⟨Z565,Z4216,(R Z7650 u85 85),Z565⟩,⟨(R u96 Z1557 96),Z5307,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z6118,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3077,(R Z6959 u85 85),Z3077,Z3077⟩⟩,⟨⟨(R Z745 u11 11),Z4784,Z7801,(R Z745 u11 11)⟩,⟨(R Z1760 u66 66),Z5498,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2410 48),Z6329,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3260,Z7106,Z3260,Z3260⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4984,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1957,Z5744,Z1957,Z1957⟩,⟨(R u51 Z2638 51),(R Z6454 u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3522,(R (R Z7399 u82 82) u85 85),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3635,Z7453,Z185⟩,⟨(R Z1198 u85 85),Z5066,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1995,Z5781,Z1995,Z1995⟩,⟨Z2764,Z6534,Z2764,Z2764⟩⟩,⟨⟨Z377,Z3869,Z7588,Z377⟩,⟨(R u32 Z1431 32),Z5222,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,Z5994,Z2168,Z2168⟩,⟨Z2965,Z6692,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z631 9),Z4668,(R (R Z7675 u85 85) u116 116),(R u9 Z631 9)⟩,⟨(R u96 Z1605 96),Z5370,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,Z6168,Z2327,Z2327⟩,⟨Z3146,Z7005,Z3146,Z3146⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4857,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1839,Z5558,Z1839,Z1839⟩,⟨(R u48 Z2467 48),(R Z6366 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3339,Z7192,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z262,Z3675,Z7484,Z262⟩,⟨(R u96 Z1238 96),Z5098,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2023,Z5812,Z2023,Z2023⟩,⟨Z2784,Z6569,Z2784,Z2784⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3886,Z7604,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1481,Z5257,Z1481,Z1481⟩,⟨Z2201,Z6044,Z2201,Z2201⟩,⟨Z2995,(R (R Z6823 u85 85) u116 116),Z2995,Z2995⟩⟩,⟨⟨(R Z669 u73 73),Z4744,Z7753,(R Z669 u73 73)⟩,⟨(R u96 Z1644 96),Z5417,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2347,(R Z6212 u116 116),Z2347,Z2347⟩,⟨Z3181,Z7032,Z3181,Z3181⟩⟩,⟨⟨Z1010,Z4905,Z1010,Z1010⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5649,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),(R Z6401 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,(R Z7221 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3758,(R Z7529 u82 82),(R Z294 u66 66)⟩,⟨Z1325,Z5156,Z1325,Z1325⟩,⟨(R u112 Z2061 112),Z5859,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,Z6604,Z2823,Z2823⟩⟩,⟨⟨(R Z508 u73 73),Z4124,Z7623,(R Z508 u73 73)⟩,⟨(R u32 Z1523 32),Z5283,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6076,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3044,Z6915,Z3044,Z3044⟩⟩,⟨⟨Z714,Z4769,(R Z7782 u116 116),Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2387 112),Z6310,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3224,(R Z7093 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z1095,Z4924,Z1095,Z1095⟩,⟨Z1925,Z5707,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6426 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3491,Z7260,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z334,Z3830,(R (R Z7552 u82 82) u116 116),Z334⟩,⟨(R u89 Z1390 89),Z5197,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2133 u73 73),(R Z5907 u85 85),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z2891 u116 116),Z6644,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z590 u11 11),Z4240,(R Z7656 u85 85),(R Z590 u11 11)⟩,⟨(R u96 Z1561 96),Z5311,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z6129,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3101,(R Z6965 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z749 u11 11),Z4796,(R Z7806 u116 116),(R Z749 u11 11)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z6336,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7115 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1148,Z5028,Z1148,Z1148⟩,⟨Z1966,Z5748,Z1966,Z1966⟩,⟨Z2648,(R Z6460 u85 85),Z2648,Z2648⟩,⟨Z3531,(R Z7407 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3652,Z7459,(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z5070,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2004,Z5786,Z2004,Z2004⟩,⟨Z2771,Z6541,Z2771,Z2771⟩⟩,⟨⟨Z382,Z3873,Z7592,Z382⟩,⟨(R u96 Z1445 96),Z5230,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2172,(R Z6008 u116 116),Z2172,Z2172⟩,⟨Z2979,Z6708,Z2979,Z2979⟩⟩,⟨⟨Z647,Z4708,(R Z7687 u85 85),Z647⟩,⟨(R u32 Z1627 32),Z5378,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2333,Z6184,Z2333,Z2333⟩,⟨Z3153,(R Z7010 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u51 Z943 51),Z4867,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1845,Z5577,Z1845,Z1845⟩,⟨(R u112 Z2473 112),(R Z6374 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3375,Z7199,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3697,(R Z7492 u82 82),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5106,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z5816,Z2027,Z2027⟩,⟨(R u51 Z2792 51),Z6576,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u9 Z466 9),Z4028,Z7610,(R u9 Z466 9)⟩,⟨(R u89 Z1498 89),Z5261,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2224 75),Z6050,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u51 Z3004 51),Z6864,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z678,Z4748,(R Z7757 u116 116),Z678⟩,⟨(R u96 Z1648 96),Z5429,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),Z6224,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R Z7068 u82 82),Z3190,Z3190⟩⟩,⟨⟨Z1023,Z4910,Z1023,Z1023⟩,⟨Z1901,Z5658,Z1901,Z1901⟩,⟨(R u113 Z2509 113),Z6410,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,(R Z7229 u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3762,(R Z7534 u82 82),(R Z299 u66 66)⟩,⟨(R u89 Z1336 89),Z5163,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2070 112),Z5863,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2835 u115 115),Z6612,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u75 Z545 75),Z4164,Z7628,(R u75 Z545 75)⟩,⟨(R u32 Z1533 32),Z5290,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z6092,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3050 u115 115),Z6939,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z719,Z4774,(R Z7786 u116 116),Z719⟩,⟨Z1723,Z5480,Z1723,Z1723⟩,⟨Z2401,Z6316,Z2401,Z2401⟩,⟨Z3235,Z7098,Z3235,Z3235⟩⟩,⟨⟨Z1105,Z4932,Z1105,Z1105⟩,⟨Z1934,Z5721,Z1934,Z1934⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6432,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3509,(R Z7272 u116 116),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z342,Z3847,(R Z7562 u82 82),Z342⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5208,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2144,Z5942,Z2144,Z2144⟩,⟨(R u113 Z2927 113),Z6652,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z600 75),Z4392,(R Z7660 u85 85),(R u75 Z600 75)⟩,⟨(R u32 Z1576 32),Z5326,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2300,Z6137,Z2300,Z2300⟩,⟨Z3108,(R Z6975 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z774,Z4805,(R Z7821 u116 116),Z774⟩,⟨Z1796,Z5507,Z1796,Z1796⟩,⟨(R u112 Z2434 112),Z6344,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7139 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1161,Z5049,Z1161,Z1161⟩,⟨Z1970,Z5752,Z1970,Z1970⟩,⟨(R u113 Z2718 113),(R (R Z6469 u85 85) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3575,Z7415,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3615,(R Z7425 u85 85),Z141⟩,⟨Z1181,Z5057,Z1181,Z1181⟩,⟨Z1977,Z5764,Z1977,Z1977⟩,⟨Z2749,(R Z6480 u85 85),Z2749,Z2749⟩⟩,⟨⟨(R Z352 u67 67),Z3860,(R Z7571 u85 85),(R Z352 u67 67)⟩,⟨(R u75 Z1406 75),Z5215,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2158,Z5970,Z2158,Z2158⟩,⟨(R u113 Z2936 113),(R Z6666 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u9 Z619 9),Z4560,(R Z7666 u85 85),(R u9 Z619 9)⟩,⟨(R u32 Z1582 32),Z5342,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,Z6149,Z2311,Z2311⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6981 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4815,(R Z7833 u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u48 Z2457 48),(R (R Z6353 u82 82) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3322,(R Z7152 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3660,Z7469,(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z5081,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z5795,Z2014,Z2014⟩,⟨Z2776,Z6554,Z2776,Z2776⟩⟩,⟨⟨Z395,Z3878,Z7597,Z395⟩,⟨(R u96 Z1456 96),Z5240,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2184,Z6022,Z2184,Z2184⟩,⟨Z2988,(R Z6799 u82 82),Z2988,Z2988⟩⟩,⟨⟨Z658,Z4734,(R Z7742 u116 116),Z658⟩,⟨(R u32 Z1634 32),Z5394,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2340,Z6194,Z2340,Z2340⟩,⟨Z3158,Z7020,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4884,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1866,Z5584,Z1866,Z1866⟩,⟨(R u112 Z2478 112),(R Z6385 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3392,(R Z7210 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z281,Z3710,(R (R Z7502 u82 82) u85 85),Z281⟩,⟨(R u89 Z1287 89),Z5139,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2039 48),Z5834,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,Z6588,Z2797,Z2797⟩⟩,⟨⟨Z478,Z4064,Z7616,Z478⟩,⟨Z1508,Z5267,Z1508,Z1508⟩,⟨(R u75 Z2231 75),Z6064,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u51 Z3017 51),(R Z6895 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z697,Z4754,Z7774,Z697⟩,⟨(R u96 Z1653 96),Z5459,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),(R Z6296 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3206,Z7080,Z3206,Z3206⟩⟩,⟨⟨(R Z1040 u116 116),Z4916,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1912,Z5692,Z1912,Z1912⟩,⟨(R u113 Z2553 113),Z6416,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3458,(R Z7236 u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z320,Z3816,(R Z7539 u82 82),Z320⟩,⟨(R Z1359 u82 82),Z5185,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨Z2841,Z6624,Z2841,Z2841⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4196,(R Z7645 u85 85),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1548 96),Z5304,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z6110,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3073,(R Z6950 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z738,Z4779,Z7794,Z738⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨(R u48 Z2406 48),Z6324,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3252,Z7103,Z3252,Z3252⟩⟩,⟨⟨Z1141,Z4937,Z1141,Z1141⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨(R u51 Z2635 51),Z6444,(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3517,(R Z7281 u116 116),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3619,(R Z7432 u85 85),Z161⟩,⟨(R Z1195 u85 85),Z5062,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1990,Z5771,Z1990,Z1990⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6488 u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z357,Z3864,(R Z7575 u85 85),Z357⟩,⟨(R u32 Z1425 32),Z5219,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,(R Z5982 u85 85),Z2165,Z2165⟩,⟨Z2958,Z6680,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z625 9),Z4632,(R Z7671 u85 85),(R u9 Z625 9)⟩,⟨(R u96 Z1602 96),Z5363,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,Z6160,Z2315,Z2315⟩,⟨Z3135,Z7002,Z3135,Z3135⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4825,Z7851,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1828,Z5548,Z1828,Z1828⟩,⟨(R u48 Z2462 48),(R Z6362 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3333,(R Z7160 u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3666,(R Z7475 u116 116),(R Z244 u85 85)⟩,⟨(R u96 Z1232 96),Z5093,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z5809,Z2019,Z2019⟩,⟨Z2781,Z6560,Z2781,Z2781⟩⟩,⟨⟨Z404,Z3883,Z7601,Z404⟩,⟨Z1475,Z5245,Z1475,Z1475⟩,⟨Z2188,Z6036,Z2188,Z2188⟩,⟨Z2992,(R Z6812 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R Z665 u73 73),Z4740,Z7750,(R Z665 u73 73)⟩,⟨(R u32 Z1639 32),Z5412,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2344,Z6205,Z2344,Z2344⟩,⟨Z3167,(R Z7024 u116 116),Z3167,Z3167⟩⟩,⟨⟨Z993,Z4902,Z993,Z993⟩,⟨Z1873,Z5603,Z1873,Z1873⟩,⟨(R u112 Z2482 112),(R Z6396 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3397,Z7218,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z288,Z3735,(R (R (R Z7506 u82 82) u85 85) u116 116),Z288⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5145,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),Z5847,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2816,Z6597,Z2816,Z2816⟩⟩,⟨⟨Z504,Z4092,(R Z7620 u116 116),Z504⟩,⟨(R u32 Z1520 32),Z5277,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z6072,Z2236,Z2236⟩,⟨Z3032,(R Z6905 u85 85),Z3032,Z3032⟩⟩,⟨⟨Z705,Z4763,Z7778,Z705⟩,⟨(R u96 Z1657 96),Z5473,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2378 112),(R Z6302 u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3211,(R (R Z7089 u82 82) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4921,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1922,Z5704,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6421,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3465,Z7255,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z328,Z3827,(R Z7547 u82 82),Z328⟩,⟨(R (R Z1386 u11 11) u25 25),Z5191,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨Z2110,Z5872,Z2110,Z2110⟩,⟨Z2869,Z6636,Z2869,Z2869⟩⟩,⟨⟨Z579,Z4220,(R Z7652 u85 85),Z579⟩,⟨(R u96 Z1558 96),Z5308,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z6120,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3078,Z6961,Z3078,Z3078⟩⟩,⟨⟨(R Z746 u11 11),Z4785,(R Z7803 u116 116),(R Z746 u11 11)⟩,⟨(R Z1761 u66 66),Z5499,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2411 48),Z6330,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3261,(R Z7108 u85 85),Z3261,Z3261⟩⟩,⟨⟨(R Z1145 u85 85),Z5001,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1958,Z5745,Z1958,Z1958⟩,⟨Z2645,(R Z6456 u85 85),Z2645,Z2645⟩,⟨Z3524,(R Z7402 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3637,Z7454,Z186⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z1996,Z5782,Z1996,Z1996⟩,⟨Z2768,Z6536,Z2768,Z2768⟩⟩,⟨⟨Z378,Z3870,Z7589,Z378⟩,⟨(R u32 Z1432 32),Z5225,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2169,Z5996,Z2169,Z2169⟩,⟨(R (R Z2967 u50 50) u57 57),Z6696,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z634,Z4688,(R (R Z7676 u85 85) u116 116),Z634⟩,⟨(R u96 Z1606 96),Z5371,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,Z6174,Z2328,Z2328⟩,⟨Z3147,Z7006,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4858,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z5562,Z1840,Z1840⟩,⟨(R u48 Z2469 48),(R Z6368 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3341,Z7193,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z263,Z3677,Z7486,Z263⟩,⟨(R u96 Z1241 96),Z5100,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,Z5813,Z2024,Z2024⟩,⟨Z2785,Z6570,Z2785,Z2785⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3976,Z7605,(R u9 (R u1 Z424 1) 9)⟩,⟨Z1482,Z5258,Z1482,Z1482⟩,⟨Z2203,(R Z6045 u82 82),Z2203,Z2203⟩,⟨Z2997,(R Z6842 u116 116),Z2997,Z2997⟩⟩,⟨⟨(R Z670 u73 73),Z4745,(R Z7754 u116 116),(R Z670 u73 73)⟩,⟨(R u96 Z1645 96),Z5422,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2348,Z6216,Z2348,Z2348⟩,⟨Z3182,Z7034,Z3182,Z3182⟩⟩,⟨⟨Z1014,Z4906,Z1014,Z1014⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5650,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6402 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3436,Z7222,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3759,(R Z7531 u82 82),(R Z295 u66 66)⟩,⟨Z1327,Z5158,Z1327,Z1327⟩,⟨(R u112 Z2064 112),Z5860,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2827,(R Z6606 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4132,Z7624,(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1530 32),Z5284,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),(R Z6080 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3046 u115 115),Z6916,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z716,Z4770,(R Z7783 u116 116),Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5477,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2388 112),Z6312,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3225,(R Z7094 u82 82),Z3225,Z3225⟩⟩,⟨⟨Z1096,Z4926,Z1096,Z1096⟩,⟨Z1929,Z5712,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6428 u116 116),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z336,Z3831,(R (R Z7553 u82 82) u116 116),Z336⟩,⟨(R u75 Z1394 75),Z5198,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2134 u73 73),(R Z5930 u116 116),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2892 u116 116),Z6646,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z591,Z4308,(R Z7657 u85 85),Z591⟩,⟨(R u32 Z1573 32),Z5312,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6130,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3103 u116 116),Z6966,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 Z761 75),Z4799,(R Z7818 u116 116),(R u75 Z761 75)⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z6338,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7116 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1149,Z5036,Z1149,Z1149⟩,⟨Z1967,Z5749,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R Z6464 u85 85),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3533,(R Z7409 u82 82),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3653,Z7460,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z5071,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2006,Z5787,Z2006,Z2006⟩,⟨Z2772,Z6542,Z2772,Z2772⟩⟩,⟨⟨Z385,Z3874,Z7593,Z385⟩,⟨(R u96 Z1446 96),Z5233,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2177,Z6014,Z2177,Z2177⟩,⟨Z2984,Z6711,Z2984,Z2984⟩⟩,⟨⟨Z648,Z4720,Z7734,Z648⟩,⟨(R u32 Z1628 32),Z5379,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2334,(R Z6185 u85 85),Z2334,Z2334⟩,⟨Z3154,Z7014,Z3154,Z3154⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4868,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1846,Z5579,Z1846,Z1846⟩,⟨(R u112 Z2474 112),(R (R Z6378 u82 82) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3378,Z7200,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3701,(R Z7494 u82 82),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5107,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,Z5830,Z2028,Z2028⟩,⟨(R u51 Z2793 51),(R Z6578 u116 116),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u9 Z469 9),Z4032,(R Z7612 u116 116),(R u9 Z469 9)⟩,⟨(R u89 Z1499 89),Z5263,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2226,(R Z6054 u85 85),Z2226,Z2226⟩,⟨Z3005,(R Z6870 u116 116),Z3005,Z3005⟩⟩,⟨⟨Z680,Z4750,(R Z7758 u116 116),Z680⟩,⟨(R u96 Z1649 96),Z5430,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),Z6228,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3191,Z7069,Z3191,Z3191⟩⟩,⟨⟨(R Z1036 u82 82),Z4911,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1905,Z5662,Z1905,Z1905⟩,⟨(R u113 Z2515 113),Z6412,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3452,(R Z7230 u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z300,Z3763,(R Z7535 u82 82),Z300⟩,⟨(R u89 Z1337 89),Z5164,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2071 112),Z5864,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2836 u115 115),Z6613,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R u75 Z548 75),Z4168,Z7630,(R u75 Z548 75)⟩,⟨(R u32 Z1534 32),Z5293,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z6094,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3051 u115 115),Z6941,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z720,Z4775,Z7788,Z720⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5483,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z6317,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3236,Z7099,Z3236,Z3236⟩⟩,⟨⟨Z1114,Z4933,Z1114,Z1114⟩,⟨Z1943,Z5723,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6434,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3510,Z7273,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3848,(R Z7564 u82 82),(R Z347 u67 67)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5211,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z6656 u116 116),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z605,Z4404,(R (R Z7661 u85 85) u116 116),Z605⟩,⟨(R u32 Z1577 32),Z5330,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,Z6140,Z2305,Z2305⟩,⟨Z3109,(R (R Z6976 u85 85) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z777,Z4806,(R Z7822 u116 116),Z777⟩,⟨(R Z1812 u115 115),Z5508,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2435 112),Z6346,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7141,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1164,Z5053,Z1164,Z1164⟩,⟨Z1971,Z5753,Z1971,Z1971⟩,⟨(R u113 Z2719 113),(R (R Z6470 u85 85) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3589,(R Z7417 u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3616,(R Z7427 u85 85),Z158⟩,⟨Z1184,Z5058,Z1184,Z1184⟩,⟨Z1978,Z5765,Z1978,Z1978⟩,⟨Z2750,(R Z6481 u85 85),Z2750,Z2750⟩⟩,⟨⟨Z353,Z3861,(R (R Z7572 u85 85) u116 116),Z353⟩,⟨(R u32 Z1419 32),Z5216,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z5972,Z2159,Z2159⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6668 u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z621,Z4576,(R (R Z7667 u85 85) u116 116),Z621⟩,⟨(R u96 Z1599 96),Z5345,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z6152,Z2312,Z2312⟩,⟨Z3132,Z6994,Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4816,(R Z7834 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1820,Z5541,Z1820,Z1820⟩,⟨(R u48 Z2458 48),(R (R Z6354 u82 82) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3326,Z7153,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3661,Z7470,(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),Z5087,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z5801,Z2015,Z2015⟩,⟨Z2777,Z6556,Z2777,Z2777⟩⟩,⟨⟨Z398,Z3879,Z7598,Z398⟩,⟨(R u96 Z1457 96),Z5241,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2185,Z6029,Z2185,Z2185⟩,⟨Z2989,(R Z6804 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z659,Z4735,Z7746,Z659⟩,⟨(R u32 Z1636 32),Z5398,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2341,Z6197,Z2341,Z2341⟩,⟨Z3163,Z7021,Z3163,Z3163⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4896,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1869 u116 116),Z5585,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2479 112),(R Z6386 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3393,(R Z7213 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z282,Z3712,(R (R Z7503 u82 82) u85 85),Z282⟩,⟨(R u89 Z1293 89),Z5140,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2044 48),Z5835,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2804 51),Z6592,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z497,Z4068,Z7617,Z497⟩,⟨(R u89 Z1511 89),Z5269,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u75 Z2233 75),Z6065,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u51 Z3019 51),Z6899,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z702,Z4757,Z7775,Z702⟩,⟨(R u96 Z1654 96),Z5462,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6298,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3207,(R Z7085 u82 82),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4917,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1918,Z5699,Z1918,Z1918⟩,⟨(R u113 Z2554 113),Z6417,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3460,(R Z7237 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3817,(R (R Z7540 u82 82) u116 116),(R (R Z322 u3 3) u5 5)⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨Z2084,Z5869,Z2084,Z2084⟩,⟨Z2864,Z6628,Z2864,Z2864⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4200,(R (R Z7646 u85 85) u116 116),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z5305,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z6112,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3074,(R Z6952 u82 82),Z3074,Z3074⟩⟩,⟨⟨Z739,Z4780,Z7796,Z739⟩,⟨Z1752,Z5495,Z1752,Z1752⟩,⟨(R u48 Z2407 48),(R Z6326 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3255,Z7104,Z3255,Z3255⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4939,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1955,Z5733,Z1955,Z1955⟩,⟨(R u51 Z2636 51),Z6448,(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3519,Z7288,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3620,Z7446,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1196 u85 85),Z5063,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1992,Z5778,Z1992,Z1992⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6489 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z359,Z3866,(R Z7576 u85 85),Z359⟩,⟨(R u32 Z1426 32),Z5220,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2166,Z5990,Z2166,Z2166⟩,⟨Z2959,Z6684,Z2959,Z2959⟩⟩,⟨⟨Z628,Z4644,(R (R Z7673 u85 85) u116 116),Z628⟩,⟨(R u96 Z1603 96),Z5368,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,Z6162,Z2318,Z2318⟩,⟨Z3143,(R Z7003 u116 116),Z3143,Z3143⟩⟩,⟨⟨Z894,Z4848,Z894,Z894⟩,⟨Z1831,Z5550,Z1831,Z1831⟩,⟨(R u48 Z2464 48),(R Z6364 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3335,(R Z7161 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z247,Z3668,(R Z7476 u116 116),Z247⟩,⟨(R u96 Z1235 96),Z5095,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z5810,Z2020,Z2020⟩,⟨Z2782,Z6564,Z2782,Z2782⟩⟩,⟨⟨Z405,Z3884,Z7602,Z405⟩,⟨Z1476,Z5253,Z1476,Z1476⟩,⟨Z2189,Z6041,Z2189,Z2189⟩,⟨Z2993,Z6816,Z2993,Z2993⟩⟩,⟨⟨(R Z666 u73 73),Z4742,Z7751,(R Z666 u73 73)⟩,⟨(R u32 Z1642 32),Z5414,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2345,Z6208,Z2345,Z2345⟩,⟨Z3179,(R Z7025 u116 116),Z3179,Z3179⟩⟩,⟨⟨Z999,Z4903,Z999,Z999⟩,⟨(R (R Z1892 u33 33) u53 53),Z5624,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R Z6398 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3399,Z7219,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z289,Z3741,(R (R Z7508 u82 82) u85 85),Z289⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5146,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2050 48),Z5849,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,Z6600,Z2821,Z2821⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4104,(R Z7621 u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1521 32),Z5280,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z6073,Z2242,Z2242⟩,⟨Z3035,Z6910,Z3035,Z3035⟩⟩,⟨⟨Z706,Z4767,Z7780,Z706⟩,⟨(R u96 Z1658 96),Z5474,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2385 112),(R Z6304 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3222,(R Z7091 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4922,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1923,Z5705,Z1923,Z1923⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6422,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3488,Z7258,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z329,Z3828,(R Z7550 u82 82),Z329⟩,⟨(R u89 Z1388 89),Z5192,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2130,Z5879,Z2130,Z2130⟩,⟨Z2870,Z6640,Z2870,Z2870⟩⟩,⟨⟨Z581,Z4228,(R Z7653 u85 85),Z581⟩,⟨(R u96 Z1559 96),Z5309,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R Z6122 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3081,Z6962,Z3081,Z3081⟩⟩,⟨⟨(R Z747 u11 11),Z4789,(R Z7804 u116 116),(R Z747 u11 11)⟩,⟨(R Z1762 u66 66),Z5501,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2428 112),Z6332,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3262,(R Z7109 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5007,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨Z2646,(R Z6457 u85 85),Z2646,Z2646⟩,⟨Z3525,(R Z7404 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3639,(R Z7455 u116 116),Z187⟩,⟨(R Z1200 u85 85),Z5068,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1997,Z5783,Z1997,Z1997⟩,⟨Z2769,Z6538,Z2769,Z2769⟩⟩,⟨⟨Z379,Z3871,Z7590,Z379⟩,⟨(R u96 Z1440 96),Z5226,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z5998,Z2170,Z2170⟩,⟨(R (R Z2971 u50 50) u57 57),Z6700,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z637 9),Z4696,(R (R Z7677 u85 85) u116 116),(R u9 Z637 9)⟩,⟨(R u96 Z1607 96),Z5372,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2329,(R Z6178 u82 82),Z2329,Z2329⟩,⟨Z3151,Z7007,Z3151,Z3151⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4860,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z5564,Z1843,Z1843⟩,⟨(R u48 Z2471 48),(R Z6370 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3352,(R Z7196 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z267,Z3683,Z7488,Z267⟩,⟨(R u96 Z1242 96),Z5101,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z5814,Z2025,Z2025⟩,⟨Z2786,Z6572,Z2786,Z2786⟩⟩,⟨⟨Z459,Z3984,(R Z7606 u116 116),Z459⟩,⟨Z1486,Z5259,Z1486,Z1486⟩,⟨Z2217,(R Z6046 u82 82),Z2217,Z2217⟩,⟨Z2998,(R Z6850 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z671,Z4746,(R Z7755 u116 116),Z671⟩,⟨(R u96 Z1646 96),Z5423,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2349 48),Z6221,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3184,Z7036,Z3184,Z3184⟩⟩,⟨⟨Z1015,Z4907,Z1015,Z1015⟩,⟨Z1899,Z5651,Z1899,Z1899⟩,⟨(R u113 Z2507 113),(R Z6404 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3437,Z7224,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3760,(R Z7532 u82 82),(R Z296 u66 66)⟩,⟨(R Z1330 u25 25),Z5160,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2065 112),Z5861,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2833,(R Z6608 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4152,Z7625,(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1531 32),Z5287,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6084,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3047 u115 115),(R Z6932 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z717,Z4771,(R Z7784 u116 116),Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5478,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2389 112),Z6313,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3226,(R Z7095 u85 85),Z3226,Z3226⟩⟩,⟨⟨Z1101,Z4927,Z1101,Z1101⟩,⟨Z1930,Z5714,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6429,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3496,Z7263,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z340,Z3832,(R (R Z7554 u82 82) u116 116),Z340⟩,⟨(R u75 Z1396 75),Z5203,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2135 u73 73),Z5934,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2921 113),Z6648,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z593 75),Z4348,(R Z7658 u85 85),(R u75 Z593 75)⟩,⟨(R u32 Z1574 32),Z5313,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,Z6134,Z2292,Z2292⟩,⟨(R Z3104 u116 116),Z6969,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 Z763 75),Z4802,(R Z7819 u116 116),(R u75 Z763 75)⟩,⟨(R u51 Z1771 51),Z5505,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2432 112),Z6340,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7133,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1159,Z5044,Z1159,Z1159⟩,⟨Z1968,Z5750,Z1968,Z1968⟩,⟨(R u113 Z2712 113),(R Z6465 u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3566,(R Z7411 u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3654,(R Z7462 u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z5072,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5788,Z2009,Z2009⟩,⟨Z2773,(R Z6546 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z386,Z3875,Z7594,Z386⟩,⟨(R u96 Z1450 96),Z5236,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2180,Z6016,Z2180,Z2180⟩,⟨Z2985,Z6712,Z2985,Z2985⟩⟩,⟨⟨Z652,Z4728,(R Z7735 u116 116),Z652⟩,⟨(R u32 Z1629 32),Z5381,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,(R Z6186 u85 85),Z2335,Z2335⟩,⟨Z3155,(R Z7016 u116 116),Z3155,Z3155⟩⟩,⟨⟨Z967,Z4869,Z967,Z967⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨(R u112 Z2475 112),(R (R Z6380 u82 82) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3380,(R Z7206 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z275,Z3703,(R (R Z7495 u82 82) u116 116),Z275⟩,⟨Z1250,Z5110,Z1250,Z1250⟩,⟨Z2029,Z5831,Z2029,Z2029⟩,⟨(R u51 Z2794 51),(R Z6580 u116 116),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z471,Z4044,Z7613,Z471⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨(R u75 Z2228 75),(R Z6056 u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u51 Z3007 51),(R Z6872 u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z692,Z4751,Z7768,Z692⟩,⟨(R u96 Z1650 96),Z5453,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),Z6232,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3192,Z7073,Z3192,Z3192⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4912,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1906,Z5671,Z1906,Z1906⟩,⟨(R u113 Z2516 113),Z6413,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3454,(R Z7231 u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z308,Z3764,(R Z7536 u82 82),Z308⟩,⟨(R u89 Z1339 89),Z5171,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2073 112),Z5865,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2838 u115 115),Z6616,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 Z557 75),Z4172,Z7632,(R u75 Z557 75)⟩,⟨(R u32 Z1535 32),Z5296,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6096,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3054,Z6942,Z3054,Z3054⟩⟩,⟨⟨Z721,Z4776,Z7789,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6318,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3248,Z7100,Z3248,Z3248⟩⟩,⟨⟨Z1119,Z4934,Z1119,Z1119⟩,⟨Z1948,Z5724,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6436,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3512,Z7274,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3849,(R Z7566 u82 82),(R Z348 u67 67)⟩,⟨(R u89 Z1401 89),Z5212,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2146,Z5958,Z2146,Z2146⟩,⟨(R u113 Z2930 113),(R Z6660 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z611,Z4512,(R Z7662 u85 85),Z611⟩,⟨(R u32 Z1578 32),Z5332,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2306,Z6142,Z2306,Z2306⟩,⟨Z3115,(R Z6977 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4808,Z7824,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5520,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z6348,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7143,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1165,Z5054,Z1165,Z1165⟩,⟨Z1972,Z5757,Z1972,Z1972⟩,⟨(R u113 Z2724 113),(R (R Z6472 u85 85) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3596,Z7418,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29868 ok29868)
