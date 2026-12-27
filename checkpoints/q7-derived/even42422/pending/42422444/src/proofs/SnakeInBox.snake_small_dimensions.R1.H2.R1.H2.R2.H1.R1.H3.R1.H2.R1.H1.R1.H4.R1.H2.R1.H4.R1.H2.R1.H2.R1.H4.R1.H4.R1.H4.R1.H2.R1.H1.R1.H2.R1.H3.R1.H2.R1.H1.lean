import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s15203 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 945840589646643226) (lf 1171593) (lf 1171593)) (lf 12416622761) (lf 8523604059) (lf 3506553)) (node (node (lf 117110136316053) (lf 945866977925742662) (lf 117110136316053) (lf 117110136316053)) (lf 178126521434181) (lf 139104127393965) (lf 765686712101060616)) (node (lf 8191210140627843104910) (lf 7583965257) (lf 9372076526007534436538) (lf 7231790286609372577804)) (node (lf 105015105904783) (lf 999917878962176150) (lf 3309861) (lf 1098956382189174798))) (node (node (node (lf 110512261243017) (lf 801734196858339370) (lf 110512261243017) (lf 110512261243017)) (lf 105015911276715) (lf 14966972575) (lf 8855211853688846254096)) (node (node (lf 12282224791) (lf 134148204118086) (lf 12282224791) (lf 12282224791)) (lf 114362699776136) (lf 16577896691) (lf 5239505895649074839560)) (node (lf 125356406538405) (lf 185823237144659) (lf 115457138711704186097745982) (lf 945832894541742092)) (node (lf 1466419) (lf 14564384969) (lf 3547567) (lf 1107963581578461198))) (node (node (node (lf 112160656195725) (lf 1125993373518839850) (lf 112160656195725) (lf 112160656195725)) (lf 12685058205) (lf 1990885) (lf 6641602578033813061672)) (node (lf 1269787) (lf 59928551661581) (lf 136905641074869) (lf 6272568599774962565128)) (node (lf 828759099802173576) (lf 119311307530389) (lf 3514795) (lf 7453160223793056235534)) (node (lf 103915996995749) (lf 121510733373595) (lf 3277139) (lf 882786898207604756))) (node (node (node (lf 26939175854093) (lf 97863514767410) (lf 26939175854093) (lf 26939175854093)) (lf 12819226783) (lf 974919) (lf 7379535393577343860780)) (node (lf 85835946946058649289785356) (lf 1695823) (lf 113643749955258445950943320) (lf 74774173237256)) (node (lf 103915460059301) (lf 48934106587207) (lf 3522841) (lf 9002776797980024717326)) (node (lf 135801968418983) (lf 6241820749) (lf 3244397) (lf 9076563778673043652630)))) (node (node (node (node (lf 1368207) (lf 1098962979258941466) (lf 1368207) (lf 1368207)) (lf 16711622825) (lf 6376054815) (lf 3416479)) (node (node (lf 116560313385109) (lf 115455700910150) (lf 116560313385109) (lf 116560313385109)) (lf 125358017413317) (lf 9298240007368015970476) (lf 909811795781828634)) (node (lf 270361) (lf 14027448521) (lf 139105067245757) (lf 765688907164893196)) (node (lf 3288703017) (lf 1777753) (lf 3195187) (lf 9002920913168100835342))) (node (node (node (lf 614413) (lf 8707746001783609655338) (lf 614413) (lf 614413)) (lf 138001260109995) (lf 1056863) (lf 6346391615862070296604)) (node (node (lf 1253401) (lf 111058057232458) (lf 1253401) (lf 1253401)) (lf 1663051) (lf 16846348531) (lf 6272532570977943535624)) (node (lf 11745435815) (lf 119861130461395) (lf 1153061708849987774) (lf 1062926485256241164)) (node (lf 102816619602099) (lf 16711885013) (lf 3342661) (lf 6272586620770541846548))) (node (node (node (lf 1171471) (lf 9002956957358282653738) (lf 1171471) (lf 1171471)) (lf 16980091037) (lf 15906676933) (lf 6715425585324827770924)) (node (lf 3959676955) (lf 114912724082885) (lf 69827109511255) (lf 693629116385280008)) (node (lf 102816082665643) (lf 134704470319253) (lf 3408145) (lf 7748326143371455447054)) (node (lf 134702591025317) (lf 138003676356763) (lf 3359063) (lf 1062930883168223252))) (node (node (node (lf 82209907429036952849072140) (lf 945863679390826564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1056825) (lf 66528037642281) (lf 8043681230626878980140)) (node (lf 86322065875085) (lf 122059751022794) (lf 1153058410180837560) (lf 5682236762817187397644)) (node (lf 130304812884139) (lf 65426781003799) (lf 3473693) (lf 9002812826777043746830)) (node (lf 9076653869361651925142) (lf 14832853197) (lf 3482023) (lf 82470754910230)))) (node (node (node (node (lf 40134926016521) (lf 84669778165786) (lf 40134926016521) (lf 40134926016521)) (lf 67623924949035) (lf 14967070935) (lf 3473791)) (node (node (lf 30238650343447) (lf 1126015363751493702) (lf 30238650343447) (lf 30238650343447)) (lf 5839069255) (lf 69826572574799) (lf 111055641034785)) (node (lf 1319065) (lf 16174948557) (lf 9445872513900345131228) (lf 882782497476739084)) (node (lf 11879702701) (lf 5973401625) (lf 3359035) (lf 1062927584633618446))) (node (node (node (lf 352283) (lf 9224254835848416624682) (lf 352283) (lf 352283)) (lf 1548349) (lf 1827037) (lf 8043591149838238384156)) (node (node (lf 84628054252200188107210772) (lf 1098993765584846930) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 129207314784459) (lf 16846315699) (lf 639585920856735752)) (node (lf 1384489) (lf 1744981) (lf 2105599) (lf 6567707501054132387854)) (node (lf 133053390684339) (lf 16711884953) (lf 3424585) (lf 7748398204264028389396))) (node (node (node (lf 13892722831) (lf 1125993373519118378) (lf 13892722831) (lf 13892722831)) (lf 8523341883) (lf 15369543845) (lf 7600869300864496861228)) (node (lf 120409073885339) (lf 130305886871749) (lf 140204444672215) (lf 8707628889501600137224)) (node (lf 128655344124075) (lf 121510330671253) (lf 3293461) (lf 738668411193950222)) (node (lf 9002839869819446395028) (lf 138003407790235) (lf 3318163) (lf 1125981278890934292))) (node (node (node (lf 7674638256168252850312) (lf 1107993268392083524) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564857) (lf 15906726091) (lf 8855419034664868462636)) (node (lf 8117414157133615939732) (lf 122059683872910) (lf 139105067163867) (lf 639588117598289932)) (node (lf 8707709976289488486564) (lf 103366625961301253300994070) (lf 3408159) (lf 9002893891570336563214)) (node (lf 3825639449) (lf 16980353237) (lf 3309941) (lf 747682207921127450)))) (node (node (node (node (lf 13490135177) (lf 90167336304676) (lf 13490135177) (lf 13490135177)) (lf 103916399648939) (lf 14967038159) (lf 6862963493724590800912)) (node (node (lf 1252047979033116695) (lf 135247849914438) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 57729259970569) (lf 111225898279995991730552880) (lf 10805428294)) (node (lf 160532187676709) (lf 16174948497) (lf 9445872510601273245884) (lf 76972793839628)) (node (lf 11879686313) (lf 8120901705) (lf 3440961) (lf 1125977980356329486))) (node (node (node (lf 1946296333) (lf 1062942977796128810) (lf 1946296333) (lf 1946296333)) (lf 12685107373) (lf 1810641) (lf 7600833264370896437278)) (node (lf 6789122479188201341064) (lf 128656686547147) (lf 1675407238955171892) (lf 9076437670186895654920)) (node (lf 89464347826477860678582280) (lf 64327135043605) (lf 3318163) (lf 666610817155891214)) (node (lf 64324987412517) (lf 104576584825608357357895706) (lf 3539277) (lf 9076563777573532024852))) (node (node (node (lf 11745353871) (lf 1098971775352291370) (lf 11745353871) (lf 11745353871)) (lf 17114325179) (lf 860199) (lf 8855247897879028072492)) (node (lf 981886983952629915) (lf 121509793800333) (lf 1144050661371822262) (lf 882780301137838088)) (node (lf 59926403964941) (lf 9002984002601856041108) (lf 3408153) (lf 7748398200965493506062)) (node (lf 93696104730989123407757334) (lf 9224371956933029609626) (lf 3473761) (lf 1098959680724385812))) (node (node (node (lf 46731190542357) (lf 1062957271581818948) (lf 46731190542357) (lf 46731190542357)) (lf 9445588753034933305504) (lf 15772246187) (lf 7822338320538517733428)) (node (lf 86441664369572614550798350) (lf 7583965263) (lf 9372081034555501134010) (lf 639588120282644492)) (node (lf 8707709976289488437388) (lf 135804653068499) (lf 3522847) (lf 945833992576876558)) (node (lf 12416639157) (lf 16980353181) (lf 3408249) (lf 9002776804577094483994))))) (node (node (node (node (node (lf 1237129) (lf 84669375234074) (lf 1237129) (lf 1237129)) (lf 12416622745) (lf 6376087583) (lf 3539321)) (node (node (lf 117110136348821) (lf 111057654333510) (lf 117110136348821) (lf 117110136348821)) (lf 178126521466949) (lf 9298240007368016167116) (lf 882782501436162060)) (node (lf 8191210140627843072142) (lf 5436416017) (lf 2072701) (lf 9224038646573628030988)) (node (lf 855780697969082510) (lf 9076798002144061571222) (lf 3326245) (lf 1107963581578133518))) (node (node (node (lf 122893) (lf 882798990151155754) (lf 122893) (lf 122893)) (lf 105015911211163) (lf 17114587295) (lf 9150359758868735950864)) (node (node (lf 14429708439) (lf 135247849963590) (lf 14429708439) (lf 14429708439)) (lf 118760746287240) (lf 16846332147) (lf 6272523563778688778248)) (node (lf 125356406571173) (lf 185823505580115) (lf 115457138711701987074490430) (lf 945832894944395276)) (node (lf 168228903354419) (lf 16711885015) (lf 3178821) (lf 9076897040647423164430))) (node (node (node (lf 112161729937549) (lf 909820590599782442) (lf 112161729937549) (lf 112161729937549)) (lf 16980091061) (lf 1990891) (lf 9298059825442386935848)) (node (lf 32437673631771) (lf 100344237589254090412032012) (lf 139104664461525) (lf 9002686722688942260232)) (node (lf 828759099802157192) (lf 121510330785989) (lf 3547567) (lf 675618016813301774)) (node (lf 99517816152213) (lf 122610245066955) (lf 3293523) (lf 909808493555925012))) (node (node (node (lf 26939175837705) (lf 97863917420594) (lf 26939175837705) (lf 26939175837705)) (lf 17114325167) (lf 581671) (lf 8043618180232095678508)) (node (lf 85837127663781805736280084) (lf 61028197556239) (lf 113643749955258445145505848) (lf 945830695921139720)) (node (lf 95119232770189) (lf 65426915254355) (lf 3375389) (lf 9076563774274997141518)) (node (lf 135801968418967) (lf 6241820701) (lf 3285391) (lf 909809593067552790)))) (node (node (node (node (lf 1368215) (lf 1107970178647900186) (lf 1368215) (lf 1368215)) (lf 16711622809) (lf 8523604047) (lf 3359103)) (node (node (lf 116560313417877) (lf 1062964968028782662) (lf 116560313417877) (lf 116560313417877)) (lf 125358554284229) (lf 9298226494919463764140) (lf 882798994110578730)) (node (lf 270353) (lf 16174948559) (lf 139105067180221) (lf 7748398199865981878284)) (node (lf 3288670225) (lf 5973401685) (lf 3309875) (lf 9076707889463073259534))) (node (node (node (lf 221199) (lf 882798992835510314) (lf 221199) (lf 221199)) (lf 138001260109979) (lf 761945) (lf 6641539521041959993372)) (node (node (lf 13745439023113) (lf 1107996566927245386) (lf 13745439023113) (lf 13745439023113)) (lf 50033081294923) (lf 16577880275) (lf 639585918575034376)) (node (lf 12282306727) (lf 133055269994707) (lf 1056895) (lf 1098955282677874700)) (node (lf 102266796671155) (lf 14564368537) (lf 3211591) (lf 693635711173345300))) (node (node (node (lf 25840603766799) (lf 9076743933653255077930) (lf 25840603766799) (lf 25840603766799)) (lf 4228341815) (lf 15906676901) (lf 6862999537914772619308)) (node (lf 6107160603) (lf 130306155323595) (lf 69827109511223) (lf 7231889363602151653384)) (node (lf 102266259734699) (lf 134704738771141) (lf 3457297) (lf 693632415322816526)) (node (lf 103915996881045) (lf 138003407855819) (lf 3424599) (lf 81371243003924))) (node (node (node (lf 82209907429036952849072136) (lf 107759119417412) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1056817) (lf 62129453998121) (lf 8855337969871575646252)) (node (lf 103914386186381) (lf 999913480378728590) (lf 2056315) (lf 6051171644292049518604)) (node (lf 130303739125901) (lf 65427317907527) (lf 3490077) (lf 882783596988366862)) (node (lf 9076653869361651826838) (lf 16980353243) (lf 3506545) (lf 1098960780236013590)))) (node (node (node (node (lf 40134926082057) (lf 1107970178648227866) (lf 40134926082057) (lf 40134926082057)) (lf 67623924949019) (lf 14967070927) (lf 3506559)) (node (node (lf 47830836387863) (lf 129749620686918) (lf 47830836387863) (lf 47830836387863)) (lf 1468220762757857351) (lf 69826572574767) (lf 111059332055110)) (node (lf 1319057) (lf 14027432081) (lf 9445872513900345131196) (lf 882782499758440460)) (node (lf 11879702697) (lf 5973385289) (lf 3522875) (lf 78072708399118))) (node (node (node (lf 614427) (lf 909820588183830570) (lf 614427) (lf 614427)) (lf 4094124077) (lf 1827033) (lf 6420241643651337650206)) (node (node (lf 84628054252200188107210760) (lf 1108000964973805650) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 129207314800843) (lf 16309182643) (lf 8707502788712033533960)) (node (lf 26940786647049) (lf 64327135158341) (lf 2105597) (lf 666610814874189838)) (node (lf 133053390700723) (lf 1794139) (lf 3457353) (lf 765693307493105684))) (node (node (node (lf 96217938927759) (lf 1062942977930657834) (lf 96217938927759) (lf 96217938927759)) (lf 12819325111) (lf 909417) (lf 7822230229749414133804)) (node (lf 120409073901723) (lf 112713566560397) (lf 140204310421719) (lf 765686710825992200)) (node (lf 1417261) (lf 9003002018649834406084) (lf 3326229) (lf 8707601871202370748430)) (node (lf 9002857884217955877012) (lf 9224371956933029675210) (lf 3375457) (lf 945837292990906388))) (node (node (node (lf 7674638256168252833928) (lf 1126007667170000964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548473) (lf 15906726059) (lf 9150666019036560490540)) (node (lf 8117414157133615939724) (lf 1712209) (lf 139105067032763) (lf 7453124193896525578252)) (node (lf 8707655931444491223180) (lf 103367511432038939215052822) (lf 3440927) (lf 9076680867865308987406)) (node (lf 3825541145) (lf 14832803997) (lf 3342709) (lf 7231889373497756303386)))) (node (node (node (node (lf 92919001391241) (lf 91266445000742) (lf 92919001391241) (lf 92919001391241)) (lf 138001394393267) (lf 17114587351) (lf 7379472327789397770256)) (node (node (lf 10671562903) (lf 137447141605446) (lf 10671562903) (lf 10671562903)) (lf 99135164195684672269221896) (lf 111225898279994892218925104) (lf 17247879238)) (node (lf 98967590600869) (lf 1728595) (lf 69827243728991) (lf 76973196492812)) (node (lf 11879686289) (lf 5973286937) (lf 3473729) (lf 1062927584767868942))) (node (node (node (lf 42333143965709) (lf 93465870909482) (lf 42333143965709) (lf 42333143965709)) (lf 12685107357) (lf 1777873) (lf 8043555122140730982430)) (node (lf 7969822190145161576596) (lf 128657491853515) (lf 139104664576213) (lf 9224011622776840503304)) (node (lf 97318121824421) (lf 102762089264516544363790356) (lf 3350935) (lf 666610817558544398)) (node (lf 64324987412501) (lf 121510733439179) (lf 3359055) (lf 801722102230433812))) (node (node (node (lf 13892837519) (lf 1107978974741250090) (lf 13892837519) (lf 13892837519)) (lf 12819292335) (lf 974959) (lf 9150395803058917769260)) (node (lf 119859250954395) (lf 8707800064226900869260) (lf 1117028513516011702) (lf 9002893888271801679880)) (node (lf 59926403915789) (lf 9003002017000365523092) (lf 3424537) (lf 765690008958222350)) (node (lf 101717107957927) (lf 1810525) (lf 3490145) (lf 693636810684973078))) (node (node (node (lf 46732801187861) (lf 1098986069003452484) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 1941613) (lf 9298113875234985246772)) (node (lf 86441664369572614550765582) (lf 5436465169) (lf 9372081034555501002938) (lf 9002650696090946486284)) (node (lf 97318524510375) (lf 122609976631447) (lf 3178789) (lf 78072305467406)) (node (lf 12416639145) (lf 1826911) (lf 3424633) (lf 801725400765317146))))) (node (node (node (node (node (lf 1368201) (lf 1062934181703106586) (lf 1368201) (lf 1368201)) (lf 16711622837) (lf 6376054863) (lf 3187075)) (node (node (lf 98966516727957) (lf 111058056986694) (lf 98966516727957) (lf 98966516727957)) (lf 117111747322053) (lf 9298240007368016167084) (lf 693635715132768276)) (node (lf 270367) (lf 7583965201) (lf 68727732084845) (lf 6272568601973985820684)) (node (lf 3288719401) (lf 1108004270019068054) (lf 3424553) (lf 909805197034340366))) (node (node (node (lf 221197) (lf 7453367404769078444074) (lf 221197) (lf 221197)) (lf 138001528610987) (lf 778333) (lf 6641602569237720039448)) (node (node (lf 118209782210711) (lf 137447141654598) (lf 118209782210711) (lf 118209782210711)) (lf 118761216090248) (lf 16443662547) (lf 7748263089678137262088)) (node (lf 1368103) (lf 185823505596499) (lf 9445881521099733975230) (lf 76973196771340)) (node (lf 168229171789875) (lf 14564384921) (lf 3260741) (lf 9224470993237368012814))) (node (node (node (lf 112161730035853) (lf 8707809052178392956970) (lf 112161730035853) (lf 112161730035853)) (lf 12684992669) (lf 16242262244) (lf 6641611587432091074604)) (node (lf 50029859676187) (lf 100344827939107644646129676) (lf 139104664330421) (lf 6272586614173472079880)) (node (lf 1400875) (lf 134704470319301) (lf 3293449) (lf 9002686725987477143566)) (node (lf 134702322573461) (lf 138003676356811) (lf 3342675) (lf 945837291111759892))) (node (node (node (lf 44531361882121) (lf 97863917699122) (lf 44531361882121) (lf 44531361882121)) (lf 17114325151) (lf 7584161865) (lf 8855274919476792344620)) (node (lf 85837127663781805736280076) (lf 100948774286038799349235726) (lf 9445854497302812229816) (lf 9002956938666584981512)) (node (lf 130303739125925) (lf 65426781003847) (lf 3391773) (lf 9224137726864941989902)) (node (lf 135802505322663) (lf 6241755165) (lf 3375473) (lf 82470754631702)))) (node (node (node (node (lf 1122313) (lf 1125984577425817626) (lf 1122313) (lf 1122313)) (lf 1531963) (lf 6375989279) (lf 3383707)) (node (node (lf 954862087519273109) (lf 115456103563334) (lf 954862087519273109) (lf 954862087519273109)) (lf 125358554316997) (lf 9298240007367613317292) (lf 93463186325537)) (node (lf 1319071) (lf 14027448465) (lf 139105067049149) (lf 765688909849247756)) (node (lf 7583703081) (lf 5973401673) (lf 3326259) (lf 945833994456023054))) (node (node (node (lf 352271) (lf 9002893906963499352106) (lf 352271) (lf 352271)) (lf 138001260044443) (lf 1056861) (lf 6641602571436743295004)) (node (node (lf 48932092846101) (lf 115456103743570) (lf 48932092846101) (lf 48932092846101)) (lf 6107537483) (lf 16577880243) (lf 7453124191697502322696)) (node (lf 12282355879) (lf 133055538430163) (lf 1056889) (lf 1107962482066833420)) (node (lf 1089973376620331187) (lf 16711885001) (lf 3342663) (lf 7231889370199221420052))) (node (node (node (lf 43432789811215) (lf 93465871188010) (lf 43432789811215) (lf 43432789811215)) (lf 4228341807) (lf 16443547845) (lf 7379508371979579588652)) (node (lf 50031738740763) (lf 114912724082829) (lf 69826975031351) (lf 765686708141637640)) (node (lf 128654538801323) (lf 119311307415701) (lf 3522833) (lf 6272631653468280750094)) (node (lf 134702322458773) (lf 120410684874907) (lf 3359067) (lf 1098959680724058132))) (node (node (node (lf 82209907429036952849055752) (lf 1062957271447289924) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 96718788214909369626001440) (lf 66527500509225) (lf 9150485875051465343020)) (node (lf 121506572230797) (lf 114363102478478) (lf 69827243499579) (lf 6272532573176966791180)) (node (lf 97318390243469) (lf 65426780905495) (lf 3522845) (lf 8707745986390446866446)) (node (lf 3825655849) (lf 14832853149) (lf 3178869) (lf 1107967979624972310)))) (node (node (node (node (lf 1188989886728962057) (lf 90166933372964) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 94905178124558541550665754) (lf 17114587355) (lf 3539327)) (node (node (lf 47832447049751) (lf 7382827078) (lf 47832447049751) (lf 47832447049751)) (lf 57729259987013) (lf 1974385) (lf 10805379142)) (node (lf 160531650773029) (lf 16174948553) (lf 9445872513900345000124) (lf 909804095509413900)) (node (lf 11879702673) (lf 8120901717) (lf 3350935) (lf 1098956382189453326))) (node (node (node (lf 614443) (lf 945849385739665450) (lf 614443) (lf 614443)) (lf 4094124061) (lf 1827025) (lf 6641602572536254922782)) (node (node (lf 84628054252200188107194376) (lf 1126015363751723090) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1053962173398221003) (lf 2007157) (lf 639585921259388936)) (node (lf 31338833158153) (lf 46734814781461) (lf 2105593) (lf 7453151216593801478158)) (node (lf 1482805) (lf 52232909905995) (lf 3539273) (lf 765693307895758868))) (node (node (node (lf 113810124972175) (lf 9003074050948594499626) (lf 113810124972175) (lf 113810124972175)) (lf 12819325103) (lf 974953) (lf 7896017206044386557996)) (node (lf 102265185861787) (lf 121509793849485) (lf 140204310192311) (lf 9002776794681489833992)) (node (lf 24741897609229) (lf 8117540287063797563540) (lf 3211543) (lf 7231889366900686536718)) (node (lf 9002857885867424645268) (lf 8191345281055680184474) (lf 3408225) (lf 81371243282452))) (node (node (node (lf 1220629) (lf 945863681269973060) (lf 1220629) (lf 1220629)) (lf 1548465) (lf 16846250187) (lf 8043618184630142189620)) (node (lf 8117414157133615890572) (lf 5436465229) (lf 140204578660539) (lf 639588119879991308)) (node (lf 8707709976289488486540) (lf 119311441748119) (lf 3473695) (lf 9224254820455253835790)) (node (lf 8120639529) (lf 16980353229) (lf 3252619) (lf 765696603746287642)))) (node (node (node (node (lf 110511187435657) (lf 91266847653926) (lf 110511187435657) (lf 110511187435657)) (lf 103916399583387) (lf 14967038111) (lf 7895981161854204739600)) (node (node (lf 100615985504407) (lf 129749754937414) (lf 100615985504407) (lf 100615985504407)) (lf 99135754527527676485877768) (lf 140753663295664) (lf 10805428328)) (node (lf 1026919682631073957) (lf 50033618231379) (lf 69827243663455) (lf 1107962482066505740)) (node (lf 11879653521) (lf 8120901657) (lf 3506497) (lf 9003074035555431710734))) (node (node (node (lf 112711552966797) (lf 1098971775351963690) (lf 112711552966797) (lf 112711552966797)) (lf 16980091067) (lf 9445732885817342951584) (lf 6862999530218191224862)) (node (lf 7969822190145161576584) (lf 128657491869899) (lf 139104933028053) (lf 666607516339306504)) (node (lf 101716168335525) (lf 102762974726248130400518164) (lf 3449251) (lf 9002677718788222386190)) (node (lf 64324987297813) (lf 138003542139091) (lf 3162451) (lf 801722104512135188))) (node (node (node (lf 113811198828687) (lf 909824986230341682) (lf 113811198828687) (lf 113811198828687)) (lf 12819292319) (lf 909383) (lf 9297969755648862617644)) (node (lf 119859250970779) (lf 8707854107422429315212) (lf 1144050111280234678) (lf 74773770584072)) (node (lf 97318390292645) (lf 9003002018649834291348) (lf 3473689) (lf 8707628892800135020558)) (node (lf 135802102669479) (lf 6241869901) (lf 3514795) (lf 765694404723032086))) (node (node (node (lf 1243039680132481045) (lf 1107993268392411204) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 46734412161093) (lf 1639378441399271468) (lf 9298122900026426048596)) (node (lf 7010483411371519295630) (lf 5436448841) (lf 9372081034554964132026) (lf 9076437672385918910476)) (node (lf 105015105904807) (lf 135804116164759) (lf 3227941) (lf 1062927584633339918)) (node (lf 12416639129) (lf 6376087639) (lf 3449251) (lf 882790194058133530))))) (node (node (node (node (node (lf 1237135) (lf 84669777887258) (lf 1237135) (lf 1237135)) (lf 12416524441) (lf 8523604055) (lf 3219847)) (node (node (lf 116558702772373) (lf 1107996566926999622) (lf 116558702772373) (lf 116558702772373)) (lf 116561924391109) (lf 8855504637150434525356) (lf 84671052955674)) (node (lf 270365) (lf 14027448525) (lf 68727732084829) (lf 7231889365801174908940)) (node (lf 7583703087) (lf 1108007568553951382) (lf 3162419) (lf 909805197436993550))) (node (node (node (lf 352269) (lf 7748515309948968140842) (lf 352269) (lf 352269)) (lf 102816351084699) (lf 778329) (lf 7822194189957278826520)) (node (node (lf 963870386419859607) (lf 1108019656671526982) (lf 963870386419859607) (lf 963870386419859607)) (lf 972891882211803272) (lf 16443662515) (lf 630578722004631560)) (node (lf 100617059377319) (lf 120410953392339) (lf 1153061709118423230) (lf 1098955282677825548)) (node (lf 168229171806259) (lf 14564368585) (lf 3293509) (lf 675621312663830548))) (node (node (node (lf 918828892453732493) (lf 945849387618811946) (lf 918828892453732493) (lf 918828892453732493)) (lf 16980091053) (lf 16443613413) (lf 7600842279266732589100)) (node (lf 50031738724379) (lf 100344827939109294114897932) (lf 2023543) (lf 693629114103578632)) (node (lf 3959791659) (lf 117112149942421) (lf 3326217) (lf 693632412638461966)) (node (lf 101716973625493) (lf 122610245001371) (lf 3424597) (lf 81370840350740))) (node (node (node (lf 82209907356971112272592904) (lf 909834881834991684) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 466993) (lf 66528037642313) (lf 7896107278036934131756)) (node (lf 85837127663781805736230924) (lf 114912858300559) (lf 1153058410315055288) (lf 74774173515784)) (node (lf 103915460059277) (lf 47834326425623) (lf 3440925) (lf 801718803695550478)) (node (lf 7010591510958326464662) (lf 14832853205) (lf 3457393) (lf 1107967979624644630)))) (node (node (node (node (lf 40133852274697) (lf 909811794506760218) (lf 40133852274697) (lf 40133852274697)) (lf 67624193450035) (lf 8523603999) (lf 3408255)) (node (node (lf 1237015) (lf 1108000964973576262) (lf 1237015) (lf 1237015)) (lf 47834058006599) (lf 8523751535) (lf 93465870680097)) (node (lf 1319069) (lf 14027432137) (lf 139104664527037) (lf 9002776796880513089548)) (node (lf 7583703057) (lf 8120901719) (lf 3522871) (lf 9002956941965119864846))) (node (node (node (lf 614415) (lf 9076680883258471776298) (lf 614415) (lf 614415)) (lf 9224227824150620029082) (lf 106390194915959185433296928) (lf 6862999529118679597084)) (node (node (lf 84628054144109948558278664) (lf 1062964968163213394) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 120410416455883) (lf 16846315731) (lf 7748272096877392019464)) (node (lf 100067236446375) (lf 133055538446547) (lf 1056881) (lf 9076897039547911536652)) (node (lf 133053122248883) (lf 14564270233) (lf 3408201) (lf 765693305211404308))) (node (node (node (lf 10671497359) (lf 1098971775352242218) (lf 10671497359) (lf 10671497359)) (lf 4228341791) (lf 16443547813) (lf 7527082324569524437036)) (node (lf 6107389979) (lf 121509793849541) (lf 136905775538391) (lf 7748398197666958622728)) (node (lf 128655344107691) (lf 134705007206597) (lf 3277077) (lf 738668408912248846)) (node (lf 9002857885867424759972) (lf 138003407855771) (lf 3391835) (lf 1107966880113016852))) (node (node (node (lf 7674638256168252850316) (lf 107759522070596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564861) (lf 16846266603) (lf 8043708252224643252268)) (node (lf 8117288054694580748428) (lf 122059751022734) (lf 140204713140443) (lf 7231763265011608305676)) (node (lf 103915460010125) (lf 103367511432038939215151174) (lf 3359007) (lf 882783599672721422)) (node (lf 8120639543) (lf 14832804045) (lf 3277173) (lf 747682205236772890)))) (node (node (node (node (lf 13490069641) (lf 90167336026148) (lf 13490069641) (lf 13490069641)) (lf 94905178124558541550600218) (lf 14967070879) (lf 6641602564839673528336)) (node (node (lf 1252047977422454807) (lf 134148204068934) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 40136939708425) (lf 111225898279995991999184976) (lf 17247830086)) (node (lf 160532187643941) (lf 14027399313) (lf 9445872513899808129212) (lf 945832893065248780)) (node (lf 16174686383) (lf 5973385241) (lf 3375425) (lf 1107963581578412046))) (node (node (node (lf 1155085) (lf 93465468256298) (lf 1155085) (lf 1155085)) (lf 12685107381) (lf 1810649) (lf 6862963501421172195358)) (node (node (lf 119309428007061) (lf 135247849963624) (lf 119309428007061) (lf 119309428007061)) (lf 119860593524939) (lf 1675405039931916340) (lf 9002650693891923230728)) (node (lf 57727112224777) (lf 64327135158293) (lf 2105585) (lf 7748299121773691174926)) (node (lf 29140480991253) (lf 104576584825608357357961242) (lf 3457357) (lf 9002776801278559600660))) (node (node (node (lf 113811198713999) (lf 9076861027243566923818) (lf 113811198713999) (lf 113811198713999)) (lf 12819325087) (lf 860231) (lf 8043591158634331406380)) (node (lf 119857371906203) (lf 130305886871693) (lf 1144050661371822294) (lf 9224137723566407106568)) (node (lf 59926403964965) (lf 9003002018649834406036) (lf 3326231) (lf 765690006676520974)) (node (lf 65424633258007) (lf 9224371956933029675162) (lf 3440993) (lf 1125981278891212820))) (node (node (node (lf 29139004497941) (lf 107759522349124) (lf 29139004497941) (lf 29139004497941)) (lf 1515697) (lf 16846250155) (lf 9298059832039456702516)) (node (lf 86441664369572614550798358) (lf 5436465225) (lf 9372081034555501134042) (lf 8707502790911056789516)) (node (lf 8707709974640019669132) (lf 135804250415255) (lf 3490079) (lf 909805195021041678)) (node (lf 8120639513) (lf 14832738461) (lf 3375481) (lf 765696606430642202)))) (node (node (node (node (lf 110512261177481) (lf 91266847932454) (lf 110512261177481) (lf 110512261177481)) (lf 138001394393259) (lf 17114587343) (lf 8043555114444149587984)) (node (node (lf 118208171548823) (lf 1099008059235991622) (lf 118208171548823) (lf 118208171548823)) (lf 99135754527527676485861384) (lf 1153054011597390000) (lf 17247879272)) (node (lf 125355869667493) (lf 1522266157846528083) (lf 115457138711704186634616894) (lf 909804097522712588)) (node (lf 16174686353) (lf 14564384981) (lf 3522881) (lf 1098956382189502478))) (node (node (node (lf 94568470151309) (lf 1107978974740922410) (lf 94568470151309) (lf 94568470151309)) (lf 12685058221) (lf 1925349) (lf 8043591150937750011934)) (node (lf 7969822190145161560200) (lf 1679437) (lf 136905641205941) (lf 9002677715489687502856)) (node (lf 97318121808009) (lf 119311307530437) (lf 3482023) (lf 675618014128947214)) (node (lf 101716973740197) (lf 121510733439131) (lf 3195219) (lf 882786895523250196))) (node (node (node (lf 1187857) (lf 945853783786176562) (lf 1187857) (lf 1187857)) (lf 17114325175) (lf 909351) (lf 9371756731943835041836)) (node (lf 1286173) (lf 8707854109071898083468) (lf 2039929) (lf 1062924286098456584)) (node (lf 97318390292621) (lf 1761367) (lf 3490073) (lf 765690009360875534)) (node (lf 105015642841255) (lf 6241869853) (lf 3539297) (lf 765694407407386646))) (node (node (node (lf 1243039680132513813) (lf 1126007667170328644) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 178125984563269) (lf 139104396091597) (lf 666607520298729480)) (node (lf 8191210140627843104918) (lf 5436448785) (lf 9298289549712696230074) (lf 9224011624975863758860)) (node (lf 96218744414351) (lf 1108007568621101266) (lf 3260709) (lf 78072708120590)) (node (lf 16711622839) (lf 6376087631) (lf 3473785) (lf 909811792090808346))))))
set_option maxRecDepth 524288 in
private def p15203 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7460e9827303a1243e15f890e927723042f849398bea0c8a2f3c5e7050118de259832e8bc70ccc2f146298c5218ec0638636926f11dc116814e926b0394499c0690a7e15a22ffc48d0bfd247623b891c926314f42ce492f85a60ae2496c163023d24ae07b8543085d24a60de8116920f241c13f4927888e1112492c47302d60532491c44b08892476116815092370abc1e94913844e0542308c48d0c21243623882d70571099e23882b881e7042c2cf859d0a7e156c0358267016903be07780f304820222484c021040e02fa482c4af079e0cb247cc3cf11b923ae11f819104f1239e1d580ba8d930a5c36448e586620ecc19144f989fe13e412f82a289ef140427b823d0a31069e0eb81a691bf113414448dd895e0cba3f2c311093d1a7e00587e489fb07dc2cb44fb89fa110c27d469b8aaa02620d1c1b90345183614c86c68c130c4c03841cb8396048a302c5d30b0d0b6616c828c8bfb0974081411582ae04dc08a45fb88aa22522fac8c10b0117be45d81188af3128c2bc45ed8a82184a2f4c4b1045606c22f1c32111860a0a2f0c0e901b5177e074808a898712342cf44698736130a0c6c18d08d1177608388e48bb3041c46f45d1820e23e22a5c1090a9516860fd85fa87c30f8c48241f3872e07ca1c8c10907210b1e1f082c68b2b14bc48644e38a5a138a270c52d09c1039608380e481c7041c07140e1820e0382073c10701cd147e295851e8a4314ac29040678216019a036c10b00d9125e2978496893714bc24d40b5821202d2057c109015d02c608480b08167042405945938b42164a2b6c5a10ad915de2ee85768b1b16542c645578b2a155a2a9c5950aa5151e2ca85468aa317442a845458ba215122dbc5e90b6d172e2fe85ca8b8f17f42e345b18bfa16c22e7c6090b9d173630685cc8baf178c2f7454f8bc6153a2eac5f50bc1174e30285ec885f177c217459f8bb210ba2cec5d7085d166e2ea842e8b33174c217426d8b3a09b22c2c59b04d903de08280f681f3041407c406b821601aa299c41d123914c620988ea854714c415145178a66145a29bc11312350446088891282eb08e40ba4069821601a211ac3df046914d62978908854f0e9c153410d8a662372039c11300e501c6089807081e3043c078406f822601ba077c10f01dd03ce08780f28207043408140ff821a03fa24ec537093902fe08880be8177044405d45198a661462274c53509d114a6298852889cf14d427344e58a6a1392080c10d0201149e29885268a4b14c429245158a661452289c5330a2514462998510827304e413685990bfa16122cbc26d085e239c2cf42f18b2e09b2176c2f1086a0bb234bc69f0d36114c34b469f88ba115c34f492188e605ac0a7490f87660aea2b0c3cd057907ce083807903e602d2261c0b5053a243c2b044bb8976130c22242a3882a14a2150c2a108760a8a28bc2490a2d23ae18388ea923f0c3c1f4843c893314bc24c491d8222027c081491b862e01ba07ac10f01e905d60a48174923312b4197491788920a222b7c3a108320c2421e42c784fa0bf416340fb885e15bc07d4235820e08d406380e287230e4404980b0922b042c01d83e501cd0d2625283490659152e0fb839d085e152c0584913874a02ea0bfc17f02a124461698040921f16842da4069831e0c1403448d187ba2342465c3cd0575073622781cc8ad717742b544a1894211122bcc44d0889150e2a1857888d311a40fa88cb093515660838558920b0e5408381f700f2156605a855901c5180e08489048b1f09b405985990ab717f42ad41d98c0607642a1858e8abf17742af490d830e126a2b7c09b0ba5152e2ad85fd0bad14fe29f854a813718342b740198032026c46b490b88920a32482c0b50ab2039a2f3c905022d15362a1854c8acb09fc48281148ab315943048558891b14fc2f34489891a10fc24445b38bd216ca484c18f060a126a483c5a90a760462482c5810b4f17442d349038a861582480c4b3036523fe258822b036523f60de811891f714c420f843c91f30f7c1fe88e491ef09b4271853d0b310a9e18782a691cb239407348f5895a06ca479c49111e310bc46786070ba517ee12d85fa83d707ac1ea4175832205d2476c309082623bc476843d055e0e9c146449f8a6e127a477c3e707d20a32476c30905d523ae15782ea83d70ca419584af07b1079e0f381eb095a06c22fdc5fb036212b409581ea91d30e3c47248e78a86177a2fdc12703cd14f629e85fa91cb10bc2b286090ba9237e46f80e08bb7107c17745418a82176c217460b84da233c2cb86078c1a182a2aac6070aa9238e228812291c312a422248d988de236205cc11101710a9e14282a691bf15ac13685410b3923761fa85188243071c09e812091b7021404583ab11ad23662248444817b04441d780bc91af044405e40fd821a095c07e48d588f21112469c47905791646306859091a30aac16145238a56102c29148cf8a56148a466c6090ac9232e13685e70bd2166a464c3470659231e255832e8b9312b422245c3895a06ba2ddc60d0b91160e30685ba8a730c8c2e184b90a7217c20e6c1cd024514ee29d8582918b0b4c14648c38b4616f245ec1a5117a0c8a460c5d10b8517062f185c0917f0c940d388bd8b8617442c548bb8b0e15ee302857a917306e40d245a38c0a168a2d5c6070b55) (q (ReplayFast.packedGroup 6 0x4dc2b240998b7e22fc2aa80c9013121ae444888c8a8f151c435481788a6205a3b9c45d116117d623087728a9f17d449441bd815606f419b813700fa153c49445c1852e0ccc2e049bf852e0cd42e0c5c1050122262298888915b117422b88ac90eb117443a410d821a13fa2a3c45310dd005619a813701560a644df8547002927ce22988a493e3225c22988a08f971f1c22987ca93df0ccc19a87cc8fab117422b87d492af0af415c83b3057e255a4dac441136927b6218843707010fde01f804307ee03c24f5c0e9010d27a6220843f044206cc12d8150847f086411f814e8c1300fc3048044938b08fc0b849bd840a13a24afc2d712be2432461c203074a235a2f3c299026e179a39bc237120118ae120823f0c5609d4120823f00e200fa33ac39f06b915162a285808c6318c408c463f83c204ba31ec0310e95175611f8237047115f64cb8297118511f608c847d0baa15f2318c153047118be14b85e68c570114189803e859b0b344e240cd937a1cda062c0c5019a18ac063863e819b033431840c58c5e19d4062863c89e713cc11e8514929b0af44d4894c93cf10c4219835c93cb10e421d835c8ed307f405d473d84c2040a398c7310e7a06dc3b449e38aa601f24f0c3eb0a21277e3d089ce93bb115c3cb495f8826257c18682ee8f43117423087a093b7054c10682388e6306e40de873093b31de44ebc45d0f19181630284b893ab1e4c4e649d38b820a0a4e8c44109b613641d2841b070117062d285c1132d1e4e22e84570f25273e3c1877f88b61dfa4e6c77b08a61dfa4e5c4570f2927260f081ae852317142d4832105220a0249ec3e707de0aea044c0a901110dd61e5893d06ea0af21adc57b0b0e22e2156c2ad06450d661ad843706b1271e10889aa845f053c48f822e92c3059c4b049c585aa09e239bc73706721e3a4e1c757138300c43a349bd86660cd439e44fd821213f2261c52f098514d6084853491ef042447b4469821211a20c6c52d031924c6084893093630bdc4d8454b8a5a152a4dbc30713791a76168869c91a30bd44684209841226da4b5c39d12d526b623889ac934f11c44d3494583fa25121c1c411070524f623a893c9367089c06e499d88f20aea27ac25909e9097612e89b2869f0ea41a7426584ca267249fc20b127d25061058940921311e40a84517875e24221fcc3f90a2d26fe14c828092c311dc4b049bd887210ec1848289050e11341ab49bb895a078c0d749b98732119c27149b7875213a227ac4f5082a149a4b5c1f709c5163e276896a8a6b0e740fb858e89870c14261853489cf131c273496b84a2147a318c0c30c61252627f84fb095225aa27ec39d09f9246623882d70575024604889a08cc3003c33048f783ee0e7447b44d5895a06cc26a8918926314b40fb839d1262138a40cc45708ba20620bcc19102f10fb61f68948936b08640d8489588be118c22c88948103080c04083ab017d26ce052841d01fd26c61c68405085d26be23c82b8869f081426084e886970d2c1a78278935b0b4415d49ab82ae26924d4c2bb060e0af24d3c2cb119525f629983a5013e09c405d494f844e08e2475c561079a2376221832e8aff06c40fc81b2856f0b4c15b44af836e04640d28153041a053a1bac307095e23ac25788dd129e0cb21a0c34106ea0ca22a7c54f0afd1a76133841305751a6623c826f044a261c4be46958d321a7422e86948d33115c22986988227141419c81bd0971043e089810f007d26962f781a4934712ac22249a181c603dc04d8562933f0934136498b861a262a1c3c0d502ef0fb407a417382e609d40bb4385831e0c1424c4141870e10cc1c2412783f6064c0938140933b108c08140fd8966267c0d980fd04ae04041bd899c933f12cc12e895d0202267620b832e82df0fb41eb416d82da05bc0e9499b8642230e46182809333097c20d84d50a51265e1b38320932b104c177499382c6053a4c8c5130a3210c41f585290a01263e0a7815102c205740be81d292f3058c4bc498d889e12824bcc14d029e247c4bc498b832a015c03749898842035a4c3c47904c609640a8425388f2096c1298150930b098c4b5497d89f61404251851892e7114423c89730246047c0a7823712f9260e11e814e92cb10444b2448b82ca112c245497982c624b44b889790245260628284b892f7053c0a6811f024625cc11b897a92f308dc4bc497f845a036a4bec479047205344bdc25512f3064c0e9497787ee03d24bac3f301e925ce0918201023d25c60b1892d0402048a16ec31509390b6e16e843905b525be26c84dd074613a22a3c5470b5125b614b827e92d7107c2944969815600524b3c41308320cba176c23905d925961d088ec92c711cc2224961843e053a4afc16b008506660a881990299257612e80a512b71074081423988f2053a0ccc1990472074a4acc3390501255e14188c306452556259832a890b1214243824307ea14520cbc30b032e12724a9c48512a30c4424e494f873e253620c8278929712c40d84949848a03c21c1c39f064e0e0a4a3c37d09560caa4a2c09d0175250e20d825f09aa1492133c2d104cd25061d880ba927f0ec4274493d87960aea48fc14d04aa053a475c3e907de0cb20cdc0450082066c03846978d2e23aa476c697123d15be34b856e887b1a5c47642798d2e10f20e9c69704f1) (ReplayFast.packedGroup 6 0x1e4329407780f601dc31340fb820a0bec026840d01f5186e10583b111ad095e12b810289a30ec410584e4899b133428f410982120e742a0446989a2106c2944305860a11a2059c09301650de62558379065d186611b825503a510f61338449135a10f431745d188f216241e8822d129116b63cb81d304461c722c2c33f075e2594220828a8abf0d143c244df8f7e1f143d387bb01121eaa204c5ad104e0cdc3d6436d8f6e20b21b5c5b70b090d7e1ff82f510ed09a6134805500ae18ca134c63900a6191a0f8c187133d02a61c48433087604241af80a900ee01e432b864b0ca6193432c83fd018e0ea4297842f0b3a196c2b689030a7a16c40fb846701ca26e401b861b01660db414e40a9871210ec1b581f1001a02a433886210a5e01c403980370bba1024202863b00aa19ba054c00d071210ec08483fd0152174421780370ada01cc11a86610c3102a6054852f0cca19cc06383a9011a036c34241f18712042426f83fd03e210bc29782690cca031c2ac41f18ada240c11a80b503e2192a26fc3890866042433186570cd219c40f8852f0ab202d406080c30aba240c314853f13620404337804900aa187c234c18f00d50dae1c481090a5a07dc26f80b50abe156c300859d07fa19a4338846713720dac23444df8a5a137c1af8389086610ec006861b006e17742e88409080a18ec310866f00aa01c230dc109001a01cc30e861b0c420f7c1fe86230a5a166c466866700ee193400786168ccf152c047809301c6030407f86288c4719b400786228c4319a4007861e8c37188433583050c35188600783010c411876333800f0c39078e1a3869483530f3c47f81a90bd1034e001837d03c6034c31b46b1844e06ca0e0c21d03811a5619586950d610d3634a834c91131a5444443d98d2a0f624a6c69512991e1634a87848e3b1a5438e43e78d2a0f9a15ec69505790dd634a8374859b1a54166434b8d2a0d2a0b6c69502d925ee34a898e83331a540cc49738d2a25ea47dc69512e51a5e34a869691db1a54476456f8d2a15ba21ec695087923d634a88fa84f31a5413c41d38d2a074a0f1c1e311e9265e22684a092c7111c4b14923896208a40d949178a4e135a317c2d1122d11be199862e86a312a42378922869b0d341a8827883b30764271498d92ca02ea39bc1e10e6e0a4a1dec5130a320ef41f8848a854714a4151841b0c6d25961d283ab0655251e25684d9048a249e1d189bc91bf12b44e44889873e0fc413c451584861452305c40b0a56063c248860a91070d5446f83568437086c4a5487785560f743eac59b0b9e0ee2308c49109321844290419f8002067a18ec31d076d1f3e228811e833f0c640cf47cb82c6052a0d4c1a90916020c06d47b1848203d211fc43f047e26d23cdc479044205f40a8471d88f2263a245c4b306590f6649e871c855f11cc24540a787d20abc1ec408188f20532001c94706fa078c4dd80030102029a122c4ad03c213720e0c24501a9048e0b081c1029e10fc0914797827605743cb843f023d067e0cf806e8f2f05740bd814c8f0b1294195844d0d611d46252832c8e730104186805103351ca6055807c8907121c241824707e2145238ec39f12990f9e1f3839f082209e2358c6b105150af64b282cf0ade0af2358c28d12ca0cb234ec333133516fe16982888b5b0ccc3d845ab866622fa02dc05b01b9168e074860889871e6c01187288217042c261437588ea0dd2170c7d50f950a4e25589c8819f11c434e40cb8e3a1f3c04cc0e901a9025e10181ce8113025c22b85a3011200cc004802b0f09022604b84570b560024044803105c102262d58009000a025c04c808908f200ac3cb86b10b8226343ca4089806216ac00482e10b56002404b847901120cd44cb85bd0b8a00ac2bd858d095e1d42044c5ab001200140158479012e0d9c3588739052e266c1498331064a032c06783b301120af42d688768b57025c22b85a39112025a2abc4a308de249a22cc88308aa221a04bc097001200ac4e642e180561d6a04bc89508b102262ab858d034a025c0da8088852716fc2de85ab0b460a4c170827e921f0ccc48749fd800a1aaa487c479121d11f60a9847c93b700ac3bb490f8372276c45fc5c50b52243a451c365133517ee23a89fc8b1311d445f41d78bf6228a0d3ca0f107502661b381d70132033c0658589034d02661b38099064922662298898942711544534a11873e136a507c453106d2186229886092bf257c48c4a0d88e2127a505c9dd0f0505a62398169043a053a504c1b913b5281e20d852693b714ec2c6811913b606920e5c161039528160b181229407088c0a54981837626024bcc3f505bd043e4bc8163021d0b8617082bf135d1ec619c87b092d30a644b44a0187a22462156c5a711820ab414149ff81be01fa4fec3d105751bce01286f293f71e1c229878493ef27dc44146e188a61b8222cc459103527e64018453100d243e141890f064527de229888488b3114c22c881c93eb114c41d4929866e0c8a0ffc1ff09d1178e1b385e2828f051c0d2472388ba1c8a122c245029d0436227844b088210fc1e88937045a0aec0b0810c8f6f0cd43db48bb917606923dbc3330f6d213e22b884e917f0f4415e48b1836e045a444c46308ba207a34dc1b7138d162634d858890ef0b84149455588ba115c43b40c98532))) (q (q (ReplayFast.packedGroup 6 0x41c0628655017a18d420b84230842195c32f86510a560944276851f05f60edc1b1842e802f090c12380010c2e0924316823d0c9608c413a826f08660e241d683a1075e018432d86550c4a07dc00f8049002e180c05a803b0aba193c022c53f060a07d200fc01d01c6159c2ad80b10722023c0818634803b030403d40178486091c1d78625075a196c0fb852d07421954124862d00c20e242198107047a192c118827504de012400b803b00c60194327801d01c608d406080c30cae18d407f808f0a96101420386510cbe13bc053401d8ace15ac466855b04da166c1c8824d080a18d4322805d0ca1005e03080e70ad214fc03482dd0cb100061248247048618b4083823d0c9608c413a826f003a1894000843307120eb41d080610cb6195429681f7002e00340398071006e039c2b3856b0ada156c1c8863500a60154322865103e2101432c842f05ea02e200bc1f70a5a156430180c1018600dc03d863500e6014c07f801f0c8a023c320824d030a14d2003c0c3018e18d420b8656800309d40038073000214da003c017004209e41fd8243048e007431282490c5a08f43258273046209d41378071000e0024027804503ce18d415386490186093c03b8090818b0fec325841d082218d406280bd849e03e200ec27304ea007405e800700e100861248247048618b411e864b04e608c413a826f086210dc1fa850d07e20fac3278657018e02cc2b385690ab614fc0108101003a062a080c62d0ca61894080804500e50406006801f03e61902010c62d0c9e04043258657008e185c01d82ff0042023438184ed05c7149c32f40218042062e04580be80430034010806d03161902080c07500ee02fc28b800d003a190430b803b05fe062c03640b381ca038c01d807500ee185c00e80be80c30e9c1d7807680a3091c12180e100c2194411e864b049e092431680c304ea0f6c21583e307be194c32b841307ce09e432a83ab074e1894326809303ee03dc2b9855b01660034007861700a201c2070c247047a090c325824f049218b4061826f086a10ec07083e507be193c32b88ed06260c44183864d0c2e19643288467009a03e42ba848d070a124432f80fb89de149a070c2f3048e08f4121864b049218b4061852d020e09cc118807901c215c404d88cd0b32038c1cc838f073a01d432686550c4a0c3c08881010c9d038617984390c96093c061852d020e03e407088cd0b360e641c7864d0caa15bc18b8651009a185a070c64b049e030c07c82310046039203cc64b018614b408382310ca60e542cd842f119a150c0718075009601da030c247047a090c325824f049218b4061852d020e08c413a80e10caa01e40308563119a181c04d85cd01f20124026861700e2003407d8653072a0f842cd862505ee007432640fb848e08f4121864b049e092431680c307ce222432b841b0cbe0256276852105c60ee203cc243048e038432a82490c5a0f8c04a839f0ca50186121824701c2195411e864b049e092431680c30a5a041c139823101c601d403c865300ee0e54088804b011e018407d861680f3090c12380e10caa08f4325824f049218b4061852d04e608c41f883e7073e222432b841b0cbe01e41ce86250222023c1bd82f080f3091c11e82430c9613b412782490c5a030c083823104ea01e41af85210c9e12440fac65908fe127a070c247047a090c325824f049218b4061852d020e09cc1188275071e038404d83730b320be417a81f4817302e4327437384ea08c41398243048e0924316823d0c96030c12780e10ae6172c1c7826f07c60f7c3298657012a10cc1d583a70c4a1934049828f06e6131c264865f09de149204ac2470486092431683df0cae0f6c04a827881c30e3c296810701f203dc024804d011e024c30b862500de01c400d8037001a0074320864d08da0bdc147829d0b5e16cc466859f01c20f8c03a88e70ca501e6083860f0c2623342bb854101ca03e417d8037009201e204ac247047a090c325824f049218b4061823104ea104420a86550cbe132426885230c1e184c466857701f203dc024804d011e025404986170c9218940378769006e01d407044d1848e090c13a8491093a1962178c0f70ae2233404d852d020e2684072807506aa0bc42cc8399073a19343128285017e193c00e803b0c2d0bc617b82f50c9a0a14327419f897a1392080c08f048e08f4121864b049e03dc2b888cd0a86026c21d82f308720924316810704620f944d080e500ea00ec30b8319062e0c3432c864d0ca214bc4d885990caa0e641cd865b0c4a12f4268837d06ad01ee06180c70c6a195c20b810080c308c42b888cd01ca00dc2a1809b048e090c03d833100ee01d4139827500c202fc00e864d07260bc4217852f033e1962178c247048609d417e830103eb193c082c659017311fc3f2406188760ec41d783a500e6196c3268655003614b432089b103ea1944178898b030a1912025c64b049e030c0828273046209d407b80f9011e012405d80b91282044421d8389075e196c32a864d0a5a0254324804b0c2e006c0378641006e07d423680e50ace15ac2b6853d04da26c427181850ca2131c2648645130a197a025c52d0c96093c06181050462012c18186450b36233407280610b2e07d42d086408c3b0bf42cd88cd01ca00dc01d807980de185a03bc0770c4a) (ReplayFast.packedGroup 6 0x9bc32a82e300430e3c297800105e610e41248247048618b4083823d0c960944264840700ca23c423384910c9a0c24328401f8492091c121862d0c9e0f9400b865b0a5e1254000843505e610e4083823d0c9609cc118827504de144423d801f0a4a197c128818d0c820084243847308e20f4c1938655071e132420380e111e218d424884930ca2191402e8182804318b41f2843b05e610e42258449028627941a98075064e021432a801b071e101c30b803b0bb9007e24a843b086a10e400f8483088211241a98327122d007e21a8439088611c429383d3064e135a00bc001087609cc0104007860e1942000c243048e0924316827300020f8c32980070cb60ea40104007848e08f412180070cbe0924316800107be195c1f1865307ce0f94327842d084a0f6c118827504de014431a841704f20e9c1d58625020a07dc32686550992192c1288467137223dc2fb818f030e181c30b8645119e014c248818305da1942003c24704860924316800107be195c137841501f50006123824304de001c022865f002e091c12180450cbe0004326801f0cb20c0400382490c5a08f4118827504de00e41d183b10caa189407d80a88073091c121804d0ca60e24022865f0002193400f86590602001c01c82490c5a041c137865b08ce018c21785990ada173403086550a4e092412382430c5a08f432584eb09de195c063831c80c3092412382430c5a08f4325823104de0e943128077011a08d403084ef0cad018e1238243008a197c0038249047a09bc293852909de195c1fe84030caa18d41bb80db01fd018629289430fae131c269896b035a17e43de88cd0426038a02bc0fb0cad01361238243008a197c003826f01f60182022c2470486007c32c8007000219340228279009a0ea432d846700c50136003804504f20e2412382430002193400f8659060200e4124862d047a192c118827504de015c32d8467009a11ec285806b080e19541d2862500ee02343eb851b0a3a25ac2ff849680d711ec083827504de150403c810b0bd6185c24b8595092219143288269131624840c140578712041c1d183b10caa189403b84070b3a10bc2ee855b0ada00dc07180c1018618d407f808f015e003400780730c2d011601c82470486000432682490c5a08f4325823104ea0fd41f883eb0c9e194c32b8393008901361238243000219341cc800700720924316823d0c9608c413a804d04f20fd41f5864f008a195a026c2470486018c329823d0c960944000864d0732007c32c8301007209243168107046209d4137843700ca19541d2862500ee01ac205840f0ca218d40268649099623dc4b5818f030e17e430b8645119a015c00e80e280d707dc083859d09fa17742ad818f006e02d430b800d00e5019620384c90a82184c300851f09c213ac25a851080c7091c12180010c9a007c32c8301000e0fc444482790caa0eac20384c912621892030c24704860004326801f0cb20c0400382490c5a08f4118827504de222432a83ab0152189202ac09f0221013e4398211104501364ae825d00aa030430b800f07c1011617e8107018e13b41af84010c3a194421780490ada150c05e80e50c6a00ec02a86168073090c123852f0cb2007e13a849c802f09e42868526800f091c12180010c9a0924316823d0c9608c413a84310866001c00b864f0072007c297852b0cb2197c21188f5082a194432b80d905561a2450682b4807310cc123824304e60e4c1cc86530cb6008625e84e8803f0bf400383fb020e187421780490a8602f431a84170846108432b865f0ca213b443b40178486091c11e864b049218b400383fb00021934083823104ea005c30b801f0c6a093c010861500720114217830103e901161218247047a192c124862d000e10cc218864d0a56197c47a84150836194406c8655051e1a1a01cc43307f6091c11e82430c9609cc1c98399071a194c32d8655033e104420d84c70cae197c276851e804308c413a856d0a86039405e8037009201ba00fc007020e105c2118421083a195c32f86510caa13b429582511362164c2b68217004e039200bc243048e08f432582490c5a001c1fd80010c9a041c13982310606005c00f86250736008431a84170846108420e86570cbe194432a84ed0a560944147859d0a8216c4309829d08aa147a010c43307f610c41278021009a194447a84190cbe195429580931255008607c8575013614fc2cc826b00d5007e1188249048e090c316823d0c96001c000864d003e038c03a8273002e0c0c1fd810704ea00e431a804b004201142ba403988660fec20b8423083a251432b865f0caa1924276852b04a20e342f684cc80430c0c21983fb0862041c026804b0ca2026c47a84190cbe1954295838d0b31007e181864b0c5a001c21983fb0862041c2b1856d003e181c2e6804f0c6a013432888f50832197c32a852b071a10ba00bc64b0c5a001c21983fb001a003c31288d7017e023c03a80e30ac6007c303809b0b9a013c31a824f01ed00061188243048e08f432582490c5a00840008617002e09e4003806100720392030c64b0c5a09e400383fb0ac6181c04d85cd003e013c31a824f009a03dc328856f11ea104c32a865f0cae13b428f8369076d013e1fd84170846108432b865f0ca2094404a401f8ac6173404d86070ada192c316800707f6)) (q (ReplayFast.packedGroup 6 0x1942007c3070616193c32c803b12662452003c62d002e194c1f1843505e610e4083800f011a006432c852f0bba1664217803b0b0615b432780e3046a0c3c06080c3003a195c3268635009203fc04f81eb0caa0aa4003828f05c9006602f862d0ca60f8c179831506221934327804704fa00ec2ee82870d05003e31680170ca60f8c21d8019017e1894010852f0cfe196400783150c99008621d82f3020e1774217803b0ada193c071830f003a1934024802101e50066316865307c60bcc083800d00721964297859f085e14fc2b683050032038a01cc05f0ca618b418a83110c9a0a1c327804704fa00ec380401f80be09bc11882730c9618b400b865307c610ec179810700ea01dc05d80bf001a00e432c831506160c4432682870ca2193c023827d008a00ec341801f085d00e603b8273087601d405f800d0176023c13782310c96005c32983e305e6041c29780390076193c18783070c9a194402285990b3e026c2dd85b3009618d404f8655051e0a6c19a8370808b10142068655013e18d201cc18f0a5e194c1f1843505e610e4083801f00da10bc2a488cd01ca030406180c7003a18d432b809f0caa07ac20282e70ca1005e32983e30876109c1c98395072e0e2c326865b0c4a19541878309062e0c54234864f0ca2185c32c865f04a2124400b80b3122a030c03a80550c69005e2b1860709ce233a008c001048e090c00b8659062a193400883990736196c31284bd127d00461248247048618b400080170cb20c4432783e50616194418c8617086a0bcc083823104de00e403a89150ad215b429f8011085e00fe20583ff00ae197a008c249048e090c3168001002e1964188864f0632185c01d83150c9a0bcc296826b0cb601b425e82090022190201cc249048e090c3168001002e1964188864f07ca0c6430b803b0616194418a864d08760bcc21c823d0c9609cc118826f0042007c2dc80390b6a09ec14d88d1051e195c32a8327110500e613782310486091c11e864b049218b400082f3002e196418c86170622193c01d83e504e610ec18a864d0042007c18586510872041c4f28355097a196c296842f13620ffc32a83270cad007e2b6854d01ca019c00cc0490039005e000843b05e6092412382430c5a041c11e864b04e614bc00f865707be005c189830f060e185c326865107fe006432a89b1071a0a3c2b6859d046a16c403a802105360a7413d846713ca12f432d4021801a003c05f86248033091c121801f0cae000400b83070ca20ffc187864d0626185c11e864b049218b406383df0a5e10ec21a82f30872041c1378019046a01d4010865b0732119c2a085990bd617341c284910cbe149c275850900720eda010c247047a090c32582490c5a007c32b8019046a01d40008017060e19441ff83130c2e0f7c297843b05e610e40838273046209bc25e819f08d20d5c26384cf0cbe0df41288491131a182c47880ad0c4900661238243003e195c0008017060e19441ff830f0c9a092431683df0a5e10ec1798107047a192c139826f0ac62334303859b0732196c0cf8469098e163c32f4017848e08f4121864b049218b400f8657018e0f7c00082f3046209bc327801707fa0ffc20186550ca218d418683090c2e193401d818f01ca24d42b480490a7e14cc036800f0c49005e12382430c9e08f432582490c5a007c32b80c707be14bc000843b05e6041c1398231002e196c07086350032008430b803b007e03944748654804309bc1218247047a192c124862d000210d4297801f0cae008432f80c7020e0c5c186864d0ca20e641af84eb0a4d00fe29781070076039449a88cd0092166c4be839d0c4900661ef810700ea08d4466859b07320e7432680190c490086123823d0486192c124862d003e195c06383df000210ec21c827304a213b420080210cb612f40cf84c70a3e183c46685cf046a0edc03a803986360d5a010c401048e08f4121864b09da0944124862d07be14bc00082f3020e09cc118826f01c218d401080750072184c2a08109071e189402a86548073147c29084c90996124424986550c921944322805d12b9008620084ed04a2031c1ef82f3020e08d401f8563119a147c2c8859b098e132c10a839d0c920684312809d03d1007e2978331000210ec21c8249048e090c316823d0c96140c1d980170cb6007c275850b0a1213bc32f82510072193c1f280210caa0c9c1ab8075008a102c328830d0612185c023864d0076119c3938721097224ec18f4045848e08f4121864b04a20004124862d0462038431a803f0a3e131c2658383014a192201fc3e505e6041c3078613119a150448a83990c2e0c5c326403985e60c4c18783070c2e1934328818f08ce102c308401f848e090c00b865b000210d4179843904de007c189830f060e185c3268651031e0e6423380390a2211ec165849b07a6179418d83270b761954147840506de131c26485250cbd00e61238001003e0c4c21a84390492143c01c83d3068a00fc16d4039803e0ac425d401f848e090c00b865b000210ec21a8439049218b4139826f0c9e0f9400f8039064e0f4c293865f008a109c1cc839d01c2193431280190c6901161938001087610d41bf8247047a090c3258251049218b432783e50a5e00041798107098e12ec1598651081623ca01cc50f048e090c32d8001086a) (ReplayFast.packedGroup 6 0x22fa10bc5810b1612ba10ac3cb08ea0062109c003107d055e0ab80c883ef00140f084ad0b8606cc0f78205069e08840c7863f033210fc145828d061e0eb415241f588c2204a0f9c46103e503be4fc845701dd033e07380cf001207dc22e81f48413078449141ff83fe07cc405420388b6201a0ffc45b08c2201a0fbc02f0e8d07d6017874a83e7117440941e98a76163425740cf83d2033a0f8c69b0f5507be2568085036507ae0dc8333117907a6231845f100d079e13988da831b0a5c0c641e5852e0a02073c0e70ffd077615d89a912f10246183809083b312ac19683d9118d072e26b81ff09b9065e0cb8488835706ac46540a791ba232a04dc343014e0d1c0e5810500820c5c186809b0511072e19f83430c6e253415b856f0389029e1e680210c6e029c15b401b850e0a34184801a801f0eec00741c5887e0a220ddc9ff01b501562598054820b0cfc08241b18f921f4428287cc835b0cbc19484a513cd018616980f900c106ae221832c834b229444e8505114106862b785be801b0d0c006834305b10006000851880cf1134033409f859e027a0cfc337037614e2072c26501c906560d98237035d04161e1810481b300b40188748817b02f437680d90e9904ee09d813d03a5006e220843f033e0ba40ca801b0659067e2208966832b24f41d38278832300cc01786e8831f05ec10c81d2831b0ccc451418b88ae1c4a0c3c4f50489020e0418974830b114c38d4183896206cc4cc84fa82f30ef4121821a828f14ec2c68147023105b60dc89c682cf12dc12581ef03b1005e220843f13d2005a003c255000d056610086188287091c2408178827f080c34b410186b60402091c441087e13da090c0010a250446229881a821706dc45d88b08213153c494410782f61822045c9870a4d00e601c808a820b0eec13c4101837203f207fc191032a0fda07ec137022d03ee25f892680b30f3c02c40b983c2251a057c337017101b6057806c81f30f3402f40f78432048a036c3e900d903ce1f584f281e3117441540ef88ba2042073c45d101d039626e84d913da02a420e83a304f1038e23c892e81c311743b740bd817a05540ab86f681b305540ad875c81a7115c45b40cf8fe211743f740c78c0a0692062c1b902b6030e2f788b8802f089c4898017029d03060f281dd03a500e601c832a817f0f3c48285e9045623fc26284fb04be135415140bd8dd605643a940bb88920b4413380cf051a0a24184834c817324e447e40b583a605b409f811a816708940e940b1844e06aa01fc27302ce00fa02cc22d123a037402c826112b502be2198437123502b6204836d109102a621a843b0701029e2b78288814b154c2f9409f859209e2033c475125e16fc462830900cd021626d84d904b2281a021c0e90109010602083ed00850176210805d0e79027646282d3013710fc15c40958d1a11743474093803e0ae2048c3ef04f102360e288de810f1b8436e407b827a0774097407988ba1b4a038c071087203c203bc129023501ce22d888480df1184425406589620192036c413060e09e2035c3a9142101a623a857880cf11d41a58285078a0aea032c22900ab06c402a81b280bf0d1c464844308820aec02f828a80c7107421088ea80c3037406b823b12ed017e142832d0652110c15e40579232243420982d70c5e11244db890b074e23bc13c405583f2242411c82530d2d014e09081cb0b59014602882950d9101463068802809b035c12b80da8097028c06e403f829e0534111821d007d012613a8277039d011e160815b120d01161e8897e804311041e68021065d00fe0bd81d2807703bc04340399186021a010c441087e0f341ec832c803f03a439c401d882614c4143828d06121104175801b86560eec2b740198c6e0f64245400381a603f40014017836215fc34b40118a26091c4c1400f86860a341a1800d88820cb2003c23d03a500061238243047a0924139823104de192c316810700020bcc21d80110ca60f8c00b80070c2e0c6418b830d0626196432686510c9e14bc13e800f00ea01dc05d80bf008a003400d859f0c8216cc235829e801f091c1218001000e185c18b864d0022194c189864f04fa0c6432c852f061a09bc1188273047a192c124862d002e0f8c21a82f30872041c007842f0b3a15b42e380e3046a0cec060865706360f541eb84f10571003e12382430002001c30b830d0ca210d4137803e800f00440008243048e0924316823d0c9609cc118826f003e001c214800f0c9a0c3c18483150c9e194432c803b122a102c20283ff031e15a432f86550cae14fc277846900d2250c32d80490c9207bc00e824b0bb1003e137823104e609241218247047a192c0008011003e001c31680170ca60f8c1798439001e007407185670ad214f42e385b7091a006432c818f00421944183864f007609f4163833b067a0b0c23d84b5076a144432b84ef08ca197c24784988043000421a8243048e09bc205840507fe103432f86550cae18d4277846912ba149432d8649098e07bc4dc40198462092412382430c5a004432983e3047a000400f826f0c96003c00e80e30ad216dc2b385c704e6001c00b830b06221944327840b07fe00ec13e865f0cae0b1c19e84ef08f612d44f0400f84de08c413982490486091c11e864b0002004400f8007086a18b4024800f007e)))) (q (q (ReplayFast.packedGroup 6 0x4040dc807d003e041c0858211009e1b3405681158bce20da085c1b903d622f419b87be820f00b441a407d805a1fd2033c025007a0074015805700b20404082802500ce03a400580490b4605c44e281e6809309dc02488da80cf06e411b81c503a20d641998013041a084441c87af0a0a067c33d83b307f2036a009c1b91172031c2c581b10a0a15442d3810b12b201f400986de80af001402b805900160404082809d038a019c10886cd0fba20dc0de87ae80cf22e42c385d30af6019c04f8114820b1fd40b68804820300b441e40e38a0a06e419c8113018e17cc106853b0c6101864af816a80a3054c4d28119041a160448488c1027d01060838080803b009401e8059005600144af8025001e0554435801d03720a8423c80110a8e018440188050d8e014428281370cee190c2ea8201039d007644b880900be284a007c47905a6038c08082bb1196007400780410209055618d810113e2243c2a3410188f20b4c071800502020aec00f84130359040623c82d301c6001415d8739082605ba064c02d108101664f9889a807b008c0c24025804a00f43b3402580b2009401e8089806a1dda034c23b0c11019e44986df0202227a02cc025007a1d3c02c87810ef601a4378837500ce00143bc876b0d56002c39f80890e8e17ec50082bf02ae1df2034c15500b21e043bd80690aae1dac3be82c1019227f202cc4750372009c37883750ef201643b580ab828e16aa02cc2d30bf6270201ec02d004b009401e8767005e217201ec0250ece208401e802b0ff50096012804b902e2052012c02500960a243ab404b804a016423a87af036e012c411800b000a0dd43ee86cd106a02ac19a89e3117d012e01280590f5e1d5c005800506ea1f743668835106e06f4011883d00ce1c22012c05902b6012c1ba800504fa1de439986ab004a1bc4033800b0f021dec0de873e804b0aa4012404b82b611dc02c8005009605e43bc87330d5606dc005873f042e15443948579066e1e020bcc02f13ed056e02c8179007a056c143876a82b70dd401e847702b607a4140877882b70dd401e815a82f305e43b5802f10cd05e602c847709d609bc025823511021a443498777066a00ac0bc8216846b09bc23b802f0ef208d410b404b809609b44ed426f8f8600bc399415b8016137a02cc05904de056c384800505090a260178832850b1d5c0178833013a0a0e01587f480b309bc4e6800b00b209f601e802b13f10166017871500b209e601580ce84df09f401480258046009413c877682b709bc0ad828310461d5c41a870900161f7404487f501d200bc41983d10b12035c210804c85070a0c142876b0e22002c02c828780561ff2142c28501120a1c01e89f8850f023c06780590e2a00bc3784285850a00f4005873f00561f6a142c00b0fc600bc39f42838ef21c5c0058059050300ac400415b82b609f6011875682b709bc014815a84f300f43a3415b82b6008c3b5415b80461de43bb890f0f02001425189630d561dec3be8299026e056a137c26d04de0dd44ed426f84de012e0258375019d09d600587e284df0dd44194185830a1c62136c02f00661d5c025874684d7115c3f4426981a6065a133c24d08b1099622e846110f9098e22b845d1151098622e887884bf116c230883a83b30764437425d88c220ba11ec45d0479095e22e885a84ab115c408425388ba1f7a128c45d049f118442d424d88c2092e22b88aa84831174120424990c2218a0f8c80d03e22012123c45d108d075e22e84571099065e0cb81d6848b116c44640d388ba1184069424188c21fb211ec45710c908de4118873138e21b20ecc45b10e1045635e87c70f5e04543e441c590be224441a87c50d36222a0cbc45b113105a623c819702d201820d6c0e3136e0bba05cc1ef097e02e20cdc1e1052609142e480fb03dd065e03083cd123105a623981690ac20f3446589a712ee035c03182ee82d711e4030405f88f200ee1e681d8801f0d1c007805f003a0f0c071803a80c30f342b088cb13520bbc21880630832018406b82df01d206b2079c99d11a626a410c403d807a050a051c3cd01d20d0406b806301460b3405340bb86fa231a02bc0bb00ad027e19b8980813b0b4c074801f1222066c49783170389026e490890d05ae249448c816b01e6065a01dc9af0076161404f401b85a6026c00d809c846b0cd41564019879a0062020c30d008108c60748674845704dc4b4421b8862086a07fc27501fd063e0be818e80c30f3403040a7879a029a007c2cf001d06460148190814311e400c405b80b60282041c241010505660c98158844b005c222421b877e122c1f9804c81db10c407683bf009906a601980ce818706e406141838062033a02cc22d00b2247209fc5e10132060c1d98261064604fc19889ea82f3169c460828305020c840bc83228307177c47285e082f30ff41ee838d05fa1f52025c22d079e012c47c40dd870e037202cc5e101320f2439e404b8096016205fc8f9079e02fc2f488ff045606a40c181f903aa142c0bc415b82b60b042b24045806600ac379403d8bf6011401e893680b70f442c4822b00b5086616f843105dd02861e8858908ea02820a1c3d10bf608b448e89370286174413184fa81430284258822b0432107c280421991fe08ac2fe80dc81430f4447f822b014203720f4c33503d2) (q (ReplayFast.packedGroup 6 0xec00f80c080771dd40b6876c806f06e401b80b7003f007c0a385a8806f009c3774025803a00940308098804b0074012804903720f3402c829708c200dc3b186ed0076011c238875c80b31aa402f807480931d5402f85f4804b1d8402f80fc803b00b400e401f852e0f340f2827f06620afc0d5401d879a0074012804900c201e402c806f08860cb4197825101760de400f406f852e0f3448c88cb00760afc13f85a90b4a16342eb88b908c2083442b85e102261ee202cc37501dd01261e680a5052e021c01bc99d14120afc02c4025879a01bc0308461105e12ac05d8379118e0cb400fc0ed0462013200ec01d00c2213a00ec0230e1e017c230872e801b00040368013001a00740128125003e03844eb8333012e1aec10888b90b1a0a4200fc6b70f1e1dc401386fb003e06d439885df0662002c2be8744803f1e3c0a280c5028e11c416b890d117e007c0664025803a17ec15f8475004a06e401b80490d5e0a5c0a380598b5209fa024c1b9015500de23a83d1135217ec2c480270dde280416a80c30be900962fd847507a226a42c480270df6280416a846101861e8a00ec125003a11e44e58a0901c216ac4eb401d8eb21aa43b080970ea900360168059001a00040368013012200740928025048e11e4504809b0b52117445786e3116a038c4b687d3057e024a012c90f0666025c04a86d70d020a440dc853b0b1a046408b88b903460624119820f03da115c09c401d8026000443a80130002007423c80f0803b004c0368001001a0164048807f006e06e41548025012a20c4345801d10520b5c4868919003e0ecc0e880ad06b21eb445e85390cf202bc0848233041e141c162813502660daa00ec06d000206e4282801d0f5a002c04980e9057e012423e8608804b06e4504809b0b8a009413085f308ba21fc04f87c0812301bc048812501be025e14b81b908de025c19985c1031a1a7409b85a90b4a0d842c685d71172059c0d14091814e243c051406f8046062a02cc02d00261dcc009806d000201bc04e80130002024422e885900da004c23c803f03d21f6402c800b066215f43f5409d8dca1b5436d8479007e07a435f809300b2002c15f833113a61b0a048c45d10f501be01180c6801b00040368013001a00b41e88475135217ec2c4806f013a280416a8091108a20a436880c3031a215a04ec5fb057e050c04e80230e16178c0058704813b008c383406f8bf60afc2c483d108ea26a423d809d05aa024406180bd00de09742f1818d00161f82061c47511c2176c09140bd8d961b3c2f1800b0d81027623d83d108ea26a42fd82190b1100360368013005a027405e8a01001902f6006809110a9027623d800d109e02462fd82d50b120f4423a8961045a1a6428c8948801b050c048400180da00041ba80f9001a10f40e8809d02e6030c39880bd0242197406280c90202009c37b410182da009c37f40c98eba14143b240c58ec21e744e387a4818701b4000809d002600b40068086813b03e40b4400181920314009806d000210f404e81b908ae1e644e38790813b1e743d289c7004e1cc404e86fa8003051423a83d10bf626b416782d3017a115c3ca81b90186009c000820d09fe118425486fc81fb11843d140c9805a031603e801300da03140648247001e037e01187228193004c03680c5087a032406f845d10a5037e007845d09850326064801300da031406f809d001e03bc22b801d0f6503be22b885081bf008c009845d08ae1c92064c01300da031401180c7001e213a063c45d0e55031623a83d10bf626b416782d30286031c3b0875d0dda02f40dc80c50002083427f846109521d8a063c5fb05a6021e22e808681831acc0b686ba816f009c35040a780461a92052c45d00461a9a051c0230d45026622b875a812f0ccc0f2409180461c3a043c0230e1901fe22e86d880db01b403ec793002501b6036801300560952033c13100cd01d623086b880db1174009c0130095019e060812e80b327ac04b85de8027092400989cc80af03f42a2822a807b00b44194025804a05340bd85a2804b054c4d2820d027e0542009c02f002627da00ec1b7066e027c28285f1018e14e42a8820d076606ea009c005007a004c00e8067004a015c1a483cd008700b4141402580260094238844700d90096012803d0026007403380c900860f3403e80590ea20cc40db80870bce224c34d8836808701d4015804280fb11341a288c480db12840cb406780c2018e01580ee803b00740274059805a208a02bc02d0f5d013e01681a6808707c43fa401d800a009401e8013001e00ac23c804f05c20074400803f01d2002c020815302be01441068223029226940e981b50086081c0fe812e80a324242f08099078e1cf200ec00f00ae11e400580ef01d2010402881b50086177c46d80b70039015e23c87fd10d203a4005804100a206d402188db041607f40ec89d10941013e435847903d2151a00ec33112ae007c048806d1311004e012803d003a00ac027801308e20b5c465807c802701640028057020206e403e8237079a004c05180e901ae018c02640138372004c106821101b620e43d780df0672044c052807e802706e400983390f9226ac3d74057887a00340828808801b0b4c1e68021014e00340d082b6809f0014012803d003a00ac02b805900ce0b5c48689190766) (ReplayFast.packedGroup 6 0x6e23c822d0b120f4448e81dd01e606044a4401788861104087401582c603dc00a843f002e27a40a6801301fe006a00ac0f702c6043c4b8892d088600541fb819d03a608843e5825b0365006e0df81d2802b005c11380f712e21ac43e5801504b6074a00cc02f00521be200ac15d023e064c0a54013940a058c11f843f0882046c48f814d035e07ec05a8126802301140c880e6801f121424e895108721454157400d805e00a437a40038aaa151a000c0090002206402540018002003c00981e112020a4c0da800500060044259801b001a02fc042801500620c9c0688039003a006439f401d80221e4a00cc76b0d561dec02b8732801b0044006802513810036009800103c2003c2598901003a0214149801b01f6004400680cf006627ea006c2a911aa0064006401d8002003c009801104120dd40c1875f003311743ab401393be0046000800f0032000c009801108ba09aa00cc013003e0042009c02d002500562af89268027004c00c80148037078448081870c6d0066000800f03c212cc35881d70021005613c8001001e004c047801106ea019c00a845d00561fda00ac29306ea12cc1e6821b06f200c402688c900361ec2009c049002600440078001002a006423c8256802b00ac0ff401388c200460178001001e00740088275006e004c01682130fb9004e050805508f2002c27a819b0fcd00464fb8013011e0074008827b001e000400a8027079a0104018c63709160e7c10d829303c207bc1bc84c1009a0d740748082804f0054021401d8002003c05f837504f10046000800f09660044009801d10ce221c149873703c207bc2af820503aa0d1c0f180fb12a90076000800f009e00560158055014213d41e684b31016235414981e10171004e000800f098e099c009802d04bd004e2598479044a00ac10140118022004c10483750079004e10a88868023131c10a8266801f003c009878d08ba0052007c00f002a004c008803508c200044ee84ad03c206cc0198099044e033a007c0130022007400a8013001e004400080270f16001435689bf0b821cd40468788804f118400ac0150022004c0444015802600440008015004e12b40f087570d6206a2013c0130f06004c3bf4015802600443bb4013805e00b40088015002600040f084ad03660004015845d019e089c4214013802a004c008824a802b00b400a401388c2004a00ac0110512004c008800100b200bc4434013802200bc0394011802227640088001002600b4230801508ba22cc0338846802b01941234013802200040098245005a223c033883480270044000805b00ca036441a4011801e00040088013005a0054005800508ba1d0c35a89bf0b821cec046879e802b004c008802d0f41004e0098011000200543d08067013100560098011001e000400a800b000a019c22e87df0da626fc2e087b5011a216200ac011000200c4013802b04a207d4005801506ca1fb2018c45d0021009e047836708ba00ac0f9824f002b1e6c23c8913129e00540bd815307660f1c19281030b7a07042bd81d30232076c0da80b0802b11e448989b300ba234a009c011001e000402d8013002a00b4012c45d0c790056032809900160194129806500b600ac00286c5137e17043d4808d0ff1004e00887a1000200b403282508023003c13d8001002212b400581e1000a170c0ca80e500261cfc355802503de186c102803b004e1bc40188747007e023439980150ef500fe0ea89eb01d201ac06b83c106a5009602d82091385004e0f084ad0366170c005801303de08140128047005a00ee0f084ad0366170c1028025000a1b3401d883d011a1ebc00a88368077001436681e10b8606d41998114804b1e6c23c80608027016c10480428023273c00780010026004401280130002003c008803788b61a7a008c02d011e004441f84790056202c4a78913044e08940a984a7114e0ccc2d589570a76017447e802301950046047827b06d200ac0a0802308b620ec403871b08f2089c112895f00a2129c00881a506b227bc33e402580161f9a007c00f007e038401d8025001e00040f084ad04f21ac401b4025801e00fc0708001007e003c01d802500ce00b4078406783c212b43cd847903de170c0d9820500c3063c0cc863e804b016c0328024807700fc0078264804b00b401587f2801f003c01f80250f25003e0008061007e003c01d89dd005e093201dc461007d003e000803b001e1184505845d00461cb2030c1e1124607da01fc03f139900ee23b84b111b215e401d405f882e040a02cc4ad03c21ac413c4049805e099a023c02d0fb90106016883e807f065c01f8001009e07dc2a3403f800200b40cb81e11246069a01dc4b1045211dc49184f903be2644121894a8027004c0008065005a20da009c02d000201944fa4001802620640028000806f00b40178824804b00b40eb4001800208f4009401d80161d02000c00100f900363c388d50ebd0006017802d00020074006801308ae1174252806d00422354426401f8016090200ec02d005e004c131801303ae01b40008013003a22b4011847908ba115c0698725132e00fc2aa81e9052e0b8404980e900160afc020805102a605240af80670ac9007622e84570dcd000603e802f000200361318012800301b40098001001a0dd41e6801d004a272c0dc80371232))) (q (q (ReplayFast.packedGroup 4 0x1a005c01f0f2e003400480050016005c30480eb0032074c09d8971023610fc10281f9001e053a00cc17d1405002e00f80090015003600f800902c6002e0018007800e27ec011801c800f003422980188007000c23c800b0072001a005c0330042001e456886a80070054000800b006e001c0058002800f000401d800708f2009447d8161006600f402982710062009c017400b800211e4019803d0036110401f800b02c6264c0a68035025a0814007c08504d1002e00080330036002c225803f001209ec23c80f3078e0f04045800f08760c6c000844f088202a40e58268803700240008033007a09cc138827b08f20094029801b000e03cc0bb8043001600ac0a4897280870004019803d005f01ec134401b805e006a020c97b000100fe0868032807b16b410e871c80531e5c23b8028807711e447082688073268c134403788a2000a01ac077010100ce00a800900c62752018c00b001203740158103086203d2017c01500020d441344015912a007a009c0150386004a015c0db00be0352003c471000d00960878000801f0b7c01240078f2e05942258081047200ac003813d023a0724007402b889605944a982ae805325ec10f80b2804f05d43e7815911c5009615d89950571007e00f881d08ae207a00fc45d0221007638f84570e29) (ReplayFast.packedGroup 2 0x6c002800f02c6005c4968a0500121824315812b0252074c3e58259003a0734005401d92de09a2007c01f000e000c007401b800e007c0018971001d006600f800d0051003e0048010801b007c09e8273000e1e5c0018009000a00440b186090236071c005c07107ed001e00f8003001611dc116817f1326)) (q (ReplayFast.packedGroup 1 0xc00a400583ae069a001c009005a2752000c01f0002007c0018797000e0064005843f0012001400680410022058c0098069045d002e003801f0f2e) (ReplayFast.packedGroup 0 0x540928001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15203 : (runProg 6 (evenMask 217) (s15203,get4 s15203 0) p15203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s15203 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z7454 u99 99),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u96 Z1450 96),(R u48 Z2404 48),Z3863⟩,⟨⟨Z501,(R Z7769 u99 99),Z501,Z501⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2780,Z5983⟩,⟨Z774,(R u48 Z2047 48),Z3157,Z6907⟩,⟨Z1188,(R Z2237 u99 99),Z3495,(R Z7142 u99 99)⟩⟩,⟨⟨⟨Z187,(R Z7634 u99 99),Z187,Z187⟩,Z1503,(R u112 Z2436 112),Z4809⟩,⟨⟨(R u67 Z555 67),(R (R Z7791 u99 99) u119 119),(R u67 Z555 67),(R u67 Z555 67)⟩,(R (R Z1867 u99 99) u116 116),(R u113 Z2921 113),Z6713⟩,⟨(R (R Z933 u66 66) u81 81),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3235,(R Z7016 u116 116)⟩,⟨Z1254,(R u112 Z2273 112),Z3620,(R Z7168 u119 119)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7659 u99 99),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1557 96),(R u113 Z2508 113),Z5314⟩,⟨Z618,Z1943,Z2988,Z6767⟩,⟨(R Z1040 u116 116),Z2166,Z3337,Z7060⟩,⟨Z1338,Z2330,Z3703,(R Z7253 u119 119)⟩⟩,⟨⟨⟨Z356,(R (R Z7699 u99 99) u116 116),Z356,Z356⟩,(R u96 Z1606 96),(R u51 (R u49 Z2589 49) 51),Z5454⟩,⟨Z692,Z1977,Z3073,(R (R Z6852 u99 99) u119 119)⟩,⟨Z1126,Z2191,Z3439,Z7115⟩,⟨Z1401,(R u48 Z2359 48),Z3813,Z7341⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z7458 u99 99),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u96 Z1457 96),(R u48 Z2408 48),Z3875⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z7776 u99 99) u116 116),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1761 u66 66) u97 97),Z2784,Z6319⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2061 112),Z3191,(R Z6973 u99 99)⟩,⟨(R u32 Z1212 32),Z2242,Z3555,Z7149⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z7647,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,Z1510,(R u48 Z2459 48),Z5058⟩,⟨⟨Z565,(R (R Z7804 u116 116) u119 119),Z565,Z565⟩,Z1871,(R u113 Z2930 113),Z6736⟩,⟨(R u67 Z968 67),(R (R Z2131 u73 73) u97 97),(R Z3262 u119 119),(R Z7027 u119 119)⟩,⟨Z1281,(R u112 Z2280 112),Z3641,Z7190⟩⟩,⟨⟨⟨Z300,Z7670,Z300,Z300⟩,(R u96 Z1561 96),(R u113 Z2554 113),Z5431⟩,⟨(R u5 Z632 5),Z1951,Z3005,(R Z6787 u116 116)⟩,⟨Z1070,Z2172,Z3393,Z7075⟩,⟨Z1348,Z2337,Z3716,(R Z7260 u99 99)⟩⟩,⟨⟨⟨Z377,(R Z7734 u99 99),Z377,Z377⟩,(R u32 Z1638 32),Z2646,Z5468⟩,⟨Z702,(R (R Z2024 u99 99) u119 119),(R Z3104 u116 116),Z6886⟩,⟨Z1130,Z2205,Z3455,Z7125⟩,⟨Z1409,(R u112 Z2376 112),Z3830,(R (R Z7384 u116 116) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7475 u116 116) u119 119),Z160,Z160⟩,Z1484,(R u112 Z2428 112),Z3884⟩,⟨⟨Z518,(R Z7781 u99 99),Z518,Z518⟩,(R u51 Z1773 51),Z2795,(R Z6569 u99 99)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2070 112),Z3205,(R Z6992 u99 99)⟩,⟨(R u96 Z1229 96),(R u48 Z2249 48),Z3589,(R Z7158 u116 116)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z7651,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,Z1519,(R u112 Z2472 112),Z5122⟩,⟨⟨Z588,(R Z7827 u119 119),Z588,Z588⟩,Z1905,(R u113 Z2937 113),(R Z6742 u116 116)⟩,⟨Z989,Z2136,(R u112 (R u96 Z3300 96) 112),Z7042⟩,⟨(R (R Z1305 u73 73) u81 81),(R u112 Z2287 112),Z3654,Z7231⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z7677 u116 116),(R u67 Z333 67),(R u67 Z333 67)⟩,(R u32 Z1576 32),(R u113 Z2558 113),Z5435⟩,⟨Z654,Z1956,Z3031,Z6824⟩,⟨(R (R Z1094 u69 69) u81 81),Z2180,Z3418,(R Z7089 u116 116)⟩,⟨Z1357,Z2341,Z3756,(R Z7264 u99 99)⟩⟩,⟨⟨⟨Z404,(R Z7739 u99 99),Z404,Z404⟩,(R u96 Z1644 96),(R u113 Z2713 113),Z5499⟩,⟨Z720,(R (R Z2029 u99 99) u119 119),Z3139,(R Z6892 u99 99)⟩,⟨Z1143,Z2211,Z3462,Z7134⟩,⟨(R u32 Z1425 32),(R u112 Z2386 112),Z3848,(R Z7419 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),(R (R Z7553 u116 116) u119 119),(R u67 Z176 67),(R u67 Z176 67)⟩,Z1497,(R u112 Z2432 112),Z4802⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7785 u99 99) u116 116),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1834,Z2865,(R (R Z6586 u99 99) u119 119)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2076 112),Z3210,(R (R Z7003 u99 99) u116 116)⟩,⟨(R u96 Z1238 96),(R u48 Z2259 48),Z3616,(R Z7162 u116 116)⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z7655 u99 99),(R u5 Z249 5),(R u5 Z249 5)⟩,(R u96 Z1547 96),(R u112 Z2478 112),Z5214⟩,⟨Z612,(R (R Z1920 u69 69) u97 97),(R (R Z2971 u50 50) u57 57),Z6746⟩,⟨Z1014,Z2156,Z3326,(R Z7047 u116 116)⟩,⟨Z1316,Z2319,Z3679,Z7236⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z7682 u119 119),(R u67 Z343 67),(R u67 Z343 67)⟩,(R u96 Z1602 96),(R u51 (R u49 Z2579 49) 51),Z5439⟩,⟨(R Z668 u69 69),Z1968,(R Z3047 u115 115),(R Z6844 u119 119)⟩,⟨Z1105,Z2186,Z3433,Z7111⟩,⟨Z1385,Z2345,Z3761,(R Z7287 u119 119)⟩⟩,⟨⟨⟨Z472,(R Z7759 u119 119),Z472,Z472⟩,(R u96 Z1658 96),(R u113 Z2726 113),Z5618⟩,⟨Z748,(R u48 Z2038 48),Z3153,(R Z6897 u119 119)⟩,⟨Z1147,Z2227,Z3467,(R Z7138 u99 99)⟩,⟨(R u96 Z1440 96),(R u112 Z2390 112),Z3859,Z7431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z7455 u99 99) u116 116),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u96 Z1451 96),(R u48 Z2405 48),Z3864⟩,⟨⟨Z504,(R (R Z7770 u99 99) u116 116),Z504,Z504⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2781,Z6063⟩,⟨Z775,(R u48 Z2048 48),Z3158,Z6916⟩,⟨(R Z1198 u119 119),Z2238,Z3496,(R Z7143 u99 99)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z7643 u99 99),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,Z1506,(R u112 Z2437 112),Z4810⟩,⟨⟨(R u67 Z556 67),(R (R Z7792 u99 99) u119 119),(R u67 Z556 67),(R u67 Z556 67)⟩,(R (R Z1868 u99 99) u116 116),(R u113 Z2924 113),Z6719⟩,⟨(R (R Z934 u66 66) u81 81),(R (R (R Z2108 u9 9) u33 33) u57 57),Z3236,(R Z7018 u119 119)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2274 112),Z3632,Z7170⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7663 u119 119),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1558 96),(R u113 Z2515 113),Z5380⟩,⟨Z621,Z1946,Z2989,Z6776⟩,⟨(R Z1041 u116 116),Z2167,Z3339,(R Z7064 u119 119)⟩,⟨Z1341,Z2332,Z3704,(R Z7257 u99 99)⟩⟩,⟨⟨⟨Z365,(R (R Z7701 u99 99) u119 119),Z365,Z365⟩,(R u96 Z1607 96),(R u51 (R u49 Z2591 49) 51),Z5459⟩,⟨Z694,Z1993,Z3077,(R Z6865 u119 119)⟩,⟨Z1127,Z2192,Z3451,Z7116⟩,⟨Z1402,(R u48 Z2361 48),Z3823,(R Z7362 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z7459 u99 99),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u96 Z1458 96),(R u48 Z2409 48),Z3880⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7777 u99 99),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1762 u66 66) u97 97),Z2785,Z6455⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2064 112),Z3193,Z6975⟩,⟨(R u32 Z1218 32),(R u48 Z2243 48),Z3560,Z7150⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z7648 u119 119),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,Z1511,(R u48 Z2461 48),Z5060⟩,⟨⟨Z567,(R Z7806 u116 116),Z567,Z567⟩,Z1873,(R u113 Z2933 113),(R Z6739 u99 99)⟩,⟨(R u67 Z970 67),(R (R Z2133 u73 73) u97 97),(R u48 (R u32 Z3274 32) 48),(R Z7031 u119 119)⟩,⟨(R (R Z1301 u73 73) u81 81),(R u112 Z2281 112),Z3644,(R Z7193 u99 99)⟩⟩,⟨⟨⟨Z308,Z7671,Z308,Z308⟩,(R u32 Z1573 32),(R u113 Z2555 113),Z5432⟩,⟨(R u5 Z633 5),Z1953,Z3006,Z6819⟩,⟨(R (R Z1089 u69 69) u81 81),Z2176,Z3395,(R Z7078 u119 119)⟩,⟨Z1350,Z2338,Z3719,(R (R Z7261 u99 99) u119 119)⟩⟩,⟨⟨⟨Z378,(R (R Z7735 u99 99) u116 116),Z378,Z378⟩,(R u32 Z1640 32),Z2647,Z5469⟩,⟨Z705,(R Z2025 u99 99),Z3105,Z6887⟩,⟨Z1131,Z2206,Z3456,(R Z7128 u99 99)⟩,⟨Z1411,(R u112 Z2377 112),Z3831,(R Z7392 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7484 u119 119),Z161,Z161⟩,Z1485,(R u112 Z2429 112),Z3885⟩,⟨⟨Z519,(R (R Z7782 u99 99) u116 116),Z519,Z519⟩,(R (R Z1787 u3 3) u33 33),Z2796,(R Z6571 u99 99)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2071 112),Z3206,(R Z6995 u116 116)⟩,⟨(R u96 Z1232 96),(R u48 Z2253 48),Z3596,(R (R Z7159 u116 116) u119 119)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z7652 u99 99),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,(R u32 Z1521 32),(R u112 Z2473 112),Z5208⟩,⟨⟨Z590,(R Z7828 u119 119),Z590,Z590⟩,Z1911,(R u113 Z2939 113),Z6743⟩,⟨Z1001,Z2144,(R u112 (R u96 Z3306 96) 112),(R Z7044 u99 99)⟩,⟨(R (R Z1306 u73 73) u81 81),Z2295,Z3656,(R Z7232 u116 116)⟩⟩,⟨⟨⟨Z334,(R Z7678 u119 119),Z334,Z334⟩,(R u96 Z1599 96),(R u51 (R u49 Z2576 49) 51),Z5436⟩,⟨Z660,Z1957,Z3037,(R Z6825 u119 119)⟩,⟨Z1095,Z2183,Z3420,Z7090⟩,⟨Z1358,Z2342,Z3758,(R Z7274 u119 119)⟩⟩,⟨⟨⟨Z405,(R Z7740 u99 99),Z405,Z405⟩,(R u96 Z1648 96),(R u113 Z2714 113),Z5503⟩,⟨Z721,Z2030,Z3141,Z6893⟩,⟨Z1144,Z2214,Z3463,Z7135⟩,⟨(R u32 Z1430 32),(R u112 Z2387 112),Z3849,Z7424⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z7599 u99 99) u116 116),Z184,Z184⟩,Z1499,(R u112 Z2433 112),Z4803⟩,⟨⟨(R u67 Z543 67),(R (R Z7786 u99 99) u116 116),(R u67 Z543 67),(R u67 Z543 67)⟩,Z1840,Z2866,(R (R Z6588 u99 99) u119 119)⟩,⟨(R (R Z930 u66 66) u81 81),Z2083,Z3223,(R (R Z7005 u99 99) u119 119)⟩,⟨(R u96 Z1241 96),(R u48 Z2260 48),Z3617,(R Z7163 u119 119)⟩⟩,⟨⟨⟨Z262,(R (R Z7656 u99 99) u119 119),Z262,Z262⟩,(R u96 Z1548 96),(R u112 Z2481 112),Z5217⟩,⟨Z614,(R (R Z1922 u69 69) u97 97),Z2978,Z6747⟩,⟨Z1016,Z2158,Z3328,(R Z7049 u119 119)⟩,⟨Z1317,Z2326,Z3680,(R Z7239 u99 99)⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z7683 u119 119),(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1603 96),(R u51 (R u49 Z2586 49) 51),Z5440⟩,⟨(R (R Z669 u69 69) u73 73),Z1973,(R Z3049 u115 115),Z6845⟩,⟨Z1114,Z2187,Z3434,(R Z7112 u116 116)⟩,⟨Z1388,Z2348,Z3762,(R Z7298 u99 99)⟩⟩,⟨⟨⟨Z478,(R Z7763 u119 119),Z478,Z478⟩,Z1712,Z2734,Z5636⟩,⟨Z749,(R u48 Z2039 48),Z3154,Z6898⟩,⟨Z1175,Z2228,Z3488,(R (R Z7139 u99 99) u116 116)⟩,⟨(R u96 Z1444 96),Z2401,Z3860,(R Z7435 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z7456 u99 99),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u96 Z1452 96),(R u48 Z2406 48),Z3866⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z7772 u99 99) u119 119),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1749,Z2782,Z6175⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2050 48),Z3163,Z6920⟩,⟨(R u32 Z1206 32),(R Z2239 u99 99),Z3510,(R Z7146 u116 116)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z7644,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,Z1507,(R u48 Z2456 48),Z4953⟩,⟨⟨Z557,(R (R Z7793 u99 99) u119 119),Z557,Z557⟩,(R (R Z1869 u99 99) u116 116),(R u113 Z2927 113),Z6724⟩,⟨Z936,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3260,(R (R Z7023 u116 116) u119 119)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2275 112),Z3637,Z7171⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7668,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1559 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z5418⟩,⟨Z622,Z1949,Z2991,Z6781⟩,⟨Z1042,Z2170,Z3357,Z7065⟩,⟨Z1343,Z2335,Z3706,(R Z7258 u99 99)⟩⟩,⟨⟨⟨Z366,(R (R Z7719 u116 116) u119 119),Z366,Z366⟩,(R u96 Z1608 96),(R u51 Z2634 51),Z5460⟩,⟨Z695,Z1999,Z3101,Z6866⟩,⟨Z1128,Z2203,Z3452,Z7117⟩,⟨Z1404,(R u48 Z2363 48),Z3826,(R (R Z7366 u99 99) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z7460 u99 99),Z141,Z141⟩,Z1466,(R u48 Z2410 48),Z3881⟩,⟨⟨(R Z511 u66 66),(R (R Z7778 u99 99) u119 119),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1763 u66 66) u97 97),Z2786,(R Z6457 u99 99)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2065 112),Z3194,(R Z6978 u119 119)⟩,⟨(R u32 Z1219 32),(R u48 Z2247 48),Z3561,(R Z7154 u119 119)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z7649,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,Z1512,(R u48 Z2463 48),Z5089⟩,⟨⟨Z581,(R (R Z7819 u116 116) u119 119),Z581,Z581⟩,(R u5 Z1880 5),(R u113 Z2934 113),Z6740⟩,⟨(R u67 Z979 67),(R (R Z2134 u73 73) u97 97),(R u48 (R u32 Z3283 32) 48),(R Z7032 u119 119)⟩,⟨(R Z1302 u81 81),(R u112 Z2285 112),Z3651,Z7228⟩⟩,⟨⟨⟨Z309,(R (R Z7674 u116 116) u119 119),Z309,Z309⟩,(R u32 Z1574 32),(R u113 Z2556 113),Z5433⟩,⟨Z634,Z1954,Z3018,(R Z6820 u99 99)⟩,⟨(R (R Z1091 u69 69) u81 81),Z2177,Z3399,Z7083⟩,⟨Z1353,Z2339,Z3733,(R Z7262 u99 99)⟩⟩,⟨⟨⟨Z379,(R Z7736 u99 99),Z379,Z379⟩,(R u32 Z1642 32),Z2648,Z5470⟩,⟨Z706,(R (R Z2026 u99 99) u119 119),Z3121,Z6889⟩,⟨Z1133,Z2209,Z3458,Z7132⟩,⟨(R u32 Z1418 32),(R u112 Z2378 112),Z3842,(R Z7393 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7533 u99 99) u116 116),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1489,(R u112 Z2430 112),Z3886⟩,⟨⟨Z531,(R (R (R Z7783 u99 99) u116 116) u119 119),Z531,Z531⟩,Z1821,Z2840,(R (R Z6578 u99 99) u116 116)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2073 112),Z3207,(R Z7001 u99 99)⟩,⟨(R u96 Z1235 96),(R u48 Z2254 48),Z3613,(R Z7160 u116 116)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z7653 u99 99),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,(R u32 Z1522 32),(R u112 Z2474 112),Z5209⟩,⟨⟨Z591,(R Z7829 u119 119),Z591,Z591⟩,(R Z1918 u97 97),Z2946,(R Z6744 u119 119)⟩,⟨Z1003,Z2145,(R u112 (R u96 Z3309 96) 112),Z7045⟩,⟨Z1307,Z2306,Z3660,(R Z7234 u119 119)⟩⟩,⟨⟨⟨Z335,Z7679,Z335,Z335⟩,(R u96 Z1600 96),(R u51 (R u49 Z2577 49) 51),Z5437⟩,⟨(R (R Z665 u69 69) u73 73),Z1959,Z3044,Z6826⟩,⟨Z1101,Z2184,Z3424,Z7108⟩,⟨Z1359,Z2343,Z3759,(R (R Z7279 u116 116) u119 119)⟩⟩,⟨⟨⟨Z459,(R Z7750 u119 119),Z459,Z459⟩,(R u96 Z1649 96),(R u113 Z2724 113),Z5603⟩,⟨Z723,(R u48 Z2032 48),Z3147,(R Z6895 u116 116)⟩,⟨Z1145,Z2219,Z3464,Z7136⟩,⟨(R u32 Z1431 32),(R u112 Z2388 112),Z3854,(R Z7425 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z7601 u99 99) u119 119),Z185,Z185⟩,Z1500,(R u112 Z2434 112),Z4807⟩,⟨⟨Z544,(R (R Z7787 u99 99) u119 119),Z544,Z544⟩,Z1843,(R (R Z2891 u116 116) u119 119),(R (R Z6658 u116 116) u119 119)⟩,⟨(R Z931 u81 81),Z2084,Z3225,(R Z7007 u99 99)⟩,⟨(R u96 Z1244 96),(R u48 Z2261 48),Z3618,Z7164⟩⟩,⟨⟨⟨Z293,(R Z7657 u99 99),Z293,Z293⟩,(R u96 Z1549 96),(R u112 Z2487 112),Z5236⟩,⟨Z616,(R (R Z1923 u69 69) u97 97),Z2984,(R Z6755 u99 99)⟩,⟨Z1017,Z2162,Z3333,Z7050⟩,⟨Z1327,Z2327,Z3697,(R Z7242 u116 116)⟩⟩,⟨⟨⟨Z346,(R Z7697 u99 99),Z346,Z346⟩,(R u96 Z1604 96),(R u51 (R u49 Z2587 49) 51),Z5441⟩,⟨(R (R Z670 u69 69) u73 73),Z1975,(R Z3051 u115 115),(R (R Z6850 u99 99) u116 116)⟩,⟨Z1122,Z2188,Z3436,Z7113⟩,⟨Z1395,(R u48 Z2350 48),Z3763,(R Z7334 u99 99)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z7764 u119 119),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1723,(R (R Z2759 u50 50) u53 53),Z5841⟩,⟨Z771,(R u48 Z2041 48),Z3155,Z6899⟩,⟨Z1185,Z2231,Z3491,(R Z7140 u99 99)⟩,⟨(R u96 Z1445 96),(R u48 Z2402 48),Z3861,(R Z7444 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z7457 u99 99) u119 119),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u96 Z1456 96),(R u48 Z2407 48),Z3868⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7774 u99 99),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R Z1760 u66 66) u97 97),Z2783,(R Z6315 u99 99)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2058 112),Z3164,Z6972⟩,⟨(R u32 Z1210 32),(R Z2241 u99 99),Z3553,(R Z7148 u119 119)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z7645,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,Z1509,(R u48 Z2457 48),Z4959⟩,⟨⟨(R Z561 u73 73),(R Z7794 u99 99),(R Z561 u73 73),(R Z561 u73 73)⟩,(R Z1870 u116 116),(R u113 Z2928 113),(R Z6727 u119 119)⟩,⟨Z967,Z2110,(R Z3261 u119 119),(R Z7024 u116 116)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u112 Z2279 112),Z3639,(R Z7179 u99 99)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7669 u119 119),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1560 96),(R u113 Z2553 113),Z5423⟩,⟨Z628,Z1950,Z2999,(R Z6784 u99 99)⟩,⟨(R u5 Z1050 5),Z2171,Z3359,(R Z7073 u99 99)⟩,⟨Z1347,Z2336,Z3710,(R (R Z7259 u99 99) u116 116)⟩⟩,⟨⟨⟨Z375,(R Z7733 u99 99),Z375,Z375⟩,(R u32 Z1636 32),Z2645,Z5467⟩,⟨Z697,Z2007,(R Z3103 u116 116),(R (R Z6870 u116 116) u119 119)⟩,⟨Z1129,Z2204,Z3454,(R Z7119 u99 99)⟩,⟨Z1407,(R u112 Z2375 112),Z3829,(R Z7368 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7464 u119 119),Z159,Z159⟩,Z1479,(R u48 Z2411 48),Z3882⟩,⟨⟨Z512,(R Z7780 u99 99),Z512,Z512⟩,Z1770,(R u51 Z2792 51),(R Z6477 u119 119)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2067 112),Z3202,Z6979⟩,⟨(R u32 Z1221 32),(R u48 Z2248 48),Z3579,Z7155⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z7650,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,Z1515,(R u48 Z2471 48),Z5116⟩,⟨⟨Z587,(R Z7823 u119 119),Z587,Z587⟩,Z1899,(R u113 Z2936 113),Z6741⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2135 u73 73) u97 97),(R u48 (R u32 Z3284 32) 48),Z7034⟩,⟨(R (R Z1304 u73 73) u81 81),(R u112 Z2286 112),Z3653,(R Z7229 u99 99)⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z7675 u116 116),(R u67 Z331 67),(R u67 Z331 67)⟩,(R u32 Z1575 32),(R u113 Z2557 113),Z5434⟩,⟨(R u5 Z638 5),Z1955,Z3028,Z6822⟩,⟨(R (R Z1093 u69 69) u81 81),Z2179,Z3417,(R Z7086 u99 99)⟩,⟨Z1355,Z2340,Z3735,(R Z7263 u99 99)⟩⟩,⟨⟨⟨Z403,(R (R Z7737 u99 99) u119 119),Z403,Z403⟩,(R u96 Z1643 96),(R u113 Z2712 113),Z5483⟩,⟨Z719,(R (R Z2028 u99 99) u119 119),Z3134,Z6891⟩,⟨Z1138,Z2210,Z3460,(R Z7133 u119 119)⟩,⟨(R u32 Z1420 32),(R u112 Z2385 112),Z3847,(R Z7414 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),(R (R Z7535 u99 99) u119 119),(R u67 Z174 67),(R u67 Z174 67)⟩,Z1490,(R u112 Z2431 112),Z4800⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7784 u99 99) u116 116),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1822,Z2861,(R (R Z6580 u99 99) u116 116)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 Z2074 112),Z3208,(R Z7002 u99 99)⟩,⟨(R u96 Z1236 96),(R u48 Z2255 48),Z3614,(R Z7161 u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z7654 u99 99) u116 116),Z247,Z247⟩,(R u96 Z1546 96),(R u112 Z2477 112),Z5211⟩,⟨⟨Z607,(R (R Z7838 u116 116) u119 119),Z607,Z607⟩,(R (R Z1919 u69 69) u97 97),(R (R Z2970 u50 50) u57 57),Z6745⟩,⟨Z1005,Z2146,(R u112 (R u96 Z3310 96) 112),Z7046⟩,⟨Z1315,Z2318,Z3675,Z7235⟩⟩,⟨⟨⟨Z336,Z7680,Z336,Z336⟩,(R u96 Z1601 96),(R u51 (R u49 Z2578 49) 51),Z5438⟩,⟨(R (R Z666 u69 69) u73 73),Z1960,(R Z3046 u115 115),Z6828⟩,⟨Z1102,Z2185,Z3430,(R Z7109 u99 99)⟩,⟨Z1376,Z2344,Z3760,(R Z7282 u116 116)⟩⟩,⟨⟨⟨Z471,(R (R Z7755 u116 116) u119 119),Z471,Z471⟩,(R u96 Z1652 96),(R u113 Z2725 113),Z5615⟩,⟨Z747,(R u48 Z2035 48),Z3152,Z6896⟩,⟨Z1146,Z2225,Z3465,(R Z7137 u99 99)⟩,⟨(R u32 Z1432 32),(R u112 Z2389 112),Z3858,(R Z7430 u119 119)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z7619 u116 116) u119 119),Z186,Z186⟩,Z1501,(R u112 Z2435 112),Z4808⟩,⟨⟨Z545,(R Z7788 u99 99),Z545,Z545⟩,Z1844,(R Z2892 u116 116),(R (R Z6660 u116 116) u119 119)⟩,⟨(R (R Z932 u66 66) u81 81),(R (R Z2105 u9 9) u33 33),Z3234,(R Z7010 u116 116)⟩,⟨(R u96 Z1247 96),(R u112 Z2269 112),Z3619,(R Z7167 u119 119)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z7658 u99 99),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1556 96),(R u113 Z2507 113),Z5242⟩,⟨Z617,Z1924,Z2987,Z6761⟩,⟨Z1027,Z2164,Z3335,(R Z7059 u99 99)⟩,⟨Z1335,Z2328,Z3699,(R Z7248 u99 99)⟩⟩,⟨⟨⟨Z353,(R Z7698 u99 99),Z353,Z353⟩,(R u96 Z1605 96),(R u51 (R u49 Z2588 49) 51),Z5442⟩,⟨Z671,Z1976,Z3052,(R Z6851 u99 99)⟩,⟨Z1124,Z2189,Z3437,(R Z7114 u119 119)⟩,⟨Z1397,(R u48 Z2352 48),Z3764,(R Z7339 u119 119)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z7765 u119 119),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2774,Z5963⟩,⟨Z773,(R u48 Z2045 48),Z3156,Z6900⟩,⟨Z1186,(R Z2236 u99 99),Z3493,(R (R Z7141 u99 99) u119 119)⟩,⟨(R u96 Z1446 96),(R u48 Z2403 48),Z3862,(R Z7453 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15203 ok15203)
