import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31308 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 9150512901047276126260) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 1157555961688080488) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788341934) (lf 1107975678622351396) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7527046286980976582788) (lf 7379481334988652527632) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639529) (lf 8855401037858544992332) (lf 8120639529) (lf 8120639529)) (node (lf 1827031) (lf 8560036922513145774088) (lf 1827031) (lf 1827031)) (node (lf 136905775308983) (lf 7453367402570055188518) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250970779) (lf 9372026939125384740892) (lf 119859250970779) (lf 119859250970779)) (node (lf 1450145) (lf 1157559253780561928) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 8781713105571002810380) (lf 17114587355) (lf 17114587355)) (node (lf 115457138711701987074490430) (lf 8781713156148537688168) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1035923583082487942) (lf 8855401018067335692328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595131529) (lf 16778535034) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 16375824500) (lf 136905372803303) (lf 136905372803303)) (lf 3227943))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 3288670225) (lf 8855364996966898057270) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1062958374046236742) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394321764486) (lf 9371873810140984098832) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12819325083) (lf 9371927887421373104206) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 8781695088973470040072) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 8781695105466144456742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122606218076303) (lf 9150485867354883948574) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907571875973) (lf 1157555955514064908) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827025) (lf 135249460641806) (lf 1827025) (lf 1827025)) (lf 2105593)) (node (node (lf 128104447402121) (lf 9150503889449974857772) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410416455883) (lf 1157552658589745188) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 127554489745446) (lf 8255283307) (lf 8255283307)) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (node (lf 483381) (lf 7896134307331279798330) (lf 483381) (lf 483381)) (node (lf 14027432081) (lf 91268592222216) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 7305658340891777351716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 7379508360984463310872) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091053) (lf 9298239996915272777818) (lf 16980091053) (lf 16980091053)) (node (lf 14967070923) (lf 127552744914956) (lf 14967070923) (lf 14967070923)) (node (lf 69827243630683) (lf 9076707919149887209540) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 160531650773029) (lf 9150368779262130241576) (lf 160531650773029) (lf 160531650773029)) (node (lf 118211393167559) (lf 1044923633766301710) (lf 118211393167559) (lf 118211393167559)) (node (lf 1884388) (lf 9002893891570336563214) (lf 1884388) (lf 1884388)) (lf 3326217)) (node (node (lf 12483674284) (lf 9298059828740921819182) (lf 12483674284) (lf 12483674284)) (node (lf 114912724082829) (lf 1157562554328760358) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429734148749316948012) (lf 129755660517446) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3293511))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925860) (lf 9371873840927309676616) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832804037) (lf 1071941382837223432) (lf 14832804037) (lf 14832804037)) (node (lf 1135041811574325428) (lf 9224263839749136498724) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117659959279750) (lf 9297915703657241051164) (lf 117659959279750) (lf 117659959279750)) (node (lf 516157) (lf 10805641224) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 7231871351402665394188) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 8781695123058330501190) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682362613892) (lf 8043681228427855724584) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933166948361) (lf 17248337958) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 9224416950041839468558) (lf 16577847527) (lf 16577847527)) (lf 3391773)) (node (node (lf 15906218149) (lf 9371909855430677545006) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 1157554859894734918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 130857722298476) (lf 69826572574799) (lf 69826572574799)) (lf 3359063)))) (node (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 16040452239) (lf 9372026952319524274228) (lf 16040452239) (lf 16040452239)) (node (lf 122609439694991) (lf 1157555961956515948) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 1071947981114949670) (lf 1974385) (lf 1974385))) (node (node (lf 43433863553039) (lf 7379517363785671557136) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 9150666036628746534988) (lf 12416639129) (lf 12416639129)) (node (lf 16577650887) (lf 8560172030501967134728) (lf 16577650887) (lf 16577650887)) (node (lf 1144050661371723990) (lf 9076680881059448520742) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10478164998020239958028) (lf 7822176178857304195102) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 10805673996) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 9224470992137856385036) (lf 14967038111) (lf 14967038111)) (node (lf 140204578824415) (lf 9003083094431732973676) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 22542605918217) (lf 9298140890235679752232) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560226109437932765320) (lf 141300801421386) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915945) (lf 107763145932836) (lf 136904835915945) (lf 136904835915945)) (lf 3424553))) (node (node (node (lf 22541666230281) (lf 3195253) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702697) (lf 8855392018564662329398) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 9076428662987640897544) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107209818288) (lf 1126008768829538374) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 9298276019115222040654) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 9224434961141814099976) (lf 14564368537) (lf 14564368537)) (node (lf 136904835801273) (lf 9076870032243798425638) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191210140627843104910) (lf 8855364983772758523934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377182341) (lf 10805690382) (lf 125908377182341) (lf 125908377182341)) (node (lf 1810641) (lf 1044919785475604494) (lf 1810641) (lf 1810641)) (lf 3252619)) (node (node (lf 128105521160357) (lf 9150666019036560490540) (lf 128105521160357) (lf 128105521160357)) (node (lf 14631403723) (lf 1157560355171254308) (lf 14631403723) (lf 14631403723)) (node (lf 8255266891) (lf 135251071254566) (lf 8255266891) (lf 8255266891)) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 1378164162030911540) (lf 8855419042361449857082) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 14698602709) (lf 127552476479496) (lf 14698602709) (lf 14698602709)) (node (lf 13724936103172250681428) (lf 9224119724561060380708) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674638256168252833928) (lf 7822320290746845429784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243487) (lf 9372063014101892137072) (lf 4228243487) (lf 4228243487)) (node (lf 16846119115) (lf 135249326424076) (lf 16846119115) (lf 16846119115)) (node (lf 114248065300118170422165562) (lf 9076843027138708570180) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 99517413531813) (lf 8855256902879259574312) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 1071945231530573838) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 8707754993589701623822) (lf 15638241445) (lf 15638241445)) (lf 3293455)) (node (node (lf 1417261) (lf 9371864819434403758126) (lf 1417261) (lf 1417261)) (node (lf 130306960629963) (lf 1044942872669356065) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 137452242026566) (lf 132507057627309) (lf 132507057627309)) (lf 3490121))) (node (node (node (lf 95117487743109) (lf 8855139796094808195088) (lf 95117487743109) (lf 95117487743109)) (node (lf 7986405415) (lf 9150548940839411433544) (lf 7986405415) (lf 7986405415)) (node (lf 134705007206597) (lf 6125057697579801018376) (lf 134705007206597) (lf 134705007206597)) (node (lf 69827109511255) (lf 9076707901557701165092) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774792) (lf 7822203199355556839452) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 1157516372826439688) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 9076545758776975998988) (lf 14832803997) (lf 14832803997)) (node (lf 139105067180221) (lf 9003074066341757288518) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1324087980348211239) (lf 8855355982071061905448) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485861384) (lf 13288611910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 9224434964440348983310) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 130304007577765) (lf 9298276001523035996206) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104534087) (lf 1157560357452955718) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826438324271) (lf 134156391448686) (lf 69826438324271) (lf 69826438324271)) (lf 3318163)))) (node (node (node (node (lf 882795696314450053) (lf 3162479) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 8781505959783715618958) (lf 8043618185729653817398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 1157562559026380908) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184944) (lf 891820488694218820) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1216014783430770703) (lf 7822320286348798918672) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622837) (lf 9372062994310682837068) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 8707754990291166740488) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8781541983078813581350) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939724) (lf 7600842271570151194654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125984563269) (lf 1157515273583230988) (lf 178125984563269) (lf 178125984563269)) (node (lf 778333) (lf 91268994875406) (lf 778333) (lf 778333)) (node (lf 9445881518900173848766) (lf 9224480056511715786868) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 89464347826477860678582280) (lf 9372026945722454507560) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 141303217340526) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 129753378816036) (lf 136905372803241) (lf 136905372803241)) (lf 3391789))) (node (node (node (lf 1188989886728896521) (lf 3211639) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686289) (lf 9298140897932261146678) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 6051171642093026263048) (lf 5436416017) (lf 5436416017)) (node (lf 8255348851) (lf 1108015261040951404) (lf 8255348851) (lf 8255348851))) (node (node (lf 26939175837705) (lf 8043483061248158040088) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107741) (lf 9372026969911710318676) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 693632417335984140) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2056315) (lf 9224480013630762303526) (lf 2056315) (lf 2056315))) (node (node (lf 270361) (lf 9298239963929923944478) (lf 270361) (lf 270361)) (node (lf 1026937276964839556) (lf 747686058359308302) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2105561) (lf 7305649321597894688782) (lf 2105561) (lf 2105561)) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 7379517380278345973806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 1157533967026012198) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 127556503011396) (lf 68726792478765) (lf 68726792478765)) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 3309947) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11363716799950966136868) (lf 9298276008120105762874) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1786070) (lf 135249057988616) (lf 1786070) (lf 1786070)) (node (lf 139104933028053) (lf 8781532974780047196196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905049) (lf 9372026936926361485336) (lf 14429905049) (lf 14429905049)) (node (lf 12819325087) (lf 141296773898254) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 909811796520026124) (lf 1810525) (lf 1810525)) (node (lf 140204578660539) (lf 9076870048736472842308) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125906229469349) (lf 7379535391378320605224) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035941177416278150) (lf 1157560353694859278) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443547845) (lf 8707773007988211138574) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 59926403915789) (lf 9150512897748741242926) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1157555959272161348) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135039063399366860) (lf 134153975529546) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3244363))) (node (node (node (lf 112710479093893) (lf 7379409277394614468624) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819292327) (lf 9298276015816687157320) (lf 12819292327) (lf 12819292327)) (node (lf 1540295950055702615) (lf 8560027915313891016712) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 69826975031351) (lf 9224416962136467374116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14564139161) (lf 9371765730346996776988) (lf 14564139161) (lf 14564139161)) (node (lf 2105535) (lf 1157533965012746248) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 8707754992490189996044) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345000124) (lf 9224471024023693590598) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059377319) (lf 7822347321140702724136) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514274869385) (lf 15570575464) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 11007115300) (lf 66528037642313) (lf 66528037642313)) (lf 3178789)) (node (node (lf 1433647) (lf 9371765743541136310324) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 1157554860163170378) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584176538449985582) (lf 137455329034356) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473761)))) (node (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 9371846809433940754486) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 1157562559160598638) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107241) (lf 1107993270808395844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113811198713999) (lf 9371864802941729341456) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 8707773004689676255240) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955257345633878072) (lf 9002920926362240368678) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1288081174635479071) (lf 7527091324072197799966) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 125907840344261) (lf 1157533965281181708) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 127552879132686) (lf 729169) (lf 729169)) (lf 1056889)) (node (node (lf 128104447402149) (lf 9371765739143089799212) (lf 128104447402149) (lf 128104447402149)) (node (lf 1486237360290627659) (lf 882795697723179044) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150634525732254580904) (lf 137449960325156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326259))) (node (node (node (lf 92919001325703) (lf 3342711) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686353) (lf 9372062982216054931510) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9002650693891923230728) (lf 16174948559) (lf 16174948559)) (node (lf 1007731) (lf 1108019659087462516) (lf 1007731) (lf 1007731))) (node (node (lf 82209907429036952849055752) (lf 8855193843688383250456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091067) (lf 9298239994716249522262) (lf 16980091067) (lf 16980091067)) (node (lf 14832853195) (lf 91268860657676) (lf 14832853195) (lf 14832853195)) (node (lf 69827377979451) (lf 9224263857341322543172) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 7600842277067709333544) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 891801246435426318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 7231871352502177021966) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3383707)) (node (node (lf 8560118009301034123400) (lf 9371765740242601426990) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551661581) (lf 1157554857747251238) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 135253084520516) (lf 62129722466349) (lf 62129722466349)) (lf 3162439))) (node (node (node (lf 7379454317793767399556) (lf 3441021) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1098981675520925860) (lf 9371864833728054919240) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531287651155116117) (lf 891797397742075912) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1135043461982748884) (lf 8707755005684329529380) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 100066162573446) (lf 8855148809891132719132) (lf 100066162573446) (lf 100066162573446)) (node (lf 17114325175) (lf 141303619682337) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 7305649320498383061004) (lf 8389369933) (lf 8389369933)) (node (lf 139654822838458) (lf 9224480030123436720196) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 125905692565637) (lf 9297996775047603634216) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 2105498) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 9224281842053018107918) (lf 16040927463) (lf 16040927463)) (lf 3424537)) (node (node (lf 11879686285) (lf 9298113871936450363438) (lf 11879686285) (lf 11879686285)) (node (lf 8707854109071898132676) (lf 909835987185123398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 130857453863016) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3375445))) (node (node (node (lf 918820095555379332) (lf 7600815242275805528080) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3825655833) (lf 9150512914241415659596) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 9224110701968642834440) (lf 14564384967) (lf 14564384967)) (node (lf 13798732086116386258998) (lf 9224443983734231646244) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 120409073901723) (lf 7822347314543632957468) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105533) (lf 1157552656710696968) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 8707908114877520871436) (lf 6375989279) (lf 6375989279)) (node (lf 69827243729007) (lf 9076870052035007725642) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 127005875364007) (lf 9371873823335123632168) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 17248911468) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621361844068098120) (lf 13557252170) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3309861)) (node (node (lf 11879702671) (lf 8855355988668131672116) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967755) (lf 1157560357721391178) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 891802896508174372) (lf 140203773452495) (lf 140203773452495)) (lf 3162467))))) (node (node (node (node (node (lf 1097860) (lf 3342691) (lf 1097860) (lf 1097860)) (node (lf 16040452263) (lf 8855392017465150701620) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 1157559260223012968) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317645164718) (lf 1125990077131866148) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1171471) (lf 7600842263873569800208) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 9298122895628379537484) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 8707610875103090622472) (lf 16577650887) (lf 16577650887)) (node (lf 140204310323415) (lf 8560172046994641551398) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 1157560353292206088) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 9003074034455920082956) (lf 14967070879) (lf 14967070879)) (node (lf 140204578889967) (lf 9224435013918372233320) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1035927981128999046) (lf 9150548923247225389096) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906121) (lf 141298251284516) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 16510042230) (lf 132506789404873) (lf 132506789404873)) (lf 3309863))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 9150512902146787754038) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 6124949611188743929864) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856689) (lf 1071965573300994118) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927837190414786694) (lf 8855391997673941401616) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16845889723) (lf 9150666037728258162766) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 9003056017858387312648) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 8781713119864653971494) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12819095695) (lf 9298059819944828796958) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 1157559254048997388) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105567) (lf 137448483930126) (lf 2105567) (lf 2105567)) (lf 2105585)) (node (node (lf 97318121808009) (lf 9298077842039919706156) (lf 97318121808009) (lf 97318121808009)) (node (lf 119860593524939) (lf 1157554857613033508) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315742795) (lf 129753513033766) (lf 7315742795) (lf 7315742795)) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 942133) (lf 8043708259921224646714) (lf 942133) (lf 942133)) (node (lf 16174948553) (lf 107761266884616) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 7453232293481722200100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6493974569610265067656) (lf 7527091320773662916632) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1564735) (lf 9298276025712291807322) (lf 1564735) (lf 1564735)) (node (lf 16846151899) (lf 129751768203276) (lf 16846151899) (lf 16846151899)) (node (lf 69827243499579) (lf 9224281871739832057924) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 160532187643941) (lf 9297942731852075089960) (lf 160532187643941) (lf 160532187643941)) (node (lf 127007486189767) (lf 1157552657113350158) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906709733) (lf 9076680867865308987406) (lf 15906709733) (lf 15906709733)) (lf 3326221)) (node (node (lf 1425580) (lf 8855355985369596788782) (lf 1425580) (lf 1425580)) (node (lf 121509793849541) (lf 891820489163980868) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788191944845393964) (lf 130855172161606) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3342663))) (node (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 9298113886230101524552) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 1098962980601495560) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 8560199067492894195748) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 48932092846089) (lf 7379472334386467536924) (lf 48932092846089) (lf 48932092846089)) (node (lf 516153) (lf 17248092168) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 7305658327697637818380) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 9076843028238220197958) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1026919682631049348) (lf 8855337967672552390696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 13154656324) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8781713106670514438158) (lf 16040911047) (lf 16040911047)) (lf 3440925)) (node (node (lf 12684992653) (lf 9150666020136072118318) (lf 12684992653) (lf 12684992653)) (node (lf 8707854109071898083468) (lf 1071965573770756166) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 134156257230956) (lf 69826572574767) (lf 69826572574767)) (lf 3424599)))) (node (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 9372062981116543303732) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 1157559260491448428) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 1098969578879221798) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 9371765723749927010320) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 9298239989218691383372) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 8707745983091911983112) (lf 5973401685) (lf 5973401685)) (node (lf 1144050661371592886) (lf 9224254833649393369126) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10478164998020239958028) (lf 8855193846986918133790) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 46734412161093) (lf 17248124940) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 9224479999337111142412) (lf 17114587343) (lf 17114587343)) (node (lf 140204578824383) (lf 9076870070726705397868) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112241189) (lf 9371927866530652176424) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 141302814687336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 108862657576996) (lf 128108608430249) (lf 128108608430249)) (lf 3457321))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702673) (lf 9298113876334496874550) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 9224002615577585745928) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464106941382832) (lf 1126010967852793930) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9346855575561) (lf 9298275985030361579536) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 9372062995410194464846) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 9224443968341068857352) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812229816) (lf 9224443984833743274022) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1318945) (lf 9150512888952648220702) (lf 1318945) (lf 1318945)) (node (lf 1026937276964864197) (lf 17248141326) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105565) (lf 1062934183985119246) (lf 2105565) (lf 2105565)) (lf 3318163)) (node (node (lf 128104447385737) (lf 9298239971626505338924) (lf 128104447385737) (lf 128104447385737)) (node (lf 14631420107) (lf 1125990077601628196) (lf 14631420107) (lf 14631420107)) (node (lf 1941613) (lf 137450094542886) (lf 1941613) (lf 1941613)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 14631485652) (lf 129751499767816) (lf 14631485652) (lf 14631485652)) (node (lf 13724936103172250681396) (lf 7453367401470543560740) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282224793) (lf 9298059816646293913624) (lf 12282224793) (lf 12282224793)) (node (lf 8523341855) (lf 9372081028500401651824) (lf 8523341855) (lf 8523341855)) (node (lf 14698504347) (lf 137448349712396) (lf 14698504347) (lf 14698504347)) (node (lf 114248139087094465260372026) (lf 9224416979728653418564) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 95119098552453) (lf 9150404808059149271080) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 1157555955648282638) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 8781541969884674048014) (lf 16443613413) (lf 16443613413)) (lf 3326223)) (node (node (lf 59926672416781) (lf 7822347324439237607470) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793849485) (lf 1044942876494856260) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127590573) (lf 127556905664586) (lf 139104127590573) (lf 139104127590573)) (lf 3539273))) (node (node (node (lf 95118293082253) (lf 9297861653864642740240) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170161703) (lf 8855419050058031251528) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716100) (lf 7231862342004387381256) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827109511223) (lf 9224281854147646013476) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774792) (lf 9297942725255005323292) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564857) (lf 882794046778015752) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 9224119711366920847372) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 9076861042636729712710) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 161631296618535) (lf 9150503887250951602216) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614661) (lf 17248600134) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 9003083042754686468110) (lf 15503777959) (lf 15503777959)) (lf 3408159)) (node (node (lf 130304812884133) (lf 9372062977818008420398) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 1157562556476244038) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 135255903092846) (lf 69826438094895) (lf 69826438094895)) (lf 3375457)))) (node (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 1157559260625666158) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279995991998988336) (lf 1062957274534608964) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 96216999387271) (lf 9150485859658302554128) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524441) (lf 9372081008709192351820) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 9076689871766028861448) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 8560199068592405823526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224588) (lf 8855220868584682405918) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521434181) (lf 1157516373094875148) (lf 178126521434181) (lf 178126521434181)) (node (lf 778329) (lf 107761669537806) (lf 778329) (lf 778329)) (lf 2105473)) (node (node (lf 89464347826477860678565896) (lf 9298275998224501112872) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 141303754211446) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063176) (lf 130852890460196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457325))) (node (node (node (lf 1188989886728962057) (lf 3252619) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686381) (lf 9150666024534118629430) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 7453124191697502322696) (lf 7583965201) (lf 7583965201)) (node (lf 958579) (lf 1099009161297821806) (lf 958579) (lf 958579))) (node (node (lf 82208726765350394861289480) (lf 9297861658262689251352) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107381) (lf 9372062998708729348180) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 7305550241306580729868) (lf 1794139) (lf 1794139)) (node (lf 69827377979507) (lf 8560181070686570725444) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 270353) (lf 9372026940224896368670) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1157516373229092878) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 8560027918612425900046) (lf 1777825) (lf 1777825)) (lf 3482023)) (node (node (lf 8560118009301034123428) (lf 7600878309163263246382) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 1157536166049300518) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930564993069) (lf 129755526299716) (lf 59930564993069) (lf 59930564993069)) (lf 3260741))) (node (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702591025317) (lf 9372062984415078187066) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 137448081276936) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 9076680879959936892964) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429708423) (lf 9372080980121890029592) (lf 14429708423) (lf 14429708423)) (node (lf 17114325179) (lf 1319041) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 1071941383105658892) (lf 6241869909) (lf 6241869909)) (node (lf 139654890217690) (lf 9224444001326417690692) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 125905424130181) (lf 8043618178033072422952) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789254) (lf 1125988427059118094) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443547813) (lf 8781559984283183562766) (lf 16443547813) (lf 16443547813)) (lf 3490065)) (node (node (lf 11068532865974057410572) (lf 9298086850338686091310) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 1157559257807093828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399366828) (lf 135253487173706) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3293515))) (node (node (node (lf 112711552835717) (lf 8855148803294062952464) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388711) (lf 9372062992111659581512) (lf 16577388711) (lf 16577388711)) (node (lf 14564384967) (lf 8707601867903835865096) (lf 14564384967) (lf 14564384967)) (node (lf 13798732086666477846614) (lf 9224434976534976888868) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 972878685320454280) (lf 7527172387765978988572) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 909815644542287880) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 8781541968785162420236) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 9076843030437243453514) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 96218610196615) (lf 8855364989270316662824) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 17248878696) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 11141333030) (lf 66528037642281) (lf 66528037642281)) (lf 3195173)) (node (node (lf 61026049777679) (lf 7527172400960118521908) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 1071967772794011722) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735783) (lf 137455463252086) (lf 140203907735783) (lf 140203907735783)) (lf 3490145)))) (node (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 3288703017) (lf 9298077847537477845046) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 1157560360539963508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 1126007669317910596) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113811198697607) (lf 8855364976076177129488) (lf 113811198697607) (lf 113811198697607)) (node (lf 8254906427) (lf 9298122896727891165262) (lf 8254906427) (lf 8254906427)) (node (lf 8120901657) (lf 8781559980984648679432) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554793) (lf 9076707902657212792870) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613844549646) (lf 7600959365160463040542) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 112713432342661) (lf 1157536164304470028) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194915959185433296928) (lf 129751902421006) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 1056881)) (node (node (lf 97318121824393) (lf 7527172396562072010796) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486246156383649867) (lf 1157532867380150308) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9150666052579047833768) (lf 107763280150566) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391797))) (node (node (node (lf 110512261111943) (lf 3375481) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959873589) (lf 9372080996614564446262) (lf 3959873589) (lf 3959873589)) (node (lf 14027448465) (lf 9224011622776840503304) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1126034057596977268) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 9297915701458217795608) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058221) (lf 9372026971011221946454) (lf 12685058221) (lf 12685058221)) (node (lf 16846135515) (lf 107761535320076) (lf 16846135515) (lf 16846135515)) (node (lf 68727732068443) (lf 8560199085085080240196) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1319057) (lf 7822203205952626606120) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 1157533965415399438) (lf 179225630408775) (lf 179225630408775)) (node (lf 942187) (lf 7453232281387094294542) (lf 942187) (lf 942187)) (lf 3178761)) (node (node (lf 8560118009301034107016) (lf 7600959373956556062766) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114897932) (lf 1157555957258895398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 137452107808836) (lf 68726792233005) (lf 68726792233005)) (lf 3211591))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 8855365006862502707272) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544308438262711230532) (lf 909811796251590664) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982748852) (lf 8781541981979301953572) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 117658348617862) (lf 7379454319987958022172) (lf 117658348617862) (lf 117658348617862)) (node (lf 12819226783) (lf 1157502079175065608) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 8560027917512914272268) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8707773038774536716358) (lf 2072701) (lf 2072701))) (node (node (lf 810742502202318980) (lf 9371783751342576058408) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 40136939708425) (lf 11007172644) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 8707908115977032499214) (lf 16577798375) (lf 16577798375)) (lf 3473689)) (node (node (lf 15906250925) (lf 9371900848231422787630) (lf 15906250925) (lf 15906250925)) (node (lf 8117504253868195217548) (lf 1157536168196784198) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 134155988795496) (lf 1957999) (lf 1957999)) (lf 3391829))) (node (node (node (lf 918828891648401540) (lf 8855193839290336739344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8120639543) (lf 9298086866831360507980) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 7231871349203642138632) (lf 16577667287) (lf 16577667287)) (node (lf 140204444672231) (lf 9076897052742051069988) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 102265185861787) (lf 8855364982673246896156) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515697) (lf 1157554855733985288) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 9003056020057410568204) (lf 8523603999) (lf 8523603999)) (node (lf 69827243663455) (lf 9224444004624952574026) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 127005338427527) (lf 8855392010868080934952) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 17248927854) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098088) (lf 15570518120) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3326245)) (node (node (lf 16040468655) (lf 9150503893848021368884) (lf 16040468655) (lf 16040468655)) (node (lf 114912858300559) (lf 1157562556744679498) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407143362735) (lf 909817295017689124) (lf 131407143362735) (lf 131407143362735)) (lf 3195235))))) (node (node (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 12819226767) (lf 9298122882434240004148) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 1157560359734657128) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788145326) (lf 891803996019802150) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 25840603766799) (lf 8855220860888101011472) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 8855419052257054507084) (lf 12416639157) (lf 12416639157)) (node (lf 1761479) (lf 8781397851398063046664) (lf 1761479) (lf 1761479)) (node (lf 140204310192311) (lf 8707745999584586399782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1279055281669775372) (lf 6420223629252828135454) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 2105505) (lf 1157562552315494408) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 9003083041655174840332) (lf 14967038159) (lf 14967038159)) (node (lf 140204578889951) (lf 9224444021117626990696) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1035927981531652230) (lf 8855419032465845207080) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262142083443769540) (lf 141298385502246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 16778477690) (lf 132506789404841) (lf 132506789404841)) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 7583703057) (lf 9298086854736732602422) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 7231754255613330292744) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 1098987171065266246) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 927837191354318991) (lf 9298113855443775946768) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16845856923) (lf 9298239990318203011150) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 8781713103371979554824) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238713) (lf 9224434977634488516646) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14966579343) (lf 9298077834343338311710) (lf 14966579343) (lf 14966579343)) (node (lf 117111747289221) (lf 1157560353560641548) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826977) (lf 747682210068611086) (lf 1826977) (lf 1826977)) (lf 3187075)) (node (node (lf 128104984289445) (lf 9371864818334892130348) (lf 128104984289445) (lf 128104984289445)) (node (lf 119860593524939) (lf 1157555957124677668) (lf 119860593524939) (lf 119860593524939)) (node (lf 8255299691) (lf 130853024677926) (lf 8255299691) (lf 8255299691)) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 3506553) (lf 110511187370117) (lf 110511187370117)) (node (lf 483383) (lf 9298086856935755857978) (lf 483383) (lf 483383)) (node (lf 14027399313) (lf 108860778528776) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 8707610890496253411364) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 9371765728147973521432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 9372063002007264231514) (lf 4228309039) (lf 4228309039)) (node (lf 14967070875) (lf 130851279847436) (lf 14967070875) (lf 14967070875)) (node (lf 114248139091603013227069530) (lf 8707908145663846449220) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 160532187676709) (lf 9371729708147047514152) (lf 160532187676709) (lf 160532187676709)) (node (lf 113812943986823) (lf 1062938032275816462) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443580645) (lf 9224254820455253835790) (lf 16443580645) (lf 16443580645)) (lf 3211535)) (node (node (lf 1523884) (lf 9150503890549486485550) (lf 1523884) (lf 1523884)) (node (lf 130305886871749) (lf 1157533969039278148) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 134153707094086) (lf 132507057823917) (lf 132507057823917)) (lf 3424585))) (node (node (node (lf 1207006484530069517) (lf 7379382255796850196496) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825655847) (lf 9371900862525073948744) (lf 3825655847) (lf 3825655847)) (node (lf 16443416773) (lf 1107970179856252936) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 1261038684137005064) (lf 9371720694350722990108) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 516145) (lf 1157515273314795528) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 8707610877302113878028) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792886373586534460) (lf 9224416980828165046342) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1368103) (lf 9298059825442386935848) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 13288128545) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 9003074035555431710734) (lf 16040911015) (lf 16040911015)) (lf 3473693)) (node (node (lf 15906349229) (lf 9298239972726016966702) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 1157555959406379078) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 135255768875116) (lf 62129856700463) (lf 62129856700463)) (lf 3490135)))) (node (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 9372080995515052818484) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 1157560360003092588) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856946257) (lf 1107976778133979174) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1216014782356914191) (lf 7527172381168909221904) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622761) (lf 9372026965513663807564) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 9076680864566774104072) (lf 5973401673) (lf 5973401673)) (node (lf 1117028512710705334) (lf 7453376409769309945894) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506572230797) (lf 9297915704756752678942) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857270853) (lf 141297580081164) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 10335928334) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099733975230) (lf 9224444023316650246252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241161) (lf 9150666016837537234984) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 141303083122796) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 111061680865316) (lf 136904835899561) (lf 136904835899561)) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686383) (lf 9371900852629469298742) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 78074452492296) (lf 5436448785) (lf 5436448785)) (node (lf 9445818463007429755056) (lf 1108013062017695848) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 26939175854093) (lf 9372080975723843518480) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094009373) (lf 9372081009808703979598) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 9224470989938833129480) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302006923448) (lf 9076897053841562697766) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270367) (lf 9371873817837565493278) (lf 270367) (lf 270367)) (node (lf 1026932878649892996) (lf 141297580097550) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1810593) (lf 1071941383239876622) (lf 1810593) (lf 1810593)) (lf 3350935)) (node (node (lf 128104984289417) (lf 9372026947921477763116) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1157562554194542628) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 108864805060676) (lf 68727060930667) (lf 68727060930667)) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 3244411) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094074917) (lf 9150666026733141884986) (lf 4094074917) (lf 4094074917)) (node (lf 1753300) (lf 130851011411976) (lf 1753300) (lf 1753300)) (node (lf 13724918087124272185396) (lf 8560172045895129923620) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14429708441) (lf 9371864807339775852568) (lf 14429708441) (lf 14429708441)) (node (lf 12819325111) (lf 9372081032898448162936) (lf 12819325111) (lf 12819325111)) (node (lf 16846119067) (lf 747682209934393356) (lf 16846119067) (lf 16846119067)) (node (lf 140204713140411) (lf 8781713136357328388164) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125905692598437) (lf 9297978760649094119464) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 1098966829294845966) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 9224263827654508593166) (lf 15906676933) (lf 15906676933)) (lf 3408145)) (node (node (lf 33538124849165) (lf 7896134300734210031662) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871693) (lf 1157552660737228868) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 129755928952906) (lf 130307497500845) (lf 130307497500845)) (lf 3162443))) (node (node (node (lf 112711552868493) (lf 9371648630159615164432) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639143) (lf 9298239987019668127816) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 8781695104366632828964) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416393353) (lf 8855256896282189807644) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 1157532865501102088) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 8560172032700990390284) (lf 14832738461) (lf 14832738461)) (node (lf 139104664527037) (lf 9224434995226674561094) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 161631833489447) (lf 9298077839840896450600) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502125765) (lf 13557309514) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266164902) (lf 9224443971639603740686) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927)) (node (node (lf 130303739076749) (lf 9372080992216517935150) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 1044946175029739594) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584177088541573198) (lf 137454926381166) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3408225)))) (node (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (node (lf 3288719401) (lf 8855337975369133785142) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 1157560360137310318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991730552880) (lf 1071964473789366340) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113809185431687) (lf 9371846788543219826704) (lf 113809185431687) (lf 113809185431687)) (node (lf 16711622825) (lf 8855392031758801862734) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 9224263824355973709832) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950812216) (lf 8707773021182350671910) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1302559) (lf 7379508364282998194206) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 882794047046451212) (lf 178126521466949) (lf 178126521466949)) (node (lf 761945) (lf 108861181181966) (lf 761945) (lf 761945)) (lf 1056895)) (node (node (lf 101716168335525) (lf 9372062974519473537064) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829174317131) (lf 141304022646906) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063144) (lf 134151425392676) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195187))) (node (node (node (lf 92918464454791) (lf 3277175) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879653521) (lf 9298239977124063477814) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 8559928836122088685576) (lf 14027448525) (lf 14027448525)) (node (lf 8255365235) (lf 1108016360552579182) (lf 8255365235) (lf 8255365235))) (node (node (lf 82209907429036952849072140) (lf 9371648634557661675544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 9372081013107238862932) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978123) (lf 10335911948) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827377979499) (lf 9002902928456405270596) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319071) (lf 7527046293573482151976) (lf 1319071) (lf 1319071)) (node (lf 47834058006599) (lf 882794047180668942) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 8707601871202370748430) (lf 2105553) (lf 2105553)) (lf 3514795)) (node (node (lf 8560081976655523119240) (lf 7896026214343152943150) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59929625469003) (lf 1044926383820439590) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 130855037943876) (lf 68727060930637) (lf 68727060930637)) (lf 3293509))) (node (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702859460773) (lf 8855355999663247949896) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 747682209665957896) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 9224254832549881741348) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905055) (lf 7379409283991684235292) (lf 14429905055) (lf 14429905055)) (node (lf 12819292335) (lf 141302814277665) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1107970180124688396) (lf 8389369941) (lf 8389369941)) (node (lf 139654890217658) (lf 9076897070334237114436) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 99517413499013) (lf 8855274917277769089064) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575865442438) (lf 1157562552718147598) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369543845) (lf 9002920913168100835342) (lf 15369543845) (lf 15369543845)) (lf 3522833)) (node (node (lf 90673421238059478307602444) (lf 9371873826633658515502) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1157560357318737988) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 137452510462026) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 6641584550441164013584) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 9372081006510169096264) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16577667287) (lf 8781388844198808289288) (lf 16577667287) (lf 16577667287)) (node (lf 13798732086666477846582) (lf 9003083054849314373668) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 102815008792731) (lf 9298059818845317169180) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 1157536164036034568) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 9224263826554996965388) (lf 6376054815) (lf 6376054815)) (node (lf 9445872510601273245884) (lf 8781713139655863271498) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 127005338443943) (lf 9150512894450206359592) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906183) (lf 15838576673) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 13154598980) (lf 62129453998121) (lf 62129453998121)) (lf 3227941)) (node (node (lf 61027123585039) (lf 9150485879449511854132) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 1157555959674814538) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 747687708432056356) (lf 132507192058031) (lf 132507192058031)) (lf 3514795)))) (node (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 3288702993) (lf 9371864823832450269238) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 1157562559563251828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192107185) (lf 909835986715361350) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113811198828687) (lf 9150512881256066826256) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107355) (lf 9371909873022863589454) (lf 12685107355) (lf 12685107355)) (node (lf 14564384981) (lf 9224281838754483224584) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554777) (lf 9224281855247157641254) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671579279) (lf 7822320294045380313118) (lf 10671579279) (lf 10671579279)) (node (lf 125908377215173) (lf 1157552656979132428) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 130851414065166) (lf 1827037) (lf 1827037)) (lf 2105599)) (node (node (lf 101716168335497) (lf 8043699245025388494892) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486246157188956235) (lf 1157533966891794468) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 9150666052578913616040) (lf 108862791794726) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424565))) (node (node (node (lf 84122371432581) (lf 3408249) (lf 84122371432581) (lf 84122371432581)) (node (lf 450613) (lf 8855337977568157040698) (lf 450613) (lf 450613)) (node (lf 14027432137) (lf 10335879176) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867123) (lf 1126035157108605046) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114908697059469) (lf 7600842268271616311320) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091061) (lf 9372081014206750490710) (lf 16980091061) (lf 16980091061)) (node (lf 14832853147) (lf 108861046964236) (lf 14832853147) (lf 14832853147)) (node (lf 68727731871803) (lf 8781560013969997512772) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1351717) (lf 7895990182247599030312) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 909815644944941070) (lf 179226167279687) (lf 179226167279687)) (node (lf 23757471850) (lf 8560172033800502018062) (lf 23757471850) (lf 23757471850)) (lf 3211529)) (node (node (lf 12550791341) (lf 8855337970971087274030) (lf 12550791341) (lf 12550791341)) (node (lf 114912724082885) (lf 1157559255793827878) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788193594314408012) (lf 111063962566726) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 134152768102564) (lf 9150512912042392404040) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564368581) (lf 1044919785072951304) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461982617780) (lf 9002902910864219226148) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 117659959279768) (lf 7600815248872875294748) (lf 117659959279768) (lf 117659959279768)) (node (lf 17114325167) (lf 725157614459142152) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 8707601870102859120652) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084845) (lf 8781560015069509140550) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1026919682631073957) (lf 7600959370658021179432) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874311) (lf 17248321572) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 9003056021156922195982) (lf 15638257863) (lf 15638257863)) (lf 3490073)) (node (node (lf 12684992677) (lf 8855401021365870575662) (lf 12684992677) (lf 12684992677)) (node (lf 8707800064226900869260) (lf 1044943976006484038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574827) (lf 135255500439656) (lf 69826572574827) (lf 69826572574827)) (lf 3424597))) (node (node (node (lf 918828892453732493) (lf 7379472327789397770256) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639449) (lf 8855392030659290234956) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 7305658325498614562824) (lf 14967038151) (lf 14967038151)) (node (lf 136905775440087) (lf 9224471005331995918372) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 119857371906203) (lf 8855392004271011168284) (lf 119857371906203) (lf 119857371906203)) (node (lf 1515681) (lf 1071945231127920648) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 9076842996352382992396) (lf 14967070935) (lf 14967070935)) (node (lf 69826975227967) (lf 9224471026222716846154) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 819750800968704134) (lf 9150539916047970631720) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906181) (lf 17248977012) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551554600) (lf 15838953580) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162407)) (node (node (lf 97318524477583) (lf 9298077846437966217268) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858267791) (lf 1157554862176436328) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 1044925283839049764) (lf 140203773255855) (lf 140203773255855)) (lf 3228003))))) (node (node (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 9150666023434607001652) (lf 16040583343) (lf 16040583343)) (node (lf 131406606491851) (lf 1157562558757945448) (lf 131406606491851) (lf 131406606491851)) (node (lf 1144045712428351662) (lf 1062940781860192294) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 43432789811215) (lf 7600869285471334072336) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 9298140910026889052236) (lf 12416639145) (lf 12416639145)) (node (lf 2023639) (lf 9224119709167897591816) (lf 2023639) (lf 2023639)) (node (lf 135805189939383) (lf 8781532975879558823974) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1279072873855819788) (lf 7379454321087469649950) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 9445588753034933305504) (lf 725157614727577612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 9076897039547911536652) (lf 17114587351) (lf 17114587351)) (node (lf 140204578889919) (lf 9224480049914646020200) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 9150566937645734903848) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 141300532985926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915977) (lf 91270471270436) (lf 136904835915977) (lf 136904835915977)) (lf 3408169))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 9371873831031705026614) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 7453115184498247565320) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464107210014896) (lf 1107994370320023622) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 927837191354310790) (lf 9298239956233342550032) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1126004373065261210) (lf 9372026966613175435342) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 9003074032256896827400) (lf 16711885013) (lf 16711885013)) (node (lf 136905641107641) (lf 9003083055948826001446) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122608365592719) (lf 9371864810638310735902) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840311429) (lf 1157562552583929868) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810649) (lf 882790198889971726) (lf 1810649) (lf 1810649)) (lf 3219847)) (node (node (lf 101716168319113) (lf 8855392013067104190508) (lf 101716168319113) (lf 101716168319113)) (node (lf 13826097355) (lf 1157559255659610148) (lf 13826097355) (lf 13826097355)) (node (lf 7449960523) (lf 134151559610406) (lf 7449960523) (lf 7449960523)) (lf 3506497))) (node (node (node (lf 110512261111941) (lf 3539321) (lf 110512261111941) (lf 110512261111941)) (node (lf 942135) (lf 9371873833230728282170) (lf 942135) (lf 942135)) (node (lf 16174948497) (lf 111059801817096) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 8781397866791225835556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 7600959361861928157208) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 9298276037806919712880) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 134149814779916) (lf 122610245001371) (lf 122610245001371)) (node (lf 114248139091603013227069498) (lf 8781695121958818873412) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 1315079681447624741) (lf 7379517376979811090472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023060679) (lf 1157554856136638478) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 8560181040999756775438) (lf 15638241477) (lf 15638241477)) (lf 3244303)) (node (node (lf 1523886) (lf 9298077843139431333934) (lf 1523886) (lf 1523886)) (node (lf 112713566560397) (lf 1157536168062566468) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091565) (lf 135253218738246) (lf 139104396091565) (lf 139104396091565)) (lf 3457353))) (node (node (node (lf 86321394720901) (lf 7379400270195359711248) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508519) (lf 8855401035659521736776) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 1125984578365767688) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511283) (lf 8781559996377811468324) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1261056277933719577) (lf 7379481341585722294300) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 499769) (lf 747686057956655112) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 9002758782482003574796) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245805) (lf 8781713137456840015942) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 30239724216359) (lf 9371846801737359360040) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 13288874054) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959)) (lf 3490077)) (node (node (lf 15906218125) (lf 9372026949020989390894) (lf 15906218125) (lf 15906218125)) (node (lf 61028331806795) (lf 1157559257941311558) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826438324303) (lf 137454792163436) (lf 69826438324303) (lf 69826438324303)) (lf 3539287)))) (node (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 7527109351664846848054) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 1126029660020228204) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946225) (lf 1125991176643493926) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1216014783430656015) (lf 7600959357463881646096) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622745) (lf 9298276018015710412876) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 8560181037701221892104) (lf 8120901719) (lf 8120901719)) (node (lf 1144050110474928310) (lf 8707755006783841157158) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 990895282853224602) (lf 7379481342685233922078) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1459212463857270853) (lf 738678858970333196) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587295) (lf 90169483231246) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 9224480052113669275756) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112224777) (lf 9298239969427482083368) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 130852689494126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 127554355527716) (lf 128108474212521) (lf 128108474212521)) (lf 3375405))) (node (node (node (lf 40134926082057) (lf 3342709) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686313) (lf 9371909859828724056118) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 693632417067548680) (lf 7583965257) (lf 7583965257)) (node (lf 7986913395) (lf 1071986464021921900) (lf 7986913395) (lf 7986913395))) (node (node (lf 26939175854089) (lf 7379400274593406222360) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107757) (lf 9298239993616737894484) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 78074720927756) (lf 16711884953) (lf 16711884953)) (node (lf 9445854496202495295672) (lf 9224471006431507546150) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270365) (lf 8855392005370522796062) (lf 270365) (lf 270365)) (node (lf 1026937276696404100) (lf 1157515273717448718) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1777873) (lf 1125984578768420878) (lf 1777873) (lf 1777873)) (lf 3416479)) (node (node (lf 128105521160329) (lf 9372080991117006307372) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162635) (lf 1157532867514368038) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 111063828348996) (lf 68726792478797) (lf 68726792478797)) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 3277179) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852171301) (lf 9298239979323086733370) (lf 7852171301) (lf 7852171301)) (node (lf 1786068) (lf 134149546344456) (lf 1786068) (lf 1786068)) (node (lf 13724936101522781667380) (lf 8707745998485074772004) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14429659271) (lf 9371873814539030609944) (lf 14429659271) (lf 14429659271)) (node (lf 12819325103) (lf 141296371245064) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 891797398010511372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067032763) (lf 9076861041537218084932) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 99517145063557) (lf 9371765736944066543656) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583378350214) (lf 1157559254183215118) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906676901) (lf 8560199055398266290190) (lf 15906676901) (lf 15906676901)) (lf 3440913)) (node (node (lf 59927477723173) (lf 8855364992568851546158) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1157554859760517188) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 130855440597066) (lf 139104127393965) (lf 139104127393965)) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 6198817656675055681552) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 9372026963314640552008) (lf 135802102669479) (lf 135802102669479)) (node (lf 1540282755513507910) (lf 7453223270889304653832) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 69826975260759) (lf 9076843009546522525732) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14563877001) (lf 9297978754052024352796) (lf 14563877001) (lf 14563877001)) (node (lf 1564833) (lf 891801246032773128) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 8560181039900245147660) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345131196) (lf 9076897071433748742214) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 161631833538599) (lf 9371864816135868874792) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595147973) (lf 17248632906) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 9224480000436622770190) (lf 1908841) (lf 1908841)) (lf 3522847)) (node (node (lf 8707709976289488437388) (lf 7379517383576880857140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61029271330891) (lf 1157552661139882058) (lf 61029271330891) (lf 61029271330891)) (node (lf 13503521126143666798638) (lf 135256305746036) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3440993)))) (node (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 3288719377) (lf 9150485880549023481910) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 1126030759531855982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 1098986071553638468) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124972175) (lf 9298077826646756917264) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622809) (lf 8855401038958056620110) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 8560199052099731406856) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445145505848) (lf 8781559997477323096102) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1288081172622204942) (lf 7379517371482252951582) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 117111747322053) (lf 1157532865769537548) (lf 117111747322053) (lf 117111747322053)) (node (lf 761937) (lf 111060204470286) (lf 761937) (lf 761937)) (lf 1056893)) (node (node (lf 92919941079177) (lf 9372080988917983051816) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328519692063703115) (lf 1157516374705487908) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 8855486620552901755048) (lf 135250937036836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277107))) (node (node (node (lf 110510650499207) (lf 3309943) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 9372026953419035902006) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 8781289765007005958152) (lf 14027448521) (lf 14027448521)) (node (lf 974963) (lf 1126030759062093934) (lf 974963) (lf 974963))) (node (node (lf 82209907429036952849072136) (lf 7379409281792660979736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107357) (lf 9150666042126304673878) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195851) (lf 90169349013516) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827377979483) (lf 9076689904751377694788) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 7379481348182792060968) (lf 1319069) (lf 1319069)) (node (lf 1468220762757857351) (lf 1157532865903755278) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1712289) (lf 9224110705267177717774) (lf 1712289) (lf 1712289)) (lf 3547567)) (node (node (lf 8560118005452542083208) (lf 9150404811357684154414) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710733) (lf 1157552658723962918) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 134153572876356) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 7379454317793767399558) (lf 3416479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103366442524836) (lf 9298077857433082495048) (lf 103366442524836) (lf 103366442524836)) (node (lf 1531274456747122756) (lf 882790198487318536) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 134705544077493) (lf 8560181053094384680996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429905031) (lf 7822131141761518780444) (lf 14429905031) (lf 14429905031)) (node (lf 12819292319) (lf 141303082745889) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 6125057699778824273932) (lf 6241820701) (lf 6241820701)) (node (lf 138555311210682) (lf 9224471022924181962820) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 125906229502117) (lf 9150422822457658785832) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1319066) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 9076707889463073259534) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408153)) (node (node (lf 11879686309) (lf 8855392014166615818286) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 1157562556342026308) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 129757942218856) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3391821))) (node (node (node (lf 774704907479523460) (lf 7379454313390888255504) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3825655849) (lf 8855365009061525962828) (lf 3825655849) (lf 3825655849)) (node (lf 1777879) (lf 9076536749378697986056) (lf 1777879) (lf 1777879)) (node (lf 13798705064518622036022) (lf 9076870031144286797860) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 120409073885339) (lf 9371864809538799108124) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548449) (lf 1044923633363648520) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 8560199054298754662412) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 9224434997425697816650) (lf 2089087) (lf 2089087))) (node (node (lf 127004935774343) (lf 9298086847040151207976) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502125705) (lf 15838748780) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500509225) (lf 13288816710) (lf 66527500509225) (lf 66527500509225)) (lf 3260709)) (node (node (lf 11879702695) (lf 7600977391653600460852) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300615) (lf 1157559258209747018) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 882795697253416996) (lf 132507191861423) (lf 132507191861423)) (lf 3539297)))) (node (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 7583703085) (lf 7896134305132256542774) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1157562559697469558) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074417) (lf 1044943975536721990) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783713206245908614) (lf 9298086833846011674640) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16845873339) (lf 9298140911126400680014) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 8707908112678497615880) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554745) (lf 8707908129171172032550) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14966579355) (lf 8855337962174994251806) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1157554856002420748) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827033) (lf 134149948997646) (lf 1827033) (lf 1827033)) (lf 2105597)) (node (node (lf 128105521160359) (lf 8855355984270085161004) (lf 128105521160359) (lf 128105521160359)) (node (lf 1486246157188972619) (lf 1157536165915082788) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7449976939) (lf 111061815083046) (lf 7449976939) (lf 7449976939)) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 92918464454789) (lf 92918464454789)) (node (lf 7717969973) (lf 9150485882748046737466) (lf 7717969973) (lf 7717969973)) (node (lf 16174948557) (lf 90169080578056) (lf 16174948557) (lf 16174948557)) (node (lf 68727329415253) (lf 7231871364596804927524) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697059465) (lf 9371729699350954491928) (lf 114908697059465) (lf 114908697059465)) (node (lf 12684992669) (lf 9150666044325327929434) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 111060070252556) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243696219) (lf 9002920942854914785348) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 29140078370853) (lf 8855220874082240544808) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 1157536164438687758) (lf 179226167328839) (lf 179226167328839)) (node (lf 1892581) (lf 8781532962685419290638) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 12483674284) (lf 9150485876150976970798) (lf 12483674284) (lf 12483674284)) (node (lf 130306155323595) (lf 1157560355305472038) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788193594314407980) (lf 127556637229126) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260743))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036538020) (lf 9298086864632337252424) (lf 134153036538020) (lf 134153036538020)) (node (lf 16443449557) (lf 1062934183582466056) (lf 16443449557) (lf 16443449557)) (node (lf 1117027413064843444) (lf 9076689887159191650340) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 117659959230598) (lf 7822176177757792567324) (lf 117659959230598) (lf 117659959230598)) (node (lf 17114325151) (lf 1157503178686709768) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 9224110704167666089996) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672658419804) (lf 8707908146763358076998) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026915284316102788) (lf 7896107275837910876200) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259986953) (lf 11141390374) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9076842997451894620174) (lf 15638257831) (lf 15638257831)) (lf 3375389)) (node (node (lf 11611185293) (lf 9150548926545760272430) (lf 11611185293) (lf 11611185293)) (node (lf 8707854109071898132620) (lf 1157552660871446598) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929871) (lf 137454523727976) (lf 62129856929871) (lf 62129856929871)) (lf 3473749))) (node (node (node (lf 918828892453707908) (lf 9371720687753653223440) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120639541) (lf 9371900864724097204300) (lf 8120639541) (lf 8120639541)) (node (lf 16577716439) (lf 7453232278088559411208) (lf 16577716439) (lf 16577716439)) (node (lf 136905775440055) (lf 9224480012531250675748) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 119859250954395) (lf 9298239962830412316700) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105529) (lf 1157555955245629448) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 9224416948942327840780) (lf 14967070927) (lf 14967070927)) (node (lf 115457138711704186634616894) (lf 9224480033421971603530) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1035927981531660455) (lf 9298113868637915480104) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502109321) (lf 16510099574) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598065704) (lf 15973171310) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3211559)) (node (node (lf 12819226791) (lf 9371864822732938641460) (lf 12819226791) (lf 12819226791)) (node (lf 131405666967695) (lf 1071984265468428392) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788341966) (lf 1062939682348564516) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p31308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c05d841ca09b088c112894f009a222a825c531060a0bfc07950498a2e1c743918a370e3e28ec18b8a1d0b6a2bec1c08bfc9faf10cc05c45178e3a1c8451c871f147614c42958fd70a2e15342a1854b180619042358a2ca08f08942198616a08b0aac372503d8562136c34c86e5204720f4809c85710a9145e391871f0ba2174c7eb85ab0e3a1c8451c8a3714761c4c295830505f2408c4a782810446404c81e8699107a20fc397873110aa207c30b851708661b9444582b100da40a281ed03d027a1c8c38f85d10e3a1c8451c85310a56124c24b8a2d14320c5c821cf7108d540f6809871d0e4628dc811894f04461c8451c82811fae16ac3898531060a0bfc81e86990a32126c30b88c5103e03cc39880270f12064a809c71f0e3a1c8451c8a3b05fe0be431d86432025410681d888b005240fe07988c4a07714d41828303207540f638e8723146e088c3908a3905021c7c2e885d31fae16ac3898535060a0c0c41f88430e621ccc40f878b0c2e064c2198027111640ee03680c8a07340cc18a50378e4a1dc40a25035861a40ce3db90278ef60512811c7230e3e174c39082ff05f2409c811865aa0633eb40b6502f8ef240ae3f487b4a04f1c74391871f0ba60bfc17c9027205627c2813c71d0e4228e438f9019147540762c585409faf1c743908a390e4628dc38f85350a6215bc2b98571129e28647eb854b0ba6174432c902720370c5c1c24fd78e3a1c8451c871f14761c8c51b8573129e0bfc80e85d31fae406a80ec71d0e4228e438f8a3b05fe0be42a7901ca05b210442c502b82920982814c11311e1409e390871f06060bfc2a0865b0ad605240d95025862e1962811c14904ad408601d901f808e000a80ec261203727c480cc64316f9405e29e87ad202b21243fc501384b627c2808c531060a0bfc00a80f2a01f2fac1f58c18a01b15842ff500b8ac60d52804c11d01f93d6e1d98f5a926b15cc49a50078a6a14c40068005071d40160b5900380621df439dc8490e754006295830505f203f403381129fff1c7c38e8ffd8da613345ac4fa58f0a3e9419e4ffb890a0d527fcc02306a93fde391871f0ba13fd638e850b0a713fce117814903610b16247871904f60b1433682e90d2e134c3d24fed887a3fb27f0c5230e3a3f827f8c2f10a4604a27f7c137056e0b341834fed862e0e1a7f5c43709fe3fac7f28539074212941984b1782e606c258acb15162e0c1a316c7230c593fae26e84df06612d6e5ae8b5b060d3fa63d182e88bdf182c2f74fe5886e3f9429c4fe79fce0224043890e9fcf246c04289ba9fcb0db420b4fe3868a000a7f0c60108391fde39b87f689a71cc441f448b89a6122a277cb610209122e277848a9fbf04dc27680750221122e245851b08ae1fb47eec8570fb51fce39a87f30a35233e28f841690c3218c430479b90ae1e6a45fc8bf0112233a7edc1b9004a0e327ecc4ab0d592e665cd8b99060d2c462a3832e961f2c44587830697572eac5d683068f3b042c128876310821e727ebc149057609627eac5430a813f4e2a7855507b13f4618b838e96c31d9c17487350f4d2d7e5af8b61060d3f3e01280028e8b1d1442587ce90a31fa44284f878a7a3e1c0b54fcd8e8e1ef27e5cf190f9d3f262b085408e8f20cc3a34fc78e0615843474fc58ac6157473647018e2a1c027e1c8570ec13f0642b881c9f7f20cc4264fbd83be01da7ddc5530a811f8643187e0901b212440649c98e461c7c38e89ed13ce16d44e44fb98c6214f27dbc5350a5600540018009000a0f8a7dac30305f2003c00681ee92ab14d4182830300da03124a8c7230e42255c4a8857112a93ece7cc833a9f631fa43e04faf82d6050c7d6cf730ef92ade3918721156d3eae1cf8fa99e8e0cea396c72d0f093e9e3c2833f1f4b1cb43e14fa390961d127d0c5350a46132420b8f9f890a008c0704f9d800e057a7c9c3ed1f253e6e39187210b2616541ab8187067605ac7ccc7c10fd21e0a7cbc009000528ce39187210aea15dc5194ab78aea15dc55b4f9580123caa7c9c5a31ebb3d7429e4f9190661f423bdc72d0ef53e3e391871f1f093e2e391871f1f1528862f585e314413e3600a80029f1707842e94f898a7a3e1e3bf884b0ff53e161e285d09f0707cc0b74f8186b20cea7bfc00d00053df6390871d1e5d3dee1db8f6e9ef314fc39187210a6a14c42ae83870b393dde298852b001e11aa3cacf190f293dd623286589ee721243b84f718e421c7c17f82f904ae196a7b7c5a31edb1cac1ce4f6b9e361f423cbc8170f2d3da601b80c69ecf02ec00980a29ecb156c60a4f638ce227aa7b0c6711ebf19b45554f5d90023d5c1cf4f5b873a3d6679f83109eaf1fa43e94f55973e062c5f74f539736062c5e6472b8fa614f439588009ea31c943d683129e9f1c8c390871d132a26342f189409e9b007c0014f4b87d63d261cf833f1e8f3c8c3e74f4587623d0e1ce8f41862a3cfe3e68f3d90921eb279dc7210e3a3ce624186889e6f09a460a4f358a620c1417f8023090a0d4c06f80031e6701140794f3184c605ba797c4870d113cb600d80029e57004c0014f2987620c52793c53d067e3c963fd8f2390961eea394c7291e431ff429e4f1f8e4e1dfc0b74f1d890a114278dc8330ff93c66425877e9e2f1c8c38e82030c013c561ac8bd09e2714d429883410709) (ReplayFast.packedGroup 6 0x1f1428b894f06d1145e28b805b0e3a1f5c4628349143214d41828303004e00ac064888a8a2f1c743918a37069228642178721147215c438f8a3b0cc626642db8713043e185c40e872f0f220eec28b8c0b0c8627c415782ff05f2075409e82608cc71c741dd8723146e1c8451c8349143215c428b871f14760bfc17c86630c8627c44788a1d0b6a2ff413087230e42055c0a4859c929f0c2423548f18e3a1c8451c87d7118a0a0c09883491432125c3918a3711e2253c036888b044a41247eb494f91e21c743908a390e3e28ec331864313e21f5c46282830e4628dc1a48a190ae2125c21785170a6a14ac18182f907c607bc184813d02920da44a787cb0446064c3c6c7370f19198e38e872114721f5c462828307761c8c51b8349143215c424b842f0a2e1c7c51d87130a6a14ac60586990b6a210c50e87330f8e23c41b4866306120f8a478c71d0fae23141a48a19004e00ac81d888a8faf0eec28b87d7007214c4295846b20223ed400147d7877600e438e8723146e1c8451c8349143215c428b871f147614c4295830505fe0be44cc85b717fa302c32189f108d609840798547001210ae0d5815e87771c743918a370e4228e41a48a190ae2125c21785170e3e28ec3898531060a0bfc31d842b1332087c2db82af0c2e207440f872f0e62215441f86e50d32136414183bb143910ae21585450e421c7c39183490b26196c2af859d0c76145c38e830305fe0be47f98149004e07bc00286630c222312331c05b0e3a1c8c51b872114720d2450c8571092e10bc38982830d3220fc398866302621d3c478806b1116089405c466380b61c743918a370e4228e41a48a190ae2125c38f8a3b0e2640f458085b5111601b450e4611a022000a215c71d0e4628dc3908a39069228642b88b72877723147db80f280731c743918a370e4228e41a48a190ae2145c38f8a3b145a190401c83bb1f6a2df44cc86630b6e2ff21ddc32f1622154460140398e3e1c7451d8721147228b43208723146e0d2450c85710a2e14d429582ff077628741f1805b0856198c60585b7133201b40398075111623c48288281050609fc4a788c513e2000c01c80211fe510ae29585350a2e1c7438f8a3b0e4628dc1a48a19077628741f1805b0e4228e42b8830305fe2ff42db899900da01cc03a888b11e24144140828304fe253c46289f1029206ec01c8002877716d41858bce8693145c38e872114721c8c51b871f147614d42988611004e0d2450e85b5077628b43208c0b0856413c1c7442b8e421c7c2a8865887771c743918a3706922874215871f147616d426c8611004e1c4c29a85310a560c1417c901d061241041c6856f20b226e444582250c2e207439787d70776016c02f902893731c743918a370e3e28ec1a48a1d0b6a184401385170a6a0c1418180c7012602544dc8a270c0a17946045059a03a0c7c0015041a03a0c7c7e7503f83be01ea80ec611004e14c429a838700460c1417f80f3145f121406f43498c22009c39187210a6a14c42958349145e0c5c1c78f790b2a15142354a2f8e3a1c8c51b8349129e1844013871f147614c418282ff145e16dc82089989f9f008c0014a2f8e3e1c7451d8721147228b43208723146e0d244a785730a2e2ff460586638a8a198a1a4c611004e14d4298830305fe0d242b7838f071a06e418d8fce8cc71c8438f86588693145c1a48bfd0b1e40721a4c611004e145c38e872114721c8c51b871f147614d4298852b05fe16dc81f89992076222c33183e3071e0e1c02d807300ea15bc47883491602190c4f88fcf1fe50d2638e87211472123c517834900052c0638f871d14760ac426d81330e4228e43898b00a0a31c7c38e8a3b0562136c099872114721c4c320849316031a64828883c8cc71c7438f8a3b207e1c8451c871306120c5c516864109261354331856f0d3220f439787db08b5198e38f871d14760c5c51687211472190418c8723146e184401385b7133214d4298830305fe0e340dd81b9004a05242b581850cc6300c30582031825184628b871d0e4228e43918a370e3e28ec29a853106060bfc308856f0ae6253c82c8afb071e06ec2db85b50aaa266450e8149062e27c433186431601416638e8723146e1c8451c86110ae640844a7504d817241263a787310e9b1d6407446118a2e1c743918a370e3e28ec29a852b0c2216dc2da8999143a40fc826904907c6016c0368075111623c4099822509b60ac47eb874d20a31cbc3b08108a07f1c743908a390a620c1417f828320a240fa826c71d0e4228e4516871f147619048268af91602413e2a28658a09b1c743908a39145a124c38f8a3b0c821c4c34c88430e661e2c41f87310e9e1c8c51b86110b6a28742db89990a2e14d4295830305f241347eb83e303de0c641c0813d1806064c3318149129d3f5e02d806d111604cc7eb46118a2e1c743908a390e4628dc38f8a3b0e262bec5fe837907024134308881f0e6220fc828904f145a19042498698a09f1c743908a390a2e2bec8288bfd06f20e045e78be106ae114c827848f20af0cf482ac31320a73cf43dc505185020a0c4a7804f1189413e28b8afb17fa0de41c0871d0e4628dc8268611103e1cc441f872114721c4c298852b0d3218ec23546118a2e1c743918a370e2614d429585230c2e184421584250866176c50e8a271116)) (q (ReplayFast.packedGroup 6 0x3d407588570e3a1c7c5498723151a14ac182830305f207bc4d2811101022262088c30301ea14d418280c91e56031207ac2c501d6215c38e871f15261c8c54687210a560c1418182f901ea04440f789a50b6e2c7c57d811311ee017444c803f00821672088c0f5058a15bc07588570e421c74548871f15261c8c54687130a620c1417f805b000a208c57d8acf01e616dc46689a509360a0c03486991132211c112843301721cdc3aa40f590ae1c7438f8a930e462a3407a8111113201a44d285b716f1044638e830505fe009c29880f3119a0b1418180eb0f2625bc0d8855f005629642c7854081eb009c17f830301d61c743c9896f0362000442b871f15261c8c54685350a560c1417c81ef0192269444c85b7163e017405588f7168e044410081bf01ea027a3c9c0270e3a14d4298830506060bfc3c980c913311e4e390871d15220a040c38027058a15bc075871f15261c8c54687130a620c1417f82f9001a03cc7bc88cd0b2a126c014854511320984034806713fe269447b86430b6e40f2162c0eb10ae1c8438e8a910e462a3418182f9058a07bc3c9896f0ae61e74803800500d2296457c802d11311e76390871d15221c8c546879312de15cc0758ba1000600845db8189002a2be23cdc02915f11e4e0758857058a1e4617c830303de1e3e17f81bb03661e2600b8739800a000a162c0eb10ae1c743908a910e3e2a4c3918a8d06060bfc4d285b717fa15c42b98a5912de00ec0c9d01f037503ae42b871d0e422a4438f8a930e462a34075800b032625bc2b982c5134a057c2db854917f90b160ef80ea83ab3c9429e419381d6016c09e871d0e422a4438f8a930e462a34389819314b210bc2b881d5134a05240a689ff0c86087c6018a190b25087e390871f0cb5075610f85b7055e075430b81f59f821e420c9c71d03ea01340c9889883eb03ac005871d0e422a4438f8a930a6a0c1418181f50c8627fc0a4807b0006094600d80c683eb03ac005805b027a1c8438e8a910e3e2a4c0c9889903ea23dc03f84db056205244ff827f025e1e720fac53506060c14063808301d6016c09e88570e3a1c7c5498723151a1c4c29582f900d6269410f85b7055e2b5c0ea878f0f261ce4399876910b6043c3728511022e04744934193815203ac005903e81d704f442b87210e3a2a4438f8a930e462a3429a853106060bfc0c9856f0ae215cc52c896f058a22643c4813303ea05244ff82ab01d60e340dc856b1e2e2dec3058b7881d709fc013804f119a126c07582510f361d5a01dc5350a620c0c17f803b1fb51e2e01281b883eb1c743908a910e462a340c9857114b215cc4b782c51132215c38f8a930a560c1417c89a50b6e2c7c02e81f48f131c743908a910e462a340c9857114b215cc4b782c51132215c38f8a930a560c1417c864313fe05240a789a5010302040fa42c58a6a0c14181804d0191064e38e852b060a0be40c982c503eb044c47b419383ea2dcc38e88570e422a4438f8a930e4614d4298852b060a0c0c17f896f0b3a064c3208a7f08d60e0406480f3113223340148afb1ffe1b7458247878e3e1c741348ffd183d064e5b987230a921c842ca85590e3a2a444b782810b3a289c09e819283eb2dcc513871d0a9204f43908a910e4614ac18282f90c76044c47b82c512de16742ca85590502064e38e871f15260be42958305022623dc15884db025e14c417f878b1132064c01387c683271c8c38e8a8d0866088c38f8a930e260c0c17881930f0e1e24397873110aa1d3c3d2881f0dca02dc1748615010607d410889c88f171c8c38e8a8d04461c8454887130a6a0c1418180c9004e012c0c988cd0f16126c39988430d310b1638e82c513fe2dcc42b871f15261c8c5468535060a0c0c0a4814f0356269406480811131289e2a487230e42157c0cc8594858b2dcc2a488570e421c74548871f1526092c32182c50cb6302a393c72717710b16390871f04962dcc2a4865b16e61c8438e8a910e3e2a4c3218723151a16b450c82c50a7a18dc7be8c1a94330bfc178855f0ab62ef460d872784ea1c961348038858b1fec39387bb0efe1fe439287ad0e421c74548871f1526190c56c82ab16e615243918a8d0a6a0c1418185950b26061c0d5819906ae03245de889902d605b41128311058a2f4c19e836f17cd27c62478698937314f47b5839a90af215c478c54b1fed215e42b824b0e3e1c8c2eb81c90e3a1c845488a93151a14d429888f10c8226e47fb853f0a8615344f886930ae229641c28f3b17aa40d45d449f1974240e45e649b98e3e1c8c0f085d6933322643e3c0290f8d23c642b871f0e46175c38e872115222a3447881570ba1215e38f87230bae1c743908a9115262a344ff88570c860784478494f803a000a478c71f0e46175c0e48ba71fee150c2a68c0317a615c42b988c58622222e817814090af1c8438f854b0cb5208e390871d15221c7c54982ff05f218ec321826113fd20863b088570ead1f5e39988208f8f03cc46647c58c760982081c30305f2000c0aa800503dd020608181c90b6e01740408b1e8b3b167429f859a8cc72bc4576835915f10da634c83691086145e41187c687770c0c17f81b303720d260038f2a80731c8c390871f0e3a1c4c298852b147628dc51c8349143210bc24b857100720eec3318999043e16dc30b881f0e62) (ReplayFast.packedGroup 6 0x1c7422d803d10ab121406d483d907a208a068c7230e3e0344075483d8e421c7c17f82f900060c9400782570cb9208e29a852b0e660f8a26cc55109b11f6e09882830936039c56b86988ecf1fd43b347c58a6a14c43d1c355069e15741c747618e9a1d840018155043d1d863a68f708eaf15043a6c30305f2154c2a581ee8e671c8c38f854b0ba51cbe1b880548c230124390871d14a615cc4ad445b88b621b4031887e88b7017c03088e481672edc1348c0480931c8c38e852b060a0be4059804902262402068c5d70f8e2c7a057cff703dd02065c483b71619012638f871d0e462b2c15884db0e422b2438982ff05f201243978855010202bc2d588f70dca1f1450440af88b6012439780b30e461c7429a852b07c618447db80d1015e2ac418b8a6e8c231c7439180b305f20c0c04081ef135a14d422d830500ba22a47db80c888b7020405987230e3a0c0c17c80eb08b607bc4d687c700c62c7a22dc08100921cbc42a871f0e3a1c8c56584db0e422b2438982ff05f216ac47888f704c2282213dc555065d02060408109800e3e32056c0070005020638e8723021202cc38e87230a6a0c0c18280c911521c7c56584db025e01243978761151a017c04080d1156214c40568fd0821329bc38e87230a6a0c0c18280b3019222a429882ff01e62b8c01588d081a31c74391853506060c1405980c9115221543ed87610e3e2b2c15884db025e1c8456487130a56190424986e50b562a3422d805f06120f8c04040af8e3a1c8c29a8303060a02cc06488a90a620bfc56d802b01e62342056c71d0e4614d418183050166032445480490e5e1d8438f8acb0562136c09780ad062e03ac02f8108815b289c29a8531070e14c418282ff004603cc242899901bd012638e8723025e1c8456487570092234424d828301cd012638e87210e462b240248281015e2642024c71d0e4602b4504804915761c743918713107a1c84564848f0a620c1417f82f901e61844003874d04c218ec34c40af860a0bfc29880f300861842024c71d0e461e8c38f8acb056204bc3908ac90e26033406880cf126600e413d82c705d21c743918721159214c418282ff01e602bc39988a90092208c3a8c59d16e51cce391871d0442264413fc043000502be391871d0096013c4548221132102b63d1876b0eae1c7c38e872315960ac409780b30e422b243898535060a0c0c13f873311a21d44289848f15760334068893300720b1c174811b0106031445480af0e461c7417280ad0236033449940af8e3a1c8c3908ac90ea2125c537848f1576144c3ab873311a209fc3d1876b0e3e2b2c158812f01661c4c06680d1126600e416382e9023608840578991009e2b6a411c049009627fa3a8c71d0e421c8c564827f0e3e2b2c3218713107a1a643ab873311a214c418282ff01e618443a6c045008627fa399c27f025e126c07344d98e421c7c7ba443190821d62059c0b316f21c8c38e871f15961c84564830305fe0be4001800b000a095c504864316fa087c2a2900703762332216c5470b250fce391871d0ac61802059c0b3003614d41828303002a031a059c01501661c7439188a916f2234429a830305fe008c2168a6f005610c400d84d90e6206e4331817302ee3f841f947318e461c8438e830305fe15642c98549162e180226ccadf15e21c8c38e85350a46107457f83f5154d10b600d87230166008c2988535070e00ec2c580010a460c0c17f842d07e6105c7f083c702e601ec0ef81b087e702cc38e872311521c845648b7911a2126c098805b0e3e2b2c3898aa7084e279c3028089042e2d2c59d80b507e60fac3a88b3f0e660f1c3f880eb09b2146a213c7230e3a0c0c17881730bfe0842059c71d0e4622a40008b7911a204c402d89910052088400a88cd0e9a1cc43a780b90166109c0418aa71fc610b23a6c0290e3a1c843918ac90506126c098874c8e6b04c44228735104510b638e87230a6a0c0c18280c7115214c42918427086210b45538a6f01d6105c1e3838696f340440018b018a620c1417f800501e52b5e42287f50eb92b3e10c8616939315d44e44a9197be2fbc1f58c00951b0ac408548f78c864112331c8f70cc62f141af8bcc945b1c8c39081870ae6167460149ff8e461c744ff8571145927fe391871d13fe29ba3cdc5730f3529fe3ac88410fdd218e39987509037206c3b4c8630ed1296681687dc947712142264831909620c251cc5530cb52666390871d05fe0bc413a85671e7123de331836311ed1f1e391871f0e3a1f1c4cc8aca924f0c0c17c81ef0f8e249a51bd02f06251c9e60682ff05e21c9a516c577132122664cb8571113128665ea83b117f127fe2b98966939300b457c49a58e3e1c743908acd0e462b2c29a8531071e29d42b8802b15f1134e28d869909a61fba4ccc5b9135d25be4f685e51559249e38f871d0e462b2c29a830506060be406481ef115a26bc03085b9163d1f1e391871d0f8d23de1ad8bde919b1c8c390859d0e3a2b24468899114de15dc44cc02f15f11f1e2da85bb13590b1639187210a6a14c418182ff03620e1c2af859281d70b143e3854501d63dc242bc2a7038d208e3ae80e68f8f1c7438f8a9301d61c8454882ff05f2096480c89fe8f4b0084001479d82220c423c9c38106591cde18a8111a05e050a07ac7230e42157c0d085948103))) (q (q (ReplayFast.packedGroup 6 0x265c1f183871526034400f89270296000a04ac7550eba002c04a40d18e3a1c7c54989af00c203423aec755005e1c7c38e8721159a0c1429a853106060bfc17c8009001a003c064826101e622b450688d316fa2b8c322802b156a0c7c53a47559e5a00da3a9cfa502d91d36810838c8e6308040e3442d8e461c842ae836f085905ce4458312812b00bc0268b7c806f00dc04a40b9969e2d0c3498b50815b153c7c54037806e1c7c38e83050a6a0c0c05c88ad015a031a05cc173000e02e2331cbd50b17159c79d4173806e05cc22dc00b00050da62ac859482e72c2c57180ab1655040e3aa87ab0f9502e601b8002812b00bc38f871d05fe0be45be826116ba093c50640938082000a026c02f0e3e1c743908acd0a6214ac17f82f904c211ac5068645156900de00a802300921c7c38e8721159a00dc53a85710a6a148c0268b4317be024c5f7841707da2ab2026c71d0e3e14d41818305018e22b401b87230e42148c178859d009a107404a81730421025638f871d155a01244f685e50129024e38e871f0a6a0c0c18280c7115a01243908acd006e29d42b8800116862be43b086630156155419683c71639013639187210e62167201bc7230e3e1c7429a85310a46024c456804d07ca0d1420b8037002a0e342ac8fe103e2024c39187210a6a14c418182ff071a0e1c2a3859502e606c405c810304a23e6c57480ab1625094657880ab1631040e00081df078e01ea05ccb3b1f362cca026c71d0e3e024c45687230a6a14c418182f1155a013400a802300420e3404a82110ab217fa04ac71f0e3a2ab439189ed0c0a02245a54093860a14d41818f68809b1c7c38e804906060bc42ed85e513da0084108402f8e3e1c743908acd00921c4c31d802f0ade013480888d302620a0c24d8699107e21043a7881f0206016c0498035115a089421986150172176c015802914ea265c2c58037155a109c12840378a6a148c1a2841c806b1c8c39083050a6a0c0c0638037006a1672049c10300b61c7c38e8721159a18ec026901111a60a0c017856f0e26126c34c883f1082207c3a781310092020c10f88ad012602544f68aad043210942f28614843f089421980b482071c7c38e8721159a18ec026901111a60a0c017856f0e26126c34c883f10821d3c0988049060a14c429582ff05f2044c4818103115a0894219821f06d2020c00f801d016a02dc02e805f005600a44d78a9314ea265c7f98fed0cb90da6024871d0e3e013408188ad044a1c4c3908acd0c7640444698283005e15bc24d8699107e210440f84330c2a176c29a852306060bc40118021083a08444b742518bca27b2074c13101d1087e00a804c82070c1429a83030192004c062404d80060134013802f0ade1d3431d871f0e3a1c8456680490e461c4c182852b05f2001410f8113120604bc1288a750b3a10bc24b8043007e234c4568283044a1a6441f88410e9e207c05c904700ba16ac08189ae84a31c7c38e82f90a560c140028113120604bc0038027005e15bc31d8721159a01243898303008a010446988ad0506126c11284330d3220fc420874f103e02e4823805d0b5607bc4d7404d8e9a14d429882ff05f2013426c821f070e116c001800b04ad053e390871d0ab61a22026c71f0e420bfc017874d0e460c0c2ce85930abe196c0a781b0805f1c7c38e8721159a012418285310a560bfc17c802f0226013412880f311a60da453a857115f200ac456806700050da6182804d05f214ac017811304ff401c0014251809a0be42958305005e1ce4089404d802a1c7438f901111a61c845668049060a14d4298830304a229d401d838d132e007c3cd80c7115900be38f871d0e422b3402483050a6a0c0c017901111a609fc128804d14ea032401d88ad0f36265a13fc015005d013638e871f005e40444698001060a14d42988303009a094453a838d10fe007c063807884a31c7438f901111a601341848721159a0a0c31d80490e260c1429a830306d200ac12888ac809b1c7c38e83050a6a14c4181838f134a29d44568663003e031a017c71d0e3e208c5068721159a012418285350a620c0c17f84d9009a03cc1c788d314ea15c457c802f132e06ec0a7c14f0005013626c871d0e3e240c0978721159a012429a8531004e09fc141849b0ea615c42b98a75132e0e14026845b115a016c112843320991d4e38f871d0e422b3413f849b0506009c3ae890284ff009c26c871f0e3a240c097863b0e422b3402487130a6a14c4469827f070a012c027845b115a265c02d8225086615cc14080b90ea612143fa8abd108a27c213fc71d0e3e208c506863b0e422b34024871314ea10bc2b8849704fe265c11182810d3220fc420881f0c2e16ac08187c71f6e2a4a13fc71d0e3e09fc469487f8e9a1c8438f90248ebb04bc31d87130d3221143fa875d01d10da62178571092e0da2411c74d0e421c7c125865a8e9b154c2a2874d113221fc001474d8aa21c7c38e83050a560be43a68823022626bc54980d100c6240a44cc71f0e3a1c84566804906060bfc8038b01000a29d446981bb113121fe011871f0e3a15142a885350a620e1453a80150cc521b62a2883d8ab615023b0c0490e3e1c7429a853106060bfc0dd838d132e272453a445b8ec22d6438e85350a560c1418182f9022620f407580d108b60314064811d0006) (ReplayFast.packedGroup 6 0x148c29a80b90106158420e855b03e630044a3816712ea2334044808b074e0eac4aa80f910dd25d6391872112e920e63908838930f2ec41fa8bba92c306340c58aff02122e92466ca75119a2f924a0c9bd137e25042b88936907320e44c3857112c1260618182ff036604240dc495f8e4226044af4a7587e20fd45ed4a458dba2f9a4c1c3b11edd26063908981156e260a466c3ed17e902e638f871d148a1b541528b2d0e3a1c7c52286d3017215ac2b283050a6a0c0c100801d0386000c26488cd14ea028c00381df01912a1e02180de948b02e42b585650a6a148c17c82f1150e080400e81c700060a9c08e89ad013e291420a498581b6261404f4a87817215a42b2855f0a7e1c8c390871f16aa2d2c5a18b510c72169437c80490c162d1c2e980ad03922cbc518824b049e196c5a74a6980d207ba4afc98114d215cc4af4a31828a1f1629e90150ee102e638f871d1ffa02e42b385630a56148c17f82f104ea277c00f8003090a1134228831f069e10144b784ce863f14fc298852b06860c7c3e28007208526ee08e89bb0141262e390871d00922b142b9898a93bf277c5aa46c38d861af438f80390d861ae45184a498e461c7c0248ac10d72292205cc71f0e3a3ff405c4a8594ce1ef253fc64112f529d629f87230e3e0c1429a852b0a460c0c17c8415014601a406481ef00120f6c2e84a6f8e461c7440f4a6b9f6605ba533c8331029294e2d286350df21ca2526cf190f5d291e2da80ea942f405c18a4a158b4a14f24f0c1870b391b06360853c900715dc55147298d96045e394884c817302e4401811693bb1694793498596020c1429a8303142920e6391872114d62afc2bb898490071c8438e880313ba20e24dec7230e4226f20a3c18b028d27762b085350a461a1c521811d082a285a401c5610e421c7417c82f1054e071c0f884870d16098c5c88b95170a16940b787850f3e200c31c853c8edf062c0a041178172045c3b7496f803627723b7c56d05e20bfc13a876f060a14c417f801b023a000c06c896f008603ca4b7c7230e420c1429882ff1e661672392c2f105fe09d45f28beb17d21c945d8476f972213d43b78b928fcf169437c8833102a17c23b7c269170913d617882ff04ea00e45c986f91729045e17880b905f208240e382a705e20bfc13a89e0817314d4291830305f20bc459d80b90ac2084420e81c7054e071c2b08b4b0cca2b4439187210e3a25bc3438a4308a22cfc07c83eb111619b427a81170ede1eac3f38471091e284655589d1139b178c551466d8e461c7433689cc92df1c8438e8839890e1a2a05ccb550c722ccc17f82f104ea2d444ef8269165a1564391871d0a6a148c05c8417167e18142d481f112dd02e65a18b3b0a6a14c452184cb08da0ea422780b902da061c80d894681731e143cf88390f061fa43e08b4316a20cf433b8359142202e250fca1f0cd62a624c0c723130128f64ca899c92a32654391872112221ae44a88a4d0aee28f2488c7230e421c7c48849ff9f620cfa4c0c981156e299a4cac7210e3a01244ff89950aea29ca49ec7230e4224f24dfc5730aea26fa4dec9e3127e15dc4de4a4589964002521c4cb08a1278608e801b13c202524efc2f105fe09d45a58b3316a21c9637c872493bb047407047b58fd20d643da8310927b277c49e857313b928ce2af8b8a8fff1ffc29e4a17860a14d4181801b01b6000c0508b01142b00f406449478e461c844a38a33142a15cc50b4a1384d22ea40038b029423136459b49478e461c844a4894b0ae2251a506c5630ab2282629a853113e30e141c689ed80123e324f3cf8902d9278600189bb860a14c417f80d9007a03ca4bac97312ea15c44ae49958e421c744ff8994936f300454886f90be10e2e390871d071526d6391872113a2273c2b889ba935f07c44d6466d953a178c54b438b871619b43358669136919b638e8721071600e433689e0935b006c08e80a6934b212c409499d85fe0bc413a80b3007126667d3816e930715c44c14991983613645ea496f9f1205ba4adc8030a7924ce3fd853c924f1144489c46d067d2446563898f0aee29b2481cbb904d23032361c71f0072284435b8a128d7b1b0c35e802e9203234c55086b9153d23de60483eb17c123960028f8c91a71c7c38e8a43148e1adc52248d18bc222140438912919b14d429185650ad61052040c391010122b61ac831091532c841db8c08810302045c64899964e0edc60845eb8bd61794024488b8e461c7449689290bc6244243fca87150a16dc4ce483f8a7a208e792833a903f26ec53085e314b501667f3888e80af016400080568f970afc08947c78e36088c2ba86168f3708c406247938a021c421c5c9b71ec6277a1c4c3890a5e0e2a3b0c43d09be14e230ac71b0c29044e09b81128ebb038406e8015051e03ca371c2b10dc51d662a1850f05be20f438847558012151c3c9474f8a9a0cb2156c54d0661034628e852107bd02de24f8505086e14e204ac01b013d013609782ad00ba042a01bc51b14fe039a017c037012a004c3ae802f16fa000c003804c812b1c7c38e8721159a0c1429a8303012a032445681332096234c141849b016e21043ac80e6816f1c7438f853506060c1404a80c9115a1d744d2856f009210cc1128133006e020c38985310a561d3c40f80b7208e00ac01485ab14ea)) (q (ReplayFast.packedGroup 6 0xa9c56488cd0006224c0bc89b5111619c201ac0b9010614d4291889b083a00d4466880316b100d605c808305e20c0c44d8211038e070c2918535083a022429f85310a560bfc447855b16b2200c1528725069600d407c8451089e034c001814b1ee20c7a1a5c55b0172020c1788303042202240c3871f0e3a21cc1c58bbf17f2307c4ea89d302d6169435b8785073e1e7c3ea403581720bc417f855b04ea020c18182110112061c39187210e3a0c1429a834b02f60cfc3e087e90f0600d40d580c70cd500d617882ff0ab609d405c8083060608441a58089030e1c8c390871d036200d4335c68b0ce219ac510816d177500d604480b9010600d401f800291371564447c9810111222e4458085111e15c444d488b925215c448d4873977e07cc60a468b925a021445046719256021444e431f83620024235417b8e421c740bd8f5f007105ee3348671144505e618285350606031c00280c4811302e4041871f0e3a14d4291831f0abe15942b58569083a02246028a8d02f607c40bc8b8b10061a2c6038819854a1b52345cc0117de169c5ef86f9103226da0bdc31f0abe15ac29185350172020c2b2841d011215a46028a8d1126300438e81c3038e29bc51982a5180e1be4024897913aa0084001817d156a228404289c91116032c02b4089863e15ac29185350172020c2b2841d0ad202245f48c1507ea224c3434089863e02240bd81790ad6148c29a80b90106159420e8721060a0be41788873132a1a1c4a388cd0cd60e9c5648803054e3fc40e2800312aa2adc34588d117ca1be45f548d187ea3c52439c893063d20e65f2860b17c1022618f88930111206601c88191f6220e2044c3050172020c18f856b0a4614d42b2841d0d0e23344018ff1074e1c8c0e1894112aa0224045887310e215d443748938ad6157c29a8531070a0e342fdc0171f2d0c7e05c808306060bc418f82110bf615642b188d117622edc449868707da2ecc4018b8491a302e404182f106060c7c10885630ac215642fd88d1180a2fa4504868707da2fe44018b9291a302e404182f106060c7c10885630ac215642fd81f10e420bfc13a88d117be2674059834707da2fbc4018b8a868f0d1c4cc48d18172020c1788303063e08442b082ff04ea2af4449c0b901060bc4181831f141a084241cc7210e3a3d8419f46c18d2619da345c921010e224a343c72312ea1a1c2bb857314b51a1e3918721154615d452e431f8172020c39187210e3a0c140e1831f0d0e158c2ae8567177e301460a81f312820d0c55883f117f20e9c40189551fe223445564687863e02e404185350a461a1c3458bbf0ac2156c20e898715622eda345c687063e02e404187230e421c7c38e85350a463ffc5ac86c1083a200c46689d51562274c4e7868b0ab616741c58be9183e2fe41ab85dd0d6e3eaa345c0b9119a3ffc390871d0ada2f7c6008c0717de177435b839f0f9e212c3dd877f067e3e0c23682630d151b062ac8561152e3012343c31f017214d42988687177e15842ad89f114e91a1e18f81c7038602e404185350a4607cc1c58b590d8215b420e8c0110721a1c5048a43119a257a41cc56d16b228244de46c196b202e40f9838b1ffe020c391871d0a6a148c17f82f10ac218146028be9183e09d41f284170c722b04265846d067e28243dd8a3d128e212c0b387fb0d8220e21c5c5591ec90d360c6816c863f0c7c1a6838b0cca0bfc1788274871712141c5434d863e199405c80830a6a148c17f82f1069a244c2ac841d130e09d41a5434d863e199405c80830a6a148c17f82f104ea2d641c5846d069a156420e834b119a200e26583aa869b1c8c38e856d141218144a083e517be02cc4cc434b93661c8438e89d50cd6274218fc1c701721c8c390831f0ab215742ce835706962ec45dd8987067618dc3dd884b0f9e1fec1a682a5142a2f021a6c71f0e3a0be417882a70da62b242598bb30b4e0e7a1a5c559017207cc5bd43478cd2288a18fc665038e02e4041830505fe0bc4489856304ea0c7c5dd8bb70bd60d345538803054a0d2c1a38ff101c10d361a18aa106990c7e33282f105fe09d42b180b903e61214600844d04d2251c1a5831f0005244e33281c70172020c391871d0a6a148c17c82f10ada18141f28417157e2ec456482a71576244c5214abb8a6a02e404185230e461c74332856d0c0a105c0e382f905e22b2415384cb07522edc17f82750386072429587b910921dc45608a09128e2b2c0698003156e01cc11e8abb07c52b2e29582f901fa01d40894ac98e3e1c74562c4c90da52b0617c82f108a2290c26482a6957f199417882ff04ea28245b98abd84d2251a41ac81710692aee0568145172d213e40b884e956f14fc7c78fb4956b0c1429a830300d20312558c7230e4224e44e88573139d2ab602489eb0ae62512553c7210e3a17ac0f98bb7177e2f0437c8049155615cc4bc4aa185fe0bc45db8bbf132a19c413a8946953f06cc0dc8a99800e258600c8002900729bc3918721100626524afc96112e90d3605c80830ad60bc418185630422159c2ae82ff06860d344af8bb7180230140f9827507152a5e50489409527005c001480392ea200c4da4a8d97be0fd46004a1f943e2a724a0c721128129d604182f1060608442918535083a1c8c3908bbb176e261c537899512ea200e2f18802937b) (ReplayFast.packedGroup 6 0x2b45ce868b119a0e9c1d583c509660e144ca853d030e1ff43fc8833109221343b886cb02821d3614c81c903891a2e5ef87210e3a14d42988aab0d161a4c3bf8384807300e405c874d17611eee3fc853c8eff13645f340b9806a1c8438e8f2f01711d5e100801d014d1d3601a85410a6214ac18182ff05f20bc4100801d0e62070c0c082a7029a06ec001803f0012001404f875708d603e422740cb875603e405340b98e3e1c7405c8ac50172032c01c8bc112062e52336c201038e0be4178877f054d02e60658039016600d438f871d0a6a148c20a874d0fa61f4449388d30a821b4c25984cd0cda02e423684b31712169c7a4466d980a2fe42d3839f0f9e1cac42586330f763e044c840b9889a02e45c581590e461c84343868b02e219b44da86691399234e60f8bfb0b4e18dc45fc72b073e12cc449c90108a11f4601a87d10a81204e2d38f5c8fb700241c647d38072032c3a685350166148c20a80350e421c7c38e82ff05f2300460c8c1517ea18dc2a086d309661f445a588cd1f263024056854b174a304c12c869311251f4601a830305fe080400e80a3038606040a68003007e06ea3a6c0b30e3e1c745dd8bbf17662f042d383eb0c6e06fe369817b89663d720acc17b0e421c7450f40cb816600d429a852306060be417886b111a6032c0ac81be8d171c8438e8049155615c453041bf807214d4298830305fe2edc5df86f90092182c5dc80ad036626541c281798a9a3e3a065c8d3007202cc29a8523082a244c3e981bf124e24ac29187d30a6a02cc20a88d30072244c0df8927111612cc2d287210e3a1c4c48d80210e9a000c5f78c05168605e437c817b073e2aac45087cf0fa2212c41988130ffa26dc7dc81f10d161f6c06588be8fa700e446985350166148c20a89130d620be417882a70bce249c3e9892b88da214631c89dc8fa702cc46980390a6a148c20a89130d620be417882a70bce249c14c86390b4a1d345f78c050df21144259839f0d9621443e9474d8c7216943a686f911a22fe23a6c7210e3a14d42988049155615cc2b889790e9a2982494c1e70389249e46683eb167d246e38f871d1536290435c8a9c92271c8438e85350a622edc5df8bb30df20fac0248aab0d2615c45de8a6109b20e12469c6b1007202cc01a85350a460c0c17c82f11776234c0acc903054e071c0e28201083a0e9c0108541000605642e6807303dd240e05980350a6a148c18182ff10061074100801d01121dfc0e18181000603540a587fa91a702cc5c880b317ea223c29a8523082a305431a85e716962334469890188da3c9a469cc150c6a2346395839f113b12cc2284893849e280241cd05306791fee0dd803f013d06fe01a83050a6a0c0c100801d014606fc0c0800300d200fc064477f8402007408e8985000517a67a3839e8bcf08044d64089840200740c240398e3e1c7404480391ffa2faa01cc6710112059405982ff05e209d47ff8c1f18321e1c31b8039068e20e4236877f10961fec29e85e70bd2266241cc45109962d621a3c03918321c8c39085350a4610545fd8a21201e0d1a3d6c2a5038d022601a8893006a3df441c8b59099602223bfc7bb0efe0cfc2f5816e8777415419d408990721f040b280b30a6a148c1d583a9089e11441f2841d075a0224229832308da0eec19f87b910921eb418a8bcd17aa2f4437c89949137414c1884839806a20e4449cf7d17be02cc5f286b10f82059429a853106060bfc5f488230df202b42a681b3070a265241cc67116b202cc44786390a7a1fec42587bb02ca0bc417f82750a6a148c20a86b1060620e419f833b08da05ec1ab896f182a301410889df03e626d241cc5350166148c20a8165119a2a444ef89af1071223e2d285a917e9222e46986bd0e3e1c7448048398a7a3e1c3fd818b031a212c3bf816f0036284c001482397ca2fa45ef8beb10721be402447c1806a15023c2c11d02011d2e055808e8e930c6c1c340b3816619c601a8f7c81672d6429a871d006a1c8c2ff85230c02082420b8f170166132c1d48541063f15240bbc543063d02ce01a871d0e4618041048f1701662ec45df8b590a6a17fc291841707ca1c7c26583a9075a249c0bb86d3178105de01a87b910921eb42a08bb702ee113c5d7845306b20c32059cb590a6a1c7401a87230bfe148c3008209082e07c41f28f1701662dac01a8f9b0a92150c265831f075102ce5b585350e3a00d439185ff0a461804104841716b202cc2368a42816700d438e87230c0207c42ff83e51e2e266419f867101661e1c31c80350e3a1c8c30081f11e2e1eec3e0884b0fd21fec3c1853d02d616840c58903015a2ea2338c0350e3a1c8c30081f10bfe0f9413489988cd71e7c3a5438b8fd21d221a5c0350e461c8429a853106060bfc0d883870b350c7e18182ff015e3edc0d841778c6a2edc39187210e3e0c0c17f85510aaa15345de81b317721a4c36e85a1158e264c29e8575104502e629a8531063a0e12057c0350e461c8429a85310b3616542a185471f6e0e1a044c5350a620c641c2403586060bfc04480350aba15ac54f40358a4614d405c8083006a159420e808902ea05dc2af853f0a560c0c17f82f90386071c18f88030006052c0dd8009000a0f6c057431f8a4614d405c8083006a159420e808902ea05dc3918721060a0be41788ff11466)))) (q (q (q (ReplayFast.packedGroup 6 0x1194198489d88da22724d9c80d0f7526be25d84c30a71267624f844c93330034196499188c2113a4c3c4650899067e2af819e930b14f41f689fe833f067c136818293030fac4dc4979887e18a24bac4390c51257e7d8833c928f182c2be492d81fa04dc0868538925715142a0492780420602032c31100ca1d0c3db491b88761052489c1890281240e0ea833691a7002458848cd886a0cb2450c55d11410cde1f5833e84d70fac19b426789660e7a128c26b04ce0942450c36f06a5224e0ea833c911f114c198488b876226e204dd017013521ce2a3854090af3cfc1cd485184ea0a2406d484d86b20cf2425c4b30739212605d805490830d7c19e483386c63162415c6930c99209e09c813501b5208e08e8094902f0f944dc47e98aaa1fa240ac3b713710f561ea8330901f0edc0558064900f092c32f480586b60cf2400c18f02811ff60c381408ff308340c047f785821aaa3facf5907351fc63d887a90b851fbe49988310ced1fb62aa83308fd7155400783308fd3003c0b147e587360d5c1d6832c8fc70edc1cd47dd87da0cfa3e9c7d70a3513be09784ee8eb31c743ac472f80121cba371c7170dc51c6638d8ace8d331c6434c46978e321a5a082c12f0209041e0978106821704bc08546ff8e2a1bfa34ac7190d2902d609980b48c2f1c6c30b40e78262039a072c13101c91b8638b86e08dcb1c5c37246df8e2e1b7a309c71b0c251f263fa87e48f3f1fd43e447998f3e1e623a1c79f0e851d063cf87408e7f1fa439f47cb90821f8a3e3c8410fb91eae40b882a8f5320cc40747a79096201a39ec84b0e791e8642488268f372124402453d900214f228dc7f10a351e4e3f7851a8eff1fb428d47258fd6146a174c7a705d11c4639180350e3a17fa387c6f90b4a17c208cc12d0231046e096811a8e1b10bc3e3406f80de1f2a37ac71d0f251bce3908fd88de304ec3cd427b801e09ea10fc133043d1bbe38d90468d97008c7fd46af894a3fb2356c00b1f79032609d80c8818704ec06140c78276031a087c137021d031609d80c48c571c8c31546298e4618a2313c7230c4d1896391862481e704e407946ab8e3e1bd2345c7210d5d19b638e87108b371c8435644f58e421aaa094c1350251136638e870e884f1c74386441f8e3e1bca20cc71f0de10fce38f86ee863f0fcc01c4305857e3f7a162c5651e2d0946174851b0fee1ea20bbc7a105d1056617487ab0f51053e08e80a081eb158c208801f06a902e605d807a8167062c0b640af8a7a3c6c40a403f883e148420c4039807200fc243814e81370ec41884047808e3caa01fcfff007d01ce2d3859f17e100fe01c80b30e461c7c38e83050a6a148c181809b007e10740398b3b17ca2fac5f486f9005e02e407a8177018e13645f386dd17c217447c783d7119a094445040738a4614d4059803f083a026c01c82f905e2056440183a7054e071c0398171015d01ce01c809b02b2148c29a80b3007e10741d38303144e1a2c17c82f110060a9c0e281ef078e01cc0e38035058a109c00142c5807200d439187210a6a14c42cd8183002e0e1a0bbca27006a1c8c390859501ea0b120acc0390136289c2918535016600fc20e8159063e249c0bb846d0f82150c2a3854510a20be417f82590a5614d41ec830305e22fec5d58bd7183a304412783b113ed0d2e2d3839a82ef00e4298852b02ee151c2a2834788d6113218fc5230a6a02cc20e80390e3e14ac60c8bf5169623340bb85430a8e15141ec8c0917a2304c1d886dd14f505de01080030072289c01a87230e420c0c17c85930b2a03d4162834702e200347fb86ca82b300d404d80210072060c0d08a27007e02cc29a852b06060bfc17c82f102b211b40bb89270f82150c2a385450b1e0f6412c885117f62eac5eb8c1d160a3044127835b076227ca0bbc03f016630645a58639111e23347934159860a14c417f80f301bd00fe04d8039003a000c01a8089040219b406a803e813702cc04d87248173150c2a28a4517c1026e05985350a460c0c17c82f10172026c20e82111006215a04dc0b9007200d417c82f10136200c1d382a7038a006c05785410006052c0bb409b85e20bfc13a80b9007200d418182f902b2132c15381c7038a026c04e800301b22c042a085490a8607ba0acc0b9007200d43918721063d02e605984f513be233405c888f0c72240405985350a46105417882ff09ea09d44ef88cd017200e418182110efe14ac26781c701f200d40ac8bbf10e603847cd80150a92151c1a5477f8c72223c44940b985e20bfc13a80b889eb14d40598523082a14ac17f82f104ea13d43bf84ce89eb0bc417f82750a6a02cc29184150efe13d23e8c27512dd1b0e37c8bfa89eb14d40598523082a1b0c17882f9054e1f4c27a826917821f445d947d3983e2fe43e8c3eb11151b0e17882ff04ea14d40598523082a0be45dd8c191e6e1b0c153877f803626ec00147719e461dca3a4c71f0e3a1b4a365c1ef038500fe01a87230e420c1429a83030386025403480c9007e01042cd468b806a1c8c39085350a62150c1e2859301ea0e1a18fc3a9003602bc0018347063e164a1a3c5350a6240843a440b99782307c134834680731c7c38e80b900721b4c2668b86807300d4390871d1e5e02e401c8b3b0a4614d4059841d17ca2fac2d28bdf0a622fa441186350df2) (ReplayFast.packedGroup 6 0x16a47ff8c0691e315342a042598ce20962408d0170619202e0e4804703e202b41628bad17821e1e0c581411f5a05aa18dc72d1015096618d8fff04b2204460e425986363ffc0568bad183e1a4c31d856f0e420c0c17f82f905e2096412788f117821e1c0d982750316252a478c7210e46281c38e8a0b02f2011c29a8523058a080460c841b0bc228023e8c54b0a8119ce15289288c231f44308431b8ce615bc0bc80470a6a14ac01c895312521af418d83db11e212141a3431b8a9a0c6c7fb46bd9fc6000c388893c8c23184435e898a92a700e40bc80470e461c7c29a85310a5606f42eb85d306320e3c1ed894580321ce23e8c7230e421c7c3e886bd0d6e293c528857312b11f4638f8a490fa215cc4c486b912a51f46390871f15861ae452546b58b5226e2339c7d10ce618c40bc80470e461c8438f871d128a2f1c5fc869314e229cc35c86b5147e14f40de902b0ede175a4a2c7d10ce618c42b787210e3a16a44a28bd5015a1a4c53989330df21e9c5e8857f058a3d4c5d749458b5219cc318863b008e1c8c390871f0e3a0bfc17c80ad128a1a4c5388a730a7a1ae48158a3f037a175c12c83ad13ea191c18649458e461c7c29e902b06220eb41d985d703ce2c923e8c54d0f8119ce4088b7c82f305e401c45f186b220fa0bcc179128a26dc5e88ac917ae16943e88631008e24f40f887c10a8617c437c86628be32f344998831134a25145e880350be20f941aa846d0cc61a4c33949b7808e251449e87d102f226dc5584af989963c724dbc035136e18ec1a083478a6214ac1a34ab195921f440238945127a00d41a883a710060d5c1d6831120562e545c88631154f169429e49dfa0660c424a2c0350e461c7420185fe8fa31f444088047128a00e42018639182616941f281f11e42299c387894093ab3ec419d4945808e1c444a2893d007125163e888110e22304c2d2817917a600d41d383ad00720d441ab8311205614f431a89418b16306a49ec30305e2007c01282108fa31f44408c54b0f811f465648c1c8edf0eb418846c1808e1c8c38f871d0bae17360de86d4863f18bc360409383e605aa023c047006a15040e185cd0752071c17c82f10992132c1534047863e2dec01c80350a82150c056831f01260bfc1818035004a06040dd8035004a060429a85230ede106c01a8485008e0d4a3b7c035203e0d422eec1e70385024e2ee80ad007200d42a0854306060bfc0d9854d063e14d4291809308362d643d6858b154e277a049c0350e421c7417f82f101261a243e88b588cdf2e4c60e40938126007c5b54093803e14d4298838f0682024c05145dd807200d42a0854b0a9a150c056831f0a6a0c0c2ee801f038607242e681e70cde0f94051835101260322337c30305fe06cc390871f0cde2fbc5e68c03163a169c1d989b9138e18f44e2466f806a1c8438e894115620d5c1a08689127a24fc3378bf917662fdc349818b1e9d19be3378f73128a1dbc5d7466f8b4e20443dd85f10cde18cc60d49459ee63cf40a0831103160ecc589493f86060bfc17c82f117322e7c5d38b0f1752169c1d9862f1371177618182ff036600d429a852308362be400c835106ae17745cf8b2f17420fc455845dd927e278c391871f0e3a251455889d513a6273c5e68c030bba190431e89e4928b25140c58bb307e22cca4a2cbef07e22d0a49fc7230e3a251449f85e112712be618182ff036614d4298838f12822fbc5db8af916862e840c483f112712e4e3178b86971318dc5c3c58b183d2e1608e809e96f301040644a1181f6019c04f49e5a02e0c4a4f1c9e30e461c8438e8a1093b717844f249d78cea20d43ff47878f0e2f024e5c7230e3a276c4eb85e113952dae01a89b696bb301c37c8c0496ab177429e4b51804a06c25a5d03102812d1e49987a70afd2cfe1f585a716773ea41cd4b378e821f0a4f5c1971631278e2f587230e421c744f185e113d51afe7c886b31e411aee35d86bf005d2cb601a8b2c966b1b4c60c4b2d8316063c0c38bbb16322bfa595c35911892c861e683a69633005c0c04b17928217ac343489b86b2226a582d0530675226e44d833a95e3153c2a04ae995e22be40c58ae895e306240c78bb68f1f0c0c3c74ae38516166a56dc4a90946113256bc4dd099d2b46007832c959f08b43144acd804a061216dc2db0251013e027829301e52b2e30589b30b812b1659a8b370a712b06349857a957f029c0508abd8456032233bc6910ced2aee0038162956f0fac1cd47d58e861f5255ac4a301e52ab637090131fd12aae134816c954711b4550c45308992a7e2ac8540953b11b4229844a953711b454bc4cd08a12a36286812894eb0bd417d825a93e30ec44f84a6f899a3c72530c2bb044e0c1a52ec56306a12916349864a948310fc3164a3d876e0ec46704a33846618a2513cf210a7a3e447d887e4943f157c50f4a2387da0e6a510c35b18b9287e0cc8180942b3cf47944a1389663c72469c4b308a211b419b43818702234a1bac4850d960d4c21b8374941b114c227437586a611441ba89ae8db31b5c36a82d90de91aae36c86d305721aaa504c28b09e91f961f687e50675274625983b113a127fe240845093ef0ec44f9cf210a7a3e4481589f1873a12cc4e8c44f08a60c524e6c54706de0cb24dec4cd089d26ee1f286ca936f12141a949b58aa2)) (q (ReplayFast.packedGroup 6 0x15245f7860b0fe60ee458d87230e421c7c38e85bb0dba2fec36986fd068e15245f7855317ee00d439187210e3a1a4c321864117f21a242248a0302ae269a3f9c7230e4215cc54489690c7a19042bb88108cbb14d41a3852b1fa615242a985550af61c8c390871f0e3a19746018bcd076203ac3f989a50b16301437c8c070da622a45458a890b9a19a42248a8091531c7438f86d30966011c1a380730bc2212e39583968fe714d41a3852b1fa603ac2a485531806011c03987230e421c7c2918415152229ec1cd8a7914ee3d5c31e8b548cbb154c2aa83470e461c8438f860b0cba0ec45e980390fe62b1c349858b14311fce17f830305e20ec42aa82f9076e2c542a98bd3068e1c8c39085bb0b16286434986fd83be26a232ec60b009214d41a3852b1fa615242a98555008e01cc01a87230e421c7438985310ae62a244b482810aee29541c2865d15b20c3453e849309aa1bf460d86950d1221147898a7709ee0f9c3f946fd85021be437e866715960abc10d8aac861b2f4c229830d0b1640ac60d86670a791976391872115121a4c31e86410f76162c79e830d17a9173639187211512190453e45738e461c8438f8a8b12da15cc547457b8af619c460a457b94b6254c600804718120d1c5fa85a30e461c8438f871d0cba15542a88ba518261a4c3dd879b0b9a212c2dd86dd0b6a30644d4857b0daa06f4596484b8cba011c1a38bf50b9a22a40068a5b180215545d2855118261a4c390871f1326062c0c78bbb15262bfa2e6ca5b18020d1c5fa80471812168c4a9865d1e423e442a88c130d261c8438f85cd0632212c60c86dd141629c2425c04718120d1c5fa85a30e3e1c7442586d28b9b296c600865d0aa2304c3498555174a011c60487230e421c7c38e8a8f12d62a2436e85cd1659197652d8c0112a6011c604834717ea168c39187210e3e14d42958bd107b20ec432e855318261a4c547896b15121eec2db85751e7a268418681570c8e27ea32ec34717ea011c6048bd1076214d429583d914b6254c60085a30e461c8438f8ba50aae1eec7b98f3d1e520c442298a0b0cba092c51881430b6e15dc5444953807218dc4a94a5b8a8a304c319854717a21c8c390859d06ae0d1c5fa804718120ec4188902b0b4614f22e6c5b7183217344d04a5186060bfc00c8b50936726cc2e14a4f8aea0502524c643206d28fe0e283a9053212cc36449db805e1c8c38f89db13a5281e2cf87bb1596203460285c30a8a1b7460d4a01980e151460e49e39f123e0a4dbc4cb07510d1e01a83470d9600e24cac3c7074d0d1e1a3848500710d1e226895700060ca4228803512ae000c26585350a62148c17883470a8a00e4202835302520e3c02280da92af008c01c4955808e18bc21649538b1630524a8c3ed1675252e30583eb14b525161f28b89137124fe012835291e3077c005815e901700d429a8523004a0d4c1a8846d08360c7c13180888f17168c2cf8bf48e9314d429182c50402106a399c00714011c4601a830305fe1c42397cbfb07622f5a388c35100321e2a360c01f06a1122603088a6885b162c6064259806a281c4f14179858a06ca056c7a10f75011e023817916dd011e01a88f1008e02b418182ff0e5e00e412c81790a6a14ac17c82f107b610b45cc8363128a2b92216c047075a1c42023c2590e5e02b4216830305fe122416281b314160d5c4ca80470e461c8438f85d70d8206f440589510d7215d42b889568e231ccc49f80390e220f944dc85a90e92254c4a58fff17ad254e3998fff18391d2624482c50e5e00e438883e5008e07c43be87cd073212cc3a48a4b1781252e12c872f015a10b418182ff09120b140d98a0b05f20bc47b98f3d062a191c0a1818b16bd24fe12c872f015a10b418182ff09120b140d98a0b06ae265401c881916b11cbe01c871107ca10b4397893f0e66252c51f8c028e5f00e43888489082210b41628bb7015a0c0c17f81b317420f9402381f10e461c7c2a68ff70ba60eb44aa89b70f9e3c640b58ae900321cba49fc42d12a62f32244c03511e212242d385a91ffe3062244c039015a1ccc29a871102f2148c20d804704022924244893f16b1122612c830305fe0be41788b9906c6122249fc0390e6609641ab80ad085a0c0c17f85350e2205e4291841b008e08040d98a49132a282c40c81f1149e256c5d7872d1495206638f871d0d6620643374489885a0c0c17f81b3006a09641ab8047127a0d4c388853502f2148c20d809907ca2e945728055000a122449f4a4f808e00e429a871102f2148c20d8201085a292412c80ad06060bfc0d98a0b06ae26541f287230e3e3c847c8839b073e0eb41d986b70bae1b040f38b269497062c0b54a498e6600e438883e5085a2f344a58c0312a628fe4d289b894170d5c390871f122215d42b889928e2309641ab8047006a1c44503c93d06a128060cb815e92b3003c001442d84b20d5c01a87230e42150c2c9425992b20964216803884b309645b949b782f22fbc1cd83990b5212cc3a48c06934b18bc2c58c0493172fe45fb89898c5e14f24acc1790e461c7c29a852b12b2150c4c485d292b31ccc12c895918051cce0bc87230e3e14d4295854b0e6626262e881e707b5256612c8bcd12a60c4479e894b0ce2301431787ba92a705e45f787230e3e0eb41d985d703ce2c724a5c17917de) (ReplayFast.packedGroup 6 0x6fc2a883d91516286437c8fff0e5d06fe00f8347008e1c8c38f830305f20abc545830d037e016c1db81ef173e07444d5430d8e3e1c843918ac7005e0d1c0238557143216743348341157106fe00f871f0e46263c3908ac7005e151c0df837106822ae418686691752063c58141bf8a8e007c0df42af868e011c29a852b07be0f6418c805b0a8e06fe488830c809309fc01c825902ae15ec1a38047006a1c8c39085350a560c741ec83e7055e155c2ce837907de01242c581bf151225a453b8341068a2a043348ba9160606242168bbe837f011c1a38073076228645e986f90c5e06fc39743ef86ae162c2db85b50a6a0d1c295804707b203ac039849307de30745eb866f0d0e2eb21f7c71f0e3a1b4c25983971f223c8431984d2855f0f9c29a83470a56011c18e83d904b215ec2a282af0c1616d4075867116ba301431b88a8855f151415786710e3a1c7c36984b307ce14d41a3852b008e0c741ec827f04b215ec03983ef143218dc0dfc71d0e3e06fa1f7c0490e461c845448969072e1f347c88f3d1e42199c60283ef17a90abe024854507ce14d41a3852b008e0c741ec827f007209640ab857b00e61c8c390858b16ba0abc249c047068e01cc37c86b30d6e286442542af97ae1cbc5d68a8912d20abc1f7c57706210f9e01c858b04b215ec1a38bf907ce15145f7860b00923ffc36143e78af60d1c0ab8b9f063a2f1c01c8259008e01cc39187210aae2fdc4c5859d0dfa40ac1ab86870b760c4218ec03902ae011c1a3857b00e61c8c39085470aa20c741f38b9f17de2fdc37e858b17f21a4c4c687ff1eaa212441a880b17650f9e18e80490aa209fc01c857b07ce0fbc60e849309a719c431b8c1a87df1be44a043e78af6055c12c803904fe151c2a8831d07ce011c1a380730e4614d429186dd07de2e4c5d68f210f76299c3cd85ef09a60064012801f15d2106c4b944d383e200d40c08bc103162b045c343ef808e0d1c03983ee89271c7438f86d30966011c1a380731eb90fbe38e871f0da612cc1cf8f910c663c821f3c71f0e3a300c36e8ffd180d0c762a8854704fe00e412c8047068e15ec039871f0e3a182c2da8bef18061b744d28c070da612cc425427f807209642bd803507ca254c1f8827f0a8e0f9c18e860b0e4e2d0c18c86c0863b09fc1f28039006a0c7400f83510642000a18ec3e704fe15442a3857b12a60fc41f2803902ae1c8c3908b2f16862d3c3f9831d06e2204456f43e784fe15ec2f583e5007200d44ed893d06a20c8435e430d9efe2c7213fc57b068e011c391871f0a6a14ac1ec827f01d60f9c2f08a8a84ff0c3429a852b0af6254c1f883e500720964298852306060bfc17c82f107620edc5628bcd162a007c13f87f287cf15ec12c8535068e14ac02383d90e4e01240ab830d0aae254c1f885eb07ca00e403980350e461c8418182ff05f20bc44b48a89138624f41a8835707ce0fbc5cc8311205614f4333867117510fbe29a83470a56011c1ec87230e422a2402485310a46062c157831112d62b12157c2810c761ec481587a90a7a17043598667055e04fc4fc865714fa135424986e120461a521f3c535068e14ac02383d90e461c845448049179a0c44815853d0cce19c4602430d8a6a0d1c295804707b2254c01c825902ae15ec39187210ade15142ce837906ae269c3938535068e14ac02383d907e20f9c1f785eb07ca01cc18182ff05f20bc41868b99174e0ec432e430d8a6a0d1c295804707b201cc391830d09a625a44bd83b10c7d0c360248535068e14ac02383d90e461c842e683b11512197418645cd806a1c7c38e85350a6214ac2918bd3158a1b7400f8bd706aa112436944d38e4614d4298852b0a46134c53e89cb076225f2269c7230e421c4c26a863f07622a242e6828109262b64269463f97a6173431f86470b7628c24d3c3f10bd60f94391871f0a6a14c42958523005e276c2f0898f15160ec45cd897d958a2bb40c4896b84022eba4a9c34716dd23de1a38bc70072011c2bd807308a60c4c2c5902b131521261a3854706e22fbc0c78af49023063c53f898c8fe700d41a8893d162d1c9e2f08a468dfb18bc37e468792b61eec3bd8f3d028a191c189465d8e461c8454483110c7a405a12cc259007102be3878635015d0966023857b0b16303432e8c110c6e011c1a3807304b23c8232ec57b008e162c60683470df2011c01a872700461b2c216c749030109667c88047068e2fc403980350e3e1c7436984b313760e7a0abc3470aaa15240ab865d04b2114c51d42598af615542a98157008e15241a3865d181625540398259085a1eec02385551ea22f3a216c5550aa63ddc0ab80470a922ff41a3865d179e0d8c4b08afa84b315ec2aa855302ae011c2a48bfd068e197412c842d181625545e787210e3a2acc4be8b550aea15e68158312885b011c2168c0a84b3055c023855318160d1c2aa85490cba2ff412c842d8d2610b212cc157008e15545e7834717e215ec03985350a563f4c2a98c0b0a922ff43f983b3163e002c32e89550a461eec3cd857906ae0d8c12c8afb08360064424465d808e2ff45f885350a62148c20a838511ee1a1a0abc3470a92154c2aa857b0cba2fbc305815717de2fdc39187210e3e14d42988ac712221a4c1c286fd8b162fe20abc3470aaa2f1c02380730a6a14ac7e9855317ee))) (q (q (ReplayFast.packedGroup 6 0x2e40818c1117562c9c2d181d10736268c4d08a490f99040e318815081730d1c02385350a560f7c07582f9060601240f787230e3a00d401785ff07ca1c7c05c8a010b52040c5fe8ba1163a07441cd86bf1345040e02382f9060607bc1a385350a560f7c38e80350e4600bc2ff83e50e42151c2a28c0b174e2f4c59181d10736267c4d087cd1ee63cf40a0831106ae28b205cc04705f20c0c02481ef068e14d429583df005e1c8c39082ff05e215bc08180b918222eac59381d1058a267c4d081b31269040e2b7830305fe05e42b940b98b520d1c02385350a560f7c07586b3020501261a380470a6a14ac1ef87230e3a00d401785ff07ca15542a98549007603ac02480b91816300c60e85a30ae61acc4dc40b9817201241a380470a6a14ac1ef8555007615cc07585530e3a00d4391802f0bfe0f9401c881902a230442d189b882a31c7401a8723005e17fc1f286b48173155401d8549008e1c7401a8723005e17fc1f28bfd180e168c31889b8809300bc162804880770c0c17f82f905e200ec1db80b91629040e38e80350e4600bc40b85fe81730ec401d404982a63cb42a4830305fe06e40a983470a6a1c8c38e8035005e17fc2918961082d00ee0238bcf07662c7a017c02f0092163c01d85310a6a15541c78197070a00d417f82f10ce209d479a403b809200bc2c7803b06060bfc0c9407382e20362024c02f030e0d1c023804917e21e2c05c81c9029a2e7c01c82af028215147b98072817300bc1a380470a6a14ac18182ff01720f647e98547037e06ca05cc039068e011c0248bf10f162fd40178187006a02e458d8103173e07440a08f7302a229440ab835082a30d1c18182ff03661514039c07317ed040e023834717e215542a9854902a22f1c5fb8bef0772182c0e740b9807200bc1a380350a6a148c18182ff038624f41a8841b0e92026405c807b001606c205cc005017101ce37e87ba80930c6403985490a8a151c1a38049005e061c01a85350a460c0c17f803914a20d4420d8083063a070c0f88201013206c4013832702062f4c5d7827f1f0d040e0e181f10a8a040c5de84d31f0d040e29a83470a56011c2a383d90762070c0f88039066615242a2856f0e3e0c84306828102062e5c7c386311ffe19ba081c30d1346295c44b81d1092e087c0818366864f00bc1a385450092061c6098bbb0c663e1a18ec34700e61524017803914a200d41a883e50632151c2a28049030e1c7c38e830305fe072419381b1063a304c5d28bd102820ec43bc87751eae1ea41cb85c309661b7459a4327808e0be4181873903dd0c761f28039068e151c2a281870e920c745e983b109a626e218ec5490a8e0c0c17f82f905e20c745cc81411ee609fc3dd431d8a6a0d1c29580470a8e0f64390871f076203ac19085e3138e271431e831c864314d41a3852b008e151c1ec85490a8a0bfc17c8261039d0c761d887210e3e271c4e287bb0c82285218cc0730a9215141a38049005e061c0238ba318160c640e4814100723dcc4aa87ba863300bc0398549008e15146058535068e01240c380350a4600e4528835112aa106c0e181f104023e1c5dc430d8c86190439b4073805e0c0c17f80730aa606cc0df82af805e011c3c842818e421c7c54785b7134109661d989b880e700bc0398535068e054c29180390e223d3420d41cf8e461c8438f8a8b1512190c4fc407380e6134c3198073805e0d1c024807300721c441f2804717460c0c17f82f905e226e41db878f161d01ce017830305fe06cc03981c9037f00bc1a380390e22055e3a481c280e70d1c02487bb1ee61ff40174049808e168c0398c08805f1c8c390857b04b206fc305875104b206fc01785b90af6182c01c815700920ec40e78bcd06423f3a0e7c3b10a8e15145cd8bd3039e09fe3178662839f011c1a3807312b61dec127814480930d5c12c81bf005e16e42bd80490c1609fc01c8157008e0d1c03987210e3e2e7c5f785470a8a2f1c5fb86fd11ee14f44ad902b0ef60c4c0a2864515520d04226402f8af606fc12c860b0072011c1a380730e461c840178bef0a8e15142ce8bc717ee0d5c18886fd202d00be2bd8049005e06fc2f182590c16183c13f803902ae0d1c01a87210e3e1c7438985350a460abc1868a7b138e25b4547841b06820274140868915062494334848f09e604b41658ba90d2e20ec423886102b21bfc0e78639140d0c361a380470a6a14ac18c83d8855f0124017857b037e178c13f8039068e011c39187210e3e14d429585230b3a0abc5548a8f132627a4538841b07b20c9c49e809900aa272445542af8e461c842ce8049005e15ec0df85e300720d1c023871f0a6a14ac1578a5713820f64193893d00050abe2bd8259037e182c0ab8ad5009200bc2f1860d04fe00e41998047068e01cc3898497055e1e7c28b8845061a154460189a51e4222a47c88c07072e1bec25a851a861b0d1c023871f0a6a14ac1ec855712da18ec1408698855f011c38f85350a56148c1b2836706120f6453d89c712da106c04c802d112d06fe024827f00720ccc12c8347006a1c8c390871f0e3a14d42918ac7154a263c20d8281003e06fc3328689068216745368911092e2fbc34b88430a2e0c341578a8a861b10a41d88364837f14d41a385230e3e1c8c024827f154a106c017803904b2055c2bd80470a56) (ReplayFast.packedGroup 6 0x2d5c07e826109ae02d2130c139026a232422480da816b04d409b8b0916ae03f4266800b05fa0bdc2968139016a18ec13084191182191c46540b588a604e409b88af020e1d9443187630f8e1d7c3b48b57026a22dc22c85130a321134463811b05ca02d2463c135026e03f42658139116e149429b8083010e231c24284169357151434d8598935304d409c80d8868f0d1c08549a7890e09d24d2c00d1611268e1b1835915dd0a361468285030525ae1b18693062625ac2bf49a1823a1e1407d84e30225267e2a18a9e80cb0ecc032499987ea3e024c9c5a7156d263604282c90235262e143822902e206e234ac2830d2925f600a80e092db129424e835283d71474294841a83d307ac0f4825c92d740ac4044969880a0e9a3fcc01d0aca1fe24b0c55f0b2d255e2b4854092ab102c1d3473b8e7600c24a9c02104e206124a3c445018d251627f841c9283157c0c1493d832e001c00b85490abe287c0b08733126b060c16a8285005d24b61c78352924b0b7c28781289223138420f48f788760322471c41f0cc11c4e0eb8712868b07dc0de83448ffb07140e381dd03ae07fc12e47118abe06642a4829105161c440b0471383ba157c0cc8549037a287c0bf8001059a0584142825c868b06642a481c3038a1c4c1a281ff050a1ff244bc1df112d22ae21c85b50386075c0f0862c915307842a785d49133152441e48978386071418c878a90ff15842ad81ce909313ac424487d8a3a0f8a42bc5010da2109a425c2dd05a6071a307c2d50c1d1e3e00785550f1d21261ba841f108f0ae40e2484385a6109a3f6c7ed074d20ee303822d0c59208627e825f093e127413d4819816e141413d849d04bd1fb600785550fda0ea456884a509fe137421b825e86a30e9c1d5835106aa19c627e8670902f0ecc188481183c2153c2ec480b8a120b6a3c5c00b03be23c4397878b02c51ff6159825c8fe71b7432747c183e2070a3cfc0010f1f07140e1815f02c61d14159878e8f170acc3c547918766215c18a478f859e1e2e114825c8ec313b408947518f5e0c423a4c4e902251d160b1828d02bd1d0600381a702bd1cde1b183108e5f077c00588f1051a058a393c0ab00611c8e1d385d3077e18aa390c4430c551c7600381970e391c7e00e8565041a061238ec15f05760582389c1990abe057c388c00103051bfe012835487c307740e243dd87c214a41ee46fd8a16136237dc7410f6d1b0e1ad83108d830a542c681ba8d7f0a4c06c46bd8ad62b322c5c58b0afd1aee27f86b58a0a114232bc201003a159432b87308d6713242284699838e0ad40e146878406070a340c5650c0d19c624f82c48cdf0fc41cf46638ad60094331466983ca199e14f81c48cc7060432181c68cbb079c494807d056e03dc08746578302190e0e182cd050e18f2320c1c70c7a070a06ac03f004a143401f841b0ad610dc06a83528c7f0e7c3a280908a6b080c2b2853505a2070c0108185030209b431ec22f056a0972312c1990abe1662308c17d0c1f0b340e345e3803a178a1a0c341082d183609d8139002e001c0cb80508bd704ec09a85e38402027a2e7c5d30baa0af42e6c4eb083116d621c85f7045a18aa2c7c3590afa0cec2c5cfb1101115ee29f85d90ae7174c29cc43f0c5514d610181c68a631274295c50504bd148e2b087030d11146e26483a88a2f08c453442bf857e043a269c0c9092f08ac0e144938d022822216c4a10b3510a62ac892a87df121c22643e78a0e0b64342842687b30f141d343758582173c20f4063895e0a5c079405f86ea017c031887c86eb238c030886686cf08e40644365831a15fc18d816c820b0b8c1708105068f208407343458a920572193c4c9089d0c8610185dc863b0f5c4cc431983860b3c0e2430d8ab21864301430789be139422743038c321752017c02f14c10bfe017837485f300bc49642f1805e26ba162c02f0ec102de01780b6855f00bc7f54281805e3fba13fc02f1fc9097e017853884bb00bc183421f84be0bcc12e41cf8c56189411681bf83b6070a0c9c02f038606040c281db050e0c1a0bcc3ad02af0f941d340ad815a192a0a9d02b10590546327814da04e20ba088c1110625040e1f2833a81d710141d540b992661e9c4a34081899a03f2024c2a50389011e0c6816a8073003c0af402f805e1f0201ac6350a7900be1a38b6f12ae00bc1628039006a0bfc17880031602162c13a8a2e807718c47b740358e3a00ec38f86d5054a1c7438f86d30a461c8c01a802f0c0217fc17f82f1058a0824338812904ea3e8201dc04700762e34024852b0a460d1c01d84cf008e14d41ef85a3010203ac08180b881d70124075410380921c7401a8723005e17fc1f286bb137102060408549009214ac29183470076133c391871d006a00bc300814d037a03ac3088b8a81d700bc01c871d006a1c8c4a285fe810301242958523068e00ec26782f9008e14d41ef830303de020405c8b95008e0be418181ef01d61c7c35b8b831346074458640b98e461c7c43f4081808e00ec5c640498076011c040403b808e012405c8899007615440818c0b076e2c8a081c03b0a8e16a4023863102062e8c5fe87230e3a00d4017860103e2011c1628bb903163e1a081c3b7161502e602382f9060601240f783470a6a14ac1ef871d006a1c8c01785ff07ca1c8438f82ff05e2)) (q (ReplayFast.packedGroup 6 0x22b2422cf3d11591f263e4884494f30d6c6244a5786b6295a53bc6db07a5055e1d68157067529ce19d8179115929c6348857e94d305043e08a4a94cb36d42cf8db294c30614143818094b7077c02446438a7e080404481b70c861cc252bcb050d8529560c08185050e06ea528c6370c7239fa2ddc18f0b75293e6248543189529261ad833a918b0d8c0c788c4907714f479087bb20561ea47b9883b0621291e28e8529082920ee52785c082d314fc381883b02d129161ac8f731e7a1e6c0a088ad0b7215f251dc4ff15ad28be0c58189186928b61e0825f07ee0e9a481c5a71205286624e846a8b6705142d986c28eeb0aec15981c48d931b7436445c38b521d9a1e9c1450b861ea43ba40c187a6030403d43cb859a09721e0c3c107951006200847d09290be650582f8942b14fc50a410f856e043a508c6cf14212856239896d0899284615c84188137168c1ad809a9303167c1d889808a570eac298852a8d7f008413686bf0305282e294852f08d506760ce818293f711344fd8450940f080c0c24a038b3e14f2500c22b018d27ee26e846a93f3121c34649f184061a62323c4030756191c1d349e9890a24f2468c46d11a1276e1ad8312939711e41a949c989ba13941d449c787620e5a4e2cd5f0a86359a4e1c3f907820e9a4ddc7b9067926be0c4891302d61f060e487c09353132428d82e985d20eaa4d2c4dd04bd24fe81585a90a790de600c837906a50d1e1a38248927b008c1a947b39f6240ac17345bb828619142bf45b18b4627c22d7c24f02a316ec0a883150f6e1ecc3bd87ab0b6205120a8c5b30b5e05422ddc7ff12b6285c3d5877b0c9e16ec0a2492d8b4627da490c5a9123f0d644f2491d923a16a42d08d50923b35642d18d688223062c1ac811091ab0d6c0c481108ccf078c33343cb8796097a0ecc1d903f6070a3e9c71b0fa518fe2d3863e916f167c56540b98b3e02e2445c00114210bfe2d1888a843b157417f4061843a01823c5c2cf0f15198e33186bc90ab18bc522482b8c5e20aa30ac55911a9086610c86148c2715843e84261878a0982308c1ff0c21134e23484d2886710cc30948278ab621523afc55b104d06de00e875e836b06dc17d81b485cb0df4172433983c20ce234ac49b0d29195e32b871e8a6b04d429a46258a921892340c2030d011b8e26d86e28dff0b4c45b40e38046038a287c56b0dfd0b7e16f850e922b15ac49f490f8c1a24f2249c4a109250d9e2238366863b153418e485785a6215a1bac4eb06e9013e256804e91cf1554568419f8042067a037c4e900dd236e1b1831291ab18642ca42558aa609540ae48cb828623261278d1e8cf318d433c48c794ce1e02460c4e1083118562f28614916f1b440e9c50109b1018603081d28dcb136c37247d388661f4c37741c183c20702457c7bb0f42193a44ac1350272000406d48918ab221ca057c5a5015d219e243845090cb18642ac86008c27089430946798df219e2431c3cd07512176232844e90ab151434d8592904f151434d85948f97062c59540858b4202123c9c7930f9611c23e3c02103051e8e31b86331cf51e7e11381ee89c7138c08742bf89c60afa3b5c5b712591d9e1ac88928ecb0a3c3b1c4a901e51d7e100818088d308c4064446788ce11a412f4685878a0ea2328c209038d191e805867114b918fe1f881f30c7d16de1a9843706a916c62d8864e8b230aec12b4531875210d41d545198dce1b5a28ac4390c55143e2878426840b08140fc825c87ab00341ea44ef8cb20a4433044958a3e14843d143478532071219cc54f0f3d0ba621a830708a214c422742e786220e5419d42e588ba2c42171c59f0f750b8623b844a85530014795426187b213fc1d442178ab621ca0b9c5a51f0d05a6381900c82571594101860282170d5c0c38598820f14dc29688730a82150c1f140518a6604ec29b813900a2015c0048384820b04d409b85a90b4e305c0408b8e81c704d409c8854816b1a6c32d40858dba18c44d9404d827604d402688710272219409b886700020bbc41380730892224426b849501b20214071811916ae13ec07d80b51129038e3b5876d1f8610c408582e701cd02d63428856810b0b84171834680e704d409b80fd16ad013658480050016269400082fd05ee0c041778ae115a62d8c5ad80b5005201cc026851509ae04440b9827d0552087408284ee809b0004584800b000a02d40398ae100520bdc17e830105de2d6c4d28135010a241c0dd8107026a241c5b185330a5a125424d811102e6247449082a9009a11ac32885910ece18ec491891f10ba16dc372408580022c240058005016a01cc5708029134a2d8c17b82fd06020bbc5ad8ad3026a04ac09b8139010a144c24a80e3062604440b987af0552087402680db01b23c643af876704c61da4174898d059605a45ab8b5f01fa03ec139844910ae2992042c0011612002c00280b500e62b84014826080e72b8401482fd026a04dc180813911b606c40398137026a235409d809f010a239a083cb09000a2b8405a802905ee0bf4005830115a6000409a812b04c2241c0d889a902e2243c10b8257122a041c082827d05522d82130c2f705fa0c041778b5b026a04e408381050ebe1d8c06d8769086211b408c80e709f209f40a187731e460ce42428b66810b021459440b5827204dc4578001026a) (ReplayFast.packedGroup 6 0x113a01dc55f10e500a629982fd026a04dc17b82ef027203f426586ad005211942a883ef065e0cac12b8001001a197c06c859b020e09d2014c135026e03f426584b30102038c29282fd027614dc17781390052000444a80d908da121c1f382750bc6105c34089a2805304d409b80fd099612cc07d808101c62ce4292813b0a6e0c047968003082e008400a80290a7e151c2a6862d00b2180c0de807716da041401d8b06820b0fb47c98f5d0b52303a02cc30105de084445e894b110604147ae4029860204d409b80fd09961ab417e8003004200540d880e30a4a14dc7968417010214cc1778139065e0cb422480dd04ea3f2426c8211038628cc10b868b00b2273c441802912720d7c5da402986020bbc10885250a6e105c441893900520d7c4df46ad85fa04ec09b82f70a6e14b4007855511ce09ec356846515ea0f7a2f0c16b0156400a02cc537060218ac17e81b905de084402c8b3116922b745a0881f031a258c2f08966939f2b741af8b40937f07cc5ff493985fa0c040dc8af715ce2bf40f98939137e273a59cc63716fe121c31c8b81152e2d5a579c46507dd00ee59e8b53168a2d341db803a92972bcc5e38bd8917b14dc180862b0a660e342928415167a2b745a08b49168a2ce41af894a90e322f44388bc2978f2fb429985250a6e0ccc1af8417071a0162575c69306c922f64388bcb06be2baa441c88317b22f1c5f1488387da0fd45f94053802a014a014c13b027222f4441802912712f1e1f583f11671041e2af810693472ca45b68b67020a17a202cc13b026a0162440c4cb16ad21c64d18af706b62f7202ccfe700b22204045887080b304ec09a8058978b149409d81350a6e007404f80a1041a105259dc35b1675054e46d81531055043e274810e96330d6482b4a0987663d0a0fec4ab141106160c182290309066e0cd81fd16312f061f989111162107a215c54908552efe16b80de977b0af420c4bbb802a03625dcc43507b60f7427585d2976f153c0af4bb38a7e1742223c43f07b508e62238238916b075c0d1815e9167121c54b48b188c6113a35bc131025e22c445986b711692ec60c5835906761ee43e18f730e5a2ebe0a1823d02d90f2e14283ca8417082c4a947c784e61f1a5c6c54706f6165a35ec1891f5d0b6e1038b8c81ab00fc06a850d05b61af2295c9c90a552b3e21c85f7159d0e8626f83a1099d2eb626f84ce9757153c2e94ba98ac2180a519c5c91465181e30386050ab218b20bec01d02f908e611c80c4974f075c0fb81c2974b113400085510ce12e8e330865909560a442cd4b6b8a862daa5d0c5430c322e7e2ea85d105822e7627384189737148c7e48fc70516151c34542e985d20ea2295c49d0a552e6626e849d09fa097a338c671065d2e5e1d9839c8d4f1a9c25780df01b60b5c13a4b958a623fd41d54671866219c42274b5d89fe097a173c35905cd1d2e0f9874a966b159c73747d382661f4a10ec02304392c062a58b5c940f0e445804197802e065a060c005018102d62a280b4833b00540ce46578a8a2cd2212c565140d086621282188c2b150c30a43798aba0de22f5c657003a17aa5c9c5a11c052e46101856503012e3e4558600971b07ec12e4b8b8dce1b4a5c4ca4d11b52e1e687800718592e0e0c58b4a96fb110c5194643803a17ac32149358a9224d25bdc5490a8639ca5b9c59f1db52dbe37385d896d718642c945ef8bde2a1419d4b6186ce028a5aec6e703ce17625adc5d10be61b4a5acc6e70af52d560f086e70ba529ce1ac8b331f6240ac539475386b2062c3a94941833225025a8c43f046e18a25a7cd6d0b4e35625a1c59f1d5524d62af8934966b1a6c32c46c98b421b22599c7790f0629a2597c72d14d12cb637385d0965739ac2d28e6696032c042d48e36964f0794592c29d03892c8e37385190daa15ec17686f4963f070c0fc857a963b18642cb4b1b8572174a58bc1e7079a17523e4c5a50f912b7e3738adf0a312c563738660962709a47c14b1187663392587cea50b4a3a8a586c1e10d0d2c2e27085d096132c242d485a71e192c2677b85a51de92c162d285a91b9d2c0e62985a9188d2c062d385a51c552bfe63385a518c129c61258a710cbd2bee1d685d495eb096c0f08162897f0f2425f83a895df36ac576c5a91b3d2ba62cf8efa94ef092c53b48078d22201a3e4c7ff0d2f20d433c460d8f921a5a0cbc60d032d198e101866295cb1a6c32f4a1f8532071a38ec1df02c5089e34d8688832f1c744f581970e66060c0b0822705aa0a3412e4935943e06640b0893502bd2b7e369866d85a619b256cc4eb07c52b563308659085b0a442164ad386ae0d3a3b7c3570edd2b4631b8dea959b18dc31c8df28dfb168c7a245fd85ba17f437e419d84da067241dc3b903a220ea565c2b304b52b262d3895a9523168c5484ac7881e0ff412f4ac58b4e0fc47ae4ac38b4e14f2534c18b14d12ae62e586d6956f352c3058d46956737142a28dbe95631a4437b8688955b151c2a68dd695530a2c34545e987da17a43ee4a918b3e3a5a547cd7b0a8635f2545ca8b0a96150c6ed4a8b9bc615146eb4a899ba2152c6e64a839b96150c6e64a818b3e373a53fc5a11ba929f66b885551ae921166c0854b1af9209642287ba822f045c36440cb8ca2082420580ca8f1b08cc316419183221e344124a7b8772))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c346d84845876e3db2386c5451af60d0c2a282c71b96170c1a185450b4621142298f292056121c3868ddc908b170c1a18545089e26f425989830c7218dc2438f068b8715142a58dd70686121431d88450aa2152c2e18db2928f14f41af895e8b8715442a5834308da251c4de82c71b8237346f386390b85251e2298db316323702163c4cb058d24861ac883914f5206e1b1818f148a26ea386c6370a7914ae0c58b8302823dcc12387ba88c708244d643438a961544228844d0966114c1a182c9093235d46c286b30dfa35e21a1c44d08a611442a585510c7618e41a18d7d151636cc26584971b9a24846e04343889a118c22884b308be15442d0852b098a132c12f870d1b5e125c6d68f931eba344c1f2801b023a0d0c05f80a08e1b11342298451096615147a284971b96247c6de4497892e1142295c44d08a611442a285511aea35ec48f84971aed12662598a97099636ec37e8dd4859335f454b8de6858f14ac2274219876e02120c8c22b128d04c615982cd054d00de09884d7006d046e386802d0aea0642045c21901160b2440d40e9858e13e408d402b805609e424c80e8946713fc20d4847854e0b3c0e143f387e60b044234a2d85ba109a3edc3310fb60caa50ac49f04bd278e15c825c8dcb0a5412e449585460972207c2b10dc90e1e1c3840f0929273e242844a937f140c09449a981e6097c144850501c1269e27289a5887a097a4d1c44107092676257829709e9266e23e8f1d0a06036a4b3c2b3059e0972212c203038e159421282cd0325252e30c85fe820f0f642a68685055e041a49cc45d04bd24d615286d68e9f11943a748f38246047404e81c70d320a9a473c5590a862c72466c4ab117b10dc12f481b9036046a44bcea1031e391a44ac11d01b122366c3818d1b1d220e0c58c40910312944ce487387ae0cc2438c4fd089d213e51b8144905f2efc0944829849e378a35fc24f1be118b610185350aca071c0e1818112a61afc316482189fe125240fc56b0a1e16dc27f825e903313fc26e845d0d5a097c15788cc8603036c07084a906011ff600d811d01b51fb600d83428fc70ecc2d483ed13711f06229846d16311e562d289e28f2309a40b787950491051e414882f1e321dec52587c1028d1e3e61f824f189d1e2e2268a3b08a119c62328029889a00a433842db80520b6a295c0290a551d760148b948e9f00a45d242e980520ba2390c02917310f2e01483ca8e2700a449a46638052198a378c029112d1ab60148ac68d1700a44d443c180520f02329c0291459119e01484668c8f00a43fe41e9805207a219cc0290671081601482048c8300a4389434580520d1231ec0290c8118b6014863c8bdf00a4410458d80521e2a29bc029103114ce014878e86a300a41a8452d80521fb20c9c029032500be014802e843b00a410e42f180520bc2162c029058902de01480b68a4b00a43ae42af80520aba26cc0291fe909fe014827e84bf00a412f425d8052097224bc023005214fc1aa84ff0b6e113450a89a4885714fc2d086dd0c621ffc3d5884f0c922ac436243998a7e008413981830d1a163414a8653094e1a2a1b7c3bd074d0ab601483c50a9a0ab4195800106de0db41b582610c8e1a1412f84e10ba217641198720870b01b4234412182422afa1b8c53b0f210d4e06286f1092d0d0e08e896f064b036c180c28901e5029616a80a485fb00a40048371090a0d3c1a9853f05fa0cbc78e8307086a11745ae42fd8a7e0d0c19640398aaa00e217bc5a10a790bbe2ae8872827718c43644139800e10aa09bc5a90c723db209ac54b16dd04ae2298f4281c717dc2ea407783c22eda039c59f0bdd017e2d187e280bb168c5844053875a239a028d00302d901360c48142807715342ec40298052038c5b3402981c614cc2928537005200ec1c2804d00a221c419280530042006c20b82fd060206e417b82ef16be2b845b68b71165206341f6895c80a701340014051827604e4029404d827604d403b85e300e62204039889508da12cc07189a301c6149429b8417026a04e400080d900ee00ec014804d10e20144003800502e2017c0e1404d80ee159407185250a6e105c299802900760e14296804d00b60f6c02e805f029603ee101892680bf0bdc18081ef0aca15042e2812a80bb04ec09b805f11e6223402e899a807701cc071803b112a01dc236855f110203ec0d08927178a12cc10189a281f7038c014803b00ee14dc299838701f60044082c55f0a92150207dc05b009a2d8c1ad8ae08077000c01d807301c62ce409a8139003603ec06e846d02090c964408072820b041444084b3134504164cf888109662db40828b2881f70084014853305fa0bbc06b827510da27ea01dc4d900e500a60148015001204e409a8bbb01b60bf41778487152609d2014c02901c614cc17e81350a6e0bbc09c838d007601cc22480dd01b6008410b82748077113c07d84b307de14cc071853700520e341cc8b290a8e0bf409a82f705de04e401d807704ea0cc406e83ad08da18b415384c9064a2db2316c4b3099621cc2ac89a2807714cc0718537005200ec1c640fb826a04dc07d8b5689b313345ab439985fa04ec09a82ef0272006c06d80d9090e178c13a432587da1f747a38398820f0f143a7402980522d5a03bc2fd026a0bbc09c8001112a269c06c4059864a) (ReplayFast.packedGroup 6 0x51c6e840e5828e152408c80e51ba104661ac835b19ee239464b40e58a92051c65f80e501cf002c3d240e59b96367c65f835d016323946234051892e051c0288dbd00a2090c0a3813f068602c41278dd08163051c29f80e515e2039c1ac80b101fe373417b8dd481ff3ec481580cf0679039e2a481471b9503960a38d8c81af26642d281d4819f11b4550831281632a5c3e089bc80a304fc1d98243047a090424b8147068603fc00d8015004215c40588051049e033c2368a8b10723712067c451089a12cc22983151e861ebc3db85a91e321dec75789af195902c62b883b300b60c242d585a307ba0fcc0588451089a12cc09540b18766120424380cf01ae034c50789191436230c150812d0e2e0aac13e8427143a13ec16581190eda1da4218817701ca039c05881cb06c20192028c3b300a214aa2b8ca97099a0a94069810080a315c402885431cb21f8c69a40518b520ecc02888250fc634ca028cc6d1c82395c69883630156063402845718a7e2bc42a48dc10b520ecc41287e31ab514ae29f8b7b0a562bc46b48eed09323c0a295ce611ce234dc24cc3ed113503fe09f83b30486000c24c89f30b4616a40378d990a7e2bc46f3406f937a133402482a500de03fa24cc13f0766090c24b8343049e12646e28825125a2a2a24cc5a30b522a2c1d984971b8a20e42368a970d7d123e0c1826d091707140e182a1053a28ea0a6c18f0299115e2d183b1104910ae1f589d515850fa61dc81d113bd0ed61b1818f0f390ebe1f283ad11350e66136825c82f33ec4815833b02f20c420abc933104a3c8c0ab436586c60d761a683650f0619142bc424588a605420a6c14307321f1209fc13f0686051c12283af0a9a05342d0835d1ba905361d7854d02990ebe0a3813f1b5d0e660c7835f02861dcc791873d0f4e0cf419d8033006215f42bf848f0506039c2ef84330fae1d6a122c13f028e09146d781470a8e372a163c497028e36f2122c147027e09140a6854d1b5d09162b78147027e0d0c6d78dd10aaa18cc6c687bb049e3dcc518814303a2206a0a6c147027e37320a3c4cb058e114209fc13f028e15542a68aad1b220d0c09f8245028e0e642a68de316ea2ddc41486330f7622fc0a68f7307ca0fac68d81431bc226b4106818b1b450e662a685a91bce0d764de84cd00920a9423083ae829b0fb43dd853d1eba3dcc3d08fb102860cec3ee835d0aee122c3264147827e0e642d48db31b7613342a1854f073216a42d38343089e11442298487029a012472a8ecb1dae3b4c76c824f038620ac10181471d1505362a1854f0392172c49a8e551d963b5c76c824f029a20aa1d7c7f70dad0e6609f8db30a8636c41a18399126620c43dd87a11ee6153c29f8db71b12093c0a181870316366c010829b030636e418fc26310562a8c18f4245848a125c6d64245827e153424b8dc0827f091409f8f730b460d0c3dd86390c6e18cc6f788b31be10e6631b8633072622cc76a429b890e0e641f742459306152429585a3068610ac122848707de11442298db7053612621c9c6390c663b5a122c52b068636dc2d1852b1306152421586330f7624cc3d08831048a114c14d839308da12642284393872636e418f823d10550e4e2a48db08537168c3198f211f7e14f47d887bb0f42203429f86dd0c92193c12086c90d8e12cc37b845108da0cfc19b833d07ca0e4c2de86090ae217fc76342458b4614ac4c185490c663c847df8933106214f47d887bb0f4210ac22789bd089a12cc2368f6d1eba0cdc19e83b5075e0fa46dd86dd0d920904327849108ae1f647ee8861048902f605e8078848b18cc36e86c90d8a091414d87150e020c7c5e4877e8857125c1a18eb31d6a18cc3dd89331e421e844188fbf08563adc5228453089e26f422684b31d7211b43864a458d2618cc4158649047a1b7418f8a9b1d7110ae24b848707de2a5c22884531d7212cc21549839b1214ae2aa85470b460d0c6c78d950c66125c6c5853d1f6214ac236833d0fba0d7c6878f95187d14ae2aa84971b16114422684b306523e4c7968d0e892f121424b413f8b460d0c4c18243049e36dc29581c903a204fc6638f7f038600840f88f871b4d14ae12783430a8e376c09e85a30a5620046d385fb0f1d260e0a28143039207444c18547197623940e281c30632310c14e81891b36067c51dc1f704b9260e09e85ab0686206c2ab495f8c6e18cc683481b9036062c0c7895f1efe23940108c4092bf32e42fd8c20903733047bf88e5004231240c48da08e1b0c7c12286c88b87012415284cd15710d0e40d83430aa212146d68343090e170c4c185a312be206c386846d0aa615446dc8d890c6e14f47d8833d066e0cfc3ee835f1b6a0f946898c43055226b465d81f1041a07443c38d9a946f18e431b8ed893070d0c4af82c7103615446d7495f903615446ba481b8e1a170c1a1846d12be206c1d88839090a35da40dc81b068612144af8d770686257c38685c308da0d644dd833d0f723cf41898453064e361240dc343090a257c38685c308da154c70e8dfb1242206c66888e518b5257e38685c3068611b4163895f13060d6419e87b91e7a0c4c22989bd1baa26ee31c85a10ecd260e4af8343058e12146de495f8e1a170c1a1846d076224b431b8839090e12146e3483986b220e445645b19eae16c2386c5450aa2)) (q (ReplayFast.packedGroup 6 0x424069417781a614fc57880511af9034e08c8051068614fc6c08d710c66125c1278d7701a62a3c0a68359187a03fc00a8779105a20dc0a18187031635cc14d8183063e360a069c05102320d0c6c08d71049e05dc65a84971aee18cc2d78453089a239423680d3187905de1dc81d1028a1de48158177062a35e42298327010a3612019cb370065067631b86331c7105460a88359144105464198e1e827f0ee450b411980a2046409f85471af504fe0288d748233014453e8051023235d42a68d7c82330d0c0288d810ade0d0c09e85ab0aae0144319824f027e050c08c8f7305c61eec2d08d83090e0fbc22e8d7f1736361209fc18f031635cc2fd8c3c8233050c3b987771ee61e9c3d587bb158216b442a4111877207441e9406f86c60612028c147027e0d0c29f849700a201bc6e88dbd0c6604642368a97089a375422981111b1a2bc42a48dcd1b960bdc1ac80fe822337440a8853f150605341ac8111188e213c6cf81c9033904660a3806f092e36f4028813f0556363408c8a8306b203fc3bc8145028607240c3818b0396367a08cc06f028e0aac6c68343043e374431984971b7a014409f83090b560b241228dd50dba0fcc50284871ba604640a8853d188e03fc472830b07ba27f2122c24513790b262d081511baa114c4de42ab828e01bc24b8dbd027e14fc57885491b9a372c49089bb197e296c6ea427d81fe14f20e5c53f0042123a08cc13f0c6e034e1ad880501fe1ee43bc853d1e7a16ca059c6390c663bf2040c3ed117d01be040806f07de114c2438a97053604640598051027e0d0c1558df101a618cc00a81cb04f90aae08c80b3027e18e42d4827c81a70b246d58c530a9e23546cc4081823202cc09f8309068618dc13e85a90396005401080811be2379c6298dab0a860d6c0c28dde81032a5c4de847701a611ac2748080839716a42d381cb0556379a0e5c54f0a860c841ac80ff0ef21e0c0e58d991bda2c9c53484251b55072e54b89bd08da114c0e5883886430aac6ef427d8a7a27cc07f83b306b20d6c52788e51986150c66041cb86b21d9c1ca83ba80df04fc03783b3023202cc02883431bde379466486330a9e150c4728d971bba0534628406f823202cc09f834303963cb46f7863313e616a40378df2839704fc1a1827d02a6072c165c5a913e509f654b89bd08da114c41c83150f5e3c8c3ee89c4839735bc78783ed0a86226c78341538c7218cc7884119827e0d0c49681530c6e18cc6f740b380a2125c09f8343023202cc0e5827d059633644968cf10a8633bc0c581430ee63dcc78c87bb149616a40f887ad19e90b2e24b83b3059624b44f985a904163bb42a18ee48597125c2b789f30b52362c1908dc9002a0aae0378002841701bc105427d892e14fc578892d1b81082e2b88002839702cc1a184970232014409f853f039609f41058af11b81082e24b820b1b3a32f40e4849707660aac4f985a70d0e396a155c3b3053600840e483090aae125c16582ab1dc62c9c32181c3009210946a381f11dca3b841f880ae85570ed415543219b7e0ed462242cb8a7e06760ce848a855701244f985a91929082e24b8d9d0612155c24b853f00420aac66c8a310b4e33cc1058b270406064a155c29b092e0ecc155902b062a362c22989bd14620b1e2d48dc88557125c3bc882d028a397472f8e57105627cc22985a9137a398213ec5431b81072e1a18497023224b409f4177a05616c2059c343092e046409f853f01662bc40058003004205dc4968e8e82ef0d0c09f8497023202cc29f8af102ee1524472892d19223b7c1b181851dd6121c1f78a9708a63bb449f8312830b09a45754177925a3ba208cc6390c6e18cc77888b31ddd02ce24b83431b8a18cc1a1813f092e371408c81cb125a02ca0a9c5a3090e05dc1f740b384c623940288497027e0c241a1853f01663674010829b03060614360821f1b8231146e38543071236fc1b1869313e902ce13188e500a2125c09f82690166050c3bc877720561eac0a9845307de371a0a9c64d0d22054c7758c930a86236c77141538a7e27e208cc4971b160d0c09f84971b8a24b44728051092e04fc18483430232367414d821f1b8231146e38543071236fc1b181530d2627bc22989f50926113208cc8e50166039681881428167062c0c48c8f0a863242028c497027e0d0c11e824300a203940598119039609061278dc48397125c6c54119892e14fc5788119125a33c208cc5490a7e2bc424b88e50016000c010892d1dd23a3c76f8365192102ce0728051048608f409f853f01662bc42a4811906b20d6c0e588e5125a327a0e5c92d19f1046629f8af1023224b466141198016000c010811882ef0ec4095c45308a212cc7a141198a7e2bc449680ff0f0614f42d4811914b63a9208cc00b049605b40c381df02b502ce0728051048608f409f83430232093c0958177125a03fc5458de30f0610ac0598de90642369a0bbc92d01fe340c3c1853d0a86169c2d48cfb1a0a342405987ad0406339a095c359025633ec2a1892d1a0504ae1ad835911ca328c2a1892d194d04660728051048604fc08c835906b604ac4728c710a8624b4639412b99b6150c4968cdc8233046449680ff19ba14f42d485c319bd046649680ff1b2214f42d486731b310396028823d028e04fc1a182c701ca04641278d8c8233) (ReplayFast.packedGroup 6 0x7de20887e283db0ae43ad41e989be0f4a0acc4a5134d04be2708a10825b18d43e441278d36151432c82bd15c9046e0fb81be81ef0ce400140e98942097a066c1d11225031611583190421022e12b865e805f0284209802e810f126c14187350d2901b61208d8a806f0bc4228402f87fe097a015c6c9046e0aec2a586e70cb20a44015823304ba0a8c2a586e70daa1c1c385802f0b021502017c62b0a5e166a015c6c9046e0aec2a586e70cb20a442d5863b0d6217440f6856f0cae1a8c01b802f019a00ac2a0899f0abe161c11281270dae1b5407b875903d21bd412f806d058610844de83050236031426b812f025a022c22c87d90fbe1da43eb8213126228d40748087114d022e2898491124629b404589c0825f135c097815905621b8c13b840310a6144c24887691112245c4c689b082b31c5c15886e310b6217c3eb815904260854110888482cf140c16880f90251049e364854b0dce196414882370546059a062c2790dc6214c42d87690fae084c062411b824e088c47a886b11fe23ac08d88ee85bb141c336427994c62abc51588a502362762062ca95125e28a406288a284471b7c26a851111fa23e4474808b11ad049e429885b0ed21f5c09382138446185a093c8fb11da236443480c5810e03a2036c44104620e1403680c504be097409381338026029a096ca5f144a274c44f811b154903de36b85010da9033615d82910b1220da01bc99f05b900be21a83d309b22e2a015c54b0dce19640f686a30cae15bc2e886c9046e0aec14885ab0c761ac42268541133e157c2c3822505ba04cc36a8b8b005e03dc1e58421088204b406682d104ba084c015840f12fe265c4b2894d11c222ec38a849104f225dc27b8036881f135420788de8057216442d84310fae185c4b188b910f600ac4a441338ade16ac358875903d2141c12f89bd08421104182812d825a1444099881d20261b7c4bb84f9121904ce09984f910f21bbc4b9413392161c64482412d825a23744ae887912e625c44bb84db09221f4a096c133025a263c4a1808b121904ce4848133127504b609684d50a4a214c2488769120e24dc4c688768267022c4bd412d825a04cc43742258db20b3413a402f859e00ba0f6c6e70a961744364865905220fbc2cd842d17461acc36482370576152c3738659052209ec0f685f281ef03dc182411b844a046a30ec7850f4e223226ac4d50dbd149638b84d50a4917ce293852f07b51646119862a83db07b412b45258efe404c36f42dd8a3a137c56f41e985ba00ba0b3c1e90b21046e13b816702350f2e26f84fd04bd08de2a586e70ba6196411b85811fa908de09a85f31716137c36486e70a96174c21f86590522187411b859b04be19fc33e85030a4908de2a586e70cb2187409a85f30d921b5411b8001079509ee13d825687971a7425081350a961b9c2e9843f039e1594353423789420acc2e9829104ae057c42682370aca0f2c12e81b905a225f230ec5f30d921b9c36a82b30a96196414888368be704d42a586e70ba610fc32c86c90c3a137c280825f0d461a742f985408c3b04d42a586e70ba610fc148851905660b4c12e86230c3a1c1433d8ade8e0b147c382484d887e073a41bcfbb04ad19ee33d85408be7152c37385d310ae17cc59148338f3a32240c58c7a905f0fd44ee45ef8b86131412f45378a5a0ef41e185ef0a6e0eaa416c0230b6d00160028f4c905713241d148298b3e16946f3481b876e22da0abc35902ad056e0d1815a8b1b153c494858d0bb9203e1af89d500691fd610481c31346028a3f1c01f14b90606012856b03011f86119875e8a131424387405386ae014a3eec5510ce11f060e8880e8f4f0624384c18f1b411c1638287090b360bec315479d98d639340c68e3e8f0b31244418c3e895f20bc06d4295895e0a5c2cd41b3852a06e455d81b28eef1ddc44b8c848eef06240c58ca0815b18cc12780ac8edb29d40ae475b8d9e244239ec49f09422daa392c7cf1e460cda386c3fd003e0dac1a7470184be0bc44ff46e1877a097a364c54b16291b060c580e48cdf000427f8503014d193600082730aed19262ac894a86df0fdc1b7464589923c722efc4850046172e180844c8b87114422785b388fa0afe230825e80f301e415f807a8b6314fc32f45af886e111405040cf86b2033c42642fd80320bf202cc55108ca0cac02c832e8b5b11dc07780de822740243c282b7022515e600d8f7e8aef037c031868c813310ec04c45718c6e30a217bc63105ed14ae2b48af084df13f4267417f8ad20654137817e8a132a1419f44fb8a5e233a249c5a70cdd123e00084838ace120c1aac451089a0d542db84ff09ba25b412f446f8c6a2a9a201c6e114b211621e5c2b307950f7639287e108dd0f4e27f843504bd0ed60eb884b04b90e6e25584f486cb15540cb42278ab6089a1b0c3ed0675045e2d08631022d0d762ee8b170b6a2c821a8c44f089a12e423a825e8687132c1e383bd0786117412f83210a12290a190c10101fa0adc3b0431f87721b0a04cc09914010c2e3178693168d0b8e2b1840306a10b261f885a707660e6a155c2690699091616d87ac8307091c12180e482ef062c08cc9330f763c647b98bae81a70ecc3fa405180a2046424b80d30a92060c0a88177068636046bd8d770c66115c07f8d7905ee072e3458d848307))) (q (q (ReplayFast.packedGroup 6 0x15942b18e0487431eec7b9853f07420d8c0c787598eb2389242dc7bb1ee614fc1d08363031e1d6470548598c6e389a42bc6371c691ece0118f1d090a12cc2268f5d08a611fe1f28ad313c909ae1ac853d0cee247c7d8845306c21134236884104d611fc2b287b290a71174380463d87d618f2387c1f30e1d213e3b4884f0ab6360a427c6371af21da42ac855d1aee35fc426c5a707750c162328304906f18dc70648078f860cda31ec37108a60c12138c8071c3106de1ad826681ab00941b686cb05fa1c1429a80d4811306dc044820104da09c431e483389ae20ae30c85d2903f18e4701481d87da2344417480b9e4629220c9c0210402254c34c8192900f18bc70b447f99a611fc630477f890a1b2c4f4882d14660d5c3bf43bb87d614f47ae8fb111a5099e19d83bb0f7a114c7c88267089d1fc62a88fc88fcf389462c87d30f8b1f141d044cf8b4e168c71744758e9e3e5a02cc55100b2217423a898688ff0aa4696436b86d6113223ac47f08ea0e3429484ce8fc718cc6c047df8c6618e471d47d980a23f223ebc6391c6d1f4e31c8e288f930fac5d844f987d6226a109c6331c4902d61d885a30426114c27c90390db6092c05a47c792663c64134816d031635ea02cc46500b2261c19584fd17591efe0c689e684df11944c3885d0d4609ba182c44f089a12cc2368304821720c408547718ee22aaa35cc6b904911ece62a8d25055219dc66647a791ce1dbc181479d86b21eca3c8c3b114451e162d48d848f030ecc456477f93ca114c4e747778fce1e0233bc3b313e5042e33b810a81ff0d6407f8b328ee3061c473476980a21502026c24f00991d760c489e68eb7036440580de8d2f1a5c3df475992b61eec4f2877b0f36114c53881428c9f15a43e341fd91ce07f430a44eb810a1b741d6888f0c9d03363e280cc87b713ac1ed46718ad20a6c2a04525801e19c21c3c525100e0e1a085cf231e320cf4085816c8e7b2e241a6473591b62934023435580460d52393c4e1099d1c962a986f08e07114c25989ce82d315340b44523897622c217fc3f105fd05ce0f9817286d715843818523094e0daa390c3a90a622b621efc3e307be119422e875d0d551c660e28167075503a627e80e88e2f13f450a471587d60962385c47704bd1c1e1af8fb3008d1a3e2b287d080a722dc02980b88d1307840e24503946611421b5c68915521a3a15fc023090a0d3c78e836b0a060afc2264705890a008c19246ff81e60a247cf440d881a402a364c6c91399175e1608911075116d62ec85b50bad1bd617a821086a30d44260844e881f0fe420746ef88720f622dac5430b691b962a88465130e02dc195407f801a01fa313c54d046e1a1431385d4881315345cf43fb87f61022313c2c11181145628a83d90c4d1b8e25c89908dc30e9c15783a88dbf0e9c1d483f905b11b6601183010a063c72192c32501c116c6272893885230af42cd82f30522238a15ec5b1057a19620a7c01b029d137e26f84e50895107e00c834e8637182c18d42bd857a107a364c00111411abe3f4874515951a9e22e844a8b670f1c190449d9b9a074465f447d893a0afa239c63d03861a6417681ee874711cc23e83c3074611cc1fb85b305b2113a1d1c36f05b20e8a351c55115aa138442e43d5801a154423289b507aa269419743d588c20f5218dc047063617a2350c6d705ba1b4a34ec3c308c220ac45e832c87870f0c37046938792108434983a68d2b0e9c1d4869387ee0b62346c55d1fa90236055808c8cff0ab41b787210d0908ae1958437074d028679689ad014208ac5bc467d83c21fa233dc465005504ae1f78487025519b639289928caf280c1fa89d4854715ac22682a308a1185e419879d0c2e063c7414623949a1cda16cc4c105b10f261e483bf04bd0b8e01182e28c2f06243ce45e9831a15f22e2c55f124d0b7e2b082de8b771a840d786148427084c53b86568b7308bc37244ad892e15021c7c045095a0e3a2d6c05d16121684574459d8082134a0adc00703ae056a151c0250545162e3cd8f7306c6063c2dd896a8b0f063c4b54581898212e449c844c870f0e1c3b888408a4b063c1af858b108106fe0df825c8a27001c549451195b627ea282c45320ad033e3e180ce89f3168c79483b10fe113de4c3885d08da12cc2f444f18a7e08240e185c50c05136e2d485a71e0913663bc8783135d135e16789e289ab006c053449b83c60712248c28f01e50f762788335091a0f7222cc6ff1752215a0b8c28702e10c0e2a1830288630d8c393442d8036028a0b4c5510a8e05a42978b9a884b1a4c31789d6884314c41d483c904bd1026204825e86db0db44e5440f880e097a201c77b165d0f4e2cc8b510b250ed642381c485b312e412f4227955609a40c386750d2216720e9c69b044e1a3416c81d28743093c1c343858cb619842538ae28683062407240d189be034426743178a0a0d02030c5b900c105c61148171036105660ac83170d5e007c1c242a389ba25b41514387831e050a1c2c521070d0d9631b8790860b169c7a542f1827a1dda161c1dd076904862908120857727c421242b18b46271a151c025103d0a0e011899a84f3156439e4277802a16b2120c00906c9054e31b8152846f15347c2405d87220172111c55916d5088627f83a0842b001c45a4197800e065a109c54515c9) (ReplayFast.packedGroup 6 0x2b3456284db0f6500a624b8023090a003c17e8451103200a20f5c2fd0046121441686cb01e60db40f5850d1352036a3acc1e10b1a2ee445446ff83c2070a109c5a91bcd060e06081830722082c10944fb8b4616a473941838ace060a0fbc39103ed060e0c184ad0ac6157468782f1018234640c586ff0e5a2aac69042f18c6e18e46b7418381820bc42568563030629443eb41838316060c0c5817709f6136e2d48dec85e3030419984ad0ac615741788fc50eee1d62178c4db112e0bc23f7c5a70b5239e23ebcf1d09662b146c947779ce211fe1f881f30eee2c4a178c1650a7a04647ab848500463c7422684b308a6124c23f82f105fa3b1a37fcac912b616a46b6458b8b5236620fbc5a9169d03ce36589e90046121417e836d03ee12bc37f858b01e51c0e3f787d713cd198e242844d1e3a2b5c17e86d888ff11fc7ae417b99d218d467540c190fe159c0bd8333090a12b478e8a97096634940608837158905ee2b3817b00a21b8433185630e0a12140118f1d089a12cc2298703001e0bf440cc81908ba0afc19247038f763d7479e83e5069e0d5c18988851a71198e1c8866313d21b2c0fb8d7282f705ec2b3c567095905ee688870307221b8402c888f0ac61c146d28f1d07e205ea447c391111d1c0e37086630ac63c742598ac51b49198e6cd86e10e0616a46d5451f8b46169c6b1441b8a3e106a281c56b0d96121441686630a05225e31b86391e0d1c0e29e902b13d21b2c1ab83e506261c0c7ae488f93d207dc365488d890a0bf454b87628dab121478e8f9f152e24940b386d4911318dc3198eac910b2b1474346e18c6e18e475846af8aaa1aba34ec45d0d39028600d80a087bb108c1ee41d38ab6074a2ebc3750bad0cb6370832c857b14fc15e4409878a102236cc4850db11a8e23286a28c4f0f14313422b877a08aa2cec4450b3916ce26585b282b312940ac482189fa208221bc54b16a900ee1e2803a862f10dc18b4883827a201a112c285044919362b4864c81ab15ac2428ff9127a07dc06a47058b52169c7554469890a11a22f7c1d10431170e2f784bd0b8507de01182fd06da1c1428681f690ff1214151487b890a1574234c82d0a061b2a208cba108950d5625e88b084ff12142ae835483ef09fc25e899080e70d6403940418ac63d3420881f70412007c30180a30386110c020806908d121e61548c4490df33041548c4890d7133442c89bc90a73c7425d84850e1a214a434c373069d21862d18ecc90bf169c2d18ca48ebf1f1c5be875e90b715e442cd00909d2044a08cc1830231028608e80a08777169c31e83ba8c3f187c0f7485793123ec4524484f8b4e168c773481f8d4211423f0cc9b0b3e32620d6c1ad0fc1146628c82dd1715204e2ad8fd4900f1a2c3f3c20b00b11f5e34889e086970fc41a5476380463c7424284c3089a12bc180876305d626fa00ccf1d090a130c00c89fa8fa7158c25644fb83e6169c7c341699f921fc45cd84fb02d11f262d1895a8f23168c3c847c78ab626aa395c54d065516e647385b904450b2616485a70e551e761af818d200912c6009878480e33cb40389008862b0c4418a835708a612c23c2c01b0f091cee39d87b88bd30d7c2f4478588161fd44aa42c586ee0b123accb351cad1aae1ad81788c43188420e458b85d604a2283c5070d5511e61ad817909b1006600c847909f303bc25742af801a0f1c4ca83a90a8e0abc196445988b218121d0c3c500210c2e10481c284d70fac409419d833a159c2b08e22833b38d42b18e2681a737e42b38e008183217c704856b1c4501663b480c101a615a40ce80590c72383a02cc0c1033a1f7c3b480d30ace1f4c6bc85610fae207c437884f0f92016431c8e1a833b1da406985691ae61da46bc886f01a6158443c8d7081a7360c3b4878501a635e43b4884f018221bc6b8878504d606742c584f912663c8c7908f910a7e35d4137830b1aee0e8461e430b804e063c18587e684d706742c584f904d5099e1ac82668b1716a450385651c1d0c2e1af87e3061638ca135c7bb0a7e09ac702879d06c6063c2c587588f3b19dc3ce47859b0635e40608785109e03046b887c709f318dc31c8e3c85cf3c64555405988ea0162060c7690426034c3b4821310d621a46bc8769109e35c4437821301820b9c6bf87e315863d5c7d885a71aea13e461e47e386be10aa27cc53f0743002479587e51a190b9e6bb819d8ad635ca060c0c101a715946b940c18a7e06742b485671c0a38241ac85a707d613e406983ad0762333470381e716021754705887f018218cc42d8c54833b0b9c29d8859033a215c1ac83eb09f2034c1d683b10c6e33545808e3085cf0b9c2b683a1110609aa1d0ce230b4e19dc1d0879d999e1e2462c42e7866615ac70485a710b2216c62a80190cee1ce466642139af21da46b8886f05ce159c2b0879d10c2084c6bc8d750fc635fc4c3840308da201a109c21315e63842430c56110f11e766bb87c91afd0b9e4378d791ae20b9c434818b1b0609a44f385a301ca093c6ba8d7d0cf63602173c7691af235c443788611ae221ec2b18885031605dc0b682e70f061e7471342e783162aac3c18fb120560b9c6bb488584d2360a441c5a71afd21ee43488799afe169c0bb486f909e35ea435c5691ae521a631b8d8290c3090c12386c090b320dc2b5885890bf)) (q (ReplayFast.packedGroup 6 0x21fc6cd407d890a191454b8d790032121422688530c8a087400f848301ea02e403e8091012e116c1a489fb141617cc0e788a90442169c2d1885f1e023c240378f0a8443025c00c801f08b6024413b80b8812f024403e88830172006400f8485043a120c07a80970f461ecc2d38c751cda39d40378e76812301f405c8019003e1214226845308a212ec2598a970c8a087424180f5092e117c38086ad069e0d5c1b98443088a10f40518b2d03e2016422d80910b4e168c42f87351e01024618987af1e3227947ad85710e6a05bc1348cfc80fb02e400c801f090a1134429845308a212cc1518645043a03d403e822108b627ec50584a50be6073c1a788a907ca024415f8f41072d088603e8019090a0a8c10e80b901ea1134229801f0906025c17785a71c8e3aa46428ea70b0e3a8203ec019090a0a8c10e80b901ea007c001844d10a6114c22884bb09662a5c24b845f0e021ab41a7835706e6110c222843d06262cb43db877b00fa116c15f8f430123169c2d18ea280fb12cc008866709c601f40e486fd012102e600c8485089a214c22884b3152e191410e801f090603d424b80b9044227ec50584a5039e0d3c3ac83e5058a09c47ae4221890a2a5c32280588173006400f8485089a214c22884bb09660a8c10e848301ea125c22f87010d5a0d3c1ab83730886111421e80a3165a07c41bb88830172116c1558221058b169c43042ab9d923b44646831b1d9d08861108ced058a3b12110c6371eda256c39682ab0442322a05cc6171c9e39347288e530c6e02e21bbce871d123a0c74286370b4e02e47b681870c2e23c451e4277890a113422984510966006400f84830f6628244af40978032121422688530546007c24189fb04ee03bc1bb80db069e048c04b8275050e015a177c48500320a8c00f848311121eca162c63710890afe51e8b1084ff0064226870d08ba170a110c3b7184907ae311834c8017002c38e41a39d2a169c751419d8fde2caa0c1c7051d2e169474e4111961e16845a140919d3e39144008c82804b0c3451686488047068c7ce4019804a0bbc01282e3003202442428023092e2be478e8a99080212e425784ad00c615ac2268adb01e61d94349846b0bae196a079c1c3038a0b3c37a884681ab0d3c26082c481231a2c012c025022100a654b84cd0a31009600c8029004901561ed85d2804b09fc2b3802500aa374a012c7d3004a024402a8dcf04d218dc3ca8dd48123015404840c1841635e2048ca6f1af100963e98019090a125c01280551b3d00962b58197004a15ac060850e80330064177801903d600640798055012203544038d590032159c6ab86351a9e34ec6a985a512b61cb417e82ab1865035606a801881230064177809100aa088400c81eb033a024400c80551cc6060c73582bf0c6a05cc0c682fd18dd0afe0798e6681230064177809083d715740f54091803203cc44180190ace1214011849705fa261c0a9844d1e3a118422e83010db2097c08a82bf02ce0f9421c8435173e16b429e838b012207c40e342218ace39a20cec01905de067400c805501aa390a0f5c0f303d5067600c82ef044201542b38e9b00aa00642b3819d01e63be21c2c6330f89088600c822105df0e8c1b785811e39088600c82ef00320154110850301e63a5a110c0590416006402a85031d3a3a4c31b85a5090a0bf44c38c7f0f8a3a620cec5db0ad607aa0c1c88d00331f4c7e780010032060c0a382e90972130424284af15b60b64329801107ee21a20c1c0551b9d006600c8111028e3432088c0551a2d034e12786dd022100667e78183003206741998221095a051c06942218d1618dc1348795028e380a0cec87f028e37d200cc48f00aa39a47258637090a125c234855d0ad611347318e4308a609a4589873d0f2a3c646378e6b1266082c2cf8019033a39920c1cfcf091e0884403818303e6123c1b686390b4a1e547c38269031612b42ae81471c590db60a38d84830707cc02a836d0c7216943ca8f8704d2062c0c1436d80aa3752110cfcf06da1a2c0008485028e0ba422684c1095e12a434a82d9044210f41a7436d9f9e123c02a887f1d363a0431b8485100e3a742d2846f20561dfc2ae8f1d089a3a4c259845314a6279446d829906ae31fc0e3841f03e20f940574225873616520c1c87b1de503062db841b0ed501562b380c10fa601540c1816506da1214011888d044a3c7454b844d0a3e12cc2618453095e2b6c01b876306e6107c1f2839f0f9a3d5c79e8385081a3ca431b8d42881b18dc6b3438580aa1f4c28f853c86db060c1b685530a4a015417880551a2601543e981f70f650db60c1802902a601543e981f701820e443d98d3f1a8a350c6a086f904d2109443d8d3c81e7158c2428023081a03ca173c2690f7d01562b387d306da060c060816500aa08962a7848500463c7454b84c3095e2b6c0ce888d13f5067634686e70daa08941c240558fa60db402a85a30b4e082c717405581820db402a8333090a12b478e8a970966124c0ce405586da03040c1863f090a008c78e8a97089a148c25984c30ec6117c12f800706e60d3c1f2843b073e01543e7818705cd18fe1b6888d06da12140118f1d152e130c28884ae8a1b07c437f436d8ace0db40c187d3005203046da8a13092707cc249863f0f9e045478c8f311f3d0db63e98f1d0966) (ReplayFast.packedGroup 6 0x15942a042f9952e26f4266811d10d6120423b885b05f106ee0dd85eb000a019c02c41bb8d1606ea1fbc60912c10f761ad8a97060226f21edc6370c723bfa1d1c465089a119429f86a307460a42077c04301dd0df680b87368643213c5b98edc863b217c3f040ef81de396a18cc3eb00bd00ee01d8591046d0bb60778e78850314a404f412189fe048211ac201003a157c398869904690226100801d129e071c04486990abe08d615382eb05da184416887fa844b1fe42b2820d003a295411a8b84843b08942cb41018892074a07ac101050203f2077c5db017d027604e8320817f010c05cc0051b15028600283a4813f03d44d6406780ce047405f83dc8087364c403804280f301e41d44043813e169c1f5804301420df418e85dd03ce0c640778211045a343c05c86390be20f6c472821c87b7169c1ad895100a22bea05cc8e5017103be1be85a707d61e241ed8d370c7203ba18ec37d0b4e0c741edcd990c72207218ec3eb11ca34d418e8c3086fb366431c83eb0b4e26e41d98cb6843b31a463882d5102631da05ccd3707ea02e463c881314923e641ed40ef83aa30c204fc0431b1a0ccc1be4043843a010c0778d990c72169c1f580a10be2027c4098d8e813f027c6cb42b186b606061d98b3e813f006c1f583910666016404b811d08da120428481f1135a246c04f40ef808608741c882010bba016400e800301420c241998011017f179c08e810d09fe178c05f841480870fdc10e80a10b4e0fac1c883090036000c15882a91b3218e4499853d1e463d5c02c85f1066e0cec236835703021ff41f7886701de010c26e846b09661f1c5cb8cda8563169c1f583fb0c7214f47d8902b1eae292463989d105610fee739831d18f10fde00e8003040208741c8833307ee0aa402c85e7023a291c2f18113017e19bc20a43f78722028418483330022019c6b8412382460a9a10ec21d1b190f6e73f8b131c91028640380a082f71a2c02c40a1814205ec31c8e5482f735c4162846507de05ea162c6330c7239f20bdc15304fe0c1431b8e6881430f6c0508d8902f6169c1628d0f103a3662162c391058902861ed80a11b110f763ab85e3071f10ec2694067823a3cb43ab85e30876019c20a84c5201102861c880a100b20e3c68783f71b310e3e2d383eb0bf600847bf83dd164e0e3c61f87e31b1d0fde6c382d51b2d0f766c88815196d02861c880590b4e0fac0508901012d02861c880a0858b0ccc7ca82c507dd0f6e6c68333043a0df61d28d70843b01c46b840d583ea1a1413083c5043a12e406a845d06fa1caa1d2c4cb100614c435a841c8747128415e439b8aa2119442e89870dc608ac260870a81430074199894f1efe02820ddc01d0e62080404481c30d32051c2af82a705d60bb430882d1037607bc05d85e2872f2c9c1c7412586b604921c7c11b0031031643181e7079a1774062865c86f30ea41d5853110fa10721bbc697066d0c761d88a56833f19a41528673134100660cf855f003106463cf81ef038e0bb415340b99c9202e4738407b801a0f5c18e81e70bba064403d40ef81de11ec3fe43738c4e1bbc20e434f822e1d3404240a18c86080405085e7023a0254337891a86370d6c13e42d59626231c13b407180e20b52177c48704e6193c54382ee8627114422785190d42139c50c430188da141217ec0210022000a038c4cb00e24022177c4870c990b56265810d90b2113a038c071021a290c1d2847707f507560ea8a4883d311040f4814e859b18c442642c59e5a0ca422e8579014211243f642ab8ad2008413984870aed0a8e2af8fd485131d1c7d187bd0f9e1f92050c859023a0c84089832b0a52291c0504283878a146a13fc4cb10b909de1fa870e83eb0f1437181f4806f117401b41ff83fe24a20dfc2db037d09c659085dd079a079c2da425187921b7a110c9c90fb5087631386ef039d07fe59083cd0bba218c0f3812f0b6907d637283d881d70d64075876682b30d7c41f412582f214f207acabd029d02e669b80b918f103ae55189e481ab0fec064c3c9074d02e61fa81f30e0d00ae6f48ded00563782030c18f06c6200439b80310afa01840fa843280ab186402a8302814f0fc412c40a587ba0944096407d96263f2c1a540459b9e16946ea401f96b2150200cc25d03fe254a002c4850032007c0228005080a25a41a781590899001603e80051af101f6022807c812306e40ae404b9936169464e404581220064242801f090601140c0804a8123121400c801f080a03ac06a896880fb024400c40058722001418480f501710016002816501ea01f400c801f0906121408e8f2d0ffa25bc144827505da0b5416680a7012a222c1fe80c880fb006400f817b12b235d2025c07d1e3a11343c58ad7069e04941418f9f01da012c052827481eb0064242801f090600140b28181072203d47954181823a3cb43fe896f01da00f413a82d5012905ee1c8805881eb12141bc82fd00fa006400f8f1d089a1e2c56b834f0a420e3c1414091823a177a002c0910612087400c8005012221fc2428391089a114c22884b301ea007c241807d030628240bd87b2808b121448a850f0032007c0019021008a060404e80da81230e4403e8485012202e413f8662843b0e4405cc07d090a006400f8f1d089a208456b811d0601025e3fe896f0512183c13a409185fa)))) (q (q (q (ReplayFast.packedGroup 6 0xa42033c55111221fc4033402b8056343a09fc5a1027d00ee17182ad0cfe0f1420486c90a2a00ec17a8b9c84570b84115407f8a9a00341eb892903ce0cc403f85d909d20adc20c42ef87da3d72170c4070c32150c30a88e7095623341e48b0b084108ae1d58025024f1404324402d83ea00b2015c0050056362a074c5610a8203a41a8852f077a1b7a074c45d06461b7a016c55108ca21742a0822b0dc60af407489868057010c0168127005635c20d0c4070755061630c8626805b00b46c6403f86be0612016c03f0086049c3ec87e7005a29441f680511b22289c4dc83b7001a32da01fc03f041635c201fcd8d0b16005c6c38127008615347e484f70342001401f8d968343294400b8d87002e1534513895b00121cb46cb861d1555049e05c8807024e1f6402141279b120684093802d029b051c5c98dfe824f06840938e7f0b5239a40a68e01008609fc10385590fa218642a184bf164e200c4db841907ca101c1d685d304a2295c2dc838318ed0536737814d1c0109fe1868865080e212c21341f788960e0c2538222824f049c0d08043133e09a40fb8d8d028e35c211bc72d014d07de1f685a91ce20d641b08a6b0f7207c479e85dd102e337a01fc3910c3207dc1d683030ba2079401f41f7944625443e783571e321dc20d0ca51034202046fb81471c95068602181a10ab21da20d0c1a114a207dc0ab82e9099637f20fbc0eb1cc506865288080824f005c6c340d78b520202067c62f010100fe20c851d0a52105c012403b846e1bbc01d4017807e005c0368042814f1edc067402d89f639ac2d08e648057132c01640178056029c00b82ef1525029e01f802b01ae201c09382f1014e344c00b87890c5a03d468b8caf0e2a347207ac1f7169e16946a940d78056005c316805101ae18dc31c88070a8215a46f940d7807e035c4038081109a136a06bc03f024e016407a80a71b5e0e5c06b419b87ea373a06bc8071b9e375406b8dca824f01b4093414d90060ebc4db4127829a00fc050868b1afe361431c85a50ed2055c093414d814e02846ba40f581ea18e431b802b002e201c54982ef1be503d601f80a70056053400b819b0c5a03d439c88070b5a37846e68715198503d600b862d00a21ce440385ad01ea0c0466283ed04b103d61fa89810cae1eec2f8849d197e0d5c4068dcb0772068407a419b9b66005c31687891b5e299465d83ed1029053601f80a70056005c199862d074a35d400b862d100e1e246bf8d7d196a20a441d8769024f157c6bd411b9502373207ac3f70b8102be23084c90d66141c34e40a78bf600aa046cdd30c26374203ac3a306ba200a016c3ab0752101c1a182e1078500ae046802b005a029c01f80f5023602bc689835b024e09f431b863905e215a43e88d690762295c1f58d6d0d0e01d40e488c4824f0e440fb868f123902be08d8c3b0c72213401080ae823730b41ee8d1281eb0234015802d0aa2261c232874f08da029c4de803f01ea18e41788c3b0ad21f4402e83871ac103d601f89030c5a3472046c0a70056051c68b40759ade21b46b0402b805a029c01f807500a2082c1fd802b05562b344268ded189a36d42d4831a805718ec2a88465060a13dc2d485a30a8215940154075805a029c01f8051041601d40a38dd50c7202341fd8dce811b169407a407584fe261c232846d137a0c041558dd507b620ba02ec69b0cb2049c5e0402d805a01d401f8d1f0c66093c68b880700ba1eec7b9814503921a1c4268d1c80bb01b40fb402d807e029c016808d049e18cc403884d07da01d4010862d00060bbc0cd805d189a36d442b8dea80bb008431685a90b460174655814d164e046c00c8f048337008431686331efe37b46268b05198a1f140cd8dd9072e378215dc89d1205023601f802d00a2201c08a808d00da37a208ac6391be102362d3853d1f62023462782bb1b6d02362d3853d1f620cdc236895b0cd609ac25983ed144e1a9c6278001001a0c946638115011900b601f80751ba2311c403802d060301b46e7402d87ea18cc1278dd50b4a256c29e87c50cd61dec7d881430676061c016808f1b9607c42e242fd86b610aa03ac0a7007e0c04199807505f90d761f2835c8747132c50689da86bb202c3d74301814e132c05083a90a6a16ca17fc5430baa0c0c31042bb87ea2922053c021014d03f63558aa6815f18b461b40a79a1a18b401f80a71afe30f42d283f50ed215a42af8d83101e35ea053c8071b0900fe0028d15007e001407e88071b7a372431c85a90f12005c2fd862d1b5a370c0538cbc807f03f4002803f1b7901b6010862c80bf017c3ea87c0807f201c6e485a90c720aac0108dc7000618b401f8dc307e211bc7ae80af1eae12cc0f8806d1efe17746d682ff1b8101b66228cbd002202ac02f885d1b82087c036811b0186221a07ec005057635dc03ac3a5136e132c29a868700ea03f215dc0050602008415d4301814235da15dc56504062e4415d8a6108e50be61ae854b03fd08d62d285a7193908962d0859f19550836006854d10e506ee1d983b119b9066e3e087430f91064e338802881eb36bc18d8c4681131144180844e80cf0e8c2a04029811201640dd8067054600742668029041a159438f811d044a29840cd80f4805300a417c40678bd606ec04480050326253c033823481131a2c0a3808887f7) (ReplayFast.packedGroup 6 0xe9c1d483e50966045c28d806e822f18cc17b85a10dba045c7d88f210f7624cc14c833b067e1ea47df87a11e32071c0e2848d0d8a07c40e484f302de3e1c2df826904ca08ec2ba84710c1a192a089c0350d16014c31985ab07e601bc17b85a10dba02141a78fb11e4224cc0e484b30f523efc78c81c3038a28fc1d585310b7a07c414c83e307ca17f438d816f1f0e1b1c268852709da0cec19f8269030e13cc246842f02ba1e4c24886b680df16ac6dd8c53024a01d4234405380a614b429b83431b0101961de85b1065d014e296841f0a6e014c1a18d7c80a714b429981c9075a14dc042800f015e0d0c6c2403580a201bc01a8dc51ba201946638db70766014c6f181e1069204e468f84991bb5014e6db8cc70b46044c79087ff126626047c887971e32014c6f441138c6e0e8c6f788991bb501be0288035198e313c6e28dd100ca36dc1d984311f9237bc13481eb153e376a032c03500ca11ec6f14065806a37442d1800f006a37146e8806501023cb468f4065822a082c6c04035821200d2029c00700a609a4555816f030e07c40b0824b143e0922029cfc91b721e441a48d20806b0144032803500a6370c6de8cbd1b5a169c31983b3059226e47b68d151aee0f94259811280a718cc0298daf188e373c1ad8d79041637542d2827c80a718cc029806f036e0ecc1ad8a57102e06041f6902b1afe347429e886b160a37b20dbc84d1b6905666d982b11bc101be66282fd1975014e6108c430666313201ac065006a31146d68fc91b8e01bc54f8dbe806b014c032821905120c2c31981b704460b9c01a83ed02b216a41fb82ef9aea082c6dd415987da07544c282ef137205646ba846d09660eb46d8820b082100d66898d0d06b63f2410588171a42348c81585a900690b9e6d984011a35088e6218a9f084906de6108cbb195e0fb40db8cb50b52082c665421980ca088a054cc21013632ea032c05306461fa4007847280a707240f0805300ca02a46e68db31896330c6f082b11b8102a60548dbd197a08646e4820b1aed02a631980a91b5e32fc623811b063d02a62d18f211f2212b404d8db5063232ea032c1e100a607241738dcd1b66312c6618dc107660d6c52b806507ca0fb40548d1b029e35f2173c63304463f2454f82e68447088c144cc471f92374c01f8a9f1b95088e54f86330b4614f4815822301363f246d8803f1b71088e6108c4314f63122029c1e1001e0cdc0298dcd1896330c6f08dc10b4e0fac7968d1b05121d2a029c33700a6003c0f086330446370c6de8cbd06423c841db8f9106960dfa111c633001e07241118cbf188e373c501838b1e5a345c1fa874a844718cc00785a3144e129410c83b71ef6088c4d984b3107a1b6c40f4053801e077419881e10392014c6e68c4b1bc237046eb86330fc5014e31980530952370c65e881b1b7d014e0298c46895318cc00785a31e42289c7c884ad09520edc7bd8993096634748048d7e895b308418c8c4c80a7372c6e7818d00a512a666287e319810cde4488336894f168c53f44a59e5a32ba19bc1e1066e312c6e08dd7007e125e7e48de4866f18cc7e4833705cf36f46228dbf1b8e168c17343378c66003c19b8dcb0b46020420ccf2d1a310cde0078419007e06341af8cc91ba60cdc7968d20883318cc7968c47185a168c040412f83860714167821104521db2079c29302b902460f081c50386153c3458091013a03cc1da88ab1635027604e80a081231a2c0f0854f03420944048852710062c9c20c88ab0ba5027626589b7013a200a065c4b1019503ce1d5854f03c2070c0e280f3025e07e439140918a9e078407b81c3076a001c0fd82f30eea02420d0c4c103410d0e26583430895124e0a38d74891f001c07b448587de3b0223dc00f0aaa11ea241c549153d11ee0f0867d064611ce3a283e104b502be2aa80ae88df051c3ef446b8966022208ac633022911a66c285a11af9117e6c28c3d1afe03f46bb44458a7a055c3558c4886631d243b083308883006c086811d0892172a21dc6310dba168445744398c62035a219c41b1b8d10c66f48c4f05623742212c3b318921264616437f9e5a3452197c331065e0dfc1e141ab83561d7c09c43279e5a30b2111cf2d1a4502be3ee8283015e0c9a031c4870b95013e0318223009e1852210c5591f75107e1e2852c883b003c3ee42818256371a089c2810225106e24381d2882f092c0ae41d383a6114218fd017063d027e04f8441029d10564ba8979074d10361d886c30f5e1ec47918f91100a22741ce4225844a32a42d28ca4874b06341d244099c361684709411f874e181c21f860481bb120408f80dc880b38a42d08e2088030fb41fb43fd940e35e21fbc3b314ad0f7e31986391959075e16d81d687bb077459243d78b9e0f4631585390a522ef440843af840a075a1c7c4d5071e02520ebc1c703ae070a1d2c36308621bec40b43a387660d6441c889d1eb508de1238236869b091c0f54237846e0d321b5c48706d50e5e08e801b01b10e1e1e880bc870706341af85e086bb16644ce805686a30c342858864866f02ac39d836086033cac3c2415f82c2057c12581c90601075e0eb82a104b90cce2d38714857f0c2415f4323801e1aba0f4c52f03d10c160218e5a8327064c00b40298052005a180c63109d5089e31b8226856f13941ef42918a7e)) (q (ReplayFast.packedGroup 6 0xe442d48059164e04dc0ac81f1040e06a20d5c00b072216a402c8b27026604dc1d981a582b207c410381a5035301440d48559125606340e485b906ae0c444ef87af047a3c7a0d4c5a91bbd06963da8b32831b20ac2e6830282b3002c1c880590b5204dc02881c3038e072415087cb1f92377c09fc351084e219209bc00b1b3104d600282c681f304cc2d480f900a23f246f940f9826616a41c8800b0cca09a402880591b3216a46dd89ed18a606241a08b4b04961afc0e4885d08ca1d3c4c381c51122197c07c8477052a2b8c06c41338b4e136a08fc18b023d049629f8b5a8243101c26383aa823f0624647411b881604ca08bc1c30c0a08cc08f411387d62cea086c3a9128a0e9a084c00d1e5a0aba07ec465089a217423b80fd079e0f2a07ec72b06f6160c38b86eb176503161ec8261050607d406a83728133177413883cd10c62c84270865d018a02ec04c403b86de00ec1308467055903be70785a51c1102be6d285a51b5502a6186861f0c05021e00582ec810b21e468a404791ca314a01ac20f05a20252017cf950036043408e8121097a172c224847704be00bc1ff81e90b5e0d9c26a832b145a14fc2ff40339106002c07788910fe20daa005c00b0e4a00d40058165008e00ca03ec11b1b5901be0fd8832808f154c0f08117038a1f443458147108e0bd417987750dda095451c8589037100ce0028032807f20a42d08dec8067042401a8033028e35f2019c03f00660c2401a800b0aa6011c0378acd006a002c0a3842108bd011e01f8033061200d4005855300de2b340238cbd188a36fc6e483b90b420df2023cacd006a11142d0807c8067042401a800b0aa63f24332803f0c7621b40428dc11bc2312c6eb835b031a05e43c18809008e17a42bf85e5010e00cc5244085807e00d400585531f9221b4184806f028e01f431c845e80fb0c246e48ccb0772044a01fc035001600fc2498034807f003c057802c806b001403e80351b7a00fc00581e101fa04d46e98d7904162c9c1d781d71baa345c16a8dce80fb00fc2c6803f001601f433d808480fb00d46de8dcb1baa00d431c803f001618ec20e8daf06b2029c13e872d160a0234134850d02dd01561ac85f108560fb468e4035806a163401f4035800a00fc0058035010a01f407e8055024a37246e38dc308fe345405487d0824b00fc0f0807d0272002c01a808501fa01542a981650fa202a409281c3038a07c416782110532069420b8364824b33246dc8c51056237aa054c1e1026a154c34481c303f2081426b82550b0a174a03ec00b007e00d4042807d197a37246d683b30c720b2a03ec03f03c201f40e28299038607c400380350016154c0b287d10152046c092866504d20d942b6816f049607ec2fa87830e5a05740d9865f115240ac0538453075a29e41874125806a01f4003803f03c2070c0f880a90236002c0e282cf0aa605940928fc9042208a4116815d0ba619541f741259992377462883a51a41046e65d8db11a260e0c62140a9807e00d4005808500fa001c0f081c30fa207142a98165061607e458f856d0dda135c1da82530d3e110432f407d81ee00fe002800b0aa61bc401f8dbd197e00d46d7803f1b9a01f4054800b0aa62a7c08d831f0212311a054c125000a00fc6e58cbf1b9a36f403e80351b5e0ee441280c1094d01f601f86390182375201fc125000a00d401f8cc31b8236cc0548dd70766002c2a98a9f02b23784625800703563cac6f2807d1a3502a61d9835911362cfc1f283ed1bc235f42318d1a807f00d401f8dad0762168c4f98637050100fe00585a30aa602a454f8137076e04fc00381ab1e5600fc6da82ef1b720b54689413f876e002c2a98a9f0b46226409f803f807e2b444f9413f9b6a35d41778db90cda0b542368d130882113209bc00b0aa62a7c65d8cc507620fac52b8c21000e06ac664807d094902a6084800b0b46154c05483b7027e04dc7e481a91b6a36c4621835f167d06a62d1803f081a313209fc5a30c6e09a409f89f31b6104fe2d187bf08ae310a09bcdb91bba314411b8824815332ec6608c2101520ec41a6403f87620fac336803f130104d62a9825303520572092c725001503f62ad87d0812304741c7405583c2154c30c830300aa1d64290843d104e0092042c1e1086e148c223813480eb077412a40538c720aec09b403f95460dc201ac00f0fba002e002803500a2002c397825b0566126a01ac051007e00d40b280531b82078404881c3090602746bb4053807e32f46e280350b56014c6d683b900de372404281c9022e0ee46e28dc905ee40ac1888357010a07240e1834f096618cc09f84530b4216ac6228d7706fa0fbc4018dbf0896371c567846d04d21c0a037c51b099215041d585310e421b5c15b844b0da617e434182dc80a7003c2968533015e0eb40e480851b9100fe01a8053007e36dc663803500ea378c0378109189d01d60b281e10122070c241809d1b0101be1dc8a5707ca200c6c0403f8212049401a806f007e00d4029807503c2120c0e181c5013a07c4423877502ba061c3198f8708be36ec2d28db480eb36cc62580751af900fe029863302ca02446d98c4b1bce375c07e803f092e3782037c10900dd04963458034822f085400381c3038a1d044b38162822736ec6ef889b07ca200c6c2406f806a014c3198113075a) (ReplayFast.packedGroup 6 0x1a943b78592811f00e40c98aed00e301240c9814715de012407c8dd480b70bec01c81930422016c04785a700e23752047c05b0072064c755807101f23bea02dc0711609011600f803903262c9c0e182db0092051c0224039803e00e402d81e10915016e01c801f00162c9c0f081d7009202ba01cc039032a016c00f800b03c20124577405b80720a1c149805b003e0e5c19c81e1097e036406f871908ee103a02dc01f00720a1c1498397032a0bec17582110dfd00fe4d688f7104500e617982fb003e153c19c81e10dfe01240ae8253050a0a3c2e7889501b200e401f8b0d00320f4201fc00b15dd00e600f81e10a9e005438c85f7025d008e1f1810c803f007c3458039003e00fc01181470215011e10189f1008e071c42582a6804706840114039800e007c01c84d900b61aac345808f028e1022047c01f0d161b8c234803f100626dc2078477068501e603880a080b7001400f868b028e101201fc829007e3782020c785138607641e3800d018e01e201cc00b003e1a2c0a6401f803e030408b401f822e007c03680390092133a01cc039003e01b45d385a30b4e001c0ef81dd1a02010439881c70a3e07c405580050642016c00c8f0080b7001c1f6835f011e3f341b04041822e007c03682a5099d007e00f8117041604e201cc7e7022d007e08b800b110603e4732859f1cce04cc01540078072007c00381168073010407c80388083010401cc039000e007c577404b838a071c0f282da8083002c020805b013a00e4003801f00b22c9c05d804b05b616ec0d788e70c2a1a944ce828b034a037418b80248177001c6e5800b008200ac0038403013a27b46d78005014e36f204ec007027d00e60038193013a07842a78733161a00e204ec01f000e01b42d6404783261a1c10181c70c8215945c78680800f007c0038047032600540ef86870139011e003804701ca239405d410b9c1e168470340e5800e163404c804102b100565d38b0d03c2153c0e181c5068a005426b819502ba094c1eb40158a9e07842b98810800f001c072801501ef2c340d54015808e310400381a101ca094424780410029039600381a1008e007c01180e50b4236aa072c047003e001c0d080231b4502ee00f8c830b42321a011c1ab0aca1a1c10181c70c82008c42582c302fe109a003c047003e02ec0038111013b144c00f8224800f011c05d801f01ee07842a780070386071404e82cf054e1dd415c815d10222eac1df81cf03323102023c1a70016060c0db83090082016c17180470b42046c015801f0a76370453981a91bae18ec127855900a23f242348de5100626dc13483f9075a0f8c072835309be061c1ae846d06ae042c3a841b791ca046a0d4cdd70852378a0d3c1830236011c2d089ed1b65060e005804100b6046c0d08251002b051c00a416382c616ec0ad804b8096071a0b1c27f02b606bc115415b840e150c0df81e500de07120acc2e305f22c841e681e7080e0bfa08dc0470b42312c005805b008200ac08d815914e6068412881471102315c1e2845d0e550566005805b05c6051c62c411b8236051c62e411b8016016c02385a1028e267c62f40ed80120b941e1875480ef1dd412b4015802a11dc27c40478016010402d82e3003e00ac6298dc9008e332c0d089ed1b7629cc6ef855912561afc0288d851f92200c0ac8df307f2379c134835303a20fa45a58357030e0d72023c01f008d016e03b85a500b601040508d7e8177064c00f80ae80ef016c020801f0142361202dcb050326007c0c180f9003e3752020c193003e046c0208045830603e4022404b90ca0b4c02540418616072410486990ca2010408d8193003e006c0b182a110460474118825d00b607bc1c789ed01da1ff444a846d07ce098c43280bb02b616a403b415b8326367c6c68dcb1b7a1d4c6d740bb8236064c00f8cbf0b5203e4675405b80b602ec0ad41638236064c00f8aef01f235e208dc01f02c6069c065865104121a64091811a834f069c0388d7e834f01c42d2801f1b09068e0218e6082c71e1400f807115fd056e00f815b0b52168c61585dd1951056e00f8c9d184e16842ee8c98827f007c5814117894e084c6e640779baa36ac6cc8dbb1b92377c1d987ca8097150c7e4813e8073007c11a804b0b5232aa011cb8f022d007e345801f00721f9c0058023000e069c03b815b0b46368a0adc00b1b3d008e01c87e70016310200fc0390fce056c00f800b0046058c122813882c7002c1ee81399c0e168c6bc402383c2070416d86e9175617d4578401f8fce056c01c800b034606a40f0854f07c2001c09c802302c6007c12d415b8fce0a7c0d981b7042a056c2a9825a836f1f9c01c82a50016315201cc7e7174e00e40d98646807301b43f381950a262e9c18e833903c2153c37f81c502ba00e41a2828d0a5615ec367831283670a7c24a41ab8bd6005a0d4cc7f0b4e32120d1ca910345069600a80db01be0b5c0fe81af04e90566265825104f207da01bc037089904d6005880681f303e42d3800b1106364c0058883026904de441800b008604d60158391026708243d6805881f303e42d1821281f303e409985a90722002c09a8051026e016459381ab02b206942d483ad072a3f240d485d50c12377c0c5858e835307240f38cff1a1609a45c141598b5205641d6830303ce332a0acc56f0016))) (q (q (ReplayFast.packedGroup 6 0x3f657980050fa203f42b6412f83da071202ec81300b904ae04386b10e4e2172043c08708ca0fbc20e8028810f04ac0438daa81933d1c064412b8fba003c3458465137a0162043c4650016021c4de817a810f00146e4808708ea314a043c08702530624083408788ca154409487c30016021c226846d10822a7c7384129801611d45798c531b321cb40c48aab1be502f63c68a410179049e30282df0c05034e0e181c5053a0b6a003c00701a5015600380548243001c4a3411b800e0c7a08cc00704cd033e00380ce8103001c0404117800e09f2089c0071eb504460038384821b001c27b410b800e19da083c007023103ee003875c819b001c06640f9800e04aa07bc0070be103d60038a22815b001c05640f3800e2e5a078c00704b103be003817681d7001c39440e5800e285a071c00713710386003895a81bf001c3ff40dd800e1eea06cc0071e410356003839c8193001c1cf40c7800e16f2060c0070b7d02ee00385ec816f001c0ea406580a20684004830100ca0cb2057c007146102ae003831a813b027474683f11d2102761fa83ed1d2d02660218e408123001c449408f800e279a046c0071f0d01f627a862480971554025401f803e005400b407b800e14f2039c195051a0572037c0071265018e289801680c3157c0cc80fa80b7001c0ab404b801e057a024c0071a26346402a8d16804b3434003841d003e002c6888005027a0124010804508b60bc46898d15195e0ecc01289f71a32346c3898b0d170e044c68e4049801634442a98d1707f60282022c29b0ad2012200fc0051a2a011468e801f109a1a2c68b401f803e18dc690401f803e005c2b486330096154c024404b803e005c2958569008a1a2c6b58d551aca0fac0258d410762295c61c890f13d635740f88072809715a400b8241055501260cb82aa808b01b400fc01f1a21009600380ea803f002c441802a800f0094003801f0016016200fc01f004a35ca00fc04501ee007a022c0450092001c0258d9e8093064c0248025000e0ff2027c2010385012e003802507fa201c2d380451b4a012600f854f03c20ce40128ba70386071410081b304da013c3ad404581f2001c0128d788077150c0c640398de2064a01ac035054d001e345801f008a00ec00380d5020d001e022868b004a001c01d8fce800f016c00380ef0092002c26c80388093001c02485a51c461aac70a4049800e386c3558e288077012c00f80450d16016c04c8007004e004401d80488097007c022868b00b60264012841f0095016e00f80150325012e00380270022002c07740458d16009400f8007004e011c3c2804b0c1e0684128812908ee0114000806310a10116345805b0096011400f8007004e1e1401582e3004a011c08380031aee35d4355877909b21c240304045803e001c0138045102605c413f404b804a012c03d806f000e009c3c2805b00560b8c34580471aee1aac3bc8061030e063c0228da080f7001c0138785003e012c0008107004a35d2037c025000e009c3c2805b0056136435582e31aed018600380270f0a016c015868b004a05040e48060808b007c1708045024e0eaa030c01f000e009c3c28159038607ec06181c5008e000408382e3108e0bcc0ad80608097016c00f8007004e1e140ac82e3004a000c03781c700961d6c0788293052e1854008854d078a0f641fc8221081d01be00f806f0006001c013878502b2016c03883f900f60ea40b380d901c2128c16c407b803e001c01383a080e306f41d383ab0b921162037c00300b6007c00380270f0a05640e1807b0021016e00380270f0a1a2c012801f0a9e0ce40f081c3038a081c02d806f151a1c62037c0d901c2013c55a405b803e07842a78007004e04c40ae828700de262a027c28f01e500960a380248093031400f4045803e150c30c88e706d20b8425580c88073068c2d28304806300fc1188822804b013c012801f03ce00c407c8cbe8063016c00f802503b62c9c0278007009206240e489130ee63c640b581f1038e0a840f38027007e030c26c873f169600e4022807100620d5c2dc81b500fa18ec00381891696007c07c8269011901f60038189043e08f443a4071800e02ac07c82690fb2355a02dc01f004a076c0278007009206240e489130ee63c640b581f1004e079c01f888301ea03e40498b051df5012600f8039005601240cf819c809f001c0138039008a082c5774049804a007c0f38007004e08240484045855600a2012c1c300920714150804500b600e40388025038601ec10482fb000e009c00f815901860b8c0c9804f00c30e2401381b51a2232e46cd861d1b4202ac1b18876809f012400f8b270a8615643e8818c804b070c02481c50542011402d807100f604841718209003e056425f80390056176c0f88b27000e009c35e84d9049a3ec481580610a8618642ac818d009e0c0c352886d004a164c1d683c907ca02dc1ab8315067636b2030c007031205ac3be879b1ee6009c030807c80f7007c2a683c501c60f62030d02b0e7e007c2d580070d5601846df40718072011402481c3038a0a8402d80710b52082401581f1000e023c26c873f2056001c015818902d61df43cd8f730d7a0934127801f0b56009c68b8dd1151202746d7807b197e02ac0028dbd11221e746e5409d800e176c00f85ab00c2372c30c85590606) (ReplayFast.packedGroup 6 0x2fc44180030316003c0a1877b002b18e408a802d000a36ec0538dc8801f08fc001c001001603bc05f4001808e005c0008005006e000c00a80191b6235d46d68daf041618b42898dbb1b6a003c6214019808e256401b40178006008400e80370006243c1518051004e0aac00c400180a2000c01b8017054600740008941004e09cc00cc03700060664151855f00a22e9c00c821d009618a2013c55f004e01ca000c0010f49007601b80610005005e001806d000a00dc0018015002e00741a4845b007e35dc6bc8151196a06046bf403f800600dc00e845b069200fa00bc003006e039c00b80050006005402a806300bd015603380551b7a34541f88dc280ab0c2402a819b0091005e00180170c6e2b341058d8280cf03dc6de80f11979017e6e58dbf198231241588dd88033000c01b8ba7033201d400c404b8a5e110c03e40478042000a01bc1930005009e2a4805f0e222df4312400f8c721f8a001c0051b3a011c6cd8083004e012c00a8d9f00ce025c01b844f08a2000c1ff841308f9000e227846104120c2c32882b5005a01ac366801b0006028c3fa800f0652145c092854080d71b4c30285c70fed00de448820b04120c2c32884b30da200dc236809907ca021c045806b08590266064833e811708241858605010e08cc00681e7017900de368844d006e043c04583ff010d025e0168da71b5618c4070877b00f63ec406c8fbf009600546cf808300ce0c2c0e486510532082401388911b420d7c400812108da1144259813b01d6025c37b8103010f18141b3842c810700546cf8083010e019e01680671b4d021e0238d9a80cf344403384391b55020e62080471f2a366a027c09f0621011e025804f1a22194418582b5041200546cf80470ab2020c0438c4106920aa40548cb907ca03c2043c5591256021a041c047009615644958da7009e344410480151b3e18cc05b809b07ca0c346d14047808e02ac023804f1a22012c18580151b3e020c15481e71902115c6414083808e01ec81580151b3e36841ac88171971011e04183e51b42013c688804b0616072400a8d9f06b2011c04e80a701121dec2598801013222b404fc7b11f22035204ec0151b3e013c688804b06b2011c04e82a918810276328830b056a082461183491e56004c051851709e23f2431b8ce8813300546cf83b1012e335c0f082be812f077c0f38e44810700546cf81191b41013e00a8d9f010200546cf83ed0096046400a804f041635ec2418058809f1f64370404b9ae6082c6d58639002a367c4268da4808310a46bd4015828e00546b94039828e0102012c1a107821b7a011c24f015d007e26086bb075500560c98025002a007c1058022804b01441fd8051032600e40828024807315042b4868b0106013c178402590fe064c02880390a262e9c041804f0d16105406180a1004a0fcc68f80dd101a34a40258d4919662adc6a686dd01821224063404b9a5603743cd80df0f5632c46968c2f1a5e046c305835f1a4e15f40c3804a8107064c04180a1004500fe5d38201007d013e0c98ba7009d017e0ca855f00bd013e00e894f009e08040a581dd0c220e640be4045800a031200bc045002d022e0068386805300a404b404788d6044a019c00b026a2942017c02d000a002c16280330f45007e0f0804f003d008e345808b0106041402886f1008e005404c81950c8e00141bc81ed0972008c297802f12ae3eec2cd8175147205240e1402f80a2022c6ba802f000a041402d409980a202640b080010c22005402386f10a26022c0418105000a0de44df84b9004614bc04e802f0a82255c148844906490276082808b1aea001402dcd7700b635ea04cc09902aa1e9204cc051076a1dd40ae408b801e1e92043c6331b4d01de7d8807a80cf00b468883911b4e00140678da9090e219c0b484b30c6609ac6d2405f8e221652017c95702a500b61cd898708ca11dc4388af3005e0c1c0168077010e1ac400283d504be27b41e7843510ba1074068809f005202646888d9f021a02746718e8f00be31f2017c02d15e61544232885d0fd60cac27e8029093e04c41cd837b04be12f402c402d80ee2bcc04386b108ca1d3c002862d005a019c6cf820d01fa00bc688810d1b3901de4c380870d6201dc033889115e615442328ad50d46217427e808b0ca20c2c104884306ea171c3728604811704ac03b8af3112215442328ad510ba13f423a800b010e1ac403386ed0d460014015811f025e097c1e7861b0e561b942ea808b03920bac213860503e21e1c6df412f8d62154424f84a10656197c1ba824b038607c47d7412b80ee2bcc448885d09fa1a8c04386b100ce04ac1e7870a825701dc57988910aa2119456a80fd10ba13f423a800b0fba021c358802d00ce1bb4351846d041a001439586e506ae127c1c6859d067a186c0a787c300561cb4201808b05d6109c30281f102d60624517810d192d022e379808a81fb021c358802d11222bcc137407780161544232844d09020e6c07e812b09de01da07ec165026203f4232844d08ee120400580870d6215441aa812f04be0af41bd86a50656212403bc0770cc104be0b2813101fa11942268477090221744f6800b0aa20d5412f837b065610fc1e98b8d0d4a06c411782f5025e09ec330413181fa1194226885d15e6021c358855115aa2f040f682c10389)) (q (ReplayFast.packedGroup 6 0x29cc0144025803a00040108a73004a0ba426580298082000a012c021003a000423c868b004a23941ef40258042007400084790052000c012803711ca313a01bc559003a0084000807b02f20d5c070877b049e008c0a181c900a2061c0e181c5107a16640f882990d520d940698d8280530074010800103fe29cc184800b0aae376c00e8021000229cc12780230392070c0e281f105320d940018fc91bb900860108037007600a400e803f06b6220c0588dcd1ba237540038cbe807f008401b8883007602cc08b801c807700ec2a28a9f000500ee00e8021006e372c07f8000806f00ec01f8021006e220c05980df0f56011475f8ec31d76093c36e843b10aa114c24240459ba2372c08889ed188d00fe0148dcc806f00a46e68021110600dc229803b0166037c3d58dd11baa093c3f9403b805a36ba01bc0210002220c00e803b005a151402e8ec3089a2a7c1ed8ec108da3af401b80908077008444180b301c21dec000803b1ba20134623403b870236ba014c0290a9600ec7e480028077008401d888307b6009c6e5403b933e000a014c0010042220c05980271ba2093c01181c9038607140f8829906ca374c4098dca804f03bc00040218002002c6c6401d804e00146de40198252000200ac0010d16002c18586510412032c2058785056a01c47b38190801f0724593803a801323cc1c740038006000400580bf1106007400a80091bbe37c44368df2801300840078009005218e400c4029802a008400e800f000a000c000800b017e220c01f80291b7e37145598dc71b7a204c02e8dc108a60ec479480b50f6207447c88cbd06960212014c001001602fc01f8015004200740078003110601140148c51159a035c1998d2105523322014c001000600740108015007e01140078009008e204c0148de30762014a023c63901ae0ccc437804880530004001801d0042005400580bf008a220c0144045801602fc4418dcb1ba2106c6e9403f802a008400e8009000a000c000800b017e220c6d88dad1b6e36bc6dc802983a611b431c8902802b00840078009002a18d40148019800a370c6da8019189900a600a8665004200240028001001600fc6d68daf04d20b541bb8d1308da00a402c403f802a00840078001000a000c01f80451b7a32f423f8084808b00040018021002a00fc31a800f022e011447280371891011601b8cc0807f18d4002810b1b9636f401b8116802b008400780090002002c05f88831bda314c6dd8dd5110600146e480151a460aa41dd8cca802b00146e480810c7a0052010c0090926000400580bf11060db4013863900f605e401f802100f235fa01fc00500f2016a010c001004e00dc0108051107900de1ab863900de3c6406f883501b2299c37c8269044e04b430483350175009e00282e9099635da00ec00f00120004002800b017e18cc00e8dc31b5a009c6de80791aed009e0028c45000a2da400088831b922d9406c8f9101ba3cf47b9824f0046050c10d88e5197a0ecc07980f1102e073407280f9096a12dc2118455014a371a00ec633001200746da8027109a36ba013c00900f235d200ec001001602fc3198003049e008c0e4801d0386071402881f105320d940108147107a35ea010c0791b050076000800b017e18cc0078009000600740108027003300646e740278046072406f87970002093c31d80271b9612744098dd304d20d1a013c0011106002c1998903199611b406b8059195e14443fe4021989a30841998c46803b000400580bf0c66003c44188e5189a314c623890300b211b406b8c2d003604742e540198102042c68e82a9198900564728cca801f000400580bf001e18cc00f400f8002002c05f80050006220c00780151b7e371407d8269086500560078001001602fc0c480150012003c0558db7000636c44368db8802b0004134808e801f0004004800b017e001400188830c72377c6e48dbb1be20d6c2a28089159a040402e40098002002c05f8883005a003c6f68de90c6203747b98009009a3132004c001001602fc441800f1bda00b46f48631000a03647c88dc30006376400487551e560eb468e80f50032373a007c001001602fc002802d002a0024007888302a6036406f8a67106a007c00e8c510002220c629800b04d230f433c846d0051007e0378f1901ba3dcc4d78000801f000400280150012003c0168003001602fc441801f008a204c6e58ddf1b7e0b346ed401f805a000444182171bbe376c6608c491bae18c4066401593da005200cc01f01d9005e629801718410056000800b017e005400c8547110600b441e8152803300042a3802d000a220c06c8a671e5a20f400c801d98a231146298277185900660378f1901ba3dcc0c480931195005e6278c4b0bde311a00ac02d0002000c00580bf1106377c6ed863101ba01bc7b98f19002a3e544d78c48802b000400580bf000600b46ed80051106377c3188dbf1a3202046e580a11af5003e01680010006002c05f888302ca003c00a8ddf1bb618c40b988e50c3900564728001001e07cc016800b017e220c0848015031204540464015805a00146228c53189e10e4623400f8002002c05f8003005a220c03f800d083215e46918d1f1a3618c446480dd08763dcc22981430702062419340038002002c05f818b1106000c007816d0e5a0052007c0010016) (q (ReplayFast.packedGroup 5 0x9c00840018012001c68f80010022220c178863910da090c12386c11ac1002600880051e5a003c006800300360004441800b06160824328800903921a6400983e511e6104c04a8843007a007c5dd80db04c611b45c1833f112e01da006c0111e5a220c001830b041219440f18069104600d2004c20900120072003c0110c66093c0008005002a003400c800f0046072401381c3038a07c414c800706ca3142007c7d90005001e000863300de3c640b78269011a061c001807b2056220c6f98db91bba23940118cc9039203c4003830b0f4e0fb46b3400d8006004400c80110c6603747b9824f0c76000444180150722002c0b2805913da00840068143028a005c007861c8043001400a8081064d00160008011110600140018dc90c7200846e2842901de36fa010c0010022220c0028dc90c7203841278023080607240e28dbf00a2070c14c883d03e20d946e3401f8ab2219430f860080230054000801f026e002c01580430ca2082434c801107ca004e4d6812309a90046008806f1e46007c19f846d0002002c015801f00860c2c1048f2d1ae2208c3fe8069007a00c2008c011003e0054000800b026e18e40178e5480230004005801f008600540088013026e0082009c001001600ac00f8043041200444cf85dd002a01ec8158cb70f02363a008c001001600ac00882a9187e0004005801f002a004c04d8d908027007c00a80010016004c1d881370c7239ca009c01f06b60224259804f00290046000800b00560c2400980111e59004e000800b0056007c021830b04121a640f78231002a06ec00980a307ca038c000800b0056007c00a81bb00860c2c104869903de08c400980a307ca226c000800b0056010c1858137006618e416281ad1ce1008600580330c260b1200fc001001602e200ec20909aa006c5b08126802b0004005801d0042007c01580150085007e010868b004a007c0148153005a28da014c01f004a00843458029072603a4001401f803e00a601680250926008200fc0210052000c03280210052000c01c80270002002c001868b01c2007c3bd878f189230840a2818503a2312a014c025004200a400f814718ad00a6010802500521a2c001802701c21dec6db8db11976093c0b1814503a236ca014c01f11ca310a012c021004a00540014025803a008400280370076016c000801d0042009401480370076041c0c3805108f2072c03d817906ae03843cc806f106220f401f8559000500fe2cc85970d22267411c805718c6319412780ad04d21ae433a403b80de3c8c40189b709960f941d6833f153a039201bc02900421a2c237402980420ba4265801d0002) (ReplayFast.packedGroup 1 0x50022220c00a80010102014431b86390a8237cc2b0800280030024000805100062a7c68c40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31308 : (runProg 6 (evenMask 217) (s31308,get4 s31308 0) p31308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h69 h74 h75 h85 h89 h105 h117 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31308 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1186 85),Z5629,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2014,Z6660,Z2014,Z2014⟩,⟨(R Z2835 u117 117),(R Z7409 u13 13),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z299,Z4816,Z299,Z299⟩,⟨(R u32 Z1431 32),Z5803,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z6812,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,⟨Z3035,Z7589,Z3035,Z3035⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5189,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6020,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z7027,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3236,Z7833,Z3236,Z3236⟩⟩,⟨⟨(R Z985 u81 81),Z5404,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1860,(R (R Z6230 u10 10) u74 74),Z1860,Z1860⟩,⟨Z2659,(R (R (R Z7199 u10 10) u13 13) u74 74),Z2659,Z2659⟩,Z3501⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3829,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1218 32),Z5683,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,(R (R Z6714 u10 10) u74 74),Z2030,Z2030⟩,⟨Z2878,(R Z7456 u13 13),Z2878,Z2878⟩⟩,⟨⟨(R Z348 u69 69),Z4882,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1506 85),Z5831,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2274 112),Z6870,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3087,Z7619,Z3087,Z3087⟩⟩,⟨⟨Z765,Z5274,Z765,Z765⟩,⟨Z1754,Z6088,Z1754,Z1754⟩,⟨(R u112 Z2474 112),(R (R Z7051 u10 10) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z1025,Z5478,Z1025,Z1025⟩,⟨Z1899,Z6380,Z1899,Z1899⟩,⟨(R u49 Z2686 49),(R (R Z7221 u10 10) u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3614⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,⟨(R u25 (R u9 Z1260 9) 25),Z5726,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u112 Z2071 112),(R (R Z6751 u10 10) u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7492,Z2958,Z2958⟩⟩,⟨⟨Z392,Z4981,Z392,Z392⟩,⟨(R u96 Z1560 96),Z5864,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2332 105),(R (R Z6911 u10 10) u74 74),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3119,Z7746,Z3119,Z3119⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5337,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1796,Z6146,Z1796,Z1796⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z7134,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3359⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5549,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1954,Z6448,Z1954,Z1954⟩,⟨(R Z2757 u50 50),(R (R Z7260 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3649⟩⟩,⟨⟨⟨Z263,Z3880,Z263,Z263⟩,⟨(R Z1359 u74 74),Z5767,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u105 Z2167 105),(R Z6789 u13 13),(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R Z2997 u121 121),Z7538,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5086,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1627 32),(R (R Z5962 u10 10) u74 74),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),Z6961,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3181,Z7783,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u81 81),Z5377,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1833,(R (R Z6184 u10 10) u74 74),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7162,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3452⟩,⟨⟨(R u85 Z1128 85),Z5576,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1975,Z6584,Z1975,Z1975⟩,⟨Z2795,(R (R Z7283 u10 10) u74 74),Z2795,Z2795⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1190 85),Z5649,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2018,Z6676,Z2018,Z2018⟩,⟨Z2840,(R Z7419 u13 13),Z2840,Z2840⟩⟩,⟨⟨Z310,Z4839,Z310,Z310⟩,⟨(R u96 Z1445 96),Z5811,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2235 75),Z6842,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3046 u121 121),Z7595,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z695 u13 13),Z5201,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1712,(R (R Z6034 u10 10) u74 74),Z1712,Z1712⟩,⟨(R u112 Z2434 112),Z7035,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3251,Z7843,Z3251,Z3251⟩⟩,⟨⟨Z992,Z5410,Z992,Z992⟩,⟨Z1867,(R Z6320 u13 13),Z1867,Z1867⟩,⟨Z2663,(R (R Z7205 u10 10) u74 74),Z2663,Z2663⟩,Z3510⟩⟩,⟨⟨⟨Z158,Z3843,Z158,Z158⟩,⟨(R u96 Z1232 96),Z5689,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z6729,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2890,(R Z7460 u13 13),Z2890,Z2890⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R u32 Z1531 32),Z5835,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z6877,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3098,Z7628,Z3098,Z3098⟩⟩,⟨⟨Z774,Z5288,Z774,Z774⟩,⟨Z1758,(R (R Z6102 u10 10) u74 74),Z1758,Z1758⟩,⟨(R u112 Z2478 112),(R Z7076 u13 13),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3322⟩,⟨⟨Z1030,Z5503,Z1030,Z1030⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6396,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2698 49),(R (R Z7225 u10 10) u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3619⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5743,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u105 Z2110 105),(R (R Z6758 u10 10) u74 74),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z2967 u50 50),Z7500,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z405,Z5014,Z405,Z405⟩,⟨(R u32 Z1580 32),Z5870,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2338 105),(R (R Z6915 u10 10) u74 74),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3130,Z7757,Z3130,Z3130⟩⟩,⟨⟨Z920,Z5359,Z920,Z920⟩,⟨Z1800,Z6154,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z7140,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3388⟩,⟨⟨Z1095,Z5558,Z1095,Z1095⟩,⟨Z1958,Z6545,Z1958,Z1958⟩,⟨Z2776,(R (R Z7264 u10 10) u74 74),Z2776,Z2776⟩,Z3658⟩⟩,⟨⟨⟨Z285,Z4764,Z285,Z285⟩,⟨(R u25 Z1375 25),Z5776,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2179,Z6793,Z2179,Z2179⟩,⟨Z3005,Z7544,Z3005,Z3005⟩⟩,⟨⟨(R Z590 u11 11),Z5108,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1642 32),Z5980,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6969,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3193,Z7788,Z3193,Z3193⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5386,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1844,(R (R Z6199 u10 10) u74 74),Z1844,Z1844⟩,⟨(R u113 Z2616 113),Z7166,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩,⟨⟨Z1134,Z5584,Z1134,Z1134⟩,⟨Z1988,Z6596,Z1988,Z1988⟩,⟨Z2802,(R (R Z7287 u10 10) u74 74),Z2802,Z2802⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3818,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1199,Z5658,Z1199,Z1199⟩,⟨Z2022,Z6688,Z2022,Z2022⟩,⟨Z2862,(R Z7444 u13 13),Z2862,Z2862⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4861,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5815,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6851,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z7601,Z3052,Z3052⟩⟩,⟨⟨Z721,Z5227,Z721,Z721⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6048,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R (R Z7040 u10 10) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3262,Z7852,Z3262,Z3262⟩⟩,⟨⟨Z1014,Z5414,Z1014,Z1014⟩,⟨Z1871,(R Z6336 u13 13),Z1871,Z1871⟩,⟨Z2672,(R (R Z7210 u10 10) u74 74),Z2672,Z2672⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3852,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5700,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6734,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u49 Z2898 49),(R Z7481 u13 13),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z365,Z4916,Z365,Z365⟩,⟨(R u32 Z1535 32),Z5849,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,(R Z6886 u13 13),Z2292,Z2292⟩,⟨Z3105,Z7632,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5308,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1763 u97 97),Z6118,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2482 112),Z7086,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3333⟩,⟨⟨Z1036,Z5522,Z1036,Z1036⟩,⟨Z1930,Z6416,Z1930,Z1930⟩,⟨Z2743,(R (R Z7251 u10 10) u74 74),Z2743,Z2743⟩,Z3635⟩⟩,⟨⟨⟨Z188,Z3871,Z188,Z188⟩,⟨(R Z1333 u10 10),Z5750,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z6762 u10 10) u74 74),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z2984,Z7527,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z548 75),Z5053,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1601 96),Z5882,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2348,(R Z6938 u13 13),Z2348,Z2348⟩,⟨Z3147,Z7764,Z3147,Z3147⟩⟩,⟨⟨Z924,Z5363,Z924,Z924⟩,⟨(R Z1814 u97 97),Z6164,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2556 113),Z7147,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩,⟨⟨Z1114,Z5563,Z1114,Z1114⟩,⟨Z1963,Z6556,Z1963,Z1963⟩,⟨(R Z2781 u117 117),(R (R Z7269 u10 10) u74 74),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3665⟩⟩,⟨⟨⟨Z291,Z4774,Z291,Z291⟩,⟨(R u75 Z1403 75),Z5786,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2212 u11 11) u41 41),Z6800,(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨Z3018,Z7556,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z601 75),Z5137,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1647 96),Z5996,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),Z7004,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3207,Z7795,Z3207,Z3207⟩⟩,⟨⟨Z967,Z5390,Z967,Z967⟩,⟨Z1848,(R (R Z6210 u10 10) u74 74),Z1848,Z1848⟩,⟨Z2645,(R (R (R Z7188 u10 10) u13 13) u74 74),Z2645,Z2645⟩,Z3488⟩,⟨⟨Z1148,Z5597,Z1148,Z1148⟩,⟨Z1993,Z6612,Z1993,Z1993⟩,⟨(R Z2813 u51 51),(R (R Z7291 u10 10) u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1210 32),Z5671,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,Z6700,Z2026,Z2026⟩,⟨Z2867,(R Z7451 u13 13),Z2867,Z2867⟩⟩,⟨⟨Z336,Z4875,Z336,Z336⟩,⟨Z1466,Z5825,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6858,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3078,Z7609,Z3078,Z3078⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5249,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1750,Z6068,Z1750,Z1750⟩,⟨(R u48 Z2465 48),(R (R Z7047 u10 10) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1019,Z5453,Z1019,Z1019⟩,⟨(R (R Z1893 u5 5) u33 33),Z6362,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2678,(R (R Z7214 u10 10) u74 74),Z2678,Z2678⟩,Z3561⟩⟩,⟨⟨⟨Z175,Z3857,Z175,Z175⟩,⟨(R u96 Z1247 96),Z5706,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z6745,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 (R u25 Z2911 25) 49),(R Z7486 u13 13),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨Z379,Z4948,Z379,Z379⟩,⟨(R u96 Z1549 96),Z5858,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u105 Z2326 105),(R (R Z6904 u10 10) u74 74),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3109,Z7740,Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5332,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6134,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),Z7097,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3341⟩,⟨⟨Z1040,Z5531,Z1040,Z1040⟩,⟨Z1943,Z6432,Z1943,Z1943⟩,⟨Z2750,(R (R Z7255 u10 10) u74 74),Z2750,Z2750⟩,Z3642⟩⟩,⟨⟨⟨Z193,Z3876,Z193,Z193⟩,⟨(R Z1355 u89 89),Z5760,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z6784 u13 13),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z2993 u121 121),Z7534,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5069,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1605 96),Z5942,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z6950,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7768,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z928,Z5371,Z928,Z928⟩,⟨Z1821,(R (R (R Z6176 u10 10) u13 13) u74 74),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z7151,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3434⟩,⟨⟨(R u85 Z1124 85),Z5570,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1971,Z6570,Z1971,Z1971⟩,⟨(R Z2785 u117 117),(R (R Z7279 u10 10) u74 74),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3707⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4791,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1419 32),Z5793,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),Z6805,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3025 u51 51),Z7563,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z660,Z5165,Z660,Z660⟩,⟨(R u96 Z1651 96),Z6008,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),Z7022,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3222,Z7813,Z3222,Z3222⟩⟩,⟨⟨Z980,Z5396,Z980,Z980⟩,⟨Z1854,(R (R Z6216 u10 10) u74 74),Z1854,Z1854⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R (R Z7194 u10 10) u13 13) u74 74),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3495⟩,⟨⟨(R u85 Z1177 85),Z5621,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2006,Z6624,Z2006,Z2006⟩,⟨Z2830,(R Z7402 u13 13),Z2830,Z2830⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3774,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1187 85),Z5634,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2015,Z6664,Z2015,Z2015⟩,⟨(R Z2836 u117 117),(R Z7410 u13 13),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z300,Z4818,Z300,Z300⟩,⟨(R u32 Z1432 32),Z5805,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2229 105),Z6813,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3042,Z7591,Z3042,Z3042⟩⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨(R u96 Z1656 96),Z6024,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z7028,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3248,Z7836,Z3248,Z3248⟩⟩,⟨⟨(R Z986 u81 81),Z5405,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1864,(R Z6296 u13 13),Z1864,Z1864⟩,⟨Z2660,(R (R (R Z7200 u10 10) u13 13) u74 74),Z2660,Z2660⟩,Z3505⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3830,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1219 32),Z5684,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z6718,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2879,(R Z7457 u13 13),Z2879,Z2879⟩⟩,⟨⟨(R Z349 u69 69),Z4885,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1507 85),Z5832,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z6871,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3092,Z7623,Z3092,Z3092⟩⟩,⟨⟨(R u75 Z767 75),Z5275,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1755,Z6092,Z1755,Z1755⟩,⟨(R u112 Z2475 112),(R (R Z7052 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1027,Z5479,Z1027,Z1027⟩,⟨(R (R Z1918 u97 97) u117 117),Z6384,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u49 Z2687 49),(R (R Z7222 u10 10) u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3615⟩⟩,⟨⟨⟨Z181,Z3862,Z181,Z181⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5727,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u112 Z2073 112),(R (R Z6754 u10 10) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7493,Z2959,Z2959⟩⟩,⟨⟨Z400,Z4993,Z400,Z400⟩,⟨Z1572,Z5866,Z1572,Z1572⟩,⟨(R u105 Z2333 105),(R (R Z6912 u10 10) u74 74),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3121,Z7747,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5338,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1797,Z6148,Z1797,Z1797⟩,⟨(R u113 Z2549 113),Z7135,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3380⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5555,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1955,Z6534,Z1955,Z1955⟩,⟨(R Z2759 u50 50),(R (R Z7261 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3651⟩⟩,⟨⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1360,Z5772,Z1360,Z1360⟩,⟨(R u105 Z2168 105),(R Z6790 u13 13),(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z2998,Z7540,Z2998,Z2998⟩⟩,⟨⟨Z585,Z5092,Z585,Z585⟩,⟨(R u32 Z1628 32),(R (R Z5964 u10 10) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),Z6962,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3182,Z7785,Z3182,Z3182⟩⟩,⟨⟨(R Z934 u81 81),Z5378,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1834,(R (R Z6194 u10 10) u74 74),Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7163,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3454⟩,⟨⟨(R u85 Z1129 85),Z5581,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1976,Z6586,Z1976,Z1976⟩,⟨Z2796,(R (R Z7284 u10 10) u74 74),Z2796,Z2796⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,Z5651,Z1192,Z1192⟩,⟨Z2019,Z6680,Z2019,Z2019⟩,⟨Z2841,(R Z7420 u13 13),Z2841,Z2841⟩⟩,⟨⟨Z320,Z4848,Z320,Z320⟩,⟨(R u96 Z1446 96),Z5812,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6843,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3048 u121 121),Z7596,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z5204,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1723,(R (R Z6036 u10 10) u74 74),Z1723,Z1723⟩,⟨(R u112 Z2435 112),Z7036,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3252,Z7844,Z3252,Z3252⟩⟩,⟨⟨Z993,Z5411,Z993,Z993⟩,⟨Z1868,(R Z6328 u13 13),Z1868,Z1868⟩,⟨Z2664,(R (R Z7206 u10 10) u74 74),Z2664,Z2664⟩,Z3512⟩⟩,⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨(R u96 Z1235 96),Z5691,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z6730,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2891,(R Z7467 u13 13),Z2891,Z2891⟩⟩,⟨⟨Z354,Z4901,Z354,Z354⟩,⟨(R u32 Z1532 32),Z5836,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z6880,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3101,Z7629,Z3101,Z3101⟩⟩,⟨⟨Z777,Z5289,Z777,Z777⟩,⟨(R Z1759 u97 97),(R (R Z6104 u10 10) u74 74),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2479 112),(R Z7077 u13 13),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3326⟩,⟨⟨Z1031,Z5504,Z1031,Z1031⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6398,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2734,(R (R Z7226 u10 10) u74 74),Z2734,Z2734⟩,Z3620⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z1307,Z5744,Z1307,Z1307⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R Z6759 u10 10) u74 74),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z2968 u50 50),Z7523,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z544 75),Z5019,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1582 32),Z5871,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u105 Z2339 105),(R (R Z6916 u10 10) u74 74),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3131,Z7758,Z3131,Z3131⟩⟩,⟨⟨Z921,Z5360,Z921,Z921⟩,⟨Z1801,Z6156,Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z7141,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3390⟩,⟨⟨Z1111,Z5559,Z1111,Z1111⟩,⟨Z1959,Z6546,Z1959,Z1959⟩,⟨Z2778,(R (R Z7266 u10 10) u74 74),Z2778,Z2778⟩,Z3660⟩⟩,⟨⟨⟨Z287,Z4766,Z287,Z287⟩,⟨Z1378,Z5779,Z1378,Z1378⟩,⟨(R Z2188 u74 74),Z6796,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3006,Z7545,Z3006,Z3006⟩⟩,⟨⟨(R Z591 u10 10),Z5113,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1644 96),Z5990,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),Z6970,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3201,Z7789,Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5387,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1845,(R (R Z6200 u10 10) u74 74),Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z7167,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩,⟨⟨Z1139,Z5585,Z1139,Z1139⟩,⟨Z1989,Z6600,Z1989,Z1989⟩,⟨Z2807,(R (R Z7288 u10 10) u74 74),Z2807,Z2807⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z5661,Z1201,Z1201⟩,⟨Z2023,Z6692,Z2023,Z2023⟩,⟨Z2864,(R Z7448 u13 13),Z2864,Z2864⟩⟩,⟨⟨Z332,Z4865,Z332,Z332⟩,⟨(R u96 Z1456 96),Z5816,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6854,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z7606,Z3054,Z3054⟩⟩,⟨⟨(R Z723 u74 74),Z5231,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6052,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R (R Z7043 u10 10) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3264⟩,⟨⟨Z1015,Z5415,Z1015,Z1015⟩,⟨Z1873,(R Z6344 u13 13),Z1873,Z1873⟩,⟨Z2675,(R (R Z7211 u10 10) u74 74),Z2675,Z2675⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3854,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z5702,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z6740,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 (R u25 Z2902 25) 49),(R Z7483 u13 13),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨Z374,Z4919,Z374,Z374⟩,⟨(R u96 Z1546 96),Z5851,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z6892,Z2295,Z2295⟩,⟨Z3106,Z7735,Z3106,Z3106⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5309,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z7089,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3335⟩,⟨⟨Z1037,Z5524,Z1037,Z1037⟩,⟨Z1931,Z6420,Z1931,Z1931⟩,⟨Z2744,(R (R Z7252 u10 10) u74 74),Z2744,Z2744⟩,Z3637⟩⟩,⟨⟨⟨Z189,Z3873,Z189,Z189⟩,⟨Z1348,Z5751,Z1348,Z1348⟩,⟨Z2136,(R (R Z6763 u10 10) u74 74),Z2136,Z2136⟩,⟨Z2986,Z7529,Z2986,Z2986⟩⟩,⟨⟨(R u75 Z556 75),Z5056,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1602 96),(R (R Z5887 u10 10) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2349 48),(R Z6942 u13 13),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7765,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z925,Z5368,Z925,Z925⟩,⟨(R Z1815 u97 97),Z6166,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2557 113),Z7148,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3397⟩,⟨⟨(R Z1119 u21 21),Z5564,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1966,Z6560,Z1966,Z1966⟩,⟨(R Z2782 u117 117),(R (R Z7270 u10 10) u74 74),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3668⟩⟩,⟨⟨⟨Z292,Z4780,Z292,Z292⟩,⟨(R u75 Z1406 75),Z5787,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 Z2217 105),Z6801,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3020 u51 51),Z7560,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z617 u74 74),Z5148,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1648 96),Z5998,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),Z7005,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3208,Z7806,Z3208,Z3208⟩⟩,⟨⟨Z968,Z5393,Z968,Z968⟩,⟨Z1851,(R (R Z6212 u10 10) u74 74),Z1851,Z1851⟩,⟨Z2646,(R (R (R Z7189 u10 10) u13 13) u74 74),Z2646,Z2646⟩,Z3489⟩,⟨⟨Z1167,Z5608,Z1167,Z1167⟩,⟨Z1994,Z6614,Z1994,Z1994⟩,⟨Z2818,(R (R Z7292 u10 10) u74 74),Z2818,Z2818⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3826,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1212 32),Z5678,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2027,Z6704,Z2027,Z2027⟩,⟨Z2869,(R Z7452 u13 13),Z2869,Z2869⟩⟩,⟨⟨Z345,Z4879,Z345,Z345⟩,⟨(R u25 Z1479 25),Z5826,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨(R u48 Z2261 48),Z6859,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3080,Z7610,Z3080,Z3080⟩⟩,⟨⟨(R Z749 u11 11),Z5269,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1751,Z6072,Z1751,Z1751⟩,⟨(R u48 Z2471 48),(R (R Z7048 u10 10) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1021,Z5464,Z1021,Z1021⟩,⟨(R (R Z1894 u5 5) u33 33),Z6364,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2679,(R (R Z7217 u10 10) u74 74),Z2679,Z2679⟩,Z3564⟩⟩,⟨⟨⟨Z177,Z3858,Z177,Z177⟩,⟨(R u25 Z1255 25),Z5707,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2065 112),Z6747,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z7487 u13 13),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4950,Z380,Z380⟩,⟨(R u96 Z1556 96),Z5859,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u105 Z2327 105),(R (R Z6907 u10 10) u74 74),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3111,Z7742,Z3111,Z3111⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5333,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6136,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2499 49),Z7099,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3351⟩,⟨⟨Z1041,Z5543,Z1041,Z1041⟩,⟨Z1950,Z6436,Z1950,Z1950⟩,⟨Z2754,(R (R Z7256 u10 10) u74 74),Z2754,Z2754⟩,Z3644⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,⟨(R (R Z1356 u74 74) u89 89),Z5764,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2162 u10 10),(R Z6785 u13 13),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2994 u121 121),Z7535,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5078,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1606 96),Z5956,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6953,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3158,Z7771,Z3158,Z3158⟩⟩,⟨⟨(R Z930 u81 81),Z5372,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1822,(R (R Z6178 u10 10) u74 74),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z7158,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3436⟩,⟨⟨(R u85 Z1125 85),Z5571,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1972,Z6572,Z1972,Z1972⟩,⟨Z2787,(R (R Z7280 u10 10) u74 74),Z2787,Z2787⟩,Z3708⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4795,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1420 32),Z5794,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),Z6808,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3030,Z7564,Z3030,Z3030⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5168,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z6012,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z7024,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3225,Z7814,Z3225,Z3225⟩⟩,⟨⟨Z981,Z5399,Z981,Z981⟩,⟨Z1856,(R (R Z6220 u10 10) u74 74),Z1856,Z1856⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7196 u10 10) u13 13) u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3496⟩,⟨⟨(R u85 Z1178 85),Z5622,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2007,Z6628,Z2007,Z2007⟩,⟨Z2832,(R Z7403 u13 13),Z2832,Z2832⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1188 85),Z5641,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2016,Z6668,Z2016,Z2016⟩,⟨(R Z2837 u117 117),(R Z7414 u13 13),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z308,Z4822,Z308,Z308⟩,⟨(R u96 Z1440 96),Z5807,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z6814,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,⟨Z3044,Z7592,Z3044,Z3044⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z5194,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1657 96),Z6028,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z7031,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3249,Z7839,Z3249,Z3249⟩⟩,⟨⟨(R Z988 u81 81),Z5408,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1865,(R Z6300 u13 13),Z1865,Z1865⟩,⟨Z2661,(R (R (R Z7201 u10 10) u13 13) u74 74),Z2661,Z2661⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1221 32),Z5685,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z6721,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2887,(R Z7458 u13 13),Z2887,Z2887⟩⟩,⟨⟨(R Z350 u69 69),Z4887,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1512 85),Z5833,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2279 112),Z6874,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3093,Z7626,Z3093,Z3093⟩⟩,⟨⟨(R u75 Z768 75),Z5283,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1756,Z6096,Z1756,Z1756⟩,⟨(R u112 Z2476 112),(R Z7069 u13 13),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3318⟩,⟨⟨Z1028,Z5480,Z1028,Z1028⟩,⟨(R (R Z1919 u69 69) u97 97),Z6388,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u49 Z2692 49),(R (R Z7223 u10 10) u74 74),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3616⟩⟩,⟨⟨⟨Z182,Z3863,Z182,Z182⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5730,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u112 Z2074 112),(R (R Z6755 u10 10) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z7496,Z2962,Z2962⟩⟩,⟨⟨Z403,Z5001,Z403,Z403⟩,⟨(R u32 Z1577 32),Z5867,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u105 Z2334 105),(R (R Z6913 u10 10) u74 74),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3126,Z7754,Z3126,Z3126⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5339,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z6150,Z1798,Z1798⟩,⟨(R u113 Z2550 113),Z7136,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3384⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5556,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1956,Z6536,Z1956,Z1956⟩,⟨Z2773,(R (R Z7262 u10 10) u74 74),Z2773,Z2773⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4741,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u25 Z1362 25),Z5773,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u105 Z2170 105),(R Z6791 u13 13),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z2999,Z7541,Z2999,Z2999⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5101,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1629 32),Z5976,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),Z6966,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3184,Z7786,Z3184,Z3184⟩⟩,⟨⟨Z936,Z5380,Z936,Z936⟩,⟨Z1839,(R (R Z6197 u10 10) u74 74),Z1839,Z1839⟩,⟨(R u113 Z2614 113),Z7164,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3455⟩,⟨⟨(R u85 Z1130 85),Z5582,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1977,Z6588,Z1977,Z1977⟩,⟨Z2797,(R (R Z7285 u10 10) u74 74),Z2797,Z2797⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5652,Z1193,Z1193⟩,⟨Z2020,Z6684,Z2020,Z2020⟩,⟨Z2843,(R Z7421 u13 13),Z2843,Z2843⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4859,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5813,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6846,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3049 u121 121),Z7597,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z706,Z5206,Z706,Z706⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6044 u13 13),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R (R Z7038 u10 10) u13 13) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3260,Z7845,Z3260,Z3260⟩⟩,⟨⟨Z999,Z5412,Z999,Z999⟩,⟨Z1869,(R Z6332 u13 13),Z1869,Z1869⟩,⟨Z2669,(R (R Z7207 u10 10) u74 74),Z2669,Z2669⟩,Z3515⟩⟩,⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨(R u96 Z1236 96),Z5692,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R (R Z6731 u10 10) u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2892,(R Z7477 u13 13),Z2892,Z2892⟩⟩,⟨⟨Z356,Z4903,Z356,Z356⟩,⟨(R u32 Z1533 32),Z5837,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z6882,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3103,Z7630,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5291,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1761 u97 97),(R Z6112 u13 13),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2480 112),(R Z7078 u13 13),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3328⟩,⟨⟨Z1034,Z5505,Z1034,Z1034⟩,⟨Z1924,Z6400,Z1924,Z1924⟩,⟨Z2736,(R (R Z7248 u10 10) u74 74),Z2736,Z2736⟩,Z3632⟩⟩,⟨⟨⟨Z186,Z3869,Z186,Z186⟩,⟨(R u25 Z1312 25),Z5747,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R Z6760 u10 10) u74 74),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2970 u50 50),Z7525,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 Z545 75),Z5028,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1599 96),Z5872,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u105 Z2340 105),(R Z6933 u13 13),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3135,Z7759,Z3135,Z3135⟩⟩,⟨⟨Z922,Z5361,Z922,Z922⟩,⟨Z1808,Z6158,Z1808,Z1808⟩,⟨(R u113 Z2554 113),Z7144,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3393⟩,⟨⟨Z1112,Z5560,Z1112,Z1112⟩,⟨Z1960,Z6548,Z1960,Z1960⟩,⟨Z2779,(R (R Z7267 u10 10) u74 74),Z2779,Z2779⟩,Z3661⟩⟩,⟨⟨⟨Z289,Z4767,Z289,Z289⟩,⟨(R u75 Z1394 75),Z5784,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2189,Z6797,Z2189,Z2189⟩,⟨Z3009,Z7553,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z599 75),Z5134,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1645 96),Z5992,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z6995,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3202,Z7790,Z3202,Z3202⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5388,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R (R Z6202 u10 10) u74 74),Z1846,Z1846⟩,⟨Z2626,Z7169,Z2626,Z2626⟩,Z3463⟩,⟨⟨Z1140,Z5586,Z1140,Z1140⟩,⟨Z1990,Z6606,Z1990,Z1990⟩,⟨(R Z2808 u51 51),(R (R Z7289 u10 10) u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3821,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1206 32),Z5668,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2024,Z6696,Z2024,Z2024⟩,⟨Z2865,(R Z7449 u13 13),Z2865,Z2865⟩⟩,⟨⟨Z333,Z4867,Z333,Z333⟩,⟨(R u96 Z1457 96),Z5819,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6855,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3075,Z7607,Z3075,Z3075⟩⟩,⟨⟨Z724,Z5237,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6062,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7044 u10 10) u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1017,Z5416,Z1017,Z1017⟩,⟨Z1874,(R Z6348 u13 13),Z1874,Z1874⟩,⟨Z2676,(R (R Z7212 u10 10) u74 74),Z2676,Z2676⟩,Z3555⟩⟩,⟨⟨⟨Z173,Z3855,Z173,Z173⟩,⟨(R u96 Z1244 96),Z5703,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z6742,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2904 49),(R Z7484 u13 13),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z377,Z4920,Z377,Z377⟩,⟨(R u96 Z1547 96),Z5852,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2303,(R (R (R Z6902 u10 10) u13 13) u74 74),Z2303,Z2303⟩,⟨Z3107,Z7738,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5318,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1770,Z6130,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z7090,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3337⟩,⟨⟨Z1038,Z5526,Z1038,Z1038⟩,⟨Z1932,Z6426,Z1932,Z1932⟩,⟨Z2748,(R (R Z7253 u10 10) u74 74),Z2748,Z2748⟩,Z3639⟩⟩,⟨⟨⟨Z190,Z3874,Z190,Z190⟩,⟨Z1351,Z5757,Z1351,Z1351⟩,⟨Z2150,(R Z6780 u13 13),Z2150,Z2150⟩,⟨Z2991,Z7530,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z557 75),Z5063,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1603 96),Z5930,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R Z6944 u13 13),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7766,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z926,Z5369,Z926,Z926⟩,⟨(R Z1817 u97 97),Z6168,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2558 113),Z7149,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3399⟩,⟨⟨Z1121,Z5565,Z1121,Z1121⟩,⟨Z1968,Z6564,Z1968,Z1968⟩,⟨(R Z2783 u117 117),(R (R Z7271 u10 10) u74 74),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3670⟩⟩,⟨⟨⟨Z293,Z4786,Z293,Z293⟩,⟨(R Z1408 u89 89),Z5788,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2218 105),Z6802,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R Z3021 u51 51),Z7561,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z647,Z5155,Z647,Z647⟩,⟨(R u96 Z1649 96),Z6000,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z7008,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3210,Z7808,Z3210,Z3210⟩⟩,⟨⟨Z969,Z5394,Z969,Z969⟩,⟨Z1852,(R (R Z6213 u10 10) u74 74),Z1852,Z1852⟩,⟨Z2647,(R (R (R Z7192 u10 10) u13 13) u74 74),Z2647,Z2647⟩,Z3491⟩,⟨⟨Z1168,Z5614,Z1168,Z1168⟩,⟨Z1996,Z6616,Z1996,Z1996⟩,⟨Z2820,(R Z7398 u13 13),Z2820,Z2820⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1215 32),Z5679,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,Z6708,Z2028,Z2028⟩,⟨Z2870,(R Z7453 u13 13),Z2870,Z2870⟩⟩,⟨⟨Z346,Z4880,Z346,Z346⟩,⟨(R u85 Z1500 85),Z5827,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2269 112),Z6862,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3081,Z7611,Z3081,Z3081⟩⟩,⟨⟨(R u75 Z761 75),Z5270,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1752,Z6080,Z1752,Z1752⟩,⟨(R u112 Z2472 112),(R (R Z7049 u10 10) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z1023,Z5476,Z1023,Z1023⟩,⟨(R (R Z1896 u5 5) u33 33),Z6368,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2680,(R (R Z7218 u10 10) u74 74),Z2680,Z2680⟩,Z3566⟩⟩,⟨⟨⟨Z178,Z3859,Z178,Z178⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5713,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u112 Z2067 112),(R (R (R Z6749 u10 10) u13 13) u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2947,(R Z7488 u13 13),Z2947,Z2947⟩⟩,⟨⟨Z383,Z4971,Z383,Z383⟩,⟨(R u96 Z1558 96),Z5862,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u105 Z2328 105),(R (R Z6908 u10 10) u74 74),(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3115,Z7744,Z3115,Z3115⟩⟩,⟨⟨Z883,Z5334,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6138,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7131,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3352⟩,⟨⟨(R u85 Z1070 85),Z5547,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1951,Z6440,Z1951,Z1951⟩,⟨(R Z2755 u50 50),(R (R Z7257 u10 10) u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3645⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,⟨(R (R Z1357 u74 74) u89 89),Z5765,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u105 Z2164 105),(R Z6787 u13 13),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z2995 u121 121),Z7536,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5080,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1607 96),Z5958,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6954,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3163,Z7772,Z3163,Z3163⟩⟩,⟨⟨(R Z931 u81 81),Z5374,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1824,(R (R Z6180 u10 10) u74 74),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z7160,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3437⟩,⟨⟨(R u85 Z1126 85),Z5573,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1973,Z6578,Z1973,Z1973⟩,⟨Z2789,(R (R Z7281 u10 10) u74 74),Z2789,Z2789⟩,Z3710⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4803,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1425 32),Z5798,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u105 Z2226 105),Z6809,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3033,Z7565,Z3033,Z3033⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5174,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z6014,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z7025,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3229,Z7816,Z3229,Z3229⟩⟩,⟨⟨(R Z983 u81 81),Z5400,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1858,(R (R Z6224 u10 10) u74 74),Z1858,Z1858⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7197 u10 10) u13 13) u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3498⟩,⟨⟨Z1180,Z5623,Z1180,Z1180⟩,⟨Z2010,Z6656,Z2010,Z2010⟩,⟨Z2833,(R Z7405 u13 13),Z2833,Z2833⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1189 85),Z5647,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2017,Z6672,Z2017,Z2017⟩,⟨(R Z2839 u117 117),(R Z7418 u13 13),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z309,Z4830,Z309,Z309⟩,⟨(R u96 Z1444 96),Z5809,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z6817,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,⟨Z3045,Z7593,Z3045,Z3045⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z5198,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1658 96),Z6030,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7034,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3250,Z7842,Z3250,Z3250⟩⟩,⟨⟨Z989,Z5409,Z989,Z989⟩,⟨Z1866,(R Z6316 u13 13),Z1866,Z1866⟩,⟨Z2662,(R (R Z7202 u10 10) u74 74),Z2662,Z2662⟩,Z3509⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨(R u96 Z1229 96),Z5686,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z6723,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2888,(R Z7459 u13 13),Z2888,Z2888⟩⟩,⟨⟨(R Z352 u69 69),Z4899,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1515 u89 89),Z5834,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2280 112),Z6875,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3094,Z7627,Z3094,Z3094⟩⟩,⟨⟨Z770,Z5284,Z770,Z770⟩,⟨Z1757,Z6100,Z1757,Z1757⟩,⟨(R u112 Z2477 112),(R Z7072 u13 13),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3320⟩,⟨⟨Z1029,Z5490,Z1029,Z1029⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6392,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2693 49),(R (R Z7224 u10 10) u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3618⟩⟩,⟨⟨⟨Z183,Z3864,Z183,Z183⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5731,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u112 Z2076 112),(R (R Z6756 u10 10) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,Z7497,Z2965,Z2965⟩⟩,⟨⟨Z404,Z5013,Z404,Z404⟩,⟨(R u32 Z1578 32),Z5869,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,(R (R Z6914 u10 10) u74 74),Z2336,Z2336⟩,⟨Z3127,Z7755,Z3127,Z3127⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5353,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1799,Z6152,Z1799,Z1799⟩,⟨(R u113 Z2551 113),Z7139,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3385⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5557,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1957,Z6540,Z1957,Z1957⟩,⟨Z2775,(R (R Z7263 u10 10) u74 74),Z2775,Z2775⟩,Z3656⟩⟩,⟨⟨⟨Z284,Z4758,Z284,Z284⟩,⟨Z1369,Z5775,Z1369,Z1369⟩,⟨Z2176,(R Z6792 u13 13),Z2176,Z2176⟩,⟨Z3000,Z7542,Z3000,Z3000⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5105,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1632 32),Z5978,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),Z6968,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3189,Z7787,Z3189,Z3189⟩⟩,⟨⟨Z941,Z5381,Z941,Z941⟩,⟨Z1843,(R (R Z6198 u10 10) u74 74),Z1843,Z1843⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3456⟩,⟨⟨(R u85 Z1131 85),Z5583,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1980,Z6592,Z1980,Z1980⟩,⟨Z2801,(R (R Z7286 u10 10) u74 74),Z2801,Z2801⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z5654,Z1194,Z1194⟩,⟨Z2021,Z6686,Z2021,Z2021⟩,⟨Z2844,(R Z7422 u13 13),Z2844,Z2844⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4860,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5814,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6850,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3051 u121 121),Z7600,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z5225,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6046,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2437 112),(R (R Z7039 u10 10) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3261,Z7848,Z3261,Z3261⟩⟩,⟨⟨Z1005,Z5413,Z1005,Z1005⟩,⟨Z1870,(R Z6334 u13 13),Z1870,Z1870⟩,⟨Z2670,(R (R Z7209 u10 10) u74 74),Z2670,Z2670⟩,Z3527⟩⟩,⟨⟨⟨Z161,Z3849,Z161,Z161⟩,⟨(R u96 Z1238 96),Z5697,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R Z6733 u13 13),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2895 49),(R Z7479 u13 13),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z359,Z4911,Z359,Z359⟩,⟨(R u32 Z1534 32),Z5848,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R Z6884 u10 10) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3104,Z7631,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5294,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1762 u97 97),Z6116,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2481 112),(R Z7081 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3331⟩,⟨⟨Z1035,Z5508,Z1035,Z1035⟩,⟨Z1927,Z6412,Z1927,Z1927⟩,⟨Z2742,(R (R Z7249 u10 10) u74 74),Z2742,Z2742⟩,Z3633⟩⟩,⟨⟨⟨Z187,Z3870,Z187,Z187⟩,⟨(R u25 Z1316 25),Z5748,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R Z6761 u10 10) u74 74),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z2971 u50 50),Z7526,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u75 Z547 75),Z5035,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1600 96),Z5874,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,(R Z6937 u13 13),Z2345,Z2345⟩,⟨Z3141,Z7761,Z3141,Z3141⟩⟩,⟨⟨Z923,Z5362,Z923,Z923⟩,⟨(R Z1813 u97 97),Z6160,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2555 113),Z7146,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3394⟩,⟨⟨Z1113,Z5562,Z1113,Z1113⟩,⟨Z1962,Z6552,Z1962,Z1962⟩,⟨Z2780,(R (R Z7268 u10 10) u74 74),Z2780,Z2780⟩,Z3663⟩⟩,⟨⟨⟨Z290,Z4768,Z290,Z290⟩,⟨Z1395,Z5785,Z1395,Z1395⟩,⟨(R (R Z2211 u11 11) u41 41),Z6798,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,⟨Z3011,Z7555,Z3011,Z3011⟩⟩,⟨⟨(R u75 Z600 75),Z5136,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1646 96),Z5994,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z7003,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3206,Z7794,Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5389,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1847,(R (R Z6204 u10 10) u74 74),Z1847,Z1847⟩,⟨Z2628,Z7172,Z2628,Z2628⟩,Z3467⟩,⟨⟨Z1147,Z5588,Z1147,Z1147⟩,⟨Z1991,Z6608,Z1991,Z1991⟩,⟨(R Z2810 u51 51),(R (R Z7290 u10 10) u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1209 32),Z5669,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z6698,Z2025,Z2025⟩,⟨Z2866,(R Z7450 u13 13),Z2866,Z2866⟩⟩,⟨⟨Z335,Z4874,Z335,Z335⟩,⟨(R u96 Z1458 96),Z5824,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6857,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3077,Z7608,Z3077,Z3077⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5248,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨Z1749,Z6064,Z1749,Z1749⟩,⟨(R u48 Z2462 48),(R (R Z7045 u10 10) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1018,Z5417,Z1018,Z1018⟩,⟨(R Z1892 u33 33),Z6352,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2677,(R (R Z7213 u10 10) u74 74),Z2677,Z2677⟩,Z3559⟩⟩,⟨⟨⟨Z174,Z3856,Z174,Z174⟩,⟨(R u96 Z1245 96),Z5704,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z6744,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z7485 u13 13),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨Z378,Z4927,Z378,Z378⟩,⟨(R u96 Z1548 96),Z5857,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2309,(R (R Z6903 u10 10) u74 74),Z2309,Z2309⟩,⟨Z3108,Z7739,Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5330,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6132,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7094,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3339⟩,⟨⟨Z1039,Z5529,Z1039,Z1039⟩,⟨Z1934,Z6428,Z1934,Z1934⟩,⟨Z2749,(R (R Z7254 u10 10) u74 74),Z2749,Z2749⟩,Z3641⟩⟩,⟨⟨⟨Z192,Z3875,Z192,Z192⟩,⟨(R (R Z1354 u74 74) u89 89),Z5759,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6783 u13 13),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2992,Z7533,Z2992,Z2992⟩⟩,⟨⟨(R u75 Z558 75),Z5066,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1604 96),Z5934,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z6946,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7767,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z927,Z5370,Z927,Z927⟩,⟨Z1818,(R (R (R Z6174 u10 10) u13 13) u74 74),Z1818,Z1818⟩,⟨Z2574,Z7150,Z2574,Z2574⟩,Z3433⟩,⟨⟨(R u85 Z1122 85),Z5568,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1969,Z6568,Z1969,Z1969⟩,⟨(R Z2784 u117 117),(R (R Z7278 u10 10) u74 74),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3672⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4789,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1418 32),Z5792,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z6804,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,⟨(R Z3023 u51 51),Z7562,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z654,Z5164,Z654,Z654⟩,⟨(R u96 Z1650 96),Z6006,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),Z7010,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3211,Z7811,Z3211,Z3211⟩⟩,⟨⟨Z972,Z5395,Z972,Z972⟩,⟨Z1853,(R (R Z6215 u10 10) u74 74),Z1853,Z1853⟩,⟨Z2648,(R (R (R Z7193 u10 10) u13 13) u74 74),Z2648,Z2648⟩,Z3493⟩,⟨⟨(R u85 Z1175 85),Z5617,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2004,Z6620,Z2004,Z2004⟩,⟨Z2823,(R Z7401 u13 13),Z2823,Z2823⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1216 32),Z5681,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2029,Z6712,Z2029,Z2029⟩,⟨Z2873,(R Z7455 u13 13),Z2873,Z2873⟩⟩,⟨⟨(R Z347 u69 69),Z4881,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1501 85),Z5830,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2273 112),Z6869,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3082,Z7618,Z3082,Z3082⟩⟩,⟨⟨(R u75 Z763 75),Z5273,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1753,Z6084,Z1753,Z1753⟩,⟨(R u112 Z2473 112),(R (R Z7050 u10 10) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z1024,Z5477,Z1024,Z1024⟩,⟨(R (R Z1897 u5 5) u33 33),Z6372,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2682 49),(R (R Z7219 u10 10) u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3613⟩⟩,⟨⟨⟨Z179,Z3860,Z179,Z179⟩,⟨(R u25 Z1258 25),Z5714,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R u112 Z2070 112),(R (R Z6750 u10 10) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2952,Z7491,Z2952,Z2952⟩⟩,⟨⟨Z386,Z4978,Z386,Z386⟩,⟨(R u96 Z1559 96),Z5863,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R (R Z6909 u10 10) u74 74),Z2330,Z2330⟩,⟨Z3117,Z7745,Z3117,Z3117⟩⟩,⟨⟨Z894,Z5336,Z894,Z894⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6140,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z7133,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5548,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1953,Z6444,Z1953,Z1953⟩,⟨(R Z2756 u50 50),(R (R Z7259 u10 10) u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3647⟩⟩,⟨⟨⟨Z262,Z3879,Z262,Z262⟩,⟨(R (R Z1358 u74 74) u89 89),Z5766,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u105 Z2165 105),(R Z6788 u13 13),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R Z2996 u121 121),Z7537,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5081,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1608 96),Z5960,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6958,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3179,Z7782,Z3179,Z3179⟩⟩,⟨⟨(R Z932 u81 81),Z5376,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1828,(R (R Z6182 u10 10) u74 74),Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7161,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3451⟩,⟨⟨(R u85 Z1127 85),Z5574,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1974,Z6580,Z1974,Z1974⟩,⟨Z2790,(R (R Z7282 u10 10) u74 74),Z2790,Z2790⟩,Z3712⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4812,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1426 32),Z5801,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2227 105),Z6810,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3034,Z7566,Z3034,Z3034⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5188,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),Z6016,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z7026,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3234,Z7817,Z3234,Z3234⟩⟩,⟨⟨(R Z984 u81 81),Z5401,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1859,(R (R Z6226 u10 10) u74 74),Z1859,Z1859⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7198 u10 10) u13 13) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3500⟩,⟨⟨(R u85 Z1185 85),Z5624,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2013,Z6658,Z2013,Z2013⟩,⟨(R Z2834 u117 117),(R Z7406 u13 13),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31308 ok31308)
