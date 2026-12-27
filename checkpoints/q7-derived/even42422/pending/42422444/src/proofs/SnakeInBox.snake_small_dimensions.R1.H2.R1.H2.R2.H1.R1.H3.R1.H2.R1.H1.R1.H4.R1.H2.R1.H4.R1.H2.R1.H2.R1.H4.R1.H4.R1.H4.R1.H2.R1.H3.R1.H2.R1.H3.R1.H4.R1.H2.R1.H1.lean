import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s39271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 111061680865316) (lf 57349)) (node (lf 29140078370853) (lf 963882481382768716) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101532535098593321030) (lf 9372026940224896368670) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1777873) (lf 1157518572252381198) (lf 1777873) (lf 1777873))) (node (node (lf 1155211) (lf 3473761) (lf 135255903092846) (lf 1155211)) (node (lf 131403384971407) (lf 7896125277042280857616) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491851) (lf 9372080988917983051816) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 16510099574) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600842263877932630150) (lf 734172511369134104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655861) (lf 8043564126041450856472) (lf 3825655861) (lf 3825655861)) (node (lf 16443449557) (lf 9371909859828724056118) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968363734) (lf 8781280757807751200776) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5972893717) (lf 810742501865848876) (lf 5972893717) (lf 5972893717)) (node (lf 12819325111) (lf 6346436651858344083484) (lf 12819325111) (lf 12819325111)) (node (lf 16846151899) (lf 9150666042126304673878) (lf 16846151899) (lf 16846151899)) (node (lf 140204578824383) (lf 130851279847436) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 9076689887159191650340) (lf 2483200005)) (node (lf 828759099802157192) (lf 1117010366271782998) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1486237360156401674) (lf 7379508369780556333096) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 195720855224356) (lf 1157515274120101908) (lf 195720855224356) (lf 195720855224356))) (node (node (lf 42334217707533) (lf 3211639) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 7895909108658213191704) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 7600896323561772761134) (lf 7583965263) (lf 7583965263)) (node (lf 16175194321) (lf 1157562554597195818) (lf 16175194321) (lf 16175194321))) (node (node (lf 114908697043081) (lf 1134996726496591896) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 7896026202248525037592) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 9298086856935755857978) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 738665112659066888) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550643851) (lf 963865988708352046) (lf 12550643851) (lf 12550643851)) (node (lf 466993) (lf 7379517370382741323804) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 1319041) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7453223274187839537166) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133315338245) (lf 3342663) (lf 9224471005331995918372) (lf 40133315338245)) (node (lf 8633859947400709554314) (lf 6715299469142098378768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832738507) (lf 7600896320263237877800) (lf 14832738507) (lf 14832738507)) (node (lf 2056427) (lf 1157560354097512468) (lf 2056427) (lf 2056427))) (node (node (lf 774704907479523466) (lf 3391869) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 20535787574) (lf 9150296712871999160344) (lf 20535787574) (lf 20535787574)) (node (lf 14027399313) (lf 9371927869829187059758) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 1098989370558283850) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 756694358199435294) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124085) (lf 9298059816646293913624) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 9150566955237920948296) (lf 8120901719) (lf 8120901719)) (node (lf 140204578660539) (lf 9002902895471056437256) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51131384569877) (lf 1135006073083625524) (lf 51131384569877) (lf 51131384569877)) (node (lf 2105521) (lf 6715371534432717832222) (lf 2105521) (lf 2105521)) (node (lf 6376054863) (lf 1157540562082611208) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 9076689875064563744782) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187435657) (lf 3457359) (lf 115462277578826) (lf 110511187435657)) (node (lf 12684992683) (lf 7526983229984559317008) (lf 12684992683) (lf 12684992683)) (node (lf 61028197556295) (lf 9150512894450206359592) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573144236) (lf 11409825834) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 81605370651179753903570950) (lf 756694357259911184) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1098981675520925844) (lf 9371702677753190219800) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 981902380739747986) (lf 9371783759039157452854) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827109511255) (lf 141303619682408) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 954862087519273109) (lf 774711505823563816) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091061) (lf 9371927857734559154200) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 8855401038958056620110) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 6051198665889813790732) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12819095695) (lf 954865386523361338) (lf 12819095695) (lf 12819095695)) (node (lf 118211393167559) (lf 7896026205547059920926) (lf 118211393167559) (lf 118211393167559)) (node (lf 9371950412022486253726) (lf 765700456734605324) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277079) (lf 108861583835156) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 134151425392676) (lf 1138823)) (node (lf 10773132750418941878276) (lf 1135019267223158860) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14564270279) (lf 7600833269868454576168) (lf 14564270279) (lf 14564270279)) (node (lf 1712289) (lf 945844441963970574) (lf 1712289) (lf 1712289))) (node (node (lf 11476787339) (lf 3457381) (lf 137455463252086) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 9372062961325334003728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 7379535393577343860780) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 891806195512819754) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 783715955561054232) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 6715425574329711493144) (lf 3825639465) (lf 3825639465)) (node (lf 14832803989) (lf 9372062982216054931510) (lf 14832803989) (lf 14832803989)) (node (lf 9372063017957162926262) (lf 78074452492296) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119309428007049) (lf 927836092177694764) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 7379454319987958022172) (lf 12819292335) (lf 12819292335)) (node (lf 16846119115) (lf 9150666044325327929434) (lf 16846119115) (lf 16846119115)) (node (lf 9445881521099733975230) (lf 7453250294686092181516) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9002920925262728740900) (lf 4764803079)) (node (lf 101166882300040) (lf 1135026963804553306) (lf 101166882300040) (lf 101166882300040)) (node (lf 129207314800843) (lf 8043591156435308150824) (lf 129207314800843) (lf 129207314800843)) (node (lf 135255904018630) (lf 1157518572655034388) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 6346391613663047041048) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 7822320302841473335342) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 1157540566243360838) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 774708756574732316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9150418326558640242840) (lf 9371765728147973521432) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804653068499) (lf 9150666026733141884986) (lf 135804653068499) (lf 135804653068499)) (node (lf 2056315) (lf 93467615510536) (lf 2056315) (lf 2056315))) (node (node (lf 12550660235) (lf 1135002774548742190) (lf 12550660235) (lf 12550660235)) (node (lf 1564857) (lf 9371783744745506291740) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 725156514947497992) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 93468018163726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926016521) (lf 3539273) (lf 115460130095146) (lf 40134926016521)) (node (lf 26941055131661) (lf 7895891089861657165840) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980237) (lf 8855274917277769089064) (lf 13758980237) (lf 13758980237)) (node (lf 16040943819) (lf 17248321572) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453732493) (lf 3506557) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3557072917) (lf 6641584554839210524696) (lf 3557072917) (lf 3557072917)) (node (lf 50033618231379) (lf 9371765743541136310324) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 1126010968322555978) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981046451145187332) (lf 819744752982736926) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4094074925) (lf 7822347312344609701912) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 9372026963314640552008) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 9002956938666584981512) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10478164998020239958028) (lf 918834390481076278) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14228750536) (lf 7822176178857304195102) (lf 14228750536) (lf 14228750536)) (node (lf 6375989279) (lf 1157559253780561928) (lf 6375989279) (lf 6375989279)) (node (lf 3211535) (lf 9003083042754686468110) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900803498022609030) (lf 3227987) (lf 135253487173706) (lf 900803498022609030)) (node (lf 12684992677) (lf 6715371526736136437776) (lf 12684992677) (lf 12684992677)) (node (lf 61028197523471) (lf 8043744278822639026216) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 13557309514) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 819744752043212816) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 7600833261072361553944) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8855337975369133785142) (lf 1744981) (lf 1744981)) (node (lf 1684412239320891446) (lf 1157560360137310318) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 5838675975) (lf 837761900606865448) (lf 5838675975) (lf 5838675975)) (node (lf 9298010295745849426076) (lf 6198817663272125448220) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 67626341195859) (lf 8855419053356566134862) (lf 67626341195859) (lf 67626341195859)) (node (lf 2089087) (lf 9002677717688710758412) (lf 2089087) (lf 2089087))) (node (node (lf 1318945) (lf 1116994973108994106) (lf 1318945) (lf 1318945)) (node (lf 118210990497927) (lf 9297978755151535980574) (lf 118210990497927) (lf 118210990497927)) (node (lf 778273) (lf 1157540562351046668) (lf 778273) (lf 778273)) (node (lf 3424537) (lf 130851816718356) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 7453250307880231714852) (lf 1335435)) (node (lf 98967322140834) (lf 1117005968225271886) (lf 98967322140834) (lf 98967322140834)) (node (lf 14027399305) (lf 7600842277067709333544) (lf 14027399305) (lf 14027399305)) (node (lf 1892515) (lf 1157555955648282638) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3309935) (lf 9002920943954426413126) (lf 13624500363)) (node (lf 3288719405) (lf 6346382606463792283672) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 9150548925446248644652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 945849391041364010) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 44531361882121) (lf 900809545872900120) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639529) (lf 8043591147639215128600) (lf 8120639529) (lf 8120639529)) (node (lf 5973401683) (lf 8043681238323460374586) (lf 5973401683) (lf 5973401683)) (node (lf 113643749955258445950943288) (lf 81372987424776) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 972878685320454280) (lf 1116987276527599660) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325167) (lf 9297915703657241051164) (lf 17114325167) (lf 17114325167)) (node (lf 6241869901) (lf 9372081016405773746266) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 945832894541742092) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9002956954059747770404) (lf 9597689991)) (node (lf 1342097980676988938) (lf 1135043456478969976) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1053962173263995018) (lf 7600878305864728363048) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8121032777) (lf 1157536164841340948) (lf 8121032777) (lf 8121032777))) (node (node (lf 112709673787531) (lf 3506553) (lf 112709673787531) (lf 112709673787531)) (node (lf 16174686381) (lf 6862900447727854010392) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 7896134300734210031662) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 1107994367903711265) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 900809546141335580) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751533025091626) (lf 9150422813661565763608) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 999917878962176198) (lf 9371864833728054919240) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827243499579) (lf 9127657480) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14698373259) (lf 900818892459933748) (lf 14698373259) (lf 14698373259)) (node (lf 1548473) (lf 9371873816738053865500) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 725160912994074632) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 9530310670) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 137450362978346) (lf 79791760605864921497911300)) (node (lf 90671650296583557193433100) (lf 7600761199080276983824) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1810637) (lf 7822320299542938452008) (lf 1810637) (lf 1810637)) (node (lf 15772246187) (lf 1157536165915082788) (lf 15772246187) (lf 15772246187))) (node (node (lf 25839664226311) (lf 3408255) (lf 25839664226311) (lf 25839664226311)) (node (lf 101716973625493) (lf 7527028270378879615000) (lf 101716973625493) (lf 101716973625493)) (node (lf 185823505596499) (lf 9298059832039456702516) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641074869) (lf 1157555960211685458) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516339658901) (lf 927831144039825438) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107757) (lf 9371873814539030609944) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 9371873843126332932172) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084829) (lf 1125974681821446152) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14832345237) (lf 981884785264377910) (lf 14832345237) (lf 14832345237)) (node (lf 1630279) (lf 7527046288075924013086) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1157503178955145228) (lf 17114587355) (lf 17114587355)) (node (lf 3408145) (lf 7305649324896429572116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1138699) (lf 3391829) (lf 134154512400466) (lf 1138699)) (node (lf 1433647) (lf 7895981161854204739600) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 9150566937645734903848) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 852001) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124972175) (lf 927831143100301328) (lf 113810124972175) (lf 113810124972175)) (node (lf 7986470967) (lf 6641611576436974796824) (lf 7986470967) (lf 7986470967)) (node (lf 14564368595) (lf 7896134305132256542774) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672231) (lf 1157562559563251828) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838921735) (lf 954855490918711336) (lf 5838921735) (lf 5838921735)) (node (lf 4228341791) (lf 6715326497336932417564) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139091) (lf 9298239990318203011150) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711704186634747966) (lf 7453223273088327909388) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270353) (lf 927851485340483656) (lf 270353) (lf 270353)) (node (lf 127007486173319) (lf 7896125284738862252062) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827033) (lf 1125988426924900364) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 9002902902068126203924) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1409359877) (lf 3227955) (lf 9076563786369625047076) (lf 1409359877)) (node (lf 57727649128457) (lf 1117009266760155220) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081294923) (lf 9150368779262130241576) (lf 50033081294923) (lf 50033081294923)) (node (lf 133056612319394) (lf 1157560353694859278) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 24740152582149) (lf 3457393) (lf 9224480037820018114642) (lf 24740152582149)) (node (lf 3288703017) (lf 6862891440528599253016) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 7600869301964008489006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323209296) (lf 1157555957527330858) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 79724190736521) (lf 963859940656201752) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 7379517368183718068248) (lf 12416639129) (lf 12416639129)) (node (lf 7986667603) (lf 9371846811632964010042) (lf 7986667603) (lf 7986667603)) (node (lf 136905775554777) (lf 90169080578056) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550660253) (lf 900815593925050414) (lf 12550660253) (lf 12550660253)) (node (lf 1056831) (lf 7379481341585722294300) (lf 1056831) (lf 1056831)) (node (lf 8389369941) (lf 9372081032898448162936) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 81373390077966) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1122313) (lf 3211591) (lf 1107975676206317604) (lf 1122313)) (node (lf 96218878664843) (lf 5829855753602429288464) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249052440094493458444) (lf 8855256902879259574312) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642281) (lf 1071945231933227028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95118293082253) (lf 3244411) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855234388183685070992) (lf 7822131139562495524888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 9371873826633658515502) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 945866983227408458) (lf 8389599349) (lf 8389599349))) (node (node (lf 29139004497941) (lf 963859940924637212) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845889723) (lf 7822320290746845429784) (lf 16845889723) (lf 16845889723)) (node (lf 1108007568553951430) (lf 8855401035659521736776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204713140411) (lf 137448081276936) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 981886983952629898) (lf 963869287243235380) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1515697) (lf 9372080982320913285148) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 765700456466169864) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 137448483930126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 92919001325703) (lf 3457357) (lf 130855172161606) (lf 92919001325703)) (node (lf 11879686315) (lf 6346391609265000529936) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 9371846801737359360040) (lf 1695823) (lf 1695823)) (node (lf 16980517037) (lf 141298250874916) (lf 16980517037) (lf 16980517037))) (node (node (lf 25840603750407) (lf 3539327) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702859460773) (lf 8043537104443686584344) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410819158163) (lf 9372026952319524274228) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117027414004367540) (lf 1157560358258262098) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 810733705035423890) (lf 1080953531370700830) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685107357) (lf 9150548914451132366872) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 9372026965513663807564) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 6272532573176966791180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 1144014371850010678) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419398) (lf 7600842271570151194654) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967038111) (lf 738678858970333196) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 9002749779680795328532) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2885804043) (lf 3318163) (lf 16375513192) (lf 2885804043)) (node (lf 61027123585067) (lf 7379517363785671557136) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 9298239969427482083368) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 15973228654) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955783) (lf 1080953530431176720) (lf 113810124955783) (lf 113810124955783)) (node (lf 16510288055) (lf 7527055291976643887128) (lf 16510288055) (lf 16510288055)) (node (lf 121510330785941) (lf 9371900852629469298742) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310421719) (lf 5460866824533992112136) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1252047979033116678) (lf 1116985077504344104) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 8523341879) (lf 8043492070646436053020) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 9371909876321398472788) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 108861046964236) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319057) (lf 1117002669690388552) (lf 1319057) (lf 1319057)) (node (lf 1035945575462789254) (lf 8043744273325080887326) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1810649) (lf 1157515273717448718) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 9076870022348193775636) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 115459727441956) (lf 90117)) (node (lf 3020234789) (lf 981896879892283468) (lf 3020234789) (lf 3020234789)) (node (lf 99135754527527676485877768) (lf 9372062969021915398174) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105561) (lf 891801246435426318) (lf 2105561) (lf 2105561))) (node (node (lf 11476770955) (lf 3490145) (lf 137454926381166) (lf 11476770955)) (node (lf 855780697969082510) (lf 9371864802941729341456) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 122609439694991) (lf 7527055302971760164908) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407411798191) (lf 17248993398) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842271574581174410) (lf 734173610880778264) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655849) (lf 9150368770466037219352) (lf 3825655849) (lf 3825655849)) (node (lf 14564368533) (lf 9298140897932261146678) (lf 14564368533) (lf 14564368533)) (node (lf 9372063017957968363702) (lf 9076428662987640897544) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84628054252200188107194376) (lf 819749701120606252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325103) (lf 6420223628153316507676) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 9372026971011221946454) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578693311) (lf 134149814779916) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 1105927) (lf 3424565) (lf 9224263839749136498724) (lf 1105927)) (node (lf 101166882300068) (lf 1135024764781297750) (lf 101166882300068) (lf 101166882300068)) (node (lf 1486237360290619402) (lf 7600869298665473605672) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577847527) (lf 10805739540) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3252619) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583703057) (lf 8043483061248158040088) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 8855274920576303972398) (lf 5436465169) (lf 5436465169)) (node (lf 16175194289) (lf 909835987185123398) (lf 16175194289) (lf 16175194289))) (node (node (lf 114910844559497) (lf 1144003925751349272) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524441) (lf 8043600154838469885976) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 9371873833230728282170) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 9002749773083725561864) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698127499) (lf 981880387217866798) (lf 14698127499) (lf 14698127499)) (node (lf 401441) (lf 7896026204447548293148) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 108862456733766) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 8781388847497343172622) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209157) (lf 3408201) (lf 9224480012531250675748) (lf 40133852209157)) (node (lf 8633913990596238000266) (lf 6862873421732043227152) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679563) (lf 7822257249148155150376) (lf 1679563) (lf 1679563)) (node (lf 1925323) (lf 1125988427461771284) (lf 1925323) (lf 1925323))) (node (node (lf 918820095555379338) (lf 3416479) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482805) (lf 9297870665461944008728) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 9150666020136072118318) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 1157559258209747018) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 9371846792941266337816) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 9298140907827865796680) (lf 5973401625) (lf 5973401625)) (node (lf 138005018534075) (lf 9224263824355973709832) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10478020867438799912972) (lf 1144013272338382900) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 2105505) (lf 6862945487022662680606) (lf 2105505) (lf 2105505)) (node (lf 8523604055) (lf 88519813693448) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 8781559984283183562766) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261177481) (lf 3490127) (lf 13556842570) (lf 110512261177481)) (node (lf 11611234445) (lf 7600770206279531741200) (lf 11611234445) (lf 11611234445)) (node (lf 43435743043599) (lf 9371873823335123632168) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957100478636) (lf 17248370730) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 81605370723237347941498886) (lf 774708755769425936) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098979476296204436) (lf 6420241640352802766872) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1089988771796639890) (lf 7822320307239519846454) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827109511223) (lf 141303753916520) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3691241497) (lf 783718705078321192) (lf 3691241497) (lf 3691241497)) (node (lf 12684992669) (lf 9372026936926361485336) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 9150548944137946316878) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980599005) (lf 81373255860236) (lf 16980599005) (lf 16980599005))) (node (node (lf 14966579343) (lf 963872585778118714) (lf 14966579343) (lf 14966579343)) (node (lf 127007486189767) (lf 8043600158137004769310) (lf 127007486189767) (lf 127007486189767)) (node (lf 778333) (lf 891801246301208588) (lf 778333) (lf 778333)) (node (lf 3293463) (lf 111060607123476) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 135250937036836) (lf 1204359)) (node (lf 99517413531813) (lf 1144026466477916236) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 6641611585233067819048) (lf 13490512009) (lf 13490512009)) (node (lf 9445732885817342951584) (lf 88520216346638) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 13624270987) (lf 3211631) (lf 1098971775352242218) (lf 13624270987)) (node (lf 1071961176731410574) (lf 9372080975723843518480) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 7822320301741961707564) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 1157533967294447658) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 810737553325326360) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 7379508360984463310872) (lf 3825639449) (lf 3825639449)) (node (lf 16443416725) (lf 9372080996614564446262) (lf 16443416725) (lf 16443416725)) (node (lf 9372058511608756486326) (lf 7305550239107557474312) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 828750302635262088) (lf 954857689941966892) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819292319) (lf 7600815248872875294748) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 9298239996915272777818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 765688909446594572) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 122887) (lf 3375425) (lf 9076707901557701165092) (lf 122887)) (node (lf 828759099802157192) (lf 1144034163059310682) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1053962173398221003) (lf 9150395800859894513704) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8121098345) (lf 891801246838079508) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017453136398098442) (lf 3424633) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174686383) (lf 6420178589958019465240) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 7896107279136445759534) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 141300532576326) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850312) (lf 783715955829489692) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 7379535382582227583000) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 9298239979323086733370) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 108860778528776) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14698143883) (lf 1144009973803499566) (lf 14698143883) (lf 14698143883)) (node (lf 1564849) (lf 9150485866255372320796) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 1157502079175065608) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 108861181181966) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 11409358890) (lf 40134926082057)) (node (lf 33538124898341) (lf 8043465042451602014224) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712333) (lf 9150422822457658785832) (lf 1712333) (lf 1712333)) (node (lf 16040943787) (lf 1157518573728776228) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 7852171301) (lf 6715371531134182948888) (lf 7852171301) (lf 7852171301)) (node (lf 1522266157846528083) (lf 7822320306140008218676) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134706483601589) (lf 1157562556744679498) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10182981059645284720644) (lf 837759151492251678) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094074909) (lf 7896134288639582126104) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 9298276015816687157320) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 1071931485487693832) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 927841589735833654) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1671368) (lf 7895963155152276619294) (lf 1671368) (lf 1671368)) (node (lf 8523603999) (lf 1107974028146950152) (lf 8523603999) (lf 8523603999)) (node (lf 3244303) (lf 9224443971639603740686) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900812294115631238) (lf 3277139) (lf 137452510462026) (lf 900812294115631238)) (node (lf 11611185293) (lf 9371702673355143708688) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465358) (lf 8855401018067335692328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 17248632906) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 96216999387271) (lf 837759150552727568) (lf 96216999387271) (lf 96216999387271)) (node (lf 466999) (lf 7895981166252251250712) (lf 466999) (lf 466999)) (node (lf 64327135158293) (lf 9150485880549023481910) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537855774774) (lf 1157562559160598638) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5838921753) (lf 900812295390167080) (lf 5838921753) (lf 5838921753)) (node (lf 1564735) (lf 6346391615862070296604) (lf 1564735) (lf 1564735)) (node (lf 67626072694859) (lf 9298140911126400680014) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243729007) (lf 9076464693983683182604) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270367) (lf 1135009371618508858) (lf 270367) (lf 270367)) (node (lf 127007083520135) (lf 9371765731446508404766) (lf 127007083520135) (lf 127007083520135)) (node (lf 729169) (lf 88520082128908) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 134150351650836) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335443) (lf 3506477) (lf 7748398213060121411620) (lf 1335443)) (node (lf 98967590576290) (lf 1135020366734786638) (lf 98967590576290) (lf 98967590576290)) (node (lf 14564270217) (lf 7895990182247599030312) (lf 14564270217) (lf 14564270217)) (node (lf 1990891) (lf 1098966829294845966) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3375473) (lf 9076870049835984470086) (lf 1155085)) (node (lf 3288719401) (lf 6420169582758764707864) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 9371909854331165917228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 1157540564364312618) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82209907429036952849072140) (lf 918823944382414872) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 9150395792063801491480) (lf 8120639513) (lf 8120639513)) (node (lf 6376054867) (lf 8855337977568157040698) (lf 6376054867) (lf 6376054867)) (node (lf 113643749955258445950812216) (lf 666607518621007880) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7969822190145161560200) (lf 810743601377476654) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 9371702679952213475356) (lf 17114325151) (lf 17114325151)) (node (lf 8389369947) (lf 9298276037806919712880) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 1071933684510949388) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 9076743930354720194596) (lf 13355786375)) (node (lf 1342104577746755594) (lf 1144050655733727352) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1053962173398212746) (lf 7822239234749645635624) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121032745) (lf 945844442366623764) (lf 8121032745) (lf 8121032745))) (node (node (lf 95118293049483) (lf 3539321) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879653521) (lf 7379409281792660979736) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 8855364992568851546158) (lf 14027448521) (lf 14027448521)) (node (lf 16846315731) (lf 1107994370789785670) (lf 16846315731) (lf 16846315731))) (node (node (lf 1728659) (lf 918823944650850332) (lf 1728659) (lf 1728659)) (node (lf 12685107371) (lf 9297996766251510611992) (lf 12685107371) (lf 12685107371)) (node (lf 1108007568621101266) (lf 8855365006862502707272) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1702428837122097210) (lf 130851011411976) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 837756402579685514) (lf 918833290969448500) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 1548465) (lf 9371909845535072895004) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 738678858701897736) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 130851414065166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605869319544422404) (lf 3293515) (lf 111063962566726) (lf 79791760605869319544422404)) (node (lf 11068316686594672459788) (lf 7895909104260166680592) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832738445) (lf 7896107275837910876200) (lf 14832738445) (lf 14832738445)) (node (lf 16980517099) (lf 945846092506480676) (lf 16980517099) (lf 16980517099))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 7600815246673852039192) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 9371864822732938641460) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 1098993768604794962) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525703317) (lf 954852741804097566) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107741) (lf 7896161310237346398232) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 9371900864724097204300) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 5460875833932270125068) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12684861581) (lf 1080963977066709046) (lf 12684861581) (lf 12684861581)) (node (lf 47834058006599) (lf 7600833264370896437278) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 725160913262510092) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 7453223277486374420500) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006739467) (lf 3424597) (lf 135254024044626) (lf 1006739467)) (node (lf 26941189349391) (lf 7527055287578597376016) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 9298140890235679752232) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043718479918) (lf 1319016) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198713999) (lf 954852740864573456) (lf 113811198713999) (lf 113811198713999)) (node (lf 12752191671) (lf 6715398552731947221016) (lf 12752191671) (lf 12752191671)) (node (lf 134704738771155) (lf 8855364996966898057270) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 1126035157578367094) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1252030385236410374) (lf 963862690173468712) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 8523341883) (lf 7526983236581629083676) (lf 8523341883) (lf 8523341883)) (node (lf 14832853203) (lf 9372026966613175435342) (lf 14832853203) (lf 14832853203)) (node (lf 115457138711704186634616894) (lf 8781388846397831544844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 963880282359513160) (lf 1319071) (lf 1319071)) (node (lf 1035945575865450695) (lf 7896134291938117009438) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827025) (lf 725160913396727822) (lf 1827025) (lf 1827025)) (node (lf 3440925) (lf 9076689878363098628116) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 2483101701) (lf 3277107) (lf 7453376408669798318116) (lf 2483101701)) (node (lf 10920940896786848227336) (lf 1135023665269669972) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1486237360290627659) (lf 9297942731852075089960) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 958569) (lf 1125988427059118094) (lf 958569) (lf 958569))) (node (node (lf 42332338626565) (lf 3482023) (lf 1108016358136594536) (lf 42332338626565)) (node (lf 3288702993) (lf 7379400274593406222360) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 7600878309163263246382) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323012656) (lf 1157559256062263338) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059469) (lf 981874339165716504) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 7527091320773662916632) (lf 16711622839) (lf 16711622839)) (node (lf 6376054855) (lf 9371864826031473524794) (lf 6376054855) (lf 6376054855)) (node (lf 136905775554745) (lf 6272631650169745866760) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698143901) (lf 918829992434565166) (lf 14698143901) (lf 14698143901)) (node (lf 499769) (lf 7527055294175667142684) (lf 499769) (lf 499769)) (node (lf 6241820701) (lf 88519813898248) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 8781316789903305113614) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541129293831) (lf 3227975) (lf 1125990074984235044) (lf 22541129293831)) (node (lf 129205167038635) (lf 6198790635077291409424) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495245659191222284) (lf 9150404808059149271080) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 62129453998121) (lf 1098966829697499156) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479126669) (lf 3277179) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959873589) (lf 7895918115857467949080) (lf 3959873589) (lf 3959873589)) (node (lf 16174948557) (lf 8855401021365870575662) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 1157540566511796298) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 981874339434151964) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856939) (lf 7896107267041817853976) (lf 16845856939) (lf 16845856939)) (node (lf 1777753) (lf 9298122893429356281928) (lf 1777753) (lf 1777753)) (node (lf 139105067229371) (lf 765686710423339016) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 981886983818330250) (lf 981883685752750132) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 1515681) (lf 6346436652957855711262) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 891801246032773128) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 7453250295785603809294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 3490125) (lf 134153707094086) (lf 110511187370119)) (node (lf 103915460059301) (lf 6641539514444890226704) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523139655) (lf 9371864816135868874792) (lf 44535523139655) (lf 44535523139655)) (node (lf 16174915757) (lf 1157555957124677668) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863536647) (lf 734170311808974864) (lf 43433863536647) (lf 43433863536647)) (node (lf 134702322458773) (lf 8855193843688383250456) (lf 134702322458773) (lf 134702322458773)) (node (lf 133605361377491) (lf 9372080995515052818484) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513849524) (lf 1126015366369067090) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954848893111279762) (lf 1116982328389730334) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16980091067) (lf 9371909843336049639448) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 9372062994310682837068) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 7453124193896525578252) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 4228112399) (lf 900822190994817082) (lf 4228112399) (lf 4228112399)) (node (lf 1468216364308684806) (lf 7895990176750040891422) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114587343) (lf 1157515273583230988) (lf 17114587343) (lf 17114587343)) (node (lf 3178773) (lf 9076536755975767752724) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033287691) (lf 3375457) (lf 16509747304) (lf 5033287691)) (node (lf 61026049810447) (lf 7896026197850478526480) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439695047) (lf 9372026945722454507560) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192058031) (lf 17248927854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198828687) (lf 1116982327450206224) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252682408119) (lf 7600842268271616311320) (lf 135252682408119) (lf 135252682408119)) (node (lf 16443416787) (lf 8043744286519220420662) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421687) (lf 6051162634893771505672) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1253401) (lf 1134999476013858856) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 8855148809891132719132) (lf 4228243487) (lf 4228243487)) (node (lf 14967070931) (lf 9372026969911710318676) (lf 14967070931) (lf 14967070931)) (node (lf 140204578889951) (lf 111060070252556) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1351843) (lf 1135017068199903304) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442438) (lf 8855401012569777553438) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1810641) (lf 10805690382) (lf 1810641) (lf 1810641)) (node (lf 3473695) (lf 9076897043945958047764) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3244331) (lf 11006705700) (lf 90119)) (node (lf 3557105701) (lf 1080976071694614604) (lf 3557105701) (lf 3557105701)) (node (lf 12101532535098593320968) (lf 9372080983420424912926) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1777825) (lf 1157533965415399438) (lf 1777825) (lf 1777825))) (node (node (lf 13624254603) (lf 3514795) (lf 135256305746036) (lf 13624254603)) (node (lf 1071961176731410602) (lf 9371873810140984098832) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 131405532717199) (lf 7896026213243641315372) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 16778535034) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174406) (lf 756694357796782104) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655833) (lf 9297942723055982067736) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 9150666024534118629430) (lf 134704738771093) (lf 134704738771093)) (node (lf 9372063017957968232630) (lf 5460875831733246869512) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 101715094446217) (lf 900814494413422636) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819325087) (lf 6641584557038233780252) (lf 12819325087) (lf 12819325087)) (node (lf 14698569931) (lf 9372062999808240975958) (lf 14698569931) (lf 14698569931)) (node (lf 140204310388959) (lf 135249326424076) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 7748542328248197529636) (lf 1006706695)) (node (lf 96768365985928) (lf 1144031964036055126) (lf 96768365985928) (lf 96768365985928)) (node (lf 120410416455883) (lf 7822230227550390878248) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 17248190484) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3277175) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 9371648634557661675544) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9371783754641110941742) (lf 5436448841) (lf 5436448841)) (node (lf 132507191877809) (lf 1157536168196784198) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6493974569610265067656) (lf 734173611149213724) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622825) (lf 9150404799263056248856) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 8855419042361449857082) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 9076536749378697986056) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698373277) (lf 1080959579020197934) (lf 14698373277) (lf 14698373277)) (node (lf 96718788214909369626001440) (lf 9371765730346996776988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 17247830049) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 9076536752677232869390) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 108863060230186) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 7526956208386795044880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 7896044225443127574568) (lf 13758980237) (lf 13758980237)) (node (lf 1925291) (lf 1157562553120800788) (lf 1925291) (lf 1925291))) (node (node (lf 918828891648401546) (lf 3441021) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639461) (lf 6346436649659320827928) (lf 3825639461) (lf 3825639461)) (node (lf 8855378520966094717072) (lf 9372062977818008420398) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727329169461) (lf 1107996569813041226) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801122309) (lf 783715955963707422) (lf 46732801122309) (lf 46732801122309)) (node (lf 4094124061) (lf 7896125281440327368728) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 9371927884122838220872) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134042) (lf 909801898499457032) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10478164982626875768844) (lf 837769597188259894) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445588753034933305504) (lf 7379454321087469649950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054815) (lf 141296371826696) (lf 6376054815) (lf 6376054815)) (node (lf 3178765) (lf 9076743918260092289038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110512261243017) (lf 3162451) (lf 130855440597066) (lf 110512261243017)) (node (lf 11879686309) (lf 7895918111459421437968) (lf 11879686309) (lf 11879686309)) (node (lf 52232104534031) (lf 7896161319033439420456) (lf 52232104534031) (lf 52232104534031)) (node (lf 138554170245292) (lf 13288874054) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 81605370723245044522893318) (lf 783715955024183312) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1098981675319459988) (lf 7379472332187444281368) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1089990970819895442) (lf 7896107283534492270646) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 66528440148023) (lf 141304022384744) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838725145) (lf 810740302842593320) (lf 5838725145) (lf 5838725145)) (node (lf 16980091053) (lf 9372062965723380514840) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 666609717644263436) (lf 16980598973) (lf 16980598973))) (node (node (lf 14966841503) (lf 981886984287633466) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986823) (lf 8855256897381701435422) (lf 113812943986823) (lf 113812943986823)) (node (lf 778329) (lf 909815644810723340) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 115458653700116) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 137449960325156) (lf 1335431)) (node (lf 810742502202319010) (lf 963883580894396494) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 114912455614601) (lf 6715398561528040243240) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 141296774479886) (lf 1925351) (lf 1925351))) (node (node (lf 1400971) (lf 3244399) (lf 1107978974741200938) (lf 1400971)) (node (lf 1071961176664260750) (lf 5829873772398985314328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131406606491791) (lf 7896107278036934131756) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017710) (lf 909820594022334506) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 26939175854089) (lf 819744752580083736) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639541) (lf 7600869289869380583448) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406036) (lf 7822320309438543102010) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 639585920856735752) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711117960) (lf 963864889196724268) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 17114325175) (lf 7895963154052764991516) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 9298276025712291807322) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 9076563773175485513740) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 9224281854147646013476) (lf 4764852231)) (node (lf 1400875) (lf 1117024659922944112) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 9297969753449839362088) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7584161865) (lf 1157533965818052628) (lf 7584161865) (lf 7584161865))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879686313) (lf 6641539518842936737816) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 8855337970971087274030) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 1071965573770756166) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252833928) (lf 810737553593761820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624193450027) (lf 7600896311467144855576) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804653068487) (lf 9298276008120105762874) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 111059801817096) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14698373279) (lf 819754099167117364) (lf 14698373279) (lf 14698373279)) (node (lf 1564833) (lf 9371846795140289593372) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 725157614459142152) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 111060204470286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 134151828045866) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 5829873768000938803216) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 9297996775047603634216) (lf 14027432077) (lf 14027432077)) (node (lf 16846250187) (lf 1157533966891794468) (lf 16846250187) (lf 16846250187))) (node (node (lf 17043571204107) (lf 3359103) (lf 17043571204107) (lf 17043571204107)) (node (lf 7852171285) (lf 6862945483724127797272) (lf 7852171285) (lf 7852171285)) (node (lf 185823237144659) (lf 7896107282434980642868) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 141301337882706) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670547) (lf 900809546275553310) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107765) (lf 8043708241229526974488) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 9372062992111659581512) (lf 8120901657) (lf 8120901657)) (node (lf 9372076526007534436538) (lf 1098953083654569992) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10537312397) (lf 954863187500105782) (lf 10537312397) (lf 10537312397)) (node (lf 1736904) (lf 8043537107742221467678) (lf 1736904) (lf 1736904)) (node (lf 14967070935) (lf 1125988426656464904) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 90169885884436) (lf 3260687) (lf 3260687)))) (node (node (node (lf 900812294652502150) (lf 3293523) (lf 14093713490) (lf 900812294652502150)) (node (lf 12684992653) (lf 6420241635954756255760) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929432590) (lf 9150548923247225389096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574767) (lf 14094180434) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113809185431687) (lf 900809545336029200) (lf 113809185431687) (lf 113809185431687)) (node (lf 516151) (lf 8043555118842196099096) (lf 516151) (lf 516151)) (node (lf 12544200349672429731860) (lf 9371846809433940754486) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204444672243) (lf 1157560360539963508) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5838725127) (lf 918826693899681832) (lf 5838725127) (lf 5838725127)) (node (lf 4228341815) (lf 6420178592157042720796) (lf 4228341815) (lf 4228341815)) (node (lf 12765696389844770185298) (lf 9371927887421373104206) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 69826975227999) (lf 90169349013516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270365) (lf 1144016570873266234) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 7896044219945569435678) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194915959185433296928) (lf 141296640262156) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 135249863294996) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 89070240874630) (lf 3506479) (lf 765702103586127908) (lf 89070240874630)) (node (lf 1384489) (lf 1144027565989544014) (lf 1384489) (lf 1384489)) (node (lf 972891882211819656) (lf 8043564134837543878696) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925283) (lf 1157559254183215118) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559947) (lf 3408241) (lf 9076897071433748742214) (lf 15944059559947)) (node (lf 3288719377) (lf 6641530511643681980440) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 9372026947921477763116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372022478413690945710) (lf 141298653528106) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82209907429036952849072136) (lf 927831143637172248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 9371756720948718764056) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 9150485882748046737466) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445145505848) (lf 8781316786604770230280) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671595667) (lf 819750800632234030) (lf 10671595667) (lf 10671595667)) (node (lf 9371806279240076607646) (lf 7379472334386467536924) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869853) (lf 9372063014101892137072) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1107962482066784268) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 9224317882944665042980) (lf 13355835527)) (node (lf 1342104577880973322) (lf 1144052854756982908) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1679437) (lf 7896026211044618059816) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 1157540562887917588) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093899) (lf 3187075) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686377) (lf 7526983234382605828120) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 9150512897748741242926) (lf 16174948559) (lf 16174948559)) (node (lf 1126035163149394130) (lf 1157560357452955718) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 1220629) (lf 927831143905607708) (lf 1220629) (lf 1220629)) (node (lf 16845873339) (lf 9371783742546483036184) (lf 16845873339) (lf 16845873339)) (node (lf 1108004270019068102) (lf 9371873840927309676616) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1702429936633724986) (lf 134149546344456) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 981871590655541386) (lf 927840490224205876) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1548449) (lf 9372026939125384740892) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 9127075848) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 134149948997646) (lf 3416479) (lf 3416479)))) (node (node (node (lf 84122371432583) (lf 3342667) (lf 115462009143366) (lf 84122371432583)) (node (lf 97318390292645) (lf 9371648630159615164432) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679501) (lf 9150485872852442087464) (lf 1679501) (lf 1679501)) (node (lf 15772262573) (lf 1157540563961659428) (lf 15772262573) (lf 15772262573))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025301) (lf 7822176175558769311768) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211795902611) (lf 9371909858729212428340) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 1157559258746617938) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117110136316053) (lf 963859941058854942) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107381) (lf 9371900836136794882072) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 8855401037858544992332) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619420) (lf 6051171644292049518604) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345229) (lf 1116992774085738550) (lf 14832345229) (lf 14832345229)) (node (lf 47834057990151) (lf 7895981169550786134046) (lf 47834057990151) (lf 47834057990151)) (node (lf 14967038159) (lf 666609719321985036) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 7748371182666264117268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885787659) (lf 3359067) (lf 137453047332946) (lf 2885787659)) (node (lf 61026184060971) (lf 7600842263873569800208) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967751) (lf 9371927866530652176424) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740299874350) (lf 2105448) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113810124955787) (lf 963859940119330832) (lf 113810124955787) (lf 113810124955787)) (node (lf 135252682408119) (lf 6862972505321892069400) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311307530389) (lf 9150512902146787754038) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204444672183) (lf 1157562559697469558) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1252047977422454790) (lf 981877088682983464) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 4228309039) (lf 7600770212876601507868) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 9372062995410194464846) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186097745982) (lf 9076536751577721241612) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319069) (lf 981894680869027912) (lf 1319069) (lf 1319069)) (node (lf 963883583378350214) (lf 7896161313535881281566) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105567) (lf 738678859104550926) (lf 2105567) (lf 2105567)) (node (lf 3473693) (lf 9076743921558627172372) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1409392645) (lf 3309875) (lf 7748524313849688014884) (lf 1409392645)) (node (lf 97318121808009) (lf 981902377450422358) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175256455500821782538) (lf 9371729708147047514152) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 860197) (lf 1157562552718147598) (lf 860197) (lf 860197))) (node (node (lf 24740957921293) (lf 3506545) (lf 1108019656671527016) (lf 24740957921293)) (node (lf 7583703085) (lf 7526974227183351070744) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 7896026214343152943150) (lf 5436465229) (lf 5436465229)) (node (lf 111225898279995991730552880) (lf 1107978977626996778) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 97316511015049) (lf 1080953530968047640) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 7600878297068635340824) (lf 12416622761) (lf 12416622761)) (node (lf 7986733143) (lf 8043708259921224646714) (lf 7986733143) (lf 7986733143)) (node (lf 136905775325369) (lf 7305649318299359805448) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550643859) (lf 927837191689322542) (lf 12550643859) (lf 12550643859)) (node (lf 499761) (lf 7600842270470639566876) (lf 499761) (lf 499761)) (node (lf 8389369933) (lf 88520082333708) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 90169483231246) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13745036271621) (lf 3260743) (lf 9076870031144286797860) (lf 13745036271621)) (node (lf 129205167055019) (lf 6346364587667236257808) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027432139) (lf 9371765736944066543656) (lf 14027432139) (lf 14027432139)) (node (lf 66527500509225) (lf 1157559254585868308) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3309947) (lf 112711552868493) (lf 112711552868493)) (node (lf 20535754804) (lf 8043492068447412797464) (lf 20535754804) (lf 20535754804)) (node (lf 14027432081) (lf 9150548926545760272430) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 141300801011786) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29138736029701) (lf 1116982328255512604) (lf 29138736029701) (lf 29138736029701)) (node (lf 1126004373065261226) (lf 8043681219631762702360) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 5973401685) (lf 9371909869724328706120) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 9076563770976462258184) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 981886983952547978) (lf 1080962877555081268) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 2105529) (lf 6420223629252828135454) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 909815644542287880) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 8781415869095107444750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 3359055) (lf 135253218738246) (lf 110512261111943)) (node (lf 95119232770189) (lf 6715326490739862650896) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139599) (lf 7822347321140702724136) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980222125) (lf 1098968479837356068) (lf 16980222125) (lf 16980222125))) (node (node (lf 43433863667727) (lf 734172510832263184) (lf 43433863667727) (lf 43433863667727)) (node (lf 846777897163456660) (lf 9150341748868272947224) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120410953375891) (lf 8043618185729653817398) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982617780) (lf 1157562557281550418) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 954862087250813074) (lf 1134996726899245086) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685058221) (lf 8855419023669752184856) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 9372081008709192351820) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025498824769596) (lf 8781289767206029213708) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6375596047) (lf 918836589504331834) (lf 6375596047) (lf 6375596047)) (node (lf 1468220762355195910) (lf 7600869293167915466782) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14966972575) (lf 10805673996) (lf 14966972575) (lf 14966972575)) (node (lf 3277077) (lf 9224110708565712601108) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033517067) (lf 3408225) (lf 16778215528) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 9371765723749927010320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717255) (lf 9298275998224501112872) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 16375881844) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6420178585566483398790) (lf 1134996725959720976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16510337207) (lf 7822203197156533583896) (lf 16510337207) (lf 16510337207)) (node (lf 14295916693) (lf 8855401025763917086774) (lf 14295916693) (lf 14295916693)) (node (lf 140204310323415) (lf 76974940848136) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1677893641) (lf 1144006675268616232) (lf 1677893641) (lf 1677893641)) (node (lf 8523341871) (lf 9150296715071022415900) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 9372062998708729348180) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889919) (lf 115458116829196) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1400995) (lf 1144024267454660680) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 9150548917749667250206) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 17248141326) (lf 2105565) (lf 2105565)) (node (lf 3490079) (lf 93469494558756) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 141837671120900) (lf 3260715) (lf 130852890460196) (lf 141837671120900)) (node (lf 3557138469) (lf 1117004868713644108) (lf 3557138469) (lf 3557138469)) (node (lf 14027399367) (lf 7379472340983537303592) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 909815644944941070) (lf 2105553) (lf 2105553))) (node (node (lf 1171595) (lf 3539297) (lf 137455329034356) (lf 1171595)) (node (lf 1071953480082866318) (lf 9372026932528314974224) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 131406606491847) (lf 9371765739143089799212) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407143362735) (lf 17249026170) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842271574514024582) (lf 774708756306296856) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639543) (lf 9371729699350954491928) (lf 8120639543) (lf 8120639543)) (node (lf 16443482325) (lf 9372026953419035902006) (lf 16443482325) (lf 16443482325)) (node (lf 9150697582724241866934) (lf 6051171642093026263048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119307280490633) (lf 918828892922937388) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325179) (lf 6715371533333206204444) (lf 17114325179) (lf 17114325179)) (node (lf 16846119123) (lf 9372081014206750490710) (lf 16846119123) (lf 16846119123)) (node (lf 140204310257855) (lf 137448349712396) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 73735) (lf 3506491) (lf 909817291662245924) (lf 73735)) (node (lf 101166412497032) (lf 1080983768276009050) (lf 101166412497032) (lf 101166412497032)) (node (lf 129207314784459) (lf 7896017203845363302440) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577781959) (lf 765700457271476244) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 3309943) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702697) (lf 6198817661073102192664) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 7600959373956556062766) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731607728) (lf 945864784204152902) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674566190327676371080) (lf 756694358065217564) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 9297978751853001097240) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 9150566947541339553850) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410180837560) (lf 9224110701968642834440) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 12550660243) (lf 1116988376039227438) (lf 12550660243) (lf 12550660243)) (node (lf 1564861) (lf 7379535384781250838556) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 141303619682337) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 9224110705267177717774) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 111062083518506) (lf 40133852274697)) (node (lf 1417261) (lf 7600743184681767469072) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 8043618178033072422952) (lf 14832738507) (lf 14832738507)) (node (lf 16846282987) (lf 11007172644) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828892453707914) (lf 3473789) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094074917) (lf 6420223625954293252120) (lf 4094074917) (lf 4094074917)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1157560357721391178) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931263069331460) (lf 810737553727979550) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389107771) (lf 9371864807339775852568) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 9298239987019668127816) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134010) (lf 945830695518486536) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10478164998020239958036) (lf 900819991971561526) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 14295867593) (lf 7600815249972386922526) (lf 14295867593) (lf 14295867593)) (node (lf 8523604047) (lf 1098966828892192776) (lf 8523604047) (lf 8523604047)) (node (lf 3244301) (lf 1071934784022577166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 756688309946753158) (lf 3195219) (lf 134153975529546) (lf 756688309946753158)) (node (lf 11879686285) (lf 8043492064049366286352) (lf 11879686285) (lf 11879686285)) (node (lf 61028197556239) (lf 9371900844932887904296) (lf 61028197556239) (lf 61028197556239)) (node (lf 138554572898476) (lf 17248600134) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113809185431691) (lf 810737552788455440) (lf 113809185431691) (lf 113809185431691)) (node (lf 9002857885867424645268) (lf 7527046284777389129752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089990970954113170) (lf 8043681236124437119030) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69826975031351) (lf 1157559260625666158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691192327) (lf 819747502097350696) (lf 3691192327) (lf 3691192327)) (node (lf 16980091037) (lf 9372080980121890029592) (lf 16980091037) (lf 16980091037)) (node (lf 52232909905995) (lf 9371909873022863589454) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513900345000124) (lf 8781316788803793485836) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581619609742) (lf 1080966176089964602) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 127008023060679) (lf 9150404802561591132190) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056863) (lf 945844441829752844) (lf 1056863) (lf 1056863)) (node (lf 3408153) (lf 9932963860) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 7305676355290286866468) (lf 1204363)) (node (lf 94569275629730) (lf 1080977171206242382) (lf 94569275629730) (lf 94569275629730)) (node (lf 119310502125705) (lf 7379481348182792060968) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 1071945231530573838) (lf 1990887) (lf 1990887))) (node (node (lf 1663115) (lf 3285391) (lf 9076897056040585953322) (lf 1663115)) (node (lf 1450033) (lf 6198808653873847435288) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 9150485875051465343020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 1157536166317735978) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898505) (lf 837759151089598488) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 7896017195049270280216) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 7896107285733515526202) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 6051198663690790535176) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 972878685320454292) (lf 1080958479508570156) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819226783) (lf 9150341751067296202780) (lf 12819226783) (lf 12819226783)) (node (lf 6241869909) (lf 9372063002007264231514) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 9076689873965052117004) (lf 2105473) (lf 2105473)))) (node (node (node (lf 581639) (lf 3440961) (lf 945846088681275428) (lf 581639)) (node (lf 32438747504683) (lf 1144046257687216240) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576194228362) (lf 7379517376979811090472) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7584161833) (lf 909815645347594260) (lf 7584161833) (lf 7584161833))) (node (node (lf 95117487743115) (lf 3473785) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686289) (lf 6715326495137909162008) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 9371846805035894243374) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 1157559257941311558) (lf 16846348531) (lf 16846348531))) (node (node (lf 1220755) (lf 819744752848519196) (lf 1220755) (lf 1220755)) (node (lf 8254873643) (lf 7896044216647034552344) (lf 8254873643) (lf 8254873643)) (node (lf 9076798002144061571270) (lf 9372062984415078187066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727731871803) (lf 115457848393736) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698373267) (lf 837768497676632116) (lf 14698373267) (lf 14698373267)) (node (lf 2105535) (lf 9371864809538799108124) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1157503178686709768) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 115458251046926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 135251339690026) (lf 79791760533807327459983364)) (node (lf 33538124898317) (lf 6420169578360718196752) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027432077) (lf 9371783751342576058408) (lf 14027432077) (lf 14027432077)) (node (lf 16846250155) (lf 909817295487451172) (lf 16846250155) (lf 16846250155))) (node (node (lf 25839664226315) (lf 3383707) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593222676) (lf 7379454317788934766616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505580115) (lf 8043681235024925491252) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 1071972170840522834) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283283) (lf 918823944785068062) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009373) (lf 9150512885654113337368) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 9372081006510169096264) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 1107960283043528712) (lf 2072701) (lf 2072701))) (node (node (lf 12684861589) (lf 963870386754863158) (lf 12684861589) (lf 12684861589)) (node (lf 1736908) (lf 9150341752166807830558) (lf 1736908) (lf 1736908)) (node (lf 14967070927) (lf 725157614727577612) (lf 14967070927) (lf 14967070927)) (node (lf 3375377) (lf 6272631656766815633428) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294652559497) (lf 3342675) (lf 130855977467986) (lf 900812294652559497)) (node (lf 6936768500368374268044) (lf 7600833256674315042832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300615) (lf 9371909852132142661672) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856700463) (lf 17248698450) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938927759) (lf 918823943845543952) (lf 96217938927759) (lf 96217938927759)) (node (lf 974903) (lf 9371720692151699734552) (lf 974903) (lf 974903)) (node (lf 12544308438262711230484) (lf 9371864823832450269238) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 136905775538391) (lf 1126034058066739316) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838921759) (lf 927833893154439208) (lf 5838921759) (lf 5838921759)) (node (lf 4228341807) (lf 6641539521041959993372) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185290) (lf 9150666037728258162766) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 115457138711704186634747998) (lf 6272631652368769122316) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270361) (lf 918844286085726280) (lf 270361) (lf 270361)) (node (lf 118211393151111) (lf 7600977379558972555294) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827037) (lf 1157559254048997388) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 137448886583316) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 872488965) (lf 3195187) (lf 9002776810074652622884) (lf 872488965)) (node (lf 57727112224777) (lf 963886879429279828) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8855220874082240544808) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 1107974028549603342) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559941) (lf 3441009) (lf 9076897078030818508882) (lf 15944059559941)) (node (lf 7583703087) (lf 6715317487938654404632) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 9372080991117006307372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 1071950180607967274) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 954852741401444376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 6863008534118911098904) (lf 12416639145) (lf 12416639145)) (node (lf 5839151175) (lf 9298059835337991585850) (lf 5839151175) (lf 5839151175)) (node (lf 113643749955257345633878072) (lf 9002677715489687502856) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10671595659) (lf 837765199141748782) (lf 10671595659) (lf 10671595659)) (node (lf 516157) (lf 7895981168451274506268) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 9372081028500401651824) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 6051198666989325418510) (lf 1056881) (lf 1056881)))) (node (node (node (lf 108861181722759) (lf 3547567) (lf 1071946878650482724) (lf 108861181722759)) (node (lf 102816082665643) (lf 5756068777307456864272) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052440094493458444) (lf 8043600163634562908200) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642313) (lf 141297177133076) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686353) (lf 7600770210677578252312) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 9298086850338686091310) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1157562556476244038) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 954852741669879836) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819325099) (lf 7600959361861928157208) (lf 12819325099) (lf 12819325099)) (node (lf 1108007568621101254) (lf 8043744296414825070664) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140443) (lf 135249057988616) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 981886983952629906) (lf 954862087988478004) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 2105533) (lf 9372062967922403770396) (lf 2105533) (lf 2105533)) (node (lf 1826911) (lf 10805641224) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 135249460641806) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499207) (lf 3391821) (lf 13288407110) (lf 110510650499207)) (node (lf 97318390292621) (lf 6198817656675055681552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738445) (lf 9298059825442386935848) (lf 14832738445) (lf 14832738445)) (node (lf 16980517069) (lf 90170758856740) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863553039) (lf 3506559) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 7895963151853741735960) (lf 103915996881045) (lf 103915996881045)) (node (lf 133605361361107) (lf 9150666023434607001652) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863540) (lf 1108000967859552338) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 117110136348821) (lf 981874339568369694) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107373) (lf 8043744270026546003992) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 9371909871923351961676) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 78074720927756) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414157133615890572) (lf 1135007172595253302) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468220762757857351) (lf 7379481342685233922078) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587351) (lf 1157506477490077708) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 8781388850795878055956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 15972810856) (lf 5033271307)) (node (lf 34637770743823) (lf 7895990169053459496976) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 9150666016837537234984) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 15972810785) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911367) (lf 981874338628845584) (lf 96217938911367) (lf 96217938911367)) (node (lf 135252682408119) (lf 7379481339386699038744) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832804051) (lf 9371873831031705026614) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 5239505895649074839560) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033067526) (lf 1080956280485314600) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 4228309023) (lf 7895918118056491204636) (lf 4228309023) (lf 4228309023)) (node (lf 14832853195) (lf 9372081009808703979598) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711701987074490430) (lf 93467883945996) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319065) (lf 1080973872671359048) (lf 1319065) (lf 1319065)) (node (lf 1035941177416278150) (lf 8043735266125826129950) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1826977) (lf 738668412871671822) (lf 1826977) (lf 1826977)) (node (lf 3490077) (lf 1098959680724336660) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 2483134469) (lf 3326259) (lf 9002902910864219226148) (lf 2483134469)) (node (lf 101716168319113) (lf 1080981569252753494) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486230763086635018) (lf 6715425583125804515368) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 958501) (lf 738678859507204116) (lf 958501) (lf 958501))) (node (node (lf 42333143965709) (lf 3539313) (lf 9224480056511715786868) (lf 42333143965709)) (node (lf 3288670225) (lf 7600761203478323494936) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9150404811357684154414) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 1157560355573907498) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114908697059465) (lf 1116982327987077144) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 7822239225953552613400) (lf 12416622745) (lf 12416622745)) (node (lf 7986667591) (lf 8855364999165921312826) (lf 7986667591) (lf 7986667591)) (node (lf 136905641107641) (lf 7453223270889304653832) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698127507) (lf 954858789453594670) (lf 14698127507) (lf 14698127507)) (node (lf 499745) (lf 9371729701549977747484) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 88520216551438) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 6272631653468280750094) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 9076897052742051069988) (lf 22541129293829)) (node (lf 8633913991695816810658) (lf 6420151563962208682000) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912724082829) (lf 7379535391378320605224) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958123) (lf 1107974028952256532) (lf 1958123) (lf 1958123))) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 20535787572) (lf 8855148807692109463576) (lf 20535787572) (lf 20535787572)) (node (lf 16174948553) (lf 9371909855430677545006) (lf 16174948553) (lf 16174948553)) (node (lf 8121131061) (lf 1071967772794011722) (lf 8121131061) (lf 8121131061))) (node (node (lf 46730922074117) (lf 1134996726765027356) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548349) (lf 9150485864056349065240) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 8855419050058031251528) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857147) (lf 891787499989942280) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1286173) (lf 1116991674574110772) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 6641584558137745408030) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 945844441561317384) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 8781541969884674048014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001391241) (lf 3408207) (lf 137452242026566) (lf 92919001391241)) (node (lf 11611234469) (lf 7379409277394614468624) (lf 11611234469) (lf 11611234469)) (node (lf 52232104534087) (lf 7896134297435675148328) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554573144268) (lf 1157559255659610148) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 81604190059559036492267526) (lf 734173610343907344) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675520925860) (lf 9297915701458217795608) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970954121427) (lf 9297996782744185028662) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2023543) (lf 141303216980072) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519248530) (lf 1144003926154002462) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058205) (lf 9150566928849641881624) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 8043744299713359953998) (lf 14564270233) (lf 14564270233)) (node (lf 16980599029) (lf 9076437672385918910476) (lf 16980599029) (lf 16980599029))) (node (node (lf 10551960982613844549646) (lf 927843788759089210) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1468220762757849094) (lf 7822230222052832739358) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 17114587295) (lf 17248124940) (lf 17114587295) (lf 17114587295)) (node (lf 3211543) (lf 93468420816916) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597722763) (lf 3440993) (lf 134156391448686) (lf 9597722763)) (node (lf 131403519221903) (lf 7600977371862391160848) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 9372062974519473537064) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 17248977012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7600770206283894702214) (lf 1144003925214478352) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 7895990173451506008088) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 9150548930943806783542) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310192311) (lf 630578721601978376) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825410069) (lf 783720904101576748) (lf 3825410069) (lf 3825410069)) (node (lf 8523341855) (lf 9297870667660967264284) (lf 8523341855) (lf 8523341855)) (node (lf 14967070923) (lf 9372081013107238862932) (lf 14967070923) (lf 14967070923)) (node (lf 140204578824415) (lf 9396092940) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1351717) (lf 954875282128011340) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9298122870339612098590) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 765700456868823054) (lf 1810593) (lf 1810593)) (node (lf 3178789) (lf 108862657576996) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p39271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e5606581f303ce177c2ec85d30bea17bc2db81f1172a2b245478ae115b22b5c1a581c30f2216543f787f117421efc3da8ad510ea21f4288856d0e521cc43958acd15be0d6c612c6cd0ecd2e5606581f303ce17742ec85d30bea17cc2f8810903522e3c0058b95174f0bcc5c84b95882a44743924b9196322c2c15d8b2a971f05640dd8011010245947b08b8d855a09a41e241a983e6069c0d48b85055a0d5c1e24b8582b203048b281fb1ec12e060f981d9008200fc086810f03e2032c00c8017003600e45ca82ff07520ec41dc83bd063e0c8c18c832703ce16dc2f785f10ba617642ee85df031a04bc5c28b810332054c5c68b8f057630dc61a8ba118652e3e6228c471742310a5c6cc29184a2e846134b81807e2e1408680cb0032005c5d38b87170206ea5c3c08d05052e163c8879518fd2e06195803d007e043408781f10196006400b801b174e2e0464581c317262e345c28b87171e15041bc82f10d7a462c35b8b910cd21d9c19d8288991700043f887b5105a0e941768173058230ae86c87de970330ac5c2834910422e02644c7b7115530ae1a58c291856309c2ca8541175b07145d5c5ed0fe2230c43e4ba783e22e9c5d5834b03861fc43da882d074a0bb461e837d18192eae5c580d717052e9e60580d718452e560f9818b226a14ec2f8855b0abe15842aa81e7025e0e141c5838f07262e540cd8151174e2eac5d687910f2a35325d6cbad0b1e465c66682bb19c92eb666782bb19cd2eae66582bb19c52e9e68a87951a1a343c6888ba18b1e465a5cac36b172a30fc62a8c2f17120d143ca83071733451c0e14b9582be0eac1b58c8917322e845d68bab174e1e44183822b04162e541a1822f074a094441688c3101932261d58c8903861fc43f987f50f6a1edc3dc887d10e62044115820b1916166c2768253191a323c3ca85109917322c6868ca9045e0942644c3a707360d141a78d0d1a1e3454644859b22e6082c35b82dea32f16e48cb519b878e03128c8c90307720ea40658557029a005441091911555208611b828285e31e5416788210f6a20b445483a505e21c4a8ccc4450921465e29e84c90bda13b48cac87d2327230c43848838f76220c2f6519181ae2adc25983e50829463e8108517206546361f28036901f1e6c3ce8ac3158216641a886bb0a8a13bc1298873115a203a42dd163017e0f3a409c59d04a610ec409888510b5462e18086e723130e9488d91879056461646788cca30722dc3ef5181869a0c348bac6bd22e945fe57b80d7166d45f637186e716b145ee58380d716a145e657980d7163945de57880d716192a7e54980d7153d45d616783a51042230c41651738f2a13bc43887b510fa22a42f6851d0e2545c62ae8724a2df0c3488c516d8c8219928b5c50b05bd45a60098212a2cf1904331516582b2084c7b05163855a0d741058ddb1bb20f128b0c2ad06ba082c137515f83ee44d430183c4a2bb082c115515b83960b3c3f988ad104545663578618a2af193c30c51558416454e1ae82dea2a30d748a7c2ad078945360fb818aa297190430c5149965a035c57a4bc397860c8c55851478fee0e943dd8832a28b388c71283c498af2b7c89b8c56a28707cc0fb8aa6a283398473183c4a277056489d815e97af2f5c89b8aaaa1e343c43ef513f911e201a89ec435084144ee2ad91349c53389c71483c4a273000c85ec41f217a08ca89bc1f70abe064289ac1f7032144ce01b8014a26343bc434512fa1e61342896c6250c3144ae3288618a2530d4c88c51278c9644923e5c8a30f95144e32884328a23144c28885eca24b188c30c512390721e9c426841ea2431de4311870aa23f00041ed4825919e209288ec62707f510de20c84368eef1e442e38776a2371e443bb51198f2616841d281cb105a445e46187f0a22b1e5c34e9113874a226444d8830a22321a445cc8a31171443e041825d0181443600483fa90bb233c42e510ba17a4302884c2db0425441e31187068fc3223c3f04c4b8f3e1e6c3cc8d770cda35c2624c79f0f3a312c61f86371891435635890d4907f21e441f51058846440e85e8234a20300c407f50ff882a0f3287ac015006208a2405c79f0f3a43d23d9c7b3101543f630d8ed48f5f20243d6c0070f5e1eb2859d0b307b51f2645b87c8a1f70ff41e54d058f3e1e7431d863d1a0943e626890f7a1e60f7a87ac63b0c7a3602879c83921e322dc43350ef9146213a86fc79f0f36437a876c445079d43ae43484cea1c31e7c3cd90e08fb722d43ed4cf38ce219b467950e98c56341a873c61b1dbd439615f90db099d21b643c886ca1c7223c43550e184be198286fc4430cbd437626882c121b721b443c881ca1b322dc40b50d79dd2118475a50d58f3a1e641de83af05e61c0a3ffc8b50ffd434e3ce879b077a0edc36b90cd05b9434616582bea19f22d43e250cd8f3a1e6c27f86d4a197223c40d50c9800e213c45187a8a18f015c09550c5823200c403f8100a1871b9c66250c180fa108285fc6e51ae942e603f90b8a17b202485dc87910a542e601a8014a16f118485ac42307be42ce855884ca1631e743cc852b0e0103d607a8014a15f01fc0188014a15b202411a50ab916e20e2402c8a3100942a623083de99af1e7c3ce863d0c76335a853c3c1075e42960fe8282a14712ac150863b0d3942861e083bd0445) (ReplayFast.packedGroup 6 0x2cce1d38c8d04160b72589c5cf0c1506e66218b1300362ccc00b80190212338c0dc4e298aae14325ebcbd71701338e1568ce2837332347b141b78372003c0db4d0d896634326edc557079d338e105835d191d2cce5898b27032e010401e8017003600e4599803917192cce084812f02b6338c0658bd7170238a40db81b30b46173c0478b33223208a2599cddb1bb22cca714c109025e056c67183551c52023c114916b22330f041df84b30aae032c16d872705e61054579850907c22ccc2ed870505de3e1286cc5f50bee0f12714c4b30aae04bc0da85a30b9e38a41df83c10c1538a625985571952343e3ef841499c702041e380c295632ac466780d51a1e12cc6714d0f961a2cb415d8b1c99cf0ab400c801b06ae09ac6474ce38b9e338a5c2c42516652c4e0848b85164e311400d80170032339c5894d0d8b9e333c671cce31665339e01c8c8a999710d4123801900360cac1ab8c8f221e38a489c8ccb078a11147184ccb888a38ba5ebc0d701aa2f5a5c2c03919962e12671cb310aae182a5c2cb270032005c00d803917092ac65578ab105762ab25c6c2a704512e166228b85002202046eb8f6122ca374c5c64ccf8b4616941e74b858212322c5c24c8f9c42387c1e24c8b855a08a2622c12f02b130961c1838917212e0655b80d315f52cd61c8838307123112128c2a7069e070c3fa87b9102209441168282966712cc599860a95e72abc0698af2964f00e42b64b158abe0f32364c009011e124424a862507f115b689a82eb8abe06a62ad83cc832f010401e803f021a043c0f880cb0032005c00d803903e62e040d482ff0752079c2db85d30bb217742ef82eb0332065c2b68acf15c22b6456b8acd0f220dcc39886c906360c5456e8ac90dc20d0456fc773153f461c1d246c995c21e4456b8ba115aa1cc41b98acb0dce0aec3b98ac9119a0c843df8add10f615041e385ed0b222b422b6c3b90752032c18e83170d92429414582830c96090c12f822485d7032c0f983a903ce177c2ec85d30bde16dc1de83b103e20bac5478ae115b22b5c3c885951742071456a87ef0fe21efc3da887510fa17b428885410ada2b74394872b184a2b7a175c0cb03e60ea40f385df0bba17642e98109063a0c5c1928b2705d60c5c1928705063a0ee41d48a9f025e069c5898b15166a45f459086e116492cd67ed8f6b04ba0a0a58acb15166a0aec5944a9f87720ea45c3831d07720ea40dd882117090bae54f91770696323a0d4cb81008200f401f80cb007206a41c782eb19162b3c4828ac701ae2b4c0ca8197199b1f7c8994ccb875608a2654c1fb04410bae0d4839307160e141b58b81007a00fc08681f10032005c6458a8f15c22b341758aca991706a4621c3ab1885311654d8b4316562c64175c791068a0bac0e14c43807208a25c7c44308612cce2048490966310941e747df87ca0052364d17922920aec8bb41a9970207cc020803d007e043c0f881090196006400b803903ce17bc2f885f30bea174c2ec85dd0bbe06a40ca819703321f7c1af83c50d922b3c5708ad915ae2b4c3c88ba101ae2b545638157054a466c0eb46c986be0f14153917f05e61b22384c45501891b26153917b06be45e4364917d166207347c287058e0a183c3844b3185ba07ec20a801507d61c247f647df8fbe2b2456682bb05e62b2a3efc229054e45dc8a482bb188506a606581f303ce177c2ec85d30bea17bc2db8b81007a00fc08781f10032005c0d487df151e2b8456c8ad70f2216545d081c515aa1fbc3f887bf0f6a21d443e85ed0a2215042b68add0e521cc439586d1159a2b7c1aa87668fbf06a406581f303ce177c2ec85f50be617c45c08041007a00e43ef8791164e2cc45a147df991600e400d80170032043401e8041170206a462280cb03e6079c2fa85df0bba17642e985b703b2000459982e902e61f7c3d3881705860af2599d15103e232a4153917b153e2ccc8bc834f03861fbc3f887f50f7e1ed43dc88cd105a20445c782509953454406583c5067e32a40468283191d32a619f80cb0376004c64782830c8a090a647c1f122f62a7c8bc81c306f20bae1759146991700e400d80170032043401e8041170206a462280cb03e6079c2fa85df0bb2174c2f985f10b6e07c41798c8a991b02040604c8b99161b2639384150e4a1b24313870a99172cec54d8b3d16862cac58c86e70b2a0dcc39881c50ee646143f74c45819607cc0f385df0bba17642fa85f30be216dc0f88355078a0ab4153917f22f62a7c5988b33069e070c3f787f10fea1efc3da87b9119a20b44088251171e310e1799178972b1abc3804b8f86f245f488d83a504f60c1c5814b3395c6035c5744b318e4e105439286c90c4e2a56179870a8353032c0f981e70bbe17642e985b71702010401e803f021e07c400c8017003600e45ca8b2703522b245478add15b22b5c1a58c42835300f45c080cb03e6079c2ef80390036005c00c810f021a00fc0208b95164e17642e985f50b6e07c408481a9171e04bc1798a94964f1e443ca8b6495330cbc1604a959626453c19f8a9506ca2a6415d8b29164a2a5c593837322dd2a6654c8b31162e2cd4599830d06f24462589c00f018245a47b04a9596222a545878b13188716540e18541175530a63de8886971f006c00b801902122e0406581f303ce17d40d485d3171d)) (q (ReplayFast.packedGroup 6 0x203c3c7879b0f3a315c56e885b160e2b5242dc90502ae375c710826b041d203e482880f15b62b5443d855115ae2e8442d8ad895b70d7c25981f50b5e155c0ab860b03ae17540408ad702de2b2c1c483c5054a466a406cac9101a1e3c3cd879d18ae460456e480d959e203c406887b0aa22b5c0b781c5159521ee56a84b3119a204c56c8ba115ad203656785571019204e25981f50baa2b8a407c4b30f221e5c5708adb0d120aac353480d95922b3c25981f50b5e182c2ed85d515c22b5c3c8816f15960e2440783c5054a2b141a4881315ba0c3440648138b5e07d440983c703ae20b604080c49027142c393480f959e0cfc1b18367158a315c40983c715a11c2689a91370aaa2f1462980d302de303c0e28c2e831706e40fa8197008200f4086810f03e204240658019002e006c01c818b101e2acc48880d303b6077406a8af7166e0a9c416835f0e120f1457e839107060e2429d8b4316562c640b78b3b0a9e154c59c8b3f0dc621ec59e819f034600541f7c3ef006d1c263c7879b0f3a2d0459f870902ae2c1c59c4709875e375c67180810e112bf61af82a703ea0f141c48b1902de2cec2ea83cd03ea16bc3058af189620f2a416c2a703ea2c2c612882d078a1e3c3cd879d1682460459f482d86b207145c8480f8072006c00b8019021e043401e8041032e06e40c5882d101e2bc42a8855d0aae2e3406981f101962f5c4848aff16062bf43ca8ba110b62c02578cb8d15e12c1e2a28b06960b2c7c0b78b5295eb05bc58f8ba116452bc60ee80d303e204245eb8b9915fe2bd457e853d15e21e3c3cd879d160a2c0c583c6bb0b322be62f6919509dd2bc625988cd16022e843c98795160a2c0c3678726901f2e34407487b8f22163c39885ed0ee6461443d480f920607c408480cb17ae203c2a8855d0aae2aec5608ab90f2a2e8455e885b833e068c666480f89662e6455d8af115821e5457a8ab917422af446683af101e216c5544af586be07d42d7815703ae020416e820b23352bc6259879d0e4e1b4446686cf15722af45618793174123360fa88cc95c70f3c2d9860a905b00e400d80170032043c086803d0082065c0dc818b170e2e3441648cd8b522c4a416c0d303ea07c40658bd715e220b429d85f10bf2180c2a8855d0aae2bfc5818afd0f2a0c343608ba122e62c042cb8b8515f120b625980d303ba076c0f888cd16061e541868b9915fe05bc5798ae3105a1e6c582834d22e920b60fa882d0c152b8e2d485af16022e8457e482d861a1e542e785db16022c1c3708adf15ea2e0c1568ae3069220361d2882d0f6a20341294adf861a1e5456f4b9989660f8420a48cd81a607740ed81f503e2032c3ce872716661c9435b8aff0dbe05bc6868af316021bd4583879117422bf436688cd16092e1e01c803d032e06e40c58b86919b0d342c9872b0ee61d6446688cf117d2e1e4818b86971312cc0ce81a11a1d2e1e11482ad0426089a56fc3410e622b7a5c1c1f506b20e041e24b33896607d42ea860b0b5e16cc1e74b278a162a6e097815c831707d40c591371527054c1e641c587120bca0dcc197008200f401f810d03e2006400b81b905fe07145498acf178a2e2418f832703b630845938c5495270bfc18e8323064a2c2c5598a9b16662cfa0e2c1b907720ea417f8197007a00fc08681f10196006400b8039038a2a4c5538a8f01a6076c06a8ac715a62ac45cc8345069e2b344108ac4956312cc1de83b90f221e5c5708adb0d121a9a549c3bd07760ee41d482ff03e2032c2af831f06320c9c0c68a931562076c06a8b83025e2e1c68681b497170ee41d490a49707308c6308b2717152ac65b48bbf179e2f041a5879503861fc43da882d05da0e92549c1f11526034c0ed8c0b17062c9c60c4a9396d22efc5e78bc1177a0d2c3ca8375173107160dc83bd07760ee41d482ff032e00f408680cb0032005c00d831d062e0c8c19281c515262eb47b081fb04262ac41414bad82122e9e0408b3588aa030a558c237156206da549c1f115e62a4c0698375151a2ab45938ac095272aac5498af116062cce0ed8b2786961e545cc425181ae035455541c583720c8c18e8c448373065c020803d007e043c0f88019002e00e40dc81c5159e2f145c4913503ba14ec2ad856118a231542cd8795175907160dc8197007a00fc08781f10212032c00c8017003600e489b8aa7120a034c0ed81dd01aa2b1c56981c504a2375c7b08dd30422083c686835d054a06dc1c183c484a300e489b8aa715a612cc4828081018609445648b27075a0ebc1c18389036e2b2c2e785a502de182c2a88ad6964f32341ae82a50102030c00c801b1996323c86c81b70366443c2d2842502660a24170858b0d0e1a0c572c6ab0c3109465478019002e0d2c0e187ef0f7e2334128838307122b3415d8aca84a33234152808101862b4c66581b7159a06cc2e785a5084a0aec09984951596162c340868905ee1ca456d8ae10dbe1e5c3b941c5a26e2a3c097815b078e2b442cf81c50fea1ee442c843a8373065c020803d021a07c408480cb0032005c00d8b2703722acc54d80d303b62bdc88e8b331bae3d846e98b35054e09441e28ae504b60a0a599cc8d174e2ccc6124ba78032006c6718ce7174d447654d812f188a447459a825122c62b9288ec2a7010232340d9911987062082621c83907b9) (q (ReplayFast.packedGroup 6 0x94e3ce879b077a0edc30982cf04a61a4c16e86d684a71e643ce8d090f36342c35c8252902339043878e3684a7094c3cf879b1605094e12982cf0c82191430987990f3a34243cf8d070f36342c3c785fd07860edc0eb8ba50b420d4c3ae88c10f6a225432a86d515fa0f1c3338cef0416129c61e82a10c721a7a32ac3b7077a0b82129c2cf0c261e643ce8d090f36342c66486d70d7a094c57c42cf8f321e74684879b1a1627643c78135102207fc56a8cc904261af41a6830d0caa0b3c67788230b3a1edc462875c95ab204456a86410c8a1e643ce8d090f3e341c3cd8d0b076e0ebc19e8ce1160e1aec67c8afd078e199c1058c3d0c722b6a57ec799075e0edc19e8ce10f3a34243cf8d0719da18dc56dce95065e3b9256ac6130f3a1e6c16d86d69023190432286130f321e74684879b1a160edc1d78ad51022332436b86bd1de23a6c197833d19c12b56309879d0f362b5428586d495ab191456d8ad49023184c3ce879b077a0edc40886d505bd20463cc814f02aa055c4088b2895b704d43cc879d1a121e6c685860707860f041de86bb0d7a33e4664814f02aa055c5948ba503de0c4c2a685a106a6071c3f887b50fce060c01c8adb10231e643ce8d090a9a0c4c09a81ef0f36342c5d285a106a6071c3f887b50fce060c01c887d0f3e341c4ec878f0c0e0f0c1e08081002a204432a8cef0186129c09585ed01da03a467b85c917d520463cf879b15f9094e58281350c82191404987990f3a34243cf8d070f36342c4ec83b7075e07fc1358c8704260a741a8825310220cf43dc8ce10fea2c1c35d8cf902aa055c5948ba503de16840e54b079de20cbc74d4b058f3e1e6c3498b0384d62bf622a86668d271e643ce8d090f36342c1de83b705ce332435e8e5f059238f2348c6930c1a1a4257cc799076e17f41e181d7174a38f41de8af7165204e41708cc895ef180c1e183bd031d2bd6044801495e717f41e183b7025e075a56ace9b1bde1e641e083b715aa397a574c5a106a62b8e0e387f70f7623243ae4add811a005256dc12d14fa01141158c3c95ab09bc1268c8695a701ec20f4ad19d6e11847754acf865e4372566c08703792ae673d8ab18f3e1e6c31f865e95530cf40de48b589a221ae003886b111e1eaa43dc6230d15216e31283fa8f8322d43e0482187820ebc01a8282902704cc00a480f8266203604380148e1315ac26743ef8f3a1e6c36b82c3065e0afa178c79f0f36191432f41b98f32176c30541a1855a45720cbc7950a8216e42f6418b874a1c54087cc89105d04365d581ca807f010401e803f021a043c0f880cb0032006c01c8197037207d40c582ff077a1c240d08aa7159e034c0ed81dd01aa2b1c5698ab105e22b5443d853b0be217e42a8855d15ae2b740b78ba115962b6418a8ac90d8245cc2cb8b8515a10bc62598905077a07d42d785570c1623342ed85d515b22b8456b816f15960c6c18a8add15921b8456f8acd231a06720d0c70903e20424065831d062e20345c5881303b6077406a82f116322cdc0b78b3b17220fbc0cec1a103390bc61928317063a0ef417f885b155220844078b0516422c3c5ac85450d820bc41a48aeb15720d0411b8b2e95730ee41d4828290430c9418b831d07720ea417f8b0d163a2d3c5a485450d820aec1788b2d069220845744aa983ea143c0b78b05163a2c2459285450d8245cc3ca858d0b2e2bd458d85cf1709216e5c58317063a0ee41d885571572216c5cc8b21161e0aec5548b2e90b72e2c18b831d07720ec45868b1d16960aec596885b029a068456d80149573155c2d78b8b064a0c5c18e83bd07720ec40fa816f163a2c2459284b3119a182c59185db16521b8456f8b171553216c0a681a11999204e0658325062e0c741dc83a905fe07c45598aad155e2b0415d8bc310262ae42a286c105e20d244108aa8833b067400a4813864a2b040658b8b07720ec4084885b029a204c0d08541002a2aec56dc3e9006d216e2d781f503ae068488c919a902716bc1928ac1062e2abc18e8aad01960ef41dc83b107520bfc0f881a123222aa4141834906760bc435b86bd0ece2b0a406c3170e1209445798b81101a034c0b78af715fe203e2a88b98901b1c241288b81062e2bcc192831d077a07c45598aad15821e5415d8bc3101a2ae4407855115762e840d28abc901f12cc59988cd15762e8455e480d84a22e04481855717111c261de83b907620bfc0fa81f101960c7c1918319064e1c245c5880f03ba03544098c21185e31540b78c530576155461f818d02a631442a286c105e20d244068c0690270c9c18c8323063e0ef417f81f50abe06340a9885b0966233456d8813184e31b46328c690f2a1514360858f15f12b6e0b78c37183e30cc61d858f0a8a1b048b9485b97160ee41d882ff18c2308c6188c5d0a8a1b0415d82f118820d244068c08901f2e2c193831906460c7c1dc83b105fe07d45e28bbf17822f3c2af818d0576054c5e18bc90a8a1b0417883491776203611b81cd042209ba384c709178a034c60747098e1207d40f8855f031a054c40680d3181a05bc4098c12901b12cc4668bcf17922f34409879517422f2a384c70901a603546084709977a035c5e3418b8372065c020803d007e043408781f10212032c00c8017003600e40c58709154e2b3c06981db03ba03545638ad3101a) (ReplayFast.packedGroup 6 0x2d9454480610259039e3ce8799015a28cc27483cd1712110c2cc81350c0e180c2fa83bd01ce179429e85471b0a2d9407a85370a6244d4358805b00c2139400a8a890356068c0d8808718062edc697849106e20d4c0e38d750fde03543df87f903bd0e7e46787f881eb180c2fa81310a61039e3ce8799015a28cc3cf8d951712110c2cc81350f1e181c2fa839f08b603d407385ec81eb2e2422180ad09d20f343ce87991466181c30185f5025e03d46c781ab180617246ba8491010e0e6e00a8031082906ae0978603077a06ac0cd801502b6016c89a40f58f3a1e6451986070bea16ec2df8d751806124407c80f481cf1284257839b1aea2a2424880e71685116e2cc81350f3a1e643c786030bfa17d443e87b510e22304276875b098e1ca42c58d8f099214c46c2439f8f3a1e6451985990f1e180c2fa8353068e2edc69781a5033206746c78c030b7e0e6c2f68ba110fa36143da887109da131c298439b8f321e743cf8d950c0e17d425084af1aea2a240768490815b13a41e683fd1712115422184350b3204d43ce879b0f1e181c30185f5077a0ebc35d854509de21c443987b50f6e1f9c43e88a9118a1d741cd839f06a60d4438986df082a00e40c180ad0daa1ab4297845b0dca2c3222dc79917662ce45ad40ad8f1e3abc7618def00ee116c20f884b109a1e8c3d387c51072447c056445b88b6117c2f64b8989d20f3a5c3c6eb102e228645b88a0970b1e743cd87990d521c0438186d70a1e0ba41618b59899a436c15e4b5385de094a5a7c79d0f32189c3814b4983fa00525a3c3bd075e0bca5a1c12f00292d063ce879b0c2e1b5a567c56b159d2cfe31e8c7a842307ec1084b3b8c72316259cc79d0f36054c0a886dc966f01246e24b3396ca1b945ad4b2f808e3712596c1570da92cae3cf879d0f3236545b18c7b1a9218f40258dc496530cf40d94b258a160f3a58fc3bd075e0bda58ec0451b892c6e30383c307820324063807f02552c4e0f6915a961b0bdc1294af987820ef402e822895b7181c1e183c100c604b23abc33b0e8d02be3ce87991ab61e7c6ac879b076e0ebc33380af0eae197c178864122c2316c19e863915b6346a3abc79b0f321e746ad8d5d19a6225c2f5c6bd1cfd0cb6099850c83431e6c3cf8af90ccd02be3cd879f0cce1e64505879d1ab635746ac878f012609ac13180af007206842f58cd3069a0c3444b8e9b1dc2369c31b86391a62316c031805d15060a8c25781170fa21f543da87b9118220c43ae8757074a16841968baf033a346a44bc79f0f3a1e6c36b86130cbd17ae049879b0f3e199c13580af007206843cc879d077a0edc44b865f0c261b542f58baf1617055c16e48978f361e7c333826b0fe30ef41db82de8397020400a41a18f3a1e646ad879b1aba0ef41db86b70d7a1aec6698d5305ce04d40ab8155175e2d1c0f685a106a6072c2a683130306053e3f888c30fcd02be3ce87991ab61e6c6ae879f1ab2053c35e8cd3034202bc31c8c5a829f1e6c3cf866704d61e743cc8d5b1ab20f041de822b18b618e4770865f0c261b5c040814e8bd71e643cd8d5d0f1e07b42d083530eba23243dd87f70391053e3cd879f0cce1e743cc8d5b1aba35643c78311054218e40a780b9175e16841a98b090eba17ac463869f112b1ee444c414f8f3a1e646ad879f1ab218e415083110f1e180c1e183bd1506030c257869f112e1edc45587170a8a15346a98b4702ae064a057c79b0f3e199c13580930f32282c3ce8d5b1aba35643c7860707860f041de83b70d6e1aec1738d53026a053c0ab8155175e2d1c0f685a106a6072c2a683130fe21ed43f388950306068462d82a1008a1a7c54184a1015e04ac6a880ed002906863cd83bd0f3e06843334afd8a9a2c2257cc3c1076e0bc41374a7d8e2e211e2028845915e226c423484387fa0f32411c845115a225a400c3c1077a43d23dec7bd100110060aa8af68743082c17342cf811e0052129c2530f321e74684879f0f36197c57e88230f3e1e6c129865f059e1e643ce8d091a162c2c09a83a10d761af467c8cc902aa055c1e38b29174a33b40f785a106a610043da87f1038d10063cc879f1a0e12ac3ce8d0906261e3c30185f5108622a420087150a3e1b7c2998d0087432c2c09a82cf0f321e74684879f1a0e1e6c685878f0c0e0f0c1e08af9174a07b42d0835316121d741d08311062623044648c3d16521ed43dd88950fee1a7c0e584ab095e024c6768a7d00ca04b257ccb0b026a1e7c3cd82530cbe198416787990f3a3424683878f161a1c5c45488ab11621ed43db87bb1182225c3f68b13165207bc0c1803915f229f458bc2a3095e1a7a589c79b0f32342c3c7815302a233e46648599161f0d343ae4b0d86260c34594815119912c2e411879f0f36094c32f86610f3217f41e183b716162c345d280bf03ad2c3616787990f3a34243cf8d070f36342c3c7860307860ef42d083530eba2c2446083a106220c4c3da8c3d165222540c9869f00ca12ac6764b0b8f321e74684879b1a16180c2fe86b70d76143467c4b0986a6168438b875d160b22a4581c8c311812bf62a2854919f20f1c6764af98c0e0f0c1e080bd0259208e3cd879d10462b5635684fb0da9208e3cc879d1a121e6c1678d0b0d731ae477046938f3a1e6c1e083bd0dae082c11142cf8f321e74684879f21d1)))) (q (q (ReplayFast.packedGroup 6 0x14cc5ad8a550a821c4a599c3b70782068413780af161a07ec00a81331c4a17f41e181d70d6e02b43ce879b0f321e3c30185f5168e094c088816b0a66361c6c28bb3151204e431c8cd522c231ba595cb8509d21b52586c1fb1685068605781fd1686068257ec8c915c322143fb4a8986262bf2543c6a90c31068612f81a094d7102c0364a558f3a1e6459945eb9b0e05ac5b341a183421e743cd86030bea0ef41db8b4705ba044436e86d70c1e1ab41e385ea8e9307f411d86188d3f1e6c3cc865488031e7c3cd86450cc10e8631c831122261a7a0e3c0ad0f3a1e646978639189d04463548b4e815f02b43cf879b0c0e17f42fa83c307820edc1d7808f010e0234094811103ae071c05784a7112e199c8b0865f1562190424a8289067a2d1c12983a103e20a8c200809f1bbd1006056879d0f361e645db8bb917522e4c5d88b9f060e0d1c1b686390cde44521d0c0ad0f3a1e645448a6b0c7239d20e3c3c3011e023430383c1010e04a43cf879d0f36180c2fa8873038e0f1c200866107421b5c30786a90bd714cc1fc44018c0e17d4306863f092a0fda1d0c3c1076e09bc8b084010742179473a43a1815a1e743cc8d4d15121ee463f41c78bfa21cc1db83c30222075c35b879d0f361e6430185f5077a0ebc36e87a3079a1b548b0840b0d56064c2c5833d038e0e846cc8d7d151231fc5b285a106a6151c09d8045061e053a1d0c3c3077a180c0c980ad0f361e643c787490a9a0c4c1d08a8b0bd629aa3a4c0ad0f361e643c78b5515c22d9c2a283110bd718e458443a1815a1e6c3cc84ed18ea319c6408c4f0e5e04ec72241c7815a1e743cc8bb7172629542768aa482231e743cd83c1076e142c36e87a305b609ba056c79f0f32181c2fe83c307820edc51785eb02222ed40eb8af30742071c59c80ad006600540438129081601a2056c3b70bd617f41e187990f3e04445da81d7038e1e6c6cb850b015a35ea0e3c1c71cfd195632087488743071c2f58655074237ba32ac5eb0f321e7c0888bb5076e17f41e181d70f361e7456a87990f3e04445da83b70bd617f41e181d716722bcc51783c102ae0b6c32a8a87002a023413787a2950f1e643cf8b630c0e0f041e185eb025a2a1c5cc8c7b165601145c846558f3e1e641db85eb0bfa0f0c0888bb503ae055c303860321fd0e863cc879f0c0e0f041e185eb025a2a1c0e38dc9021638543cc879f0bd604445da808707422bcc5178b3700290e8630183bd2269071e1db85eb0bfa0f0c3cc879f02222ed40eb879b1b2e1e746ca86bb0d7a2cea088c5eb0f361e643cf8d970f3a365430383c307820ef41db83af038e04b48af8a8716c60444057809f1b5605f40228dd718f62c946f786bd19b2199c178916082231e643ce879f1b2a0f041d783b7077a071c8af8b630626153430383c30bd604b4543879b1b2e0d4c2d081110caa1aec35e8d7b19b20f1c6a48b2b008e36ac0a7809d026a0e8464a46558222181c2f587990f3e0f041d783b7077a071c8af8b63078604b454381bf1b9237bc0be8047008a027471e8d4918f632541e3859902c1044630385eb0f321e743cf8d9507820ebc1db83bd038e457c5b183130a9a0f0c0968a870f36365c1a985a103da1e3c30185f50d6e21cc3ae88c10f6a21f445487130dbe14cc6c185190a3a37a46e081110bd9071e3cc879f0f36365c2d08353038e2d8c3ce8d950a9a0c4c32a86b70f1e0ef41d7875d11821ed445487130dbe0bdc5a946558f361e643cf8d970b420d4c01c81c716c61e746ca854d0626053c09c8cd9026a1952571c0311019053e0f6814e838f1e6c3cc879f1b2e0d4c2d081ed0f1e180c1e183bd031e2c3409a8ae2829f060c0a781c6974b09bc3304ba186a616843ac8b05960a1c4a57ac03115e91006105840100dd2e360f681c6963b1ab48664ad58a161b72408c8111c7921ce3ce879b15a91fa645687e8905f20bc1d245eb971a1e643cf887316c628bc1de83b70102005409785eb05c21e7c3ce879b0f32180c2fa83bd075e2c7417986d504a605ac6c184d50a622d3c29945eb8f3e1e743cd879919b22e843cd87990f3e365c3ce85eb1b292e8636b8b1d8f3e1e6430185f5077a0ebc35486ad05f614cc58e410f821e0e925c6c7990f3e21cc5b18b370f321e7c2fa83c3077a0ebc5c64b9987820ef41144b91801600243cf8799145e17d41e183af0fbe00d46b98daf03ce03546004b8d83ce30040b182f304a52cfe0f78183022e1fa445687d2966f00d40188b36967735ec0ab8cd8966f181c30183c1077a08a420a8b2a963b360c0b58252961f07340ad4b0d8f361e643cf8d970f3a365435d86bd1af6055466c48c584f639ea439c3c1077a0edc1d7915f01261e7c3cc8a2f0f36365c3ce8d950c060f0c1de818f026a0204439801500b2016c0738055006231ec2f28c01150e0c446d28e0d053e076c89481cd176921ce1e183bd0c0604bc0c7487183da16fc5d581c88f8b0c4c389818311621efe44287ec8f7318ec59b47b79d563af42308ede8f4f1af458747a38f3e1e743cd86d50c2619822f2c79f0f32179431b8b3e8bcb1e7c3cc8b3b1a9116661e083bd22b913b631c8b1c88b71e7c3cd8660835704bc0ad41a38f721f52073c6030bea0f0c1de83af226a00c40f340ad971213a43ce87990c0e0f0c1e08455079a02b407381ef03e2) (q (ReplayFast.packedGroup 6 0x35dc24b86690d3a226444d88af016f02dc38a451d8f361e643ce8d990a9202b431b84ab0f1e180c2fa831302ca361c29b86df108e1c521f2c49705160f9205bc6df0a3e02da288c0ad0f361e643ce8d99032a353c31b83c30c0e180c1e083bd02562a2c0c88b2f16cd13b675e849108c635da1f2c79b0f3235dc0568cc70cde1fda0cac6070c0614441f284150a2213b433483e5015a1e643cd851d151612bc151879d1b321e3c1e186030bea0ebc02e805b03ce32045b38c050c720c442a6869d1132226c45787150dbe06523fbc79b0f3235dc3cf8cc70d22035c70845118f361e646bb85110a3a2a2c1e186030bea0ef41d7819103ce2d9c60280d51b5e011457c8c808a23144405684a10f321e6c28e8a8b054607c43ce8d990f1e0f0c2fa83af007201740f38c81180a18e406a869d022a1eee44e859f910a1f5a28ec3c30c0e0f0486345118f361e6405683c1075e19a4337828b198d13b630385f507ca125a21bc2a3095e044a0cac165016f14dc6c340af816e1e6c3cc879d1b3202b41e18603077a14440c98b67015e353c31b859e815f1e6c3cc879d1b320f0c1de80b70c0614440c98b670a9a0c4c27683b70bfa02bc0eb809301021adc51a80ad0f1e181c20a8873002a06540cf8c051b221eec36f86a90c4e1c4c36a870111520f1c1f088c31aba35dc42b84a70b2210da288c4ed076e02dc2fe83c3015e075c04086b70f361e643ce8d99146a02b43c786030bea0ef401c801502660654602818f16ce0c4c52a8d4f02ca102c54144ed816e1adc3cd87990f3a3664056878f15ee2d9c18984ed007222b427680330f361e643ce8d99015a180c2fa805d10e6320429886390fed13b63cc879b016e2bdc5b3879d1b3202b41e186070c060f044558d4f15f21054640803509da04ac54540af816e1e6c3cc879d1b3202b41e18607078202bc57b8b670a2222ac28e8d4f025a2be454584ed190114463cd87990f3a366405b8af716ce0c4c5dc86b7015a1e3c01c8511115b29546a7451d8f321e6c05b80af15ee2d9c0048bb90786181c30183c11156353c20a851d006a04ac06148ab8f321e6c05b8af716ce1e746cc83130d6e02b43c7863714aa05f471b48138102204a057c7990f3602dc35b879d1b3202b43c783c30c060ef40578d4f115600e452a8313031e2d9a455c0ad0f361e643ce8d990c6e38dc388c3c30c060ef40c98dc502fa2d9a057c7990f36230466d8bb9016e1e746cc80ad0786181c30183bd0a22064c20a8b67015e147458d8599190218e42cfce3702fa371228ec873016e1e743cd87990bfa17d41e384451afe1b5409d86ab1c6a3914718858b0ad63642288c79b0f321e746cc851106220c4c640806516cd1446205803910e602dc35b879b0f321e746cc80ad0f1e180c2fa871116ce153428886391902018c54582a3095e22ac38986df0a5e361c28e8d5d078e35fc09d8e3514fa38b228ec1ed0b3e027c08b87d9106e221c28e85ec915702b425782a30f361e643ce8d990a9a07b445588b1115a22143e987ed022e060c04f813b1aba0f1c6bf45118f361e643ce8d990e222d9c2a6840b10e607b405b86b7015a1e3c30185f51c6e3b3438b813b115635fc45683c710fe3574253859f0a222a0e2988d868e23102c01c887303da1adc3cd87990f3a3664056878f00c201945458c81054612bc31c8ecd1d5629f477187110d5222ac36a88ad078e1f4c6ae809f022d29f63cd87990c0617d436f85150a5e361a460c79b0f322ee405b86b70f3a3664056878f0786180c1de82c3061a1b744608b67032600e452a8d4f078e225a52ac4ab0c6e152453e48c18f3a1e6c05b87991b3202b409c862b1c6d1fde75587b99d9a17ae28b8d8681cf1ab486940b7816e142c3d140b78f3a1e6c3cc83c30bea0ebc05b850b0daa1ab435487b90f361e6430185f5077a0ebc29787bb05ee301468580e70bd51ee601a87bb072f079c60240b78a1602dc3ce879b07820edc36e82db04de02343cd8799146a2d0a05bcb25088a1e643cd8b25017a2a2c05b8a3511821ee45a141c383e203542e481130f9e1f54467889b0ff21fd40ef839703851ee63cd87990f3a366405683c30c0e17d41e083bd075e1fdc3dc8031044612440f38c811aee301431c80d51c1923063ce879b05b62b523dcc0ad0f361e64303860307820ef4115841519021ee46a747f78f361e643ce8d99015a0f0c30183c1077a00cc1118191190213b45b347bb8f361e6430185f5077a0ebc29982f71b0e05bc129411183da2ba2057c79d0f3602bc088812f0a161b5430b80148f6b0ef41db81fb05ba2d02088c111168e094a0d0c40b0795044643982e902220f0c1de8603031e0edc2fe81d703421adc3cc85f50a6629543da816b17651ed617481110c0617d429986b703420edc2fe83c303ae0ef40c78a550f761e743cc87b502d636123ddc79b0f3205ac6c347b58a9a0c140f780ad0f321e3c57485a106a62a2409d875d0c7218dc46088c90f6a1eec45487f70e2607243728c931af231bc69e809d014a2b6c1e38a8294ab1e743cd87990f1e2bbc5528b6516ce2d6c52a83510b420c1c2a08b050eb9068605786b70f3a1e6c3cc878f0c0617f42fa83c307820ef41db81a104de07ec58681d7002a04cc0c78b33154a2d945b385a106a61d7446087b511522d1c1298111060e) (ReplayFast.packedGroup 6 0x18bc6c447d78f361e6468e8d230e5634823eac07d21790fbe04783ef1cd51a763cc805919821cbc65243ef8c1a1e7c3cd86610fae02343f780cb082e1a743ea80710c1e18343cf879b048e197c21a881115a6213c42988a310f22064404823104f63bac1f78846902302343f780cb082e1a744084847a1ce3b9a408c4671cf51fe630d8ef08fef181c2fa869d09291fc630d8ec28fdf021c6fe47ed803a02a23f5c6710cde02b23ecca7314fe037453047d58c1e18343cf879d0f36197c22184351d1e1f5474c80871c02119c569884f114621a43eb8ea10fb23a6c43986d51d2613a438447d98c363a523ebc60f0c1a1e6c3cc874703621d123eac79f0f36183432f8443010e1a723dcc4550cbd1a7630385f50d3a18942484711994e34d43368d328d3b1e7c3cc83c1075e0a0c34845eb855e04a228ec5d10f1914462eb852e89db327c8618cbc89b3130c15b812a873b077c3fc88cf0f9e1fbc089839d0391135625c85a50c1512ae3cb869c880b130409443e5852e1a6a1cbc6d30b5a1d9a0ebc1f503ad0cb6075819c83870d4c3ad41978aa21754259860a832318fc34a414d8cba0f3a07ac085085902de2aa818e815f00c408e821d00d50176357874680b3016406580af0f361e643ce8d99015a181c30183bd076e02dc02e8d7f0a8a03d431b86391a9e320420a806300ca00e428e8a8b16ce07c4257811506261f5444d87eb030604d40a082e119b503d620280b70f361e6451a8eab029a38dc0c880f50029064602c879b0f320f0c303860307820ef40188dc5082a08a40c88d4f1902012c5b3405d880a02dc02c879b0f3228d402e8197038638dc00a80310e21070e05b805d1d561e6c3cc86030bea13f476685310bd5065e755879b0f32053471b80f5826203d43dc414d815e3b843cd8799077a0edc09a83e480bb101405b8059019602bc3cd87990f3a366451a80ad0c0e180c2fe86370c72353c6408415078e017403180390a3a01946ae801515162d9c25381f10626153408a87d90faa20dc44d88870fd6060c09a850d09aa13646c38d910b22065a05bc0ad0f361e643ce8d99016e353c31b8059006a02bc51a86030bfa070c20283cd002a2c3419640b780b200d43cd8799146a102c1cb880d00b200d4057879b0f320f0c30185fd077a0edc0078b0d0266063c05b82e10a1a05345b34405810e01621f2c2e1059a336a1cbc79b0f321e746cc80ad07820ef41158c810c72070a05ac62701690b9e205822a838702bc7708e590f361e641de83b705be13b20e0ce151c1a1c3c70c40598f321e6c1e180590c0617d41de83af0322079c5b38c0502c60bcc685419f8c8a43820cac65121bd016602c879b0f321e746cc80ad1a9e18dc73a40598816016205bc0af1c7a1e6c3cc879d1b32180c2fe83bd076e204431382e119b61b046bf850d016b1ac485840598c0e02dc301841500b21e643cd860707820f0c05b812b15161e746cc80ad1a9e18dc7068dc5021637b202cc79b0f320f0c2fa83af072e016430383c1078602dc0958193016a04d43cd879900b22ee404980ad0c0e0f041e180b702562a2c25782a30bea12440e18d768327111404280c2816b1e6c3cc80930c0e0f041e180b702562a2c3ce8d99015a180c1de819316ce02d420a8d4e816b153425782a303e218dc0238117080a02ce3ec88371091016602c879b0f3228d405a80b3002905861e185f5075e079a05ac79b0f3205846a7860707820f0c05b812b151602d4057879b0f320f0c30185fd0bea0ef40c98b670266067c023850d0a6236446e08d7f0992361a05ac0ad0f361e643ce8d991a9e18dc0ca40b38f361e7c05980b50ccd058605b86030c0e10520a6cd7f0282336a05bc0590f361e643ce8d99146a02b41e186030bea0ebc01c80b70c6e18e46a78c810a3a01940318b67151607bc189854d095e053408b8b3f0fae1f6444288371066221c0f38c0502ca361c29888130f361e642fa83af0786079c60281350f1e17f41db8dd103ae076c0ee8bb9074a07042f6414d8f321e6c056879d1b3202dc31b8d4f0c7232040318a8b00ca2d9c28e8039078617f41db8093029a0f943348161026a075c5dc809d0272325c1058cda82c302b4257879b0f321e746cc8b670a9a0c4c0f7878f03061fb4442889d0d35053604980ad0f321e6c3ce8d99016e18dc6a786391902018c545806516ce016405784ab05ce05343f8815d15e605820a6c0930f361e6451a83c1076e0f1c6ae809f01422ee464b814d15ba09ba173c0af0f361e641de83b71c7a0b9c71084ed8596336a255c0af0f361e641e185fd077a0edc09a81d705ce2ee409c8cda816f13b428e80ad0f361e643c783c30c0e17d41e08e0d1d56144405b869d095e12842538a8b1aee35748cc8128816f1e6c3cc8899113602dc2558b66816f22bc755879b0f321e746cc878f0c0617d4189854d016d1476056879b0f320a841518c8100c62a2a288c79b0f32181c2fa866908d2125c6bb43e58c0e17d41e083af07c913b63cd87991a9e00e41e185f5075e079c60284ab0a3a2d9a255c3c30c060ef40c781958f361e642fa8059146a181c7068eab025e005404784ec80b31e6c3cc879d1b3202b43c783c30c0e180c2fa83af032a353c25586370a92144401c803303ce30147068eab0a3a2d9c02a80591516320415180d50622))) (q (ReplayFast.packedGroup 6 0x7060e080e701960f041d78283077a0bd430185f50a5e13b473a884f04520ebc1de82f501961e7c3ce83c30bea2bbc0f38cfd19fe1d5c31b806319c9213e1d783bd05ea2bbc3cf879d109d22b62c4874489db13b474141c183820ebc1de82f50c0617d429780e701960f0c57781e7102a039c06583ef0c2218341e18607078232745f0868719e2035453d8129115a2a961318242915b22b464e41c1902a039c06585f507860ebc0f38aef07de1834308827104820ef417a86030a5e1e7c3ce860707821d5c67e8cff0252097411181c11ce929de065879f0f3a1e641e18607078232c465d8cbf197a2f6c33580d51dbe29dc55286370256018c65548c5918a398a59dce930a2a3a2a3abca7b01a62f820e0c6391869039e0e0860f0c1a1e6c3cc875701cd2c163ce8799015a363c31c8c7481cf2c140734b2f8bfa17d4541c1330b151cbe397805915052c1631286271cf60ebc1de82f515732bbc1298e870ed63a0a541c79b04a61cbc3968d0294fb1e7c3cd80ad1b161cb469240e78382183c306879b0f321d5c0734a73886a0f2a456c60d10171e7c3cd8af684fb1e7413e880a911b186c75747118f3e1e6438848878f361e646b28d670e56357a41cc79b0f3234f469b872b1a752006451888c8c5f4324211427d8c5618bc53940e783822cec13e80e707351b0e870822289bb18ac693439b8f3a1e6430185f51505039e733862307de1844306879f0f3a1e6c3cc813310020e6c5a387050a1e3a1c5978e7b1cea179401784dd0d860cac0738af70f3e1e7455c40e78c1a19ac1ef883921c222dc0738e49102e434473f46c38c220fbc400839b1cea1794306879b077a0edc45682bb0e5a438407382df19a2335c61644dd9cea1794287860f0f3a1e6c3f5866d07be13744438839116e205c15f82c30d8629f257bc2370cc113761f786110f3e1e6c02c872d1b161374400839b110d22b61f786110f3a20041cd8c4915d218ec31c8d1484fb18a41d783bd05ea2cec0e0822d07de1844306879f0c0617d43348281048a2bdc0d781a7026614dc577825304fa205640a8b051d69205628f88ac84fb327467e8be119f60df414b81eb0b7e077c13e87fd110a205257bc3af077a0bd41f7861115ed2cee0e0860d1c1a18748708df88d271e7c3cc869319611a46126823283831a4431387990c1e18343cd81c10e8a1e7430185f50b0e2a0e5a38a82967333c43718d62966f1e7c3ce8d810dc633f2582c5191d51202e3cf880a95e7145c0178a8a8d231e64307860d0f3607043a287471bfa2c1457986909667186c73f4af3806a0f041d7828507de18441de82f5035a06bc083880107c62bca597ca551ce91a4630687990c1e1e6c3a28b051cf60f041d782850f3e181c2fa83bd05ea16242478aef04a633cc3488c9b21ae3b1a58dc51921b92c1631287990c1e18343cd87450e8e0fbc30883bd075e0bd40d78af787362004579ce7514aa2bbe1778e8295d317943cf879d110e1cb46248d290c7a344a443c79f0f3a1e6c44348ad8a2e3b62405cc6b101634e22f2c79d0f3202b42f288ad0c76353256ec73522221342552c79f0f3a2a9256ac79b0f32307460d872b18292ae66618c170c7a32b2541c5310e09070654181c0954b32f4609863919752a0e2218a8295170f7c544c007107222dc3d24a838c1a1e7c3cd865e94ff22dc6214a558f3e1e7452a8d0519d218e46754a7d8dae39fa539c62d18a929563cf879d187230ec31b8c2e8383070434e484f99fa30d431c8cfe8d3b0f041d783bd076e45020e0c1c11cd51a4630185f5077a0ebc29b82fb09d9070634886070bea0704313848f1bfa1a744274a3580fa1e6c3cc8cb9196e222e396872b2209213e1e083af0d220a1430385f50c4e123c3ce87990c060edc19e8b470e0a14c4099839b111639ec51a884f08c2399a51ac6070bea123c3db832f19411a7634e8dfc915b1e743cc85e518fd1a767438e7507de0ebc31386110f3e1e743cc86030bea0edc19e8b470e0a14c40998801073639ec3f5869d065e19b468f48998ed619d2445cee515a2213a276c79d0f3213b2427c79f0f3a32d46598637194d1a763ce87990bca35d2349cd670cda35820e0c6910d260702276c4ed0d3a1b8c3708c9c8d3b1e643ce84ed04a61b9465f46939d0e1a4c73a884f07820ebc348828507de18443ce87990bfa17d41db833d1cf61dac0568cc50d3a18e42c58c1d02662002427c69107820ebc1428e870d263ba43cf8799076e0ebc19e832f194a328c335884e90a722dc44546938d223a1c73d87eb11310706307860d0f3e1e743cd879907820ebc70e87f71c223864144876b015a1a4c3f58d751c1a070431b86d51a6a0f1c32f4693815a183c306879f0f3a1e6c3cc8cc51c1a070431c8c1d0d261982348ce6b0d2209c4312862300fa3a1c456832f046a202443c88530c1a1e7c3cd865f086a43042b58e6f0c1e180c2fa81330a6e139a460ceed10e63b62456c69104e23a1c03e86690aca0cbc11a880910f2214c455d0c1086a2ae2348ce6b0f3e1e6434884591d0e2266197884e910f364c63c863d1a8d0e6e1f786110c0e180c1cd484f8c1a1e7c3cd865f0cc210d412387d48e5f1e6c1298cdd0e56337a02cc7310e5e0162424c79d0f3618c431a8c7c908f1e743cc80ad0c5e18ac63f48118fae35b43968d6a8fdf) (q (ReplayFast.packedGroup 6 0x20d260cc40707ed302e60584cc982f09ec11843d788c20f5a5dec4591779209e3fe8826982b21842f64c13879a0f2c2a785ab0c1530462a98722981f1334606c3fd181713a41e64c0987fe0f72603c3cb079e0ff427483dd21e61332602c17d0032009c601c1770fc21eaa600c0250f592fae3d6881d05792f8627484cc979f0cd45e74bd7897a04aa5e7c33907892f362678565036d2f262b0815c978f0b5c1094bc58b6a0d9c0eb4bc38efe1a2a229c453079d2efe00c87ac977b1da434a4bb988462ede287845907f52ed689890c09767153c1e64baf89d60b345ac4bad804a042c00b86c30f8e02a25d0c6470c4a2b7a5c0c233057e2d0e12382c304252cde20f8b1387fa29ca584c02f07b929fe53f87a495bf07ec5724145810204bc0e681ba827f00040a2813f119f0af461581769187102c45bc03300d1228e34d88950bd90e760f6839c87430a841d0410d83da043244dc37315bd1d260738748911f1e4c5d0488986962c4a442c79316111f163ca87c490e316544384881862e07123fbc02f0fed1b2604386c884a309445c04757832a1d5a1f2c79707c921fe59b80ac83871e4c0e147a78f2a1e9a43ec081168521e618e915090c70c5c17947178f2a1c5a38ac7950e2907260f681c88ee71e443b947758f221dd23b7c7910edd1dc63c887708e271e54389411783e2045a089c1f102251a663cb8698830707bc0c147598f261d623aec7930eb91d563c987548eb71e4c3ad469b8f2e1a6a414c88510c51ff644287fc8f6320a43d8481f9052207a3f2c8290fc91f8e43c87e28c43226c31048619136218242cc89b10b121de461887690af230c42b4875919e21d23eec88f0fb91f1e45187c68f8722dc3e14621911218822f6c8810bd920ce43f85ec906321f42f643a590660e923d0c8310749001e3d080068f631ec400347a58f4a001a5d5c79f01ce1e6434541df83d6077a08ac1f1022914763cc851c872f1e6c1cb4ba98f3a45c22f5c1f90bd510160fc8404816f07dc05b443783e210da58bc797162d2e7e18e915497331fac625412d83f204b2093c1f9024d04960fc8124825707e4095412983f204a25c9c0e721a9079e0f981e6847f07f411f46a78f3e1a9a5c8c797214506360fb818c831f07dc0c74b678c86437a393c79d0e4d1e363cc878c8e4b1e7439247238f3a1c8a390c79d0e41083e0fd820e841b07ec106421383f6084a121c1fd048509160fe8244848307f4120478b8f321e2a3c4c7990f111d9e3cd8766954b020c55244d983f21362289c0910a252d960ca8e8a96c70b0440d8232906b0e942f68c29106920ae41583a4906f0e9441b883496b70b0411a881ba27e206a599c625091600d41fd4af580fe046406242538a2a15ac129800514ef108c24cd13109a1094e28a8252892709ec822428d893217cc2494287850e0eac14648bb83fa2bd23ebc4610fad221e76385151d75065632281951d56187453b41958c8a0652427c6b10c31094e2b590f8832b06540fe88bb1ce906560ca8e8704a619441cdc1fd01ce39d430c86ab1665094e0ca8607109e17d424781fd01ce180c1de83af1cf63a0c7358e8708c2193c17a82530a5e1acc30c425384a61e743cc839a832b06544434b55805a42d2443c84f16aa221c30385f5091e2d6a552c1fd0c8a2a925adc79d0f3239d47418e6b0ed611846ba870f10e639fa26ec4dd14f922960fe88a4910f213c30385f516aa2d6c328888696b7437c5aa85f5109e181c443c48f0bfa17d4394858b0c0614bc40a8e6b08c2221a5aac84f1cf51eae3d5800696a718ec6244811867601763cd879900b91f5e3eb805910212d063228618967702b43cf879b167520463cd879910212cee68f872d1ae12ce60448106963f042c0714a77a1c2393252ad0ab102d22ee07386190d5222b630d861d21c2397a427c0e70f321e7c325868d0502181c34585f5109e1242452c0e70c31213e32590de8fef147c1ef47a980660052129c79d0f321ea485f82528f531b843738cf48d871ea400343f1888a10ba073ce7507e2039a276c70f0dd10fc64398b3287df0f7c13ec6e9107a070644788a482c3223c45d40e781ce032c1e083af03821894313828b02c2143c13e88c509da07043138b1e84fb058428781c107820ef413e83ef045200cc20583f487df0fbc30680e7019607041d783c10c4a0a2c30882450676070431383af077a0bd4361827d01ce032c1e086250516058428784ed0f3a1e643f58e751d063a1c3b583c3815a35d431c8c6284fb0fbc30680e7019607041d783c10c4a0a2c30882410786181c1de83e307e209f4111822904ba04a4427427d8382058431383bd075e39d474185e50dce0bd452a416181ce032c0e086270c0617d413e81610a66039c31288c501960ebc1e0828b14ee039c06583af078218941458799118a32fc3ce8cbd0f3e32ec313860f0c1a1e6c3fb83e3195618dc76f8ee30ed622b4772427d8382189c30185f50a6609f407380cb03820ebc1e0862505161e7c3cc86c30fd632ec3358cbe8d8707043128e7a84fb18341e083bd0d8609f2427c06907de0f0c30183bd109d09f607380cb03820ebc1e086250516189c30185f504fa14cc3cf879d18be35846b186930c723b7a13ec3e307da09f473a484f961a063a1cdcb391acd07061cd8629102a07023abcb3b1d3d) (ReplayFast.packedGroup 6 0x1b74725820b18e11d260d8879f0f3619143a48661046e1d5a3a4c72916ce06c4073879f0f3617f42fa81fd0c8a186433082370e92162c26b83cc8eaf01643cd87990ead20863948b670362039c3cd87990bfa17d40fe86450802186411b86ad0b161d2402c87568e931e6c3cc8d111a8a1cb46a140ad8e92186c30e8821098e230405688731071221e3228c6a9073397c0cf8e9a815b186c30e80ad107206c4138807d2206221a410c61b0c3a02b441c872916ce17f42fa858b111615ac410488b8f3e1e746a0862b1a7d208639481b104e2039c3cd8799076e0ebc72a819f10420cf474983f71a32345c22c888a90731ca45b3879b0f3217f42fa83b7075e3b0c7288873033e162c19e8d110eaf34643958d168e931ca45b386030bfa17d430d8839015a2d9c30d8757036209c403e8235101242ec4438749118215ac21140ad8f3a1e6c3cc80ad0c56352c3968d4c815b1e7c3cd80ad0e5a351a443c79f0f36229431580ad110e351a452c79d0f361e646a58d4d110f1cac3b588aa90733b0c439858b0a5e20e44438ea48eaf065439486030bfa17d474d88730b1614bc3ab88388e932d9c76380e70f3e1e6422c8c9f21ad1a7e1e083af006a0a2a349c0e70f361e641e083b70d562b7c3a3874904dd09d60d8879f0f362bdc34f41b1914a06c4321827501ce1e7c3cd86190cbe112434948a58362190c13a88a495b700cc1fc41b184ea039c0d881fd16812b56322826301060902568c97712fa19b44b14acf935619ac4d247eb80fa1e7c3cd880521de108c86087eb159d222e03e888a959f08c4388c2470e212ae601a880e8fdf2c0c418469d962e1eec21b44dd815a1e743cc87ee8363328473d81b109ba39d413a80e70f1e186432083b7075e0cf43ce87990ed602b434e87ef8c560cbc69744dd84ea039c3c786190c823a1a0d8c1b104ea039c3c786190c820ef41d784dd1dea0bcc5a744dd8fde3a7c1978e7504ea039c3c786190c820edc1d7833d09ba131c30d88c089bb3b1c3ce85fd0bea162c76c856b09b91fbe73a81b104ea039c3c786190c821e743cd8799016a2d3c38082e90a1e1fbc7478e930ad6134486e886f103e0af430d82c30dae2c1a3f7c275036202d4073879d0f361fbc75d861b16563b0a3f7c27503622d3c07387990f3a1c0428782e9016a32843cf879b00fa2b3c768832f16b62d8c16087eb048e207433390bb086a2a12319c79f0f3a18cc3f74a8580fa107a13aca8504e9205630f861b102a396213ace7f168e1aa43558ab904e922b64568e9a950b186c73a4a35811a0cec12248c5884a162a446c72b111d211e0398bac902b067c74a47b98ad62ed20d8cb67036239aa3c7c79f0f3618543dc86928e2310d433346b9912a23520d8c1b104e90f0e20a83ca84eb328473d41b196ce181c65085f5091e06543018cad0e2210540d884670f6e1fac2308caf1c0a4314018808702022b6c3498275002a0f0c56846938f3e1e6c1e083b703f618545d243c396ca06543cf83b7075e2cbc56a833d0c720cbc651427581ce1904572888c8363181c3018ca10bea2d9c247819501ce1e7c3cd83c1076e06c4320865f0cc2115413781fb0c321acc357852f102a1a4a0d8c6b90c0e180c65085f516ce123c6568711082a06543ce879904ea3a54750878f118a380401881b107851e3e7508e950e221e743cc8af9036202b43158d7484eb181c65085f516ce123c35c8b990c0632b4388841500721e743cc827904ea09ec4238af900c6019474381b1015a35d43c7862b218a38320d8cb990f3e19b43958a0f167606c46b4484797321e7c2fe85f51cea3a1c30d88471cfe19b439588730b1635a23c7c79d0f321e3c2fe83b7015a35d45428b5103e212bc08a83130a9a1f4c2cf87e9074a060c1a9813503ae2ec235cc607194217d45b3848f0f3e1e746598cb50c561ae20d8cb2f0362005235cc79d0c0e32842fa8b67091e32d43cd8cb7133a06540738e95146a3b943208ae50d7132b673a8607194217d45b3848f195932be3f5879f0f3a1e64661866b198932b63cf879d0c5a18c466187eb1add32ae3208ade994f190c1f8c08507e11c463cf87990e221fac656866b195d329603a832f16c53286073879f0f3218fc3464c9f8c7e1a2a64ec643085d325e344878c992b00240948127056601b2647c08b0029321e20483cc85fb1acc2c382fc99032a241ed4c7f86320bd263ec10701fe31ee154812c98f3118420f4c7594aa0af23d7c7af04652efe0138bbe98df143c636c587026630ca635c1fb0c3131a617782c098cf161c3a6482990520e92632c62507ed318e6f48de7078931863d7823098bf102c1144c5d8ab6063a59bc02d166d316e123820e98b32a7c3ba4c57863a08a262ac68f056e0402629c4bd0bd5312628c8c4898a304bc7f54c4f806a3e72625c7b310a931261778c04988700d47d74c41a1961eaa61fc475183130f62eb878c98770c6c3914b3788c62cda40dc23310360afa17ec13309c90be617e83a905f12cde59b83da8af313ec1e645718ae215e43054c398b5a1d2a61bc4fb079d30ce35984e6976b2ed42684c31804e00643d54c2d87fa0f22615c4610fed30a62119131099d309e3238ae483ab06d40fa81d50c15309627584cc984744c42114c2190d6133260fc34110691ece3d98230983b102c1e64c1b8626))))) (q (q (q (ReplayFast.packedGroup 6 0x2296330866306c216c43b348978c1a222e332866110ff12ec353417982f20f7c43cc7e5108121ce2a788638baa0f12424c6230ef21c022c1c583086120e634580f30d1920ce045864d08611bde37b8c3a9043154c39248158a9e134c2994811864a1c9a405c5a1014a1ffe0e48afd0eb51fe618686bd0e251fc60fd80148fd7110c64e47d78ac2063a3dcc5610e4d1ede35791248f6b11541e547b3810609041c182428f4716942d584e48f3f031c06182af025513e627c879d82be056c18f9134807700ec60941d5807607522b8c03b0ae11e6e01d8bce89ab00ec26a41978076065a3ccc03b1a191e3e01d88cc8eaf00ec43c460b80762e0a1e2c03b0c150b9601d83c485c70b941d882e284b31a9c155825904811d2601683da8e5f159422c84328e2307f489546dd86fe1dd20b9cc310fc205ca34fc5cb06fe20d2349cb7702c62a8231acb7102ca2a5a02cc6af00b118b68c287748c5704cc2c381b48bfb06943a345f581aa034c2cc45e58c2a185c3a281ad0e8d116e08c80688803193c19d8242878309c45ad43bd89561eec08a43b7978230d40b28aca875f13f41e7439b8c9e28d2178c083018902ce059840285cf32244194275810207340634239a1c6133a104c07901c5071e0e6812f02bd06c6018880e833f023c2c28430832b024412240e787fa118c01690b315a502d612e820e80bb075c0d9405983fa455a01dc79f0f3606c45b3803b07fa016475e80b50c8a039c7658661046e01742f2884915d21cb45a940e7816a19141cd40b596ce016405a8ecb1d7a039c35587f081cf01645b380b51d961904073878f0c3102d63948b6700b23a3c75e803b0f3e1e741db83af0c6218b419e832f1a51016602c8e7500761e7c3ce83c1077a067c11186350c6218b463b40ad80fa440c54240a983461fea02cc1b104e21e7c3cd83c1077a0edc1d782850c7e1cbc558866108b210d41238599228100ee02c8b670f3a1e6c75e80ad10e63b3401d8e950152184c31f86410daa3b7c77284e90ad61fac87540a996ce016475e803b1d2a01f43c780ad10e63b340d8827101ce1e7c3cd845b0cbe2b9412384351dca08c42b5910a8077016405688731d9a2d9c75e80e703fa0654322819f05e210045728e59086a11541238ee51bda20842b58077003e102c34f84211b8a0b0c4258855219e1ffc3d880a900760822056c0591dc22d9c02c8ebd038e06540568e95016a20ec755802f07b5071e11c822d102902d603e81b104e21e7c3cd880521de08c43888a84815b2d9c22c872f0f6d016630d805880bb067c850405980ba071c3228b67015a02d413a8195033e07f407383c1077a18643548ef10e920b9c02c41c79016017205ac195016a17f42fa88110b1501760568b67038e1fc4056862b0d2601740d88271075e1b743ab87990f46218c02c47a385d23a8403e8b5a8f331a4c02e81c701ce1e7c3ce879b0f321c0c38286b10a1e197c21a87f90c363b543dc8e9a8eaf02b4315869300ba071c30d8b068dbb02b4315869300ba2d9c2fe85f51726162a349c1c701ce1e743cd8799076e0ebc195833d0d5e1d1438087030aca161c28782e921ba43f2319c07d220918ae0d883c1075e18aa0e3c1b107820ebc0e3862b8c7e0a12301c4d30b15071e3ce879b0d521b5427486d716ce039c2fe85f50c66116c0e386030b162e145b386dd1d75180e3ce879b0d521b5427480e70f320edc1d78745067a01645c28edc838f082c85040ad8f3a1e6c3cc8693015a19040e386ab0e8e1d1436a86d70656159427482c321c9071e0e380ad0c06190430d88ac8c0708b432080e70c06186c776878f15c9180e03e8641036209c43cf879b0f32198432f8247086a08c440488072176432c86085650caa0cac634459980fa1662056c0ad0d263bd426385f50f3a180c1de83af0a660bdc28c82ef10fe18ac67f4693815a1a4c76e861b10e63bc2397c0e70f3e1e6464f4693838e1a4c87e86dd8c8206c4138879f0f361e64355845b0cbe1d1c3a28247046e10d42b28e93218201f462546938c82039c359863318d6186c30e8e5e8c67039c58e87b50c31137619d8aa4838f02b45b38ecb0c821e7c3cd86610cbe115434987f0815b0edc1d78729015a071c116833d09b9181e31f861889bb186c26e45999896107a26ecb67045a06c413880e70f3e1e6c3cc861d0b323b0c776807d09ba1dac773863f0d162ac422c8435083e198442a82470f6516663948b670c0e17f42fa88730c66162c02c869f041645842cc8e5108aa102c558848f1c9a1f5c72d469f8f3a1e6c44b83c70db918ce3cf879b0cce0f1c3d140598eae016211cc1b101ce1e7c3cc83c1075e0a14141863f09161a2a0e3c0ad036218cc0fe81950c8a1cbc22d82390fbe00545d5869e80b3071c02c8b049017191440581b08e5f18cc32281b10f3e1e6c57b8b670e522cbc39747578f3e1e743cd875700b21cac6958d2d0c7231323abc79b14fa1d5c31c8c730e5a311a3abc79d0f3636343968d268e5f0ef41d782f515de1cba319c1b107820ebc74f861b1d360a145b38e8f01ce1e7c3cc863f0d1611643198b6510e6094c7494633956210d43cc863f01ce1e7c345845908b62d9c747872903621e743cd85fd0bea0edc1d7848b214e380430c8ad30d5a214419e858b1d26438c2b584cf0c6629f4274861d0c56) (ReplayFast.packedGroup 6 0x1bb45bf8e130ea61d445b88b7d06ea306a37ecd1703e607d42fb81e9075a1e2c394873916fe1e4c2c986fd16ea16ec2f68883112a23243ad875506a20d3435b8b6b16de07cc0fa8609077e1a9c58b8b7a8dfb07cc0fa85f7075a1e2c39c8b7f0b261e4c39f86411a2e24940f48b9f113a220c2dc86fd16ed2e7e0f981f50bee0eb43c5873916fe164c3c9873f0e52345c0f48d4116ee16e444188c90eb61d541a8834d0d6e2dac5b78b171a7a2dea58bc1f503f207cc526860507761c9c5be8b17173e2da26a0c64103e607d449286fd8c3217dc1d686850dfa1e3269fc3b50bfe34e43b347e78276060c27791930fcd2c5e31c8b169a7b18241df867d0d4d34ee357914a9a7317dc1d6878b0f1234de3548d268eab164c3aa48578952027c4188857087134d604284309a6314546034d2f8cae1a2a58ec74b0caa1abc58e4d2d83e607d40db4d2b805618ba694c623150d349e31186069a4b1ac429584e69a470a8c34d4d2195fa072268fc6530c31228e15184af1145306e2a68c1a9a3b1dac3754bff8c8602142248430893312642104be988ce09ec2cc4ac383e607dc5618be902d62ffa0c5c3130a9a062a68dc03501f9345e0fa81f303ee2a342a1854d16ee345c5be4d198df2186236ec5cb0db9345e30283bb1a2b1bcc3924d138ef21c0c5979120995f11141f88431195e1e641e54d118a2a30921ebc461079a0f3c1fe843522460f5a687ccb707892b8e3088ae29a1b36d410b8e708ce709ec3394d0b8b5a0d9c0a981d69a13151435d87129a0f01b40954b478ca22d1a682c0bf0b65340e19086d10e4d33fe157812c99fb140428383c499f3192c140824499ef0fe425983fa99eb0d7416e4cf386ca0a941374cef8d5e19043a64ced886212c42194ceb8c821aac3af874a915709ac08284550cc622ac3324adb88162b6a674c02508ce18ba40cc81910d20afc26782c309d2057a672c5df0f1130d62d283cd097230d25d5c44508590cb61318ad5154a07f422a82f1065a031a439c64517551e8e25886b30f461acc619887309c9334e2b584cf22221cca59ac7eb0b9e10c2598c03501fd209e1b88331104e077a11cc23919a601c40fa81f91669109e213807300f63792213ce0700ee373a20dd0fb07b508e6672841b0aca109c22c8b3109d2109400283cb07fa0f6c11c883c96632cc42134ce79ba601cc6f94ce5884e109421481f903ea01c47328caf1bf601cc0618ddc99c71de443d442780e2109c221842e884f07e40fa80710ca2109c3248ce10186337a670c1f903e60efc1d682850205337e66f8de100f2373a66fc07500e637fa04ac1f903e607d40fb809499bb378c0398e02812b1a4c04a8cc699b707e40f991008837106c2c28e6c99b307e40fb806699af07e40f9803508fe03fa577c1f903ea030220dc41b15de335666a807d00f637fa66ace8d00f2381a577c41b03f23354703807315de379266ac41b00ee01ec6e781f915df11545774cd399ae39a220dc41b00e239a403b8ddd169307e40fa80c2883707cc0fa83b5075a01c420d8b4900fa2ca47484b4983e607d41da83ad1d722ca6099862b1651137666a8cd28837106c7348cd7169217dc2ff84dd0b152d2603881331691335e03b8ddc8837002c21a81f303ea01c40d9841b109e18ac75c807d1d21213e1da83ad0679106e038800b03ea07cc0d980350bee07e42ff85650676162c7348077109e040c20d8e64909f07e40fa8237191a377220dc5f70c121164247841b0c962134855884f0fee3a02427c00d0c46213a66ac07d00ea3792669cde100ee3a32668c5cb06fe077a666c3530eb130be62082c09633116407f4a7983f207dc6178b19008a29e2665c0d31b9d041613582128207040c0048104999316a40eb4cc794ca058c5244cc5805a118c5454cc380da019c2a884c10789330615184af095514e61c785df0cfe1e3229ac5390be214d265fc3130e2532f62ef81e6997700947954cb9888a0f2a65bc5570a9e0fe265ac26904ca0b92659c38d0bae1bfc3c64cad88ee122465683c5196310241fc439786c20e5a657c08b08fe10ba656c3e118260f2c2d583cc99472d4435384c300d532863248485085d327628b84cc992f13040954c7782fa051a3d9c25d0f652e0e12f86628f67090412187b3170531ce2e887410f1131c62ae8c4d8ab20f32625c3911639311e1c68788987702443288bcf168d30d62e683c5185315445d94c13832e17541e6854f07892f3e1e784310796155c2e785a309660f125e0c651168e144c1fb83fb09ab173426a4bb586320bca5d8c25f0cc92e0e12e80b516a62e0c1094bad8ad630a25d5c009170b090c120820f04262d941aa8b8497070d545c14ba58c9609025ccc6250d1d2e4e19d81ba970b0e0c5c1c2a705c916ce2d981d696cf16bc0eb4b6584260c741074b5b843e08425a9c25d016a0c741094b51897e1a9a5a7c361112d2d2e107835d0421222e322825b0766084c1b0888a968f02442174b418ad6134259dc4b109292cbe2a987269657176c3c54b1d8bb6325a029c17d00a52c1e2b58a76960b173c2ea84e689ab154426a4af988ce108a577c26305e12ba6220840907892ac61c58a978bb2079a53ec38503cd28d62ee85df0d292336156835705c9230603c87b0915b07e40f981f71696292406a8aba91570d8432b8397079d)) (q (ReplayFast.packedGroup 6 0x15ac68e8d8709a138f6013817d02ed38ee3228a869c6f097c1074bbf865e2efa71ac0751eb52e163228b849a47348c1704e31864644d2716c27b046930be03e832f185d389633887349c4301f42114b85801e097c5c24d3b802634ea70ec56b19d301ec6744e19914a084a70ac5d70f15384617790729b0336043804e0d825e3fba702c32f1e4d38060978f60978f16bc3cf425b84b62f1a6fec07d00f63ea26fcc07b00ee3d5a6f7d00b0d5240226f6c64d22b137a612e82129bbf04bc7194bbf977e202440e8b809baf15dc2164dd1871a0bca6e4c7451b8b0e1c3c64053804e014a6e0c7b304ba2bba16cc2d90425208636d86d5064220826dac74f05861b6a02cc62700b136be166901e9b570e443448b2a9b4f0cac1604da586aa0b826ccc2cd0579211638a88450805115e22784569b2f0ec40c74d95891211dc1e24d938a5a12241fd4d91825e3f3255fcabf00d5059e0a581670579363e2c484309b1b00ac630c27b18c1362e0b782c09673002c5bd82810916069c59c4d898a320bbc27684cd1b0f21b44534d8588fe2dc45e04d83805623026c0c707071a2caa6bfc2ef1a3935f629283f89af713ac2674d7986361c9a5aac46316a935de2f881e68dfb322437e4d75a166107a13ec27d0f4d35b66b6875a9ae70d8c1214aad85662ab26b8c067080a01b26b7c4eb1939227e5c8821b0f7a227a6b6c8bf10eb21d42b74d6b8aae156c22d4d698a3e0bbc0bc4d678b1210ca6b2c0291e5d19d613887690ce9358e2b290e49613145c8978b089ac314541ee4b8785de2e1a6aec5031ab9357e166814a9abb104c1e44d59805e35626adc1190016116c55dcabb00d50f7e28b802f07bd356628b8d53a1ee32726a8c02f10d63272584c5171611353e2f785f90a61353617290d90c0a14c222bc4570789352e15882b701892f5e0608bd7018d352616f835f02b5351e19087269a8b0c7c6a1c5552269348e1af835d1a460ecc1af835d025603026a0c517005e43e269fc02f0f5934f61aa82de8d3f07ac34f4d398a3a1d1a691c0c7097a030268cc38105c9218e2198ced10c5345e1c781e69a130b2c7e44d05855204aa681c3910f1533e6136826705c933962aa806c99c71de43814cd7a1e205da666c5a30b5610c2662c5590e4132fe1658cbd85de0af221fc08508e210fc217472f87be1cbc2684cbb80fa08ca657c2710d2931ce1558282983721ac2674b3780f62cda5fec1ef18351a7e3c8869e8fcf151c3f3418b83de062a44dc07b198905e6017817883ab02040ea43a18f2a0e822dec5bd11351be61b686f897f702146574ae9880e2ba25e7cbcf085d1f160f787c4966b12c445448578546215a255c2970955202e2218b34865b021c19647b78c8e1eda1a8c351101504463c981108dfb153437e4bf7895e348a5fac5a119992e3e3218b8e844f142c1e64225844e0ee41124be7805a32ea5f2c64719c521ce12f887297bf153465f4bab810a2eaa40ac5cd1029160e3268582973f1abc89048498d5e2122535c03314d5070e2d081c294b7194452d4569870e15a25bfc3631a092df62ac8d0296f7022467c4b718116335a5b7c39319c92db61c98cbc9023157440847b9864e1ee237bc5530ded100604684008faf0c9c3eb4b17870e31ca0cac65103292bde0fd91089587159428784e69583097c1094abf802a01a40978abb8646063a556c4b70251296e04884309163110c0d048a989660f2a451c3ab07720bca42bc4af02261eec69147a78a3e0f723aac7670bf21c9a3a9c5a70ecd1d4615282828e770d6c39d87668df709ac10746f986820c043d044ab8cde12aa376c38905051a16306843d079612cc21745698e8217443c542e78d0a34b42fb81f303ea0ed42ff83ad0e7e1e2435486b10df21bec3768767067a02340da812f15861d442b485a105cd15a62ff86050a1a07cc2b48bf70b722fd22b4c1f303ee1aec7778ed31c7615a409d8abc8ea307cc0fb8ac117fa05ac5f342e78f2a17dc1d68d2d0e7e1e241da83bb0d5207d40f9833d011a06d409782e10bfe1ac4302850d0df61be436f878b0d0a07e40f481f70ea2215c3a98a67157a128c2a682e70ea91d461a9879503f207cc0f481f70cfa1a243a887a714722aec5568aab155e0a8c2578541061a0dd441a485783e607dc55b8bdd02721af471d47a786a61e540fc81f303d215343aa88a91162445c4418b8d095e04e452d47538bee0eb4696873f0f120ed41dd86a903ea07cc19e808d036a04bc17085ff0d62181428687670df21b7c3c586130c1e1a1422c875315ee1a3a3a9c79503f207cc0f4867f0482196c3a9854d0eaa22a44588b0311061e9c2518a5a8eab0c4c2a68d090ff22f7a3a9c79503f207cc0f481f714722aec55a85410832215a3a8c1f303ee2afc5fd816b17c91a1669681f303ea1a145bc46fd86261c52342c1f303ea07e45268685095e128c5bd8d3d16e91a160f981f5124a1d4c5bf85930f26345c0fc8a4d0bee07a41d686fd0cd218fc3a8867d16f6228c2dc8b770eaa1a143c4873f0c311d560f981f5124a18fc3118d188ea31bf433481f303ea24943a98b7f0b261e4c68b81f9149a07a45ba85bb0ea2228c5bd47538e7234fa3a8c1f503e62dd431f81f7151a24940fc8a4d0bee07a41d6867f0cee2db4081829501ae367c30c873f0f1234fc69c8e1b0df6) (q (ReplayFast.packedGroup 6 0x2c58c8d408e932ca4707430b87760ed41df83ad00fa4502068c0d11cd1082e0b5816f1555034662f84d70bee182424883ad0ea2335488a80d11bf5036661b861b1c25034606884631cc9034612380d9026e29d43ea8599150a17d41a2836f04e6034442690ef1cca42ac10580970d85082e0f981f704a21d246d081f903e607a40fb83fd008e12b46db811700de167c10583a506162f7253ac137086a2d2457d413783e607d45ce80d316e9036612381f903e607d40fb8a7514c6291c52880d91cca04dc21a8b491bba028c1e583fd15121d2209bc3bb03e607d41da83bf075a1f54542832b21de06cc09786c3026e451262fc3ad07760ed41df914097b30eec1da83bf075a450488a826b0bee182426b848f19c2091c7348bb99cf22ee488b8dfb077e0eb414281f903ea44745ce8a7515f7027c6ee44db8c7e31aa26bc4db1cf20eb468d80cb0ea244542fb83b50c4a2bec31f8c6b0d621acc3c4833d0d1a34b432d84d7079d2bee88a81fb1c1e1edc88a8e0f1742189457d8009001e17dc302853307f244541da83bf077607d40fb8c5f04220b840ad84e91d0239b473e8d891ce52bee31291151c1e2e8430285f707760ed41df8bd9001604bc29982e115f60fe2707c5f7076a17fc1d6833d0b1634b268dd10d09b6346c6fd8b3183f207cc2458b309a3707e40f983bf075a0a1470780871a35136e26d9105221b021c6fd5105877e0eb4334828503f207cc68d8dfa97b317dc0f981f50bfe06d42c591051d0d2ca60f981f5076a0eb45944afb98be084226dc5f70c1219a4065849515f6189c1dd83b50bfe0eb41798bd90f160cf426d870b1a5a14ac2c54bd995f6189c3578e872229136e2fb81f303ea0ed42ff83ad067a34b42c5813309b644340d94afb875a17dc334911d0c12032c24a83bf050a0eec0f981f705f6447c57d8bd902c6326a88ec3bb076a0efc1d6911ca23f119c734511d84f6450288cc1f903ea003c061511788c2119c7015115a22a0efc1da826f01022d2288ac3bf076a444e22a826ea22317dc0f981f50bfe06d40d9833b0b15442e6fd88471bb9442628b88b49bd7085c7234db39b6618746e14dd99bb218746f55107909e34b2882c5f703e607d42ff858b0e8606ca5dccdfb17d239e2268cbb909a1351e2818509078916d62da81d6902331c44088d470421323e0188c8ea20716ac28651018baa14ca87fcc710e492f262ac8bc890f321e41ee48cd8422233410950fd8ab2138a87dc5550ab6138a0aac55b02a943e67d68fb308c23eaa87bc54f0b5a0f1287ac5c70f220a8c3359188a1e71e2c8838788a1d70c7c0a8818ea1d31ce43c450e78e722dba05bc153016d02ce2a480490c7a02cc08a487788321644418856f90ee15ba201c3d30805438636f82f888db0f4c23646b98d721dd286fc0850029436e86b90db00291ef6306865e8437086c3de88b2a1b7241c1178908a1af243c00a50d583ae16cc2d783cea1a70d8c13750d187020bca866c2af04dd431e4a68014a18b250c00a50c3929600522f5c0b90bd542fe12a90bd843a083a85ac50b02b942ce22583ca841b0abc159820ca16314642664d438632350a853c319226942961bd81dea14701d400e87a49a330c5468c4d8b9b1622d2850c63f0d46229259cc089167200527adc5a30ba20f120aac155031d3bd6327874c9a1f343c24b4ef1856a083a5d8c64517613bbe048865104812cee2e78b3a9ddb2134429c853113135ce0468d7303653bae22c87ea9dd314d4299855107ed221635e888486130d041844ee789861a9a184c30910553b96356800b1d56138a771c6ad09c93b8615e881721561e9a76fc55d0e413b7635586db0daa15741908724978718942438bc281db030c25b80ed0f3d052e0be801902953b661b285ad0ecd218e35684fb09c510c6307860d0862139427385ab0a9e218a76ac5a30a9e17341e24ed18daa0d8416e4eab9d560f32766cbc90db13b2e1c582f49d8f33b40dc843296171b5c36a870706be0c545854ec38ac20c9c3924ebd83f63aee7fe861d20953ade19e838503693ad60098011039a06d2757c5d70e993aae1e784d509c93aa64d889b507a626e2752c1b30ba606ea750c27b20dd3a661528e98963f1f2c58f4e9f85b6084274dc47f10491cbe420886f0e5d32b601a8cac96ab01ec5aa47e78b361f9a6c9c1fd224d014e00c8052986b30d41e744ab806a364a250c4a10955202e321880a88b700c422d4d67811e359a412c08f104909860468260887f192421f4e99837a0e3c1454e95839a06ca749c31f05bd05ee2b281bc82ef05dc0bd82bc9d1f15fc2194e8b83f62a1a71dc1fd1c7539ee3af87449b833dec80090471cf637020bdc2c302f605723d9c0830f653a1e0fd914a9ccf07f4733473b8122097c12186630cc2111c39d4d85806a3612741c75f22d90b4e1698b5a9b1f1aac7204d678c9a363a412c64d1acd0cc641283309cff153c3834e7b8c8a411a73ac56b08c23502738c12f1ec539be3248d289cd72c0c3ae4e678d52449a731c6a91b6b432c0b082bf1b6a1cca58dc2ef1635397e3af865e84c3191413083330485396e159812a912f183c3af8ceb0e8e225c1d5851c9cb30e4c3c64e5580da01a4728c2b304453936177851916b1392e0098e498c822b92722c2470cc537263af8dc919d539063af86da9b0f) (ReplayFast.packedGroup 6 0xeec0f983ad03ee14cc5ab8bf902c60bdc67d4a6d88c62b4a527c07f0e222f6a382c6b309bd0ede38283b694832e6c6db43b783e607dc1db47058e0a05bc0b591428e0b07cc0fb8ad702c62f2a105c1f303ee2bfc0f981f7041518d601e8c768ad3110c321865e835700bc0138dba8147189c299403d807a07d40fc819308aa2a7204bcc83025e4442020ce2f08ce38e201ec1ab1bba0074020803d0146449a020c5691bba06ac02080968ad3377400e9124835737640fa81f7003a007c70f8e570c36397428581aa812f007400b8db103ee07e44618e2b0c0a17dc1dd83ad1c6614c428b870505e629ea020c6050bee0eec0fc81f303ea0eb40fb8c8300820bdc29980968083320c30285f703f207cc0fa81f714c201043138531012f1c1453d81650c6a025c520404183ee07d4622812f02b62df427482c31906005c0fd86050bee07e40f985690f6e293c5368e13036615941958b0d118614c4382804114f707e40fa8ba3012e29ea382c1f903e607d40fb816f0d26025c663456983ee07d4097815b09d231141618c83077607e40f983b5077e0eb45598009036a06cc2b2832b0ad21c146a688c3161b43946df4ab3825e320c5868c5f14d9010e0fd86231b2618643248b9e807b00f41e684e903e607d40fb8ddd0086370c6d88c830a1636fc6e38d891b962acc6dd862718be04bc6228a6d05863102559c6050bee0f4428b85312245010e89281f703f2230c30285f70a62448c020c1f703f2230c895403d83e607dc021803d00822aca051c01d002e028c1e38b73224a44ae73291298a2e39b25b9c1f903ea07dc46181ab1b6129861dd83ad05e5028e0fc81f303ea028c526809b16e5028e0fc81f30146025c5305127a246005c00e81fb03f207d40fb912711860fa46d8812f059e2c340ad808d078e034452c51278c0a17dc29891259906388a406c12f1019448e0fc81f303ea299404b8b76828f30c43ee8146a243009c6db4bdb81a22bba57fcbdb02c62bfa573ca45146e027c548c0a5147928de0fc81f503ee291454880a1146d2a760fc81f50192030c04180d094b3448452c4a4583ea07dc54e81f903ee2b9c04e8a44a24307e40f981f522422dcc04e8a60a24307e40f981f5014a02845264ca1804e00ac6d64ab581163282546cab51472027c546511f846e03f25e8c1f903e61ec4856885504e2108c22c810296d7146445a4a5983f207cc0fa8bd116d6027c52c511d81ba42b288bc1f503ee2a4404f8ae6a2171924885510d8aca3502856c7ad2159442e047842e9da707e40f981f701ba035c51c4e8b8c7e44b2740c02f1cc9297e1df83ad16e2297a729c2cd05923b4c7458e529cfb07cc0fa85650ad606d40998e6c950717dc0f981f50bfe34b454181b2963f2c7c3614c2d8c8619921edc4cf07b613a46164a69826629a2607cc0f1ac136ce0fc81f51919336e1078e3701a1320e0988da0973b07cc0fa808f1cfa06d256fc09d173929a60f981f514d129e60f981f514f12b2e0688c8c94f3021c0d9471181121c42534c585011e06d2145c711077e0eb4312828b0735297e23e828a808707e40f981f714be010c51c473b83f207dc39d806f15be36cc56f873b17360eec1d682f314d20bbc02c8e8094d307e40fb8a7914d2011c5654adf8e7638da45bd10b1b6d1cee1dd81f9077e07dc45b82288e2307e40fb8c830062336c388873b07c601a239dc1f903e6320c01880fd050218241df86a70c9e0eec66c830b0446097c22186628b07110c2c14711a21a07e40f98c83006203f41408609077e1a9c32783bb19b20c2c1118adf0e761c42886cc8303f207dc4614c83a21a320a88ac6271c7544361df83bb045238da739c2ef1d0137ae1a08826861717dc0fc81f30c1203fc6f580fc80a30c2c0284caf8ef2188c6574deb8502123a5dcc1f303ea2ee2641ce470c3a39ca5cdcdeb1ce52a063af86d694a7159445a47d994a629c40528a80826f07e40f981f5026e1f648868c83013a2e6a886c0d301ae2fba760c2390aca3b02882c6a70cc53b06860842308b204da756c1f903ea10d409b80c91bc139f62c28589149d2ca60438b2895f72bec7344e1383e607d404681b499c308f411d8ce09b4f0ed41d68d2d09ca1acc19e4da183ea07dc27e815a9ac7110c1e54d1b9be60b246fa4ce18c8a090264dc8b50f5a159440e8da71a5931ae2308d74988306cc0da832b1ac529be62082be94db0234527c1f303ea0ed41d68e0f067a023c0d946838bee07e40f9860909221a0c07e413783f207cc09b8a6f149e029452c80dd14d9293e0fc81f303ea293c06e8a4c94df07cc0fa80a101aa027c5b5413794de027c09b4a6f83f207d453780a514a1317e3578e8697bb1ac43578e0e97b338bc1668ec09773021c0da489988ce09ec44c4b639b7a05f47174b199b5a30146f944d785de09ec64d430b8f861e92068c24709ae03440388e691cc239941858e8105de147c5b1832b1a5a15940438b551bf50c2e06880811632135c123830b222a2e7e0fd87b71c1e2d263588d269633021c0684afb88c637ea555caab1d46445c7564aab88c611a475f4a8982ca2a2a53ac4d3079d0c2e2fb8609091e39a45dc8e6081a3135c0688e6906162f64123874907760eb41798e651cc207e40f981f5076a0efc5948d4d1cda2e7c74082ef16c60cac69681b30aca)))) (q (q (ReplayFast.packedGroup 6 0x5c4732416d807a43240b641718356023c04680d10a1e0024043808103ee07e446183bb03ea0efc1d682830452083c52083b705f6189c1fd84591086023c04680d1010200f40fc81f303ea059452b8b6902e22eea0d5c1ab03f205ac0b281f71186143c1dd81f903e60efc1d6822905e629741db80451b6d06ae0d584cb0d1203441df83ad050607dc0fc88c3077607d41df8229191a083c5208843951e28ec5628ac722860274665468983e607d43448b8f0366004c005812f0fd6143c5348429084a1cec1fc81f703f2230c28783bb0bfe0eb430c83cf05e638a436581da8e770f8c1e5468989962e3c0d78b9c899707e40fb88c30a1e0eec1df83ad05e608a41db8e371481077621283ca83b70eec1df8229076e084452041ab83ee07e4461850f077607cc1df8b71006a03f40d5871114c22a0c1148237076e083c52041ab83f207cc01a83bf166203f41d6828482e31ec404e885502db108c6f24169819207e40f981f702da05c40b48aaf0356230c89041ab8056008c0fc81f30356380c66c8087110203f2064c1dd099603240fa81f903262dc466f81f711863284534803d116a2e740ed8e911c12379c6ef810b02fa292c2c481af1db60cbc52144cb819229a40ee81d5099600f445a8e6c8c9f29a40fa81f9032638240398de689972dc40fa81f9032608e452d84350a2607dc4618651011e297c1208247116d077606481d514d207d40fc819307760ed41df83ad1a9a378c4218095047229ea0eac1f903ee1a2489040c983f207dc06481d50e220774145c02b1942230c70141dd83aa023404b81f3019207d4315833b1a5a08e40ee864f03fa00f41dd81f9076a07dc3d288430f86230c145873b03b62b941fe82e100a608541088b9a83ab032401e81f903e607d40ea8a4f010e137431584cb0f622154421803501fe116445a84231d71210e01e88b51d4d132e04381f903e607dc011802701fe1164265868991863a02265cdbf14ee36f20eec1f903ee38ac42188c3004e36c20eac0c903ea07dc66a81d503ba1a247018e2b1d4e00ac097815b09d2132a344ccd5007a07e40fb88c319421a246508cd503ea07dc097815b09d2132c7048dbf1d7204bc0fb81f502b6142c62282c3007a0eec1da82df19d22fac76782ef173e3b5a421c03d0d1322d471941dd807a320c63685871c5637cc2958d2d005638fc19587ad103a31a20eaccd5019200f430285f703e607d40ea8ea31c063a2401588c1116a2154753842318da18ac555853700221eda0eac13519aa00f40fc81f7118632840ea8b19116a0bbc7048e170a5631b20eac1f703f2230c66a803d03aa3a346dc8c0519d20bbc74b8ebd0f6e3a720eac1f703f2230c6508cd501a207541958db303b9075601e87b110aa04d40fc81f3108604cc2c381d50d12108c85680d714cd07565b181d4908700f43d2918303b605f40ba8689116a3ae2344c7b110aa447421141dd807a33540fb81f9118632843d8885501a20efc1d68d2d0b0e0e7475c81dd1bcd0e7601e88b483b700f445a8dbe8193076c7328043190603240998e130472388c0468a83065607dc0fc88c3194200f43d6881d073a31a415f8ec517b214ac431439d8266384c11c81f703f2230c17b90ef03ee07e44618239084611646db823902fa30147398dfb0a5622b2064c3b5075a0e740218c83019238bc7218df303ee07e44618e2719aa03446508db31ba61a24138803d065e42b2344c03d1d82360c42a40c999aa03440fb81f9118632840218133190603247038b6303aa1a246d98de48d1307dc0fc88c31b7a320c5b1803d021629243d2852b102a1f0c421804e83ab18142fb81f903e607d430481f703aa2a8c5258aed013a3792064c3b5075a03241cec33d1a59032601e81f703f2230c6508cd50f62215406883bf075a0e740be80c91bfe108c210845905063ab2064c04301a2335401e81f703f2230c65087b110aa0e740fa83bf075a4304211843508b2032414186ef0d1239e46748dfa8ddf07e40fa81f71542292457588ad013a373a344c6250bee0eb4295878903210e760fb81f9118607d41df83ad1b5a36e48608435019236a40eec2831d81076e0218133190607e40f981f7010e2ee411c81db03ba230c01a8b6301fe116421190ef05ef00f489086c283bb29e41958bb9047200f47518e2b02fa3a045e88dbb11763a220edce65008607dc01a81db1232203a0edc08703f207cc01a80ff02662ee4295881507c20f32021c6050bee0eec0fc81f303ea0ed42ff83bf075a07dc2c58d2d06562a742988ab3157a2a8c5258043019600d40438e0f01fe03f459883e1046e1e2c59e8c8d15da2d8425683cd013a0dfc2e5839d09d237946f88c630b42334a021cab303ee07e42fb8605153a14c446185ff0b160bdc1dd81f51942010c56b807119aa109c04b910f15de33d468d8b10808707e40fb8a4b03e62af446186df0bee0eec30483bf03ba076c06a80d3169a2c041f08495167a19a4340868916ba2d8488d88d5112a33045c8863715b22d7c11586ef0085132e01e886b09952b5e01e88b51c112ace0fb81f90bee181454e8531118617fc2c58d2d065607cc0fa83b5075a0cf404680971c4605f45598dbf16f2058c86e4ab382fa04e409d8b0c953b17dc2ff858b077607cc1d681f716ae2fe40b18a7b85e633ea17bc6050bee) (q (ReplayFast.packedGroup 6 0xf3c28b8be081cb033c0728b4708b200f404a91291515039675c8517008503660468095007a07cc0fa8a69190604cc70981b30aca0cac064802f0f5a039440e80d9026e0afc61b8bd8826f04cc7098565019200bc04a803d0f622154231842281cb29a473480950266384c2b280c9011a29a41e8830b00620bdc87781f303ea18ac2ff83b5186e1d9c21181f303ea02340d981f908b2040c11e82370cc903660998e130aca03240f981f5011a06cc195862b1906025401e8e1b1a7e207445e82bf0e66346c3a78bb0819b03340b480e51b9e04dc06c8e0a826f380c0678095007a18142fb8e090a62145c3d88855026e08e42b28ad6826f37fc0fa80d11c0e082c0d590c10142027c5cb40e582d2033401e81371bc603940b68de70a2e076c44d8de482db378c6f08d9d019e025401e85f703f207cc0fa860903ee29a464184911bca374c231816d0f5a1ec42b2880910aa06dc542832b215a08cc0698a4714a20a2c0c0834f094a21c2072c169026e378c6f08d9d019a033c04a803d0bee07e40f981e903ea18240fb82fb14d2320c06884911bca374c2318bef17a605b45318b750d860a6c1a785910f9607240728ab715c209dc0bf83a485f705a409b8de3019a18142fb81f30c12379c298851703b612446f2846317e5076e0b48de30a2e03340678095007a294c11c413782d2033406786050bee07e40f981f5026e023c5348d67047214c42b280c903b6091c3f5845905f60eec1db8bf116ee027c53243b78a2e05ac1db43bb83f207cc0fa81f715190bee1e583fd03f207dc14583bb05f629221ddc51702de0ede7488ca51db50bee0fa81f71542027c5a2428b812a00f40b2823b8f6221041ec41db8192025401e8a590356035454481da826f17dc30483bf075a03442488283026d06ae52c823b02ca07e40fa87d882d303340678095007a07e40f981f503ee0f4446180c90aca06dc19581ab02d2377417d90ad0aca08e40688a59012a00f46dc810b05150bee1e880c90aca08e40688a59007a033c04a80d3051708ec0b28163193505a66ee81f703f2230c7368db719060f440648565047203440d581f303ea06dc19580cd019e025401e810b047605f47138169215908ee0fc81f7148a2a4451b416983560f44064856504720344138813703e607d40db83b5075a0cf40b48c6c83570f440648565047207dc0fc88c3019a373c6d6820b0356382211ccd67220d082e0678095007a1eb440e88091b3e37fc0f981f50aca06dc19581e91c0e03442b38a59215a08cc148837b214a093c1cf882b057e0c0416041ab83f207dc5348c8301a237cc0be8ae6819f07e40fb802f0515033604a803d03f207cc0fa81f7010e033c0db81b50656002c09980fd04e2033474890ad005e009c75388c31b7d033604381f303ea033c0da8095007a06ac0ea87ad103a021c0fc81f303ea033c0da800b01fa03fc00981b70656441c06680d107760efc1d682f3050a08ac3db8c691d6506ae04381f903e6002c07f8459012a00f457940cf819a025401e8565019200bc067832b03564424064802f012a00f475c8bd11d2106ae06685650192033c0d78da1035600c4195802f012a00f41058de517a23782105c0c9019e0cac06881f903ee2b9c064802f012a00f45b18bd11cc1076e52280a1222d06ae59485f7019a18242b280c907a2021c0fc81f301fe123c07e8681019e0344707873d0ccd033e1e880870c0a17dc0fc81f303ea18242ff81b31506004c0058133025e03fc07e83cf091e1434343868315c9033604381f903e607d41df83ad156a03340d9800b050a03f2066cd67109d02560f981f5076a0eb40388239036e06d404a9119019a337c26e8833067903360f981f500e208e40da8095223203340058a5b0616109a04ac071047202545c781aa812b025466a844519bd025606681f303ea01c411c81b5025e004c0db832b0bee07e430480950182109c66e8ce70c9e144c328849704820bec34382bf0582186473982c3059a0b2435482131cb902562fb81f303ea01c411c81b5026618140668531036e0cac0fc81f7047608dc0ed84450c9e337428b82fb05820254663820b019e373a17dc517000a01c440f872e83b7115421341ab819a07cc0fa8071047206d4005830b05f503360f981f500e208e40da800b036e07e406680ff01fa2cc423f81ab05f61ca45308237047a07dc0fc88c3025e04cc30285f707760ed430485ff077e1a9c11486611c6e1d9c16e81db07da38ec299422b83ee07e4461812f07760ed41df8229041e0b740ed816987c20f2a066c3b707a203240b481f703f2230c0f981f500e208e40da812f07760ed41df84cb01a2109c12e82dd045629045648aa71476033468d44cb847201c45c743b7847207d403881f901822e3c21341ab85f60cec0388ec900f601dc0d542fb83f207d456584dc835707e40f981f5067637c470d911f191905a60fb81f9118607cc0fa856500e206d40978d2d02d206ac0be82fb16c615ac03e8e430676389a17dc1f903ea064c5b88ce6835707dc0fc88c303ea06ac6de819316e236a40398dac83571594696856b00fa373419d8db882d304cc6ef817d1b7d03260648169047206ac0f983bb075a0bec0b282f317c50bee11c81ab07760eb40fb82f3164506ae0f981f702de05ac55e417188860f3a0b4c0c902d2) (ReplayFast.packedGroup 6 0x181238acafd17e91c46009801103fa0d5475b46ef802600440d946c9874a2b845c6469393d627a435d89e08d1301946544687813a027c4c346058c0a0f3a341c61503f607f432f82b104dd193e0098011037518d6078867d092918262dd849d10ed18162fd85ef03f609dc1f082e28bff2c3c16e45f783f608944b089071322262c30b801313021b640ae86c1028211747ec82171fed165618886390e2915c615181148acf0ecc1dc82e089bb04c427e803c89ab173c0b644cb836a0d6419e44a580fa01d47bd4333866635ca211c4671dda108a24cc515102e2074855886d181d117622e8f23059a3c3a22ec2cb05923c5a22bcf4d05963c82219c5d5079610c6258803a884f1ab427d803c883b01ec2318b06807b00f427140e7879e0f3421a80e6883712cc25f8be487db27bc30c403d807a3aaa1f0c03d1a8d0f1601e90f6877f00f476343bb807a3b921dbc03d08610ed601e8f5a875b00f476a439d807a3462185c03d11990bee01e8d0e85ef00f422b42e7807a2e12172c03d0f650a2e01e8d94851300f467c4277807a33f2127c03d17f5092601e8cac847b00f465a4239807a21ca115c03d1985082e01e84d4841300f461a41f9807a1e8a0fbc03d182507d601e8c3a83e700f457441e9807a2f020edc03d179d00ee01e803a83ab00f42b841b9807a1e6a0cbc03d032d06ae01e8798830300f40dc417f807a1d5a0b6c03d078905a601e82e4826f101c21e83ca81cb00f401a808b07ea3b5421940d988860024006800b0fd61f7c1e540d18cca033e1588b50819b11fc3f540c98ad61262051c0bd19fd02561328ef0809b022c4054043810e078c63e4041a10e186c83e403d83ea07e45d38095007a07d40fb8043001e021c067804102b613a43d8886f01463274051804d007a010c04380cf012a010464187b110aa023406684351c123a442318a848147010c04380cf012a00f402087ad103a07dc0fa8c45058607cc0648565036e0cac15f409781460fda026c03d0086021c0678095011e010464187b110de003c0fb81f502b603341e384e9001217dc3048eb9193a1334751850f0d920fd2020c043010e033c046808f01a2377404a803d03f207dc02080971d1a381c06c8ea3118636f45b1810b147a1e9412687c31c9e013410a8cda81b3010c04780870082025c703808d1d1a182406780111bba025401e85f703ea0efc1d683d10d8612443e580d917ba349c1448ebf155609ec6c68adf0411036601e8043010e033c04a87b11082023c2fb860907a212440208097011a0344004860503f207dc76285370a3e1e9c37783fd00d22d8a04bc097008602340438dff007a033c04a87b110aa03340478011001e002421a86050bee108420f856508b2119c2318e971d1218fc632862510b60f1c30c8bdd1b4e14ca04bc03d0086021c06780950f6221543d68809019a023c04680d11bba10d40fc81f303ea07dc8608a850aca06dc1958233046a093c1268249012e37d41098cdb0586085406c8dad11862bec70140d98086021c0678095007a1e943e187ab0fba37740be8635013a013204bc5bb03f207cc0f481f503ee1174231827701ba035c7698a4d02fe05f40c08595106a368c4618d9a80830334021808f010e033c0468011086a025401e81f303ea389c7178df311821eb442a880921822a142b2845908c601040db8e2b0c7e0cac31282350c3209c406e82e70d29010e04a803d01ca00bc06c81370a2e05b4021832b02d1010e1e885f7098e025c30285310a2e00f401780950f5a20740f981f503ee06ac19d80431aa2326c15f8693028638bc2b58e428357025401e81f31a5a2fb42b28d8a82db039409b8ddd02da0cac73085f707a2181426385310a2e00bc04a803d0f5a20240fc81f303ea07dc64d8693198e0274119416d81ca04dc28b803d005e02540b4ca531a5904de06680d9007a039401780950f62215421a813702d20cac6968a830aca161c75c90c11d2105a6066843501ca036409b803d005e02543d888550f5a20740f981f502d218ac3208eb91d2231e46348a85215a3b3c76b8459195d05a606c8748826f00f401780950f62215404b8645026e0cac0b48e690266384c2b28095084105a601e802f012a1ec442a87ad103a3ae47198c7918d23b3c76b82bf0c46394a09bc09503e607d469681b31506159409987111d723824231841c81cb075406480d91cca00f404a81f303ea15940da87ad103a04bc0db832b01ca04dc19d80d1057e0b0c1098e470592388a09bc1f303ea15940da81f303ea15940db832b18d20afc09b8ec50ad63bca09bc1331c1e04bc3138e3b03562f62072c1f303ea06d409981b70656377c6348ed70c4e34ec7078ce11ca60afa06cc443019b033404681f903e607d40728a6101b203242b281b7177205a400580ff01fa08dc11540d981ca075406c83d102d2159409b8e6c82d302345dc8a5b00160c2a09bc517012a0e72072c0d9012a00f406780e51c1204dc0f981f50aca06dc52d833b1c0e15ac70d40e5819e03640f981f501ca05a40648565036e0cec0b681ab8ad63a120b6c1f303ea03242b281b70676023406c8e7d1db505a601e80950f622104231841a81cb033c04a803d01ca0cec6b38d2d1d72159409bd1090191039607280c90aca296c73440e5819e025401e87b110de03942b28a5b1d72))) (q (ReplayFast.packedGroup 6 0x294a418c4bd07951a7e02580450a8e171c2dd869f098228dc4fe89f505762c5c4ed469f91d223fc47b82bb162e23aa2a3c9f1098223c2086c013001a0044486890b122a171c2dd892312362c5c2a340c583f607f419383b1077220c406288db122a128c08689130d3e444c483475d8092244234fc327018a20c448a88db094604344898325120a0c8448587e70c2e07ec100869f0db60f1c48880491e311a7e1928327018a2414190890b040220c448a88db09460434489801307621b340ae891708aa0d2c0fd81d71202050c04e8f60821b0c9c19289050642242c18d890d0d6e0ec41d4810d0026003400881fd0ebe0cf42a3c2bb21ad043646d829f03e207ec0fe82ff07620ee44908793069a1674086890704de024c3ae88c71196068c41b811306ea032c5c58908821b10d430a82470cc9031641887e70e3e1adc0fd81fd064a0c8419382ff07620ee452888f312ca25bc47084a3018a09bc4b0834905361a7c4b680a1021a1b3447e410d92ca0d2c009815d12e2075c2a381410b2e249c6ea810c8d3f0d2c0068611097205b420a83c707f625c410585d90bae151c4ba894112fa163c34f40c5864a23cc4b7883111c2128c18d896714a21f9c38f834b001a1844062896d097205b420a83fb14bb1764514c16312810316049832511c20c844b2831b12ce07bc35b801103fa0bfc1d883a9086a031447e86cd0ebe19644b8833d12ee151c2cb89690f2e0a8c53148fd945225ea479ca5d14a220c43f3871f0d6e0044190831b05fe0ec41dc83a9008a23a447388f114be024c53088ef018a127447986cd11fa28a61a6859d145123ce47381ef0c2e07f436d88f30ebe19642a38597067a23e447587970542298e1b68c1e94c323a41a5800d0c2212e40b6841507f617640b188de94bf239c30b81fb03fa09bc15d88eb067a297c47783c71c81297e21a8e8294bb004c1908327216a29724f2c9d113760aec4f24a5d8fce1c6c190831b14a626b452cc2ef1e6d294e0fd8f1905923c42528c8310fce0c94528896b148a293a528ca4f0096011c4704a4f83f63c64526c61d1e61292e2c0874a949325bc4b583d312e52916022804b11d9290e2eb8744948307f475e832f1e7128f60fd81fd1c0a3c6a51dc963040225fa51bc9670096271a418c7e7106212f41dc84550259286e2e681b4906320c41e54a098bb214ba4f7c61d1e7d24fe4b3816b12e524ee49d89cf02c6255249dc16502d6252249bc141027224da418c7e70e3e0d2c30b8013001a004430a81fd0c220ec41d484c102da10541fd83cf0b9a17642eb86cd127d1f9e38d871f0d6e0d2c006832506420c6c193806700da13040b685b70fce1b3449d8a6b078e13ec285853513de20c45048a2302d62482504c3b107720d34504816b122624542ce849d143628a63ae843b10b2231a50dc34b03f607f4049826f03ae241c052890094130d2c0fd81fd07620ee45068a010b3a12743ae88c710b210ec049826f03ae26340528938906324344e489d7139e272c0f7859d093a1e4c1a685431cd620c24f7c6170026004430a81fd07620ea42e785dd0bb624fa4f5c0f3171524fe3a28aa892770034036890b135a102c27d8535111305ac4dc47e78e3e0c9c192871b06420c6c1e7801302ba0d2c006806d00ce13040b687f500721adc0fd81fd05fe0ec41dc888904de16cc205893b0a6a24fc4f587e7125e05ac49c49eb83f6242c4838919028608047ed85191fa922261a5800d00da019c260816d0d6e0bfc04980bd01761fd4006806d0072102c49d8535111224fe4e6891702d6285a444c889125e24e40b589009113166c3f3890b120e050c1008888927725c448287e7124d1d5e0fd87568b9717142e58a248e271b041868712926b07ec0a882dc919b17440de48c1802600440de48bd837a132e009801103fa0e0c26548b798e61a2a427c6170026213a456c3e1079913d630b801309ea138a43bc1fd1d7921ce0fe81fb203218748464871939e0f4c4e3486b854e0a0a42dc7370cbd213e2ab855109c5210e30b86150c2234bc3a248338696003430883f918ca175440bc47502d91ffe22a83ce8feb185c00984e30b9a13923efc61700260034308852707f6173c27347d98a4e05b23e8c1fb007201143ec44a989521674089875b16061f423ecc22512c9050e0a1814112011e8e5188a1b0d822702397c61703f60b8c18f8ed08d0707ec112463592ee25e431b896a8c0b0ab465445ad8026003400881fd03c606d408381b30b020e0c2c6c35b06790d2e30a872f0b5a16ac3d1834b0cc910e6283872e86971854008872f199a16bc2d685ab0b4618142fd85ef0b1a185c00983570e9e197c34187290e8a024c06181b50fb218d41a58935127e24cc20c85bb069a35b21a5c7d90e5e16b42d586050b1a0d2c0e487f515c2216446481c31412284c20c849d08711f6639785af0b5a168c302858d145224ec1a687fe8f47004439785af0b461e8a3d9c5ad079d1cce57e8b8c8c9f19f459546058e5e181430a85ab0b5a16bc2d1892d0c9e19941ab87328f47004c0dd479983f607f415687988f3707ec0fe879986ae09ba3abc32304451cce399874f802600440fe8eb688d7127420c846a8e9307f415282848e6718144d989c106a61634394833506a2070c4c088c90d062b8404981c88e5f11441e7460588a2) (q (ReplayFast.packedGroup 6 0x3a848244a3b86aa27c61c18168917335140ad47858fd62e3c0d58d628eef13c40b6475d8ca220941cd858906762c7238ed0ed075a2eaa1e1c649088a076a1ddc4f116290c6e27d83ba846b2e1c634410d8ad60cbc5d684cf10d2201445c8e250469031618d86110c2e031408683c30be2176c2ea870b0e411c6e52c893b12191a7e2ae84b302d90f0e086834b18e22cd40b64325948a1d7446d42ed85de3fb2086c34b05da1a7c52e810d064a05b438e8a58864b1a7c0868a5d05da031400681fb0c220c8419385f113e20fdc1e18f2b12163aa40b185d9128d043652e82ed021a03141a5800d03f607f4308832506420c6c19383b10772019c036855d1dbe05b436f871b0d4e19a43c28191171603bc08c826f14761ddc48a816312a11dde17f877703de058c52947779246241c481879106f21ddc1a4829903d62a7a529c95f12861e441bc8a529477242c0b189468e370ec41dc83a90e3604a451d890b02c605ac4a385d9137128ee0fe8a5f050a07ec5308a6914763af413d8a7785963ed251dc34b0c2a269451d899d0cd602f44d5865f0ef61d9a534c1fb14cf4014532c61b2011298e165907e94bb1a7c176810d018a0d2c00681fb03fa0c94190831b064e0ee41d4890d135a272c0f783c300ce01b42ae8edf02da29744e98a5f050a26543378a61a0fe0b2c803471b83fa0ee41d48a5f050a185c00680110c221c6c08385df0e15297e30a86110f0a1a2a52ec6df139607ec0fe861105fe0ec41dc86a70cd21e140c889d9171603bc3c88119129209bc1bf898314a71ddc1a48299153d19b64ce8a0f0cda2852528c013001a004486d49fd81ba43e234fc2ed021a03141a5800d0c220c9c01c8c7102da1a7c4fe88db009227c448849fd85da0d2c638816d0d3e00e408680c5001a184452289f18e421054444c52d07f51a7e1dc82ed007204ac34f81e30d2e17c4062800d002218540fe861107720ea408382850d161e14390469f8be20ee417680390256032c08680c5002600340088611064a0c6c19387210d3e1b7c4f88a51009628dc4fb86a71112064433489fd01de0de43bb8a29218d294606583b9121a247435388890cd2248c0f183790eee240c514c8d70ffa3342444c00d002207f41dc83a90bbe041c3e8c67f05091c6e00680110c2a07f430883b90752175c2ec868b050a041a34fc55d0e4212ac20a42ed821a0c8419382ed0e36242c3e8804b11ce13044d842ed911220c41938321064a276c34f8889136226d418d89ad0c02126c08680c503fa0ee41d488e714520a7c5c58285019619a408a87210f9e167c36f9185113a2e4417689bd0eee19fc4e14889864e0c8419289db0d3e242c18d89ad0c02031430a81fd0c220ee41d484c1097e28a4142868b0e421bcc4444a2991ce26d400680111326040406b8f08877b07f41dc83a917160a1406586690779276e0068067098201b238dca2913b61304193831b064a043438d8601018a004c006801103fa0ec41d4872108360aec19e88eb008a435a4edca29064e0c6c192810d0e36180406283b107521c8415d81fd14a2012c52289db09862f9419e4a518026003400881fd1222435c024833d11b6130c5f24a29864e043406281fb03fa0ee41d48285137628a44f88a51121224443378049123a130c46d4a51809629144cc84c30cde27da4f8c915009627c2514c1fd1d7a07ec4dd800d002213040808a29121201144724a2984f627d67ce89c18c3e3ed24ddd077042e401a43dc0d721f11c6e4868a37008a1304474469f818a07ec1e1cf3505963c62086c0c5021a1c84192831b064e154c38f410d8d3e0c841928965064e2414062800d03f607f418d82ff07620ee438e83c3021a12dc25984b50962126c03388e112d625dc2f3845d0a960a8c137813501262cfa1e1c71d064a0d2c009800d002207f419383b1075221ec1e1806d098205b438d871d069621ec193800d064a0f0c03684c102da241418d89670c2e184452e870a878721ec38e869f06420c944b280c50696004c0fd831b064e0ee422e871f02b2246c0b6812d0a5a02ec1e1491b897a244e26083ca90f70c9438e832112ca03141a5831b064e0ee41d4871f0de621ec3f385d902da23ce25d84bf07951f9e4828a2912cd1c7e49f89048d3f0c9419389050642259418d80c507720ea438f869f0fce23cc26084bf10f61bcc49f48fd83fa0cf43a087290c1225d243dc97711c225bc00680110c2a07ec0fe897d10f619ac14289630202035c6848fa291e724144b58047106223823f3cc71018a1c8238fcc71018a1c84193831b064a31c41a5816d120a259c1d883a914ba0d2c0b68617002600440fe86110e161c6e3bd85d10bbe2aa2086c10d12091a7e25b84b311c217a6023896a8bcf185433140c5818a1c7c18d8327166a0d2c0b685dd0baa04342f1c90d120605bc48c410d869605b42ea85dd1275031638d871f0696185c0068611064a0c841d480c50b6e05b4086896f0b8e17042dd897d12e625d43c487370db6134c60c852e821b1c7c1a580c50b6e05b42f485e70bc61c6c35b8617001a1844190831b05fe0ea408689ad136a171c2e085bb138626e44dd8789162e1cdc39489af0db627041b6834709a61d6429788cb07ee20dc260829f11cd0436062831b064a1c6c38f834b0b6e05b419383210fce043434f8013216a) (ReplayFast.packedGroup 6 0xa4c1844a958c222e540628617152930064cb830912c52fee0628726959f18445ca80c50c2e1c2c30a90d10e8d19b63368acf0ce219bc5174bf983f634f25f9c47902d92fc614c877297271cdc39c81bc86431e5c3ca8a2c835f363c0d78b930d561d7c36a832106ba1bc25f7c39107061d1a5f6c4ad095e128c6994be58bae37125f1c66f1f652f862588b1903022da252bc1eb03e2295a5eec38105e907b62e081ec97271d7c5c98edd07992f663bd8b6897271aac3af86d50e32190432f845108962f640b64b799e222e4c7e64a4781a63f1a51fc1d90a1e24ec0b7890c94730ac435347558e163b0a378c6410ebe1aac15881b902d21d1c3c0877d0d4e1804392467783721d1a128c251148e28e406e8a3e835f3a0c320875f0cc212ec35586d51b1e0c840d78619069619dc5b48ceb070e0d540b486a30de205b438c8dc88de317c43aa46778d5619040d786190696392c741875f0cc212ec36a8d8f064219dc3a3835517c616040d2816d0ac2056a33bc6ab0c823a0c3af866109761b542e88b7902d906be320875f0d561b540d7874b0e8e1bc433b41af8d561d7c36a86410cc23a0c25d81af0ac23b0c3788bdd16d106be5f283391b1e0d54355875f0daa1904330832102d21a8c0d78be116d12f967418d8f0d561d7c36a86410cc20d5419082dd17ca1a8c0dc41ed893e07b25f2c4bb1de21a9a5f1ccab05b92f8637887250be237225eec5a517b716040b64bd98ef6225e2c08b68835f06bc0d2815a8cef19043af8661162e19dc44b43f38c4e14ac1f94bd396c22f462bd816c979f104c1e6855b00d122e645c84e29797110c6ed8d629783110c3f5880b05f52eee37a8c4690a7052c13d885310052ee635884e685f70f3c1e584b307c107a66c2809101b204dc5c7880b0fd605c40f485a305f5055618f8154913f18ec44f4bb18d0a09dc1e74bab806a31925c1c6451c6e1c5c5c14ba7864645320a3c01902fa051a5d1c029002e1eb25cfc1cd191911be2c2808f033e10b4309847b08de13942738af30a9e16bc0b64b9d88f611bc1f08afd03e60f3a067c75f07963a0c067865e9737003c2134b978036300254bc1fd011a0cec1cd8015037a03dc1c78a969727085c7f348c58be217e44624b8787a603547e04b85866a1d1a5bec5d303651d563bd877f0e4a0ee435346cf86c21b3a329c65318e20314550875496f315741e649bb827204ec4db47b3856a088a363cba90799194e36386528ee71e4462c46c78d8e1c843aac657079d1c863668cc48d8f188c35386570e421b1c36683ce8e43188c32b86a707721d7c3aa46a993763cca329c6530d521abc68f46a98ca6347c35486570e420ec43aac7270ab215741e447218cae1ecc3b346c787660ee43aa46538ca6195c30c86c71dbe1c842ac83c88c5b1e441b9862d06111b3e19086cf05bd1c561bf877283931c540e44b778be6180429845298a522f945bac4bb02d92dce225816c96e31934215443d887a05b25b4c6ab0c8239ea239c4fb1dc50136026808b04ee11cc3f547a7805e1e9a5b1c7070e060e1c70a4b6189ce139429384f702d91106220843d08f607cc3138d7d02d92226313888896bf101c0b64b5d87520ec419e4b578966130407f4b5587f244041fb4b4f8b0a2e3a529c57b14a5205e076842e878702141e14487890e205a079c4b701e52d3628a84cc82eb1e948c18174968b15945aa4b3f94760e3c0d9470f839a056213ec70f0a3e0bbc13e4b3d89b204ac598c4bd0cc52ca641f90bb166d1c761fd8c190e392be603d8af89647189c29584e709c60fec67b85cf0b4632dc0b640a9822602a454f4b1d82d208f45a78212873b0d541ce4b198b9e12c40b647e18baa00ea0bbc7e1219605da58ac5591cfd29561d383b30505052e03c8e2c80a7084c10782c3042a052c60680528fef1fdc52a8c688fbf06f40da83590b650ede0478585076e1f7c1678b15078e0fa42704b15887a11041e684f102da149c23d83f28fbf10f430b87df09ce07cc01d40f381e63412588cbff194e173c2248d63166a0f3c2ab8ccf02d92c361538283075208a20f4c62508fa07a2580c31505ea0e9c16f4243811a0906322825f1c6e090c120821316ca0a9c51d4aff864608a255ac44315692bf61e583cd09620f8257dcd4902b92bce0da8a7d03752bbe1d983b905bd2bb619d8b7a95d7023c2c48b9295d3046c0614ae7889a09d2570c4fd05f903b60e680ec95bf0fec67b818095b31fdc28f883d038235fa56bc2a9192d2a762e18a9c94f7170c53d4acb9d0e09ba564c7790c8e1a32563c4c100ae04aa562c4ad15212af6030913688db127c2364ab781e22db210dc63904361652530c5d714c107262d0835303912ace233807b1a552abe1c887889557197c6798662954f15440b64aa386b605a2542c5d10b1515c666087bb0ae11fbe542807d219107b60f685a10fde070a38bc2b516a10c36186871695431b343934a9f86e2077a54ec6e10ee52a46069829502291c4e2a28712864f0c9c2b09134951f016c89b4a8d8b562a2625c816c814712f40514a838ac20c9c3914a7b8dce1dca253c4a70d3511b62e0846c94f307bc2a6888294d31bcc6084a61870e43a22e3c79706e619ac39685c718b115c6257857094bb054c62e4425896205b421284f10cc219042c54a538d6214a42734a459f5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c83d44ef801a09e42f981dd00222d5c51f839109dd29ee4b3816f128113be53d847909dd29ee30b81fd0c221e3414288a30e0d28fe006801101fa12dc083487398da21ca4a9c615096212d432f48738dbe1844006827919ee0efc13944d585520a0a13cc87304f206a426a48d38db2061c39744d5801a184413c83f9002609cc0ee834b0c2e05b43bd85d109ce0efe1df85190a3e41521dfc8d320e509e6439800d04f209cc0ee834b00221854308855f09aa2b7c0b681810ef617443c1877f077e232c08389251292272c4fe8994924b0bbc70888d38a2e4172465c00d002207f41428287055203fa45fc00d03f63952439c27304f20b1a26ac0131866213c0ea42c7947e135213cc27303ba0d2c0fe838d10e60ee417f80c5062e0c5418c82f90dbe1dec3bc816d050a14ec00686a7117e062c209806c831707ec46586a91a1a0c840fe88d105263af413c88d302ca256c4a389590c720b1c0c548d38642242c48f891d0b2a22cc163883691a325140b28908919707ec468816512b6232c4ac48d183f6247c48e88cb8c72401245fc94102ca2412439cdd103b91f46175816c8eb307ec7d882171f391c3613d9076823f0034008811e869b07f43ac8284853307f4065827b050e2682139c95503ba185c00980110c2209cc4f1834d05321df417989cf0e0e058c48c85610e19047e08f80fc8eb3048c006801103fa0a1c1538b5700d50a66139829914420be44e7895502c624642b0895505f2273c0b1891913c6004c008870d857626e487581b285330d3413981dd0026004414c873703790a6617c89cf13c60a643868013002206cc1b8c61703f60d7c16e8b2d05bd0d361a6891906e226e418a893a854307f414982a113421f4450f4371869a24640628a210f2a0ee41d4895504e6278c1b881dd03fa0d043ac82f9062e1b7c3bc8973050a2684149818b0c7218f450f8b5113e51d661a6893b12310d3613989e306320c7c4e78299857626e2139c1dd0e72288c13988d31276246414c80c5063e234214cc1dd0e72288c13988d31276246435b8bf913721af43dc8a2084e721dc4aa81dd070e1d0450e85bf0e72288c2c987290532288406282f3139e24ec1bb89190eb226e41a6830104e51d66009801106aa24d40da429990ee25540ee83870e8228742df87391446164c3948925139e24ec1bb830712320a64139833f069a0d4c4dc8935127109ce3c981eb03fa1d6445f88cb073e20dc0ef828f019609cc43942998f2607ac0fe831f064626e44b9834d0eb222fc465839f106e077c1498299019626843a8898c924b1ce45118793070e07ac0fe82f911460bcc18b86df0ef20e7414282ff063225cc4dc89a112320d341bd8293021e2f7a46cd0eb02a61b6a469c2f911461bd41ce88d194421af44dc487382d229544d04331866220aa29ec9e9045e269a1bcc37905920b2c7f843799b5e3f42162c4112165077629e82c506f2077417c873d0e2a3b0c51f473d8dc21b944ec471594661b9c4ea462d818a2ea229eca25058a077429e82f9139e1b8c6388a208b97159485b459b863a2fe229ec1dd058a289417c89cf0dc62884062872489df20c407f42ed89861a2a162c1dd058a07ec805861f035e4212162c3790b96077430b86150e520bb416287470c5a27644e7871511ae23648c287fd10e6271451f8155135a0d041bf879103d6334406584ef05fe0c8c5c5883704e63002277c013002231740a981b2858b0bb41bc85cb03d6077439482f913b2273c3c8837f0e2a235c46c87fd147e05544d68cd1019607ec0fe8ebd20160b141638339106e0a3c139828313290bb61bc81dd03f6058c0b78919201605544dc82c905960bb4285908486f3077417c837909ab24ec481437983ba257c1bc895312aa0be44a486e703f6156c0aa894709de402c82e82cb09aa2da484244ef92aa0be44a486e703f6145c805853d05920b2c17684ff210913561a5800d0c2233dc26a83fa86f3257c4aa81dd0c2e004c27484e306f213bc4ab84c905f214f64aa89490dce41ca1bcc95f12aa077430b86150e521d1c4ae853d018a2f744a483790dce29ec4688b030b361adc3628bf9128d166e5ee894912ba13a430b81fb210a1b6c1aa8bf505ba24940a8816b120514f64ae84e912aa185c36a895b0d761b8484244ef8026255429e895f03ba003400887290e7a430c1b98a9512b61b8454e88d111a6464c6448713128e13bc48182f9127513be1b084e903f61cbc18f813502a20b7c49286b70b3613ba54ac1dd0c5a24ec76189028c5b077417c45978d3e0f320eec611172a031430b870b038a0772102c59b0b2e24ca0eec611040a2e541a586150c2e1c2c06282f307021d342e7869f159e18b4578800d0c222e541a586150c2e1d342e7869f07f20774247462d8c222b2425a8652840b18445ca80c50c2e1c2c30a820521a21d32102c611001a07ec5ca8acf0d9e185c38586df0026004430a87290e7a2a541b583ab07121a540838205218625544af8951128e25142e18671153e25041498e770c592a7e062830983f6088a102c0c503f6088c2e581eb0c2a184434a81fb0d9e303c4f68a15138625f44d5829301ba0814184839f153d08160fd82051bed303e0f587910e2a46146078c0101ba19c47d94c019326258c60082a10532269432c897e981f277c4da896f133a) (ReplayFast.packedGroup 6 0x2a8221dc6110c2e02cc38380c50c0244d40a9841107990e8e30b8615074510de47780a58d0e02944714403816623cc3bc811f07260034008861512a6197c33084bd0e920a6a1a6c11705460a544d242a98726003400881fd07720a1414dc10116d902ce479811f072617cc72c82a90772184430a81fd0166032c141840281670aa406280b3145a0d341d883b90be6047c72c86690c2e07f4308829b13222b2c14fc09310ad0a6e15480c5016628b41a6811f072617cc72c84a10cd20a7c503829b097233044fc83e5172218d214fc0a110ad02ce63682a9069a02cc44e859f053e171406585450be6047c72c82f508f210d40f880c506420e4c250859507620ee43348601093615042f68093086e283c21d85c1060d17b621a861503f607f4555454587620ee40fd81fd143e10dc04980a104de26322a0c34b03f607f42a0854d0a8a287c48c8a17086e1434049809f0142054c13789288b8b0a7c21a811f072617cc72c82a90772184430a81fd050622a4347429f816622741a681f105520314190811f072617cc72c84a10b2a0ec41dc860109360d2c30b80130c2a07f4308829b053e261c5008acb0a82197c873873709ce280c2dc8883028a163c28689fe853f22742cf889310ba19a424d86150c2212c425c868f1716032c14f83e50bda25ca1f2c00d03f6171214fc3b1077207ec0fe829f02260454049804904de261214dc89d0b3e0d3408f85f31cb20aa4308800d19ee126c30b80130c2a07ec123829b07ca12c425c868f1716032c08a8039044a198439b84e7077e18de4f9804912e517b64b7846d12d50e8e0cd81990e9502ce1a6811f0be6396433480b317ee287a059c34d023e0e4c2f98e5909420aa41d883b90cd2180430b81fd0c2215041d180b30bda2b2c17b8bf7140917b64c78987198212e431b8984816719a414d8bf70936003430a81fb0c22281425884b90d1e283c4fb8b8b07a6032c05989770b8b0c8c2d0c06904490e8e1a682a9018a0c8408f85f31cb20ec41dc8669074610d45fb843b8c2a216c51343e58c2a39121d1c43503e2126c30a85b90b2217b442c8e450b22126c30b81fd0c222fdc4c78acb012610ea1a6c2a9018a0c8408f83930be6396425083b1077219a4300849b0c2e18540fe861111ea23e447d85410b42238c56582f70cbe23bc39b88f70b7216441a6889d094e0f9434c83a311ca18dc5c58c4b0a8e032c183434d818a23ec190849b14f2236c18c8323069a23822d0c8f90cd2126c30a8611048e0a74331869b096212e4449868f11e223b442e8b8b019611b2250c4c3094116563af82a9018a18440068cf70c2e1b5c18a831f063a276c6368543077e273c4b98919008a29622a1c8f511d205ac46d453f9392277415d89b28943185430884b7094203bc347451b925e048c4eb44ef9396277c15d89b489ab18f483d43a185460c0c1d044a18c2a07f430884b709aa1a3a201cb350d1d0e86024889e86f722545fb434d91d223e4372863920f50c1e235859118290bd623c800d00221854308810109861a3a154c611001a33dc13cc11f18da0e4c17a83bf139e0bbc139c1fb2016086e30e907a82472fd42d08732823f09e43008123018a047c39241dd854e0a1206ac0d5128a035c46f40d581ba035447241a3818a086a08fc1dd02461bd43bc877d018a1844006827919ee09cc0fd82c7064e00e41a6811f0552019402f87b3060e25144a688df12b214fc0d189510cde0f4c06b8fbe83471e5c14a81f10936004c00680110c2a07f439484b1051a253c67687370e822574861859d068e1d6c46388c9034622544418115094e146c24943078936004430a81eb0b8a05bc4ca89d3138e23a43cb853f01a62b143e781a310ba17b418389cb09620a344e48ced0b3a1cdc4eb43078cde11b2154c11f0072126c0068a7b03160aa40b7899513a60c1c03589c7096e14fc31d89cb0806208c25043078022185426084b3097223a44e5842f01a643e2154c0110c2a251415484c1096612e446f8951085e21ea154c95903fa3af44a6863b0e1a3ec20c5c00d098612fc035412390e61844006827919ee09cc0ee861703fa13bc091877d0ef21c1c14382f3062e0bfc18a831911a2276c15481650a8625040c584b5098612fc4a8832511be25341e980d71e150aa64ed8905123e1504479818a824713bc4398611001a09e467b860104e6077417c82c702460c8c89a806500be0c1c0b789c711d20aa425a8b8713950aa64e389d50552274a183c95b129a086c4ac82a98c6e41ea10dc1fb0f65048e17c8a7b153a00e4091894912b60c1c2a082a9128a0a4c10d907b12b218f425f894c85530c1c0fe8391050e0a0c33f828f04362562091c03903fa05bc4ea85410742048c4ca8391050e0a0c62586690cfe0aa44e589d311d218e406a857082470c4401c85f3001a09c4149837b067e048c3c683ab1946086c4e94123801a1854308878102d21a94091868f096601aa1bdc29306f60c443ca81eb09361e8441b81a311662a442ca88e90986274a1d0c1eb0be607ec1d483b907620c7c5c5878d135a0e844ca4a9d85f229ec30085f303f644d41d483b907620c7c5c5878d153a07ac0b7899513aa26b41d0c37b0742260c100900a8743126c30b861503fa1844565844f0d42197c4e9873907420d044e24a9d83f6252454aca592016)) (q (ReplayFast.packedGroup 6 0x3be059811f06960724077875f035e17942ab85df02d903be0e480c507720ea4059811f0696185c30a81fb03fa184438a831505c61c1c077855702ae05b42ee85df03c60f1c2f285a1050628d42b882750cb218e633690808ae30ee40fe83b103f609bc202813881df004c38a83150c22185c062870703f60b8c0e480ef18da0ee41d480b3023e0d2c0ad8687074607342ef878d16da05b433480cb0e3e0f3c2098657025a1e5c2a189190c72287c02285708e2b072407780c50166047c1a583290e2a05b441180130aae057406283b1077207ec1e784130bee115409685b30d82242c4b2892d13762de2360c1fb0e7a2de44bc897111c2249c360809d1ed1208e0e480b30696047c06280ef06521c540b6855707620ee430b81fd0c221ffc56545398cae0f2a150cd630921072606283b90166047c1a588230bbe05b42b181c905f21de435382a105520f8429c48299e42187c7a64637801a01b40fd890512ca25ac31a88e1008e115a29cc7b517890a861d883b90c2e18540fe86110cc2197c22a8aca83db185c54041c981660d2c08f88230bbe05b429d8b6d018a03bc308800d00da31b41dc861703f61ca438383290c6e0b8c35b875f074614e415081ed025a024c4148927039225ea414c0c505fe07ec5bc8a5902fa0bbc48f8901111e248229cc1fb01de0314194863705c61d7c08f882316da177c1d486110c2e1c1c3c68669019631b41d883b90c2a07f429c4637823e208c2ef80c501660d2c0b683e10ac514e655b867d0a861984565809310ae1e5c50f43bd8c3642120f6c9d5138e273c49789cb13ae1e540f642a18752184430b80c50e0e00341fc83b9002204042a18539077e2fb44b982a10c72287c31b83bc904703140778611001a01b41dc83a90166047c30b861503f607f42f287010d0e1d7c17c83290b420b8c414828303ce341c2ee8a3510461c7c33683251e6520a600981fb018a184430b870105f20ca4171815b03c60f82411c6590cae2e7c09cc0a51f0903be63680c50752047c1a58317063a04e42f286870b421d7c62287bf0a1a38a42f883cb03ce195c1f280f101de1bd23dfc6110c2e1c1c0a187bf123e242c48b86c10e7a3faa3dfc16b13aa26b44e686c102823fea0a1ca21142e26e436081431fd504e600983170c22185c0628707063a31b41d480b3023e0d2c2ef878d16da05b459981390aae06bc0ae846d0f42288450b89b90d8205047f547a182d627544d689cd0d8205047f8851f1ff511b630886170e0e246448f890b122e243436086e5212a145c84b4139823e177c1d486110c2e031418b87070f1a2db459980cb0cd20c7417f83b103f607f411283e508b603c407790cd0272246448f8911120e242c48a890d12121e5437283d308da0d241ba82911d6220a209cc1fd03f60ec4062811f0bbe0ea43088617062e1c1c3c683e516da089422d90cd01de02cc1a5816d0a762ccc63683bf03de00e418e8317018a0bfc51089cf137226344d0879506920dd414883a505761efc4f18183033204e449c479796da2ccc30886170e0e0efa31cca210c72287a3b7c0c505fe25e44b2892712f618d4442475b8c2e18542e985df0e991cf60a18937122d1cce0fd845d02fa2de238ac6170c22177c386c70105f11be61df89b88deb184430a868f001a0fe430b87070b4219b42ca454784ee1b62059c8f3016510de0fd8e928167047c05985e5086e18042a380c515420f3a21bc11f016618042a380c50972179455083cc814b10dc05289868dc3185472f46878c2e18540cd81990e99151e05986110c2a151c59a868a8a8f02cc08f86110c2e1c042a385c30b4207f48408b350cda0e3c14283b90d0e104489b4699942218e45074687823e02cc30886170e02151c2e185a11236420459a866d03ba07f41c782850772003430085ed80d644d22e1c38b18fd16862d08715144116560fd903d21263fe41648ea88a8f246c30880b30be6047c006861503f6151c341806909661a2c0ee859503ce0ea42e0c3ab0445168639e8a250dc6273a0eec1fd071e07722a3c0b30e52276c2d084b30bda151c4be88e112ee25cc4b785c30dc219ac3b7837b86f623522a3c0b313b6168425985ed0c22185c3808547145e287c47c891d0dc2011479b45478166276c2d084b30bda1854308868b07fa185c38086390a8e1a6449185c10d0e245234cc0451e61151e47f88f50a8e1b84343c66b213517b630a86110d1628cc51688fb123e25e450880450cd63cca2d0c9db016616842f686098c1228b431d89f88c1318e431e89f68bdb02cc4ed85a10b8b0c9479845c19232248c370891e8b43184430b870112fa25e44708973120a18d44b586e1008e3d3a2cac00d002207ec08084b30b4110ee5b6811e880725e4470890512da25d42a685948553004c008843a8167246c20180b30ef2047c1c985c109620aa22e0c77907260f2c25982a985520bca052c437014a24a221dc7370e7206ea201c0130022100c39b8739087606ea21bc5c1013a10da2e0c8dd014224ca2ddc8e9057623aa29fc5bb022e14fc3e784190b2221d22cac1f10c1112864e989e7057626f221dc6110c2e02cc383840306ce0d2c250843b03ae11341e7454592ee259c4b489650f2e1be22a0c44f051220b221dc6110c2e02cc3838403002612840fd86cf08760572250c0c50c02) (q (ReplayFast.packedGroup 6 0x1b84331876515962bbc0ac863716f21034236d0b3078910ee1a5801302ba18e40eb4425852e0a8c472441b83f61b3c06280a50bca29a400981fb0da21b3c1d1815a855302942ec834b0aa205b425c82a9032e0eac0f38273097e179a206c73d0a7224b21a8c6f30f190aa605285d9069615440b684b9097e065c00680110c2a184415485370a66103417d8101071e09e4345835114c2197a201c40312dd0d4605285d90a660bf42c381fb044a050c30b8013002218543a581bb0e4218e40b483310652055c36982e28663054c0c642fb814a176430b861516da29f463342a9814a17641a5855102da065c30b800d0022185420d827902022db453e874d0b0e101c5bb427983fa0e3c1424143814a17641a5800d002207f4558838b11460be40a181970aa205b420d84c1050a04020a1c0a50bb20d2c5d990b302d904e6006861108ee0fda08fc1fb05c624644858911122a0f4c1bc40ef917e1a0a059c9cb132a19c44ec40a5823e02cc34380ef04f20e8c09c80a507260d8c32e834b05120bec0eb40b384f202cc1a580a502da03bc08f8617002607ec19882a90aba155c0ad8cf50db2050c1a888491d961efc5b685a086a3050c059834b014a05b415481390812125a0a1c0b3069602940b682a90aae185c2ae80ef04f207ec009833102b633d436c811f03c20bcc21d81430f7e2ccc3c685a0855309e409c80b3069602940b6811f001a18441fc83510ab210ec21281e105521e3424785e50cba359a154c11f0272003430883f9066202cc1a580a502da0d442ac842501f603c4077843b1d9609e4636861703f60db4154867d08da1b5c2828cf488db0034034860503f6454c62286370f2e246439989b886db185430886770d190d4619880b3069602940b68c710ac50cc6059834b014a05b42af836c84f302cc1a580a502da00343088cb1066202cc1a580a502da03bc30b81fb04f2157c2ae855706a2050c17182dd0ec21b520a1c0ef023e10940f082f318da185c36c814284f303bc08f8331084a078417980b3069602940b686170c2209e458a83cc84f30cc409c811f084a03c4059834b014a05b46268278884b04e405280b300260044248858915e509e608f827901de3b2c2d0836d01660d2c052816d0ac613a41a8833118da003400880c100d221dc21280750a3611b479b451b9202241c04e88da88db005c0be8ff51aa23fca212c6f91e0605f47b5427981de09e21a8c331027231b4059834b014a05b4077811f0c2e004c008861503f61ca40ac815b0ab2141421d82df17f23b2c1d3833f06c206ec0f387470a3a03ec33e846d084a146c4928350887703bc30b8611172a1df4179870686db02cc1a580a50e3d0cc6059834b014a05b4175811f0d0e10ec059834b014a05b436385570aba047c343839301de18e40b4828f0332066c09c86170c221ca407880fb05e61c1c3c6867d08da0c8437a87150626163c0b5898d13c626841a1836d045e0cc22c7c9cf130627144ca89d313a223a44e6834306de16e42c784af17f91c5652888768df32464492890c8deb07c437a46c7823e1a1c1c980ef0c7205a41d1813901660d2c052816d001a07ec21d80f105e601a436385630d9e1be2363c3930c2e07ec3088b150f1a19f436346f981660d2c052816d0026158c0ae81d708b6194c08f839301de05a40fd86c7844a1b1a37ac1ef11b51b1e07880fb057104e6059834b014a05b463881388c730d9c1d14273801a004415782a5020104e608f813903c203bc179863904e519de30b86150cb20ac433b42738c22185c38385a104e50d4649c8a23131a0d44500451b826a275c28d86bb07c22732236c9a713d2264411788768287184430b8707028611b231cc11f01de04e40f086110c2e0bcc383800d07f609e20a1c7a1028509fe00680110c2a184413f8c548bd314140d7459583fa09ec75e4139887604e215bc2b71dcd04e630880b3069602940b6813918e22e5229cc73d1376242a09cc139023e1a1c059834b014a05b407786170c2a07ec76581e714fa0e9c1d5838f0e8e0bac2ca85390da60b7a29cc0b3069602940b685570ab2047c3438c450a721bd22cac34b02da185c00981fb02b60b742ca855d0b871b643df45958026056c30a86110d2a00341fd859503131a9c3364139823e1a1c63680b3014a03bc30b86150dbe04e40d687471d960d2c0b681890dbe184400683fb002618540fd85a103ce1b3c2ac8bc907560e3c37c86950e7a1a9c3368fe883131b7c2b085c30b4104e6009801115e50296077811f0c2e185430885f10bba174c2ef875b0e8a0e141ad819921b2078c179870b014a168439186cd0d8d029630a81fd0c22029434582870c71029600882b70cb203047c28657014903be059811f0696185c00680110c2a07f430883a90772031407783190e0e31b40c4855f02da17742ef81e307f6179434385a1050641cc51a90810cda196432b813917ae2cf40528f8f1ebe3e3428b82988273004403080c102710626077831f063203141dc83a90166047c1a5861503fa18442f48715031206140b685dd0bbe078c14186f5146a1a9a38ac3b907520d2c38a871f835205b238ac6110c2a07ec0fe85dd0bbe078c1418a350d4e19b435445e9801a18441fc8c6d0c2e031407783190e0e0c8c4b3892512e515c619288e10bd224120e4c61f2139) (ReplayFast.packedGroup 6 0x34208806a81ab035487c42af8b76239a152c0a50696065c2ea8af102d90a2609c8659008e0d2c00680110c2a07f43088289052a1d440ee868c852b03fc2468bf2851304e432c80a50696185c30a861107521e04346868b0ebe19741c18389032e1754393874d0e0620cc53a852e84a31b743b8895b0dc62522089c1390cb20124049804703f607f452b88e112ee0a8c08982a50ebe1974128896d0cd2129c42b889501961d445c586ed0706454c2a2411392ee12bc151804712821ca44b180d302261f3c8c2839f05121cdc4ba85bf21490a2656886dd12f9094609c865912ee238402389410092024c052834b001a00440fe875f04a2258c3a482870752032c07f87270d3a065c31a425192ee23841a580d30d3a215c337896f032e106c31a41398092024c023834b001a00440fe8729080605b409c84bb1a9612d425f80c301fe0d8c350828704a20a241d483e508ae328c1548a5712f625b44bc896b12de0a543c9854911f90aa60fe8011001a03fc143832506da1d647844295928223844b1897b12da25a414a80d3068e12a2144c13900920d2c201816d001a12d425f861107ee029430b8615051219dc1c3877d0e96161c2884251818a1bc43934139880604e402441ed86960aa40cb83a2838711d429b41398c2a0bdc32f4049808e0d2c30b800d002218540fe86110092196c32e840304a204e40e1816d12a603fc3478bef0ea1070e09c804903fa07ec32e81c30cb602942a785530aaa06bc060851d15de434a060c00d014a15540348553018104e60fd81fd055e43340f690d306ba04e2128c0490cba070c052800d04a20d440518ce503d90d4612880490cba070c20180a508620d42128c1fd0092197430b86150f324584128874a86a307f40088047001a03fc14380490cba070c32d80a50c2e185417d80c50aa61c9c39281af0de61b441288744838702942a881c285f70aa4006806b002203f41b682fb12c625dc337896e84a302940fe81fb00921974201825108da434c1d5878d0dfe0d44023800d06c6433400882a501fa0ab432d81a50b12082c59d82a9001a01ac00880fd09de128406a866f12c60bee30482fa88db012432e84578c2e18542fe87448807029430b86150b9a290a128c13900920d2c5b941ed809219741a586170c2a0abc25e879b149605b2060c1ed0181070e052834b0c2e185425c820b148605b2060c1fb044a18dc2b880c0827307ec024865b014a004c300854f0aa615542a881af02be103409c8cff038504e600681fb03fa22fc03483b1219901260fe81fb00920ac43cd90d3008e1bba024c1fd03f6011c05286170026004430a86110e52197c3708aab06ca04e456582ad009217542e685d70cda06d41288d0b079d0dee06a895111e2034c4ce42518c221854347837b0dee003400880fd1f660354128895102c6272a1bdc00d00ce0c841928402809307f430b861103f6185432f836515960ee409c86e1014a0d2c009804902da0f142a985550aa2146c57d81d686db03542ca899c809318040fd81fd0dc2185c30886150cbe0d945658aef055a0ee4023800d1556004409c80fd014a0d2c39481dd06da01240cb866d06f60c9411587b9074610ee06a8fb2874707ec4da869914c640da1bdc66d128223844be897706f61b72192c1fb0d510126006801101fa07ec035872705522b4430482fb0b2a264c4cc88e50092115a17dc7591e190aa6006806b03f61aa4006801101fa250447089630c6a291a0eec047002600445c941439852029209cc1fb03fa0d948664047814a011c2a885d90c0200ea023c047014a17641a5891b02d9011e0a180a50bb20d2c30b800d0022184415480470aaa05b419282fb027214dc381877903ba2bc408041dd801a09e40ee83b90bd90bee19280a5008e15540a185d90c2e184417d8b6d0e0614ca192c1fb014a011c1548555064a179436787d7018a004c3438aa102bd0c962ec8393064a02763798536808f011c04e843b03f6055c17186d3074510ee15483cc864b17641a5816d0272079a060c6091051027602382a9028602942ec834b0d0e0e4c04e843b05fa03041928bb302d90c962a083e5065103061c985d90aa60d4437988331411027604e82a9014a1764236409d8746011e15480a50bb2185c00880470186030404e859d0b1e1b6c32d840d00260564192458f814a0d2c2c7459d8022011c060865d0185027600880470182030c154865d014a17641a5809d0a3a163e2a78539889e05b228ec617002607ec0ad86d505c50c96192841b818a2cba1f6c6c112c90c96006806903f6070e3418b790c6d027e052834b0c2a1d7c0d78e830cc2153c5ba4047808e02942a9809f0bca1d7c5fd409f814a154c0628d14813b02942a980c50bb207ec20d82e30d9e0b7436885e5074e0bf43798351106614ba023c00d055201a4394851d064a1a0c006806912d624144708927008e027404f8960813b027477e409f8cb2196c4bd896d0b3a0d4c0e1809f1a410c9628e800d055201a430b86150c220c9477e85390b1e18f449888ed013e02741f6865b1309163e47d893d013e0274503865b132115664ea863d138d14e600682a900d2171228ec00d055201a428e83250c123cc228ec00d00d207ec112896b120a238431a80471e61146e006806903f6184411280a50c2e004c30a81fd0cbe)))) (q (q (ReplayFast.packedGroup 6 0x1ff443088d70eea28542358a2a860325444ab859108d610642b7885e83d707ac1cc837f06ee28545198a2b13b2127418383190a9a248a14ec94f130e282c4b681eb06920dfc5f8420b814a03542a8834b009218540b684b90539044e36287a281ab030408986a301aa030405286150c2200ec092c5d50bae1a2a06ac113077203542f986010415044e1808113024a02942aa80c103f220cc06a87b904a214bc023858711810c0609283b103710bde4c1820113590a4634684b50d29049606a81250225092e06080490c2a1844350868b0962198a092c0c1014a15544198125018a094429b85350806092c3fa87b51a15094630b861119c5092e02380a50026004450d41258182029430a8611041605a42ea85d703da0e0c34a411381aa030405280130c2a07ec308812502262bec2a7820b0baa175c0f681f913e21a52089c1130799082e06080a50c2e18444198d130a6d07e6201835b03d90496062832882270304052834b0026153c28688330796134c0fc85290a6e175c42140d58182029430b86150c2203543c0838907021a3434a874d096a0eb41e640d5814a004c08981251a8603540ae4125801a2ed403640d5814a153c0898013214e056405280c101aa185c30a861109ba0f2c09286ff08ae195c22587e10d150496052852f0a2217542e6884282270294060834b00260f342a7850d0796134c0fc852905f10356419852505f10306052834b0c2e004c006861503f603540ee8cb304160ee418b83190226030420184570e8a08ac0b68159075a14ec2a8840d16f21a9c3b740c18226082c1dc83a901aa0c6418b80490c2a0304092910483ef26d43388992824b07f41428047014a004c0068011024a041c0948d0701760bda092c34b03ed0306105834b02260ee40fe83a9050a035418c8317014a32cc0ee8047001a019c09286570496065c2ea80c102d9092e006801101fa07ec1bd866d05523e8c7e482cb12c9049610583b90226012430a91048227082c1dc81fd07520a1406a8319062e077405286f70092011c30a81fb13b628fc09281130496198c25f84b50ae20dec1548f0714ee2592125c657097212c417d4125808e082c1dc81fd07520a1451f80a501aa1bdc18b831913b6180465981dd00920d2c009801103f6115c0ac8bd7024a18ac286840d0bee2de41f6420b814a035465988a301aa0124052834b0c2e004c006861503f618441258169070207b43a3874d04a20a442c38b7704160fdc25884b50cc5082e105829d897e198a148c16d078a155457d425184960d2c30a861701aa05a41c087470e9a07b41c480a50dee012402386ef03ae162412886631dce20b2128c00d002207ec10586570176113c07e8223092a0bea125c04700260044125835b06ce06ca125c6170c2a2e120eec0a50c2e18540fd8aef062a2c041ce82df0dfe0d843a340d58696029406a81970796029406a834b032e12c43f040d58092011c052834b0c2e0034008861503fa184406a8287119603fc1c1839103da1d34089816d0b0e0772089c4c3166103560088047001a041c06a89c101bb07ec7ce40d5808e0a241bd8011001a041c00981fb01ba0cac15d81b301aa0b8c577835f086e0b7c0e6831d1ae2049206ec04705120dec02480dd128a26744cb8377066a044c148825104960bfc1808bf901a909464bf834904a2166c06a4291809225fc147829d1dce2692089c047133a265c1bd8825014a0d2c00681fb0c2211a4233829108060a941fb811320350a46023837b0e720adc336425192fe0dec008800d020e18540fd834f069224ac06a82e315de10dc59e81cd1ae1092e02389450b9207ac052834b0e521dcc4d585d717ca1ce43a086f3054a26a44d189a713321e4c2c9849f0a9220d206ec04705120dec4128049014a0d2c00681fb03fa1844394859506ea0d3406e895112860a44128894106063af473b9065200e118c232824b20b21dcc1fb895f0bae0a92128c049008e250c1bd80a50e520acc0dc82ff018a0c8c18e895b120603543ca81ef0a9a0d24415882f230a3224128895f17ca1ce436f87f912b903762ca804705120dec02481fb01ba262415b8351037203141b6822500be058c48a436d92de1a6483b43518b2a0dec0fd82b315de25bc06a8201200d0d364a580dd13bd0a962a884c102d907b605286170c2a173475741dd8aa61c0c77440d5932626d406e89468093011c052834b0026004402480d5017207b42a884c103b90a264a489cb01ba26520f6c04901aa02f41e541dd943605b206ac0a51852035209cc6090c69044e30f909081ab04e432c80490126011c052834b0c2e003400881fb03fa184439480d5055a0894111831700720ea406283e5063a19740cb80ff0ea20dec08987030bae1ce439b816d0936128415789e5084a14fc27741138c2218543478fb3187a19b206ac1390cb20124052834b03f6044c14480d507521d7c393915303ba065c3da41dd808e0294006801103fa03fc14381dd0cda10ec0f640d58512044c0248047014a004c0068011054a0aa403580d5017e0bde10581b481ab0a243a481390cb2044c1528049008e0aa4006806b0022024c1a58615085e0bdc0b685b708160aa401c8351069a1f3c1cf80d5133a254406990a481ab003400880fd01a90d46006801101fa0354478434d869a128c2578a0e85ef) (q (ReplayFast.packedGroup 6 0x3cc431c843307f2011c1a5861502da125c3468bbb0b2e296431a40f38c22003421983f9008e0d2c30a81fd096e03cc09584d907560ecc451833d0ca605b424b868d0b2e1e22329c0130022173c2ee81bc8c9b011c30b86150c22125c879868c8c7315c4006806d02723cc20a0c6db0f71012e0258a51133e05044c94637801a01b425a84b7027215c4798453d94a21f1429e89908c6b271c4b3863b13a510b6023842d0cfa1a9c1d5864e8c6707ec5bc89690c5707f475e804714820cbc0be8fee8c33181486845f781f6004c2fb8acc8c0b011c0fe8b5c8bfb0a9c11145f7808e03ec26545ef80721a0a2f6c3230d1117964bb897d0cd625ba0fbc1f7138510b60068011096a10b20b2c013001a00440b290d68b2f0d2c30b8611162a165c38345e39276178a184c3ab07520c220b2c9e302ca430a2eac61700262c122e3c013001a00444c6898302de43122e2c1fd11461bb2117c8711395012e0258271045e29442ddc9e1028226ba2dcd0fd02d916c64ef8a150e5a284a2d4c34b079a0f3c2a88a888b3b09ec856423b80f6118c11d458f8e0235e4385447189ee189c35887010732163a068c0d10f7910ae1c3878a8807192421584710805166e25f8d6286cb190c2b48b8f0cc60d943a9442d89860402194c08f0b0a0ca421645938bde17c42864591873206ac34a458f8c4e1ac45dc870100162b7a204c4f108120f222c1c3cd0adf04cc2b784b9078e10245e884e083ab0754382456f8b4a16ac270454989f61ab426f454581e203e4034454184262d946d2447f81ea437a194c47f065114fe27e8c1c8a6f1ab441085b1186d14ce45387e31c7914be2fd86010a1a14a620383cc8a4b10440b6451b865e214a288c65f0cf21862277c61b1f05135627d81ae89a72db40a144af8d621372255c40b044d12a68788e3c894f007400f80171e1d11f68508c56888f110c23e443d888e10f223ec47d2215128e7e6801f1ec50136045844317962e3c1e78ccf009a143210cc3cd22060f2a0a7c54d171a053c3f982190df9127645386e8892b055c5b3448380f61eb2240c46304a511ee047858288f313f4073447590c611cc2878b4488df011c3db43318ab60cc2236c383154511ae4b1801480bf0c8c02f9134812f18042f9809716ed077e2e481de817b02f46294465810e041a22bc0a30205113e0408e948853119c13d8632849f2dbc0d981bd0b522a1207ac00b001e11148768cb9049e03d40d0873b196e101c23f847b178e05b2127c00b049e1834214871c887700a478c4437999a155c241816c83e7002c1f6800f07ee22240f98dd702d910c63268ae48847102429083f88837006478c4403890205b21f6c4091af90ede01580271e110ed66118d7a874722e40af439f808e189461343998aae0ed21bfc6b917ed0dde25f865286eb18fc0b6844b0d42197a1b6cadb08160d4c3f083f686a72cd460c435187562cfa13ec02f04f9043603e810c868f0d1c2e341f183e243d21a7c02f1dc10d362828ecc8693161c54b4329826611ba076c08101d90c1e03d842281cb11fc07240438be6010a181c0351671070e0e18212822713a4089412386a6048a14cc66905310c0609983b685db04bc38742a5918a082a14ec079182d0a560148c08819b022c066429180fa08c2141c625187d09463238bc28497122c5d5420b8b4a2c62101c557151907e62ef8e5883db189c25541678002059a0f5c7070bae1c0a0eec7b508aa09ac37d81050e2e459c0e140638982018c72d41c3841e0f3c1e583970cce199431f871683472e0c1e540d58016003c08380ff01aa20c463d41438e161c0c6a78b770bb204962a9816c81ab002c0078b5718f903061648fa2814b0c1418989d4813f07f41c18c72809317542eb8694808f011c05280490b9a175c5b440498092027c023404b9302241c0a0898a808f012c06080a503f6011c06a855304a2228c0fc40d5824a03540ee4125808e035402580c1014a185430885d5024a1a540d1888104a1011e06a804b018219a402380a50c2a07ec0fe86110e52082c0a181ed040616dc2ea85cd0806049434a82b507060a0c32b81eb044503560608047014a0d2c00680110c2a07f42eb87810ef2035405280c10ef2012c2eb81c30aaa1544077411382261e8c35d89be83870d2c30a861102da0c2435282a703861a3a105c0c5182103561dc80d5041600ea115c00d00d21a0a101c34b001a004430a861102da08ac14881fd040508ae23c82ed0529080e1c1886a83f30c5c11141ed83da07761a5824b02d9058e2728ee881ab18041a5800d002218540fe820b106614da025c04703f6035402582df17f20d7c377404b81aa07e40fd81dd15de03040248047014a0d2c00680110c2a07f41d480c5063e0944115820b0096058c4c189670ab2243451b82031e41058e14e816312090a760b1891f12220bbc26a404b9282012c4a4420b832e1544152816d0a6e03fc25f82831731012e18f8903129a012c52c41f983f62bbc0608669008e029430a81fd0c221ca42db85d50b9a175c20181ed024a1a543678a3b07060a0c32b81eb819607ac4a78a0b14521b7206ac0c10cd2012402380a5069618540fe86110e5203540cb820b0be616dc2e685d7080607b40fc81250d2a0e0c155865702d20a0c32982ff019607ac14e89b283d70c040f581df0ff6) (ReplayFast.packedGroup 6 0x174c0b6855d0ac2103445f868316f218cc482414f808e0d2c00980110ece0d9c1ad81b3037604ee2e9811798e205b2089c7bb022d034e08980d3136d043e1d583b3067903ce02381fd01df0d5419e40d382261e8c35e8a1880bb011c0fe909f065e423a025c0470696185c308805d032e12cc06982f90c321b7c329869f02da1c046c0855f0aae36ac1c6867d05e60c8417f8317062a012c4b4897912e225dc482896312ca0a5c0f7836f0682043c389404b8696034c30882f90c2e01740cb86190ca61a7c380838d05e60ec402384b302da155c18a86d90ece004c2af815d1b0219f46d5861501de10340eb8877009602fc32f40ef8696034c30882f90c2e01740cb86190ca61a7c380838d05e612cc0b68557062a004c2af815d03f6104c5bc40d3869601740cb86170c22034c38587070bb61a7a069c05d0696065c02380d301de157c2ae85a116de178a077c34b00ba12cc0c081970306034e02e862d054203bc02e81fb01a603cc4278925081e2a52079c05d09660d2c0cb816d0bba178c0fe834b00ba12cc0b68653008e00442ee80130b9e06d41ac833d07561814069818f21d63ad43cd82a101de0d2c02e819703f605bc2e3900b0402251a069c0ef00ba12cc023834b00260034008813b029e05b42e785dd0baa194c19f89d1036a132c4a4860500c206fc4ca80fd11d203cc06984c91f89053e02e884f081e0efc077413b85422754188879501de0174259834b032e011c17a890d03de0cfc0b68557109e27341638b6f13b20df44e2837307422744152819b040a24bc09d8345029e1b221d0c731099242621bec0470c2e004c0d681990e22056c2e1433f869601740cb85dd0bc50bd602e84b30696157c89b816d0c0a194a150c05d09660d2c0cb82a112ce0bd40b685dd0ca6178c3028065226d0bd602e82a112ce03bc4278683081e0efa150c0ef00ba12cc1a582a10bba05b4427855f03f605ac4828925081e0892150c0ef069601740cb8047002600440fe82a10b9e194c0da8359067a0eac2f185ed14f50a86077805d09660d2c0cb816d0abe0b1a077c05d09660d2c0cb80470c2e18440778a250bb6060434f855f0e0e24645b7893a81df0d2c02e81970c2e18443b4870b01de060e31685a081df0d2c02e8197030625cc07786170c221da438584b3008e003400882a10526157c0b686530bba18142658955157a268447a80fd01a63eda150ca1d008e004c00881fb03761c443a789b906ae0d6c4c68a2304021cac821418381de185c1a5805d032e18443b4870b030618b42d082930abe01947184293943a185c30887690e16011c14989e30e624222149c1990bc5060e0238013002207ec0dd874f0c0a0ecc11140ef8c2e0d2c02e81970c221da438584b30026173c34f816d0b42157c2ab8919142e03bc0ad893902763fb2077c19b0bc501761e580ef0306017419180470696004c00881fb03fa12c4149816d041617740da83590b820cf2149c1a900b9060e1e5865300ba0d2c258871e81e7273452e892e81df01740d480ef226a0634302865315f903be02e81a90696004c006801100d612dc0b685cf0bba194c0da86051526063a02ec1fb01e6017472880ee81f701d4126801f0f5d03be11580f280bb017421986050ca603cc0c18611077203bc00683f903f6089435382a10ca6011c1a5801300221514242858b0379017621980c50c0a194c0798183062e0ea4308800d07f207ec11283e513d6193457e805c81df03cc07780fb030712dc1f240fb8306184430b843301e603bc18b8707063a03ec00984e70b0a138c2ea800d07f20d2c0fd849102da13d4279805d14b212d202ec60507620d2c009801108b6151402e40ef81de03ca0c1c43315e20a4a07dc5ef01e710cc1a586170026060c30c865305ea138c0798571096e1dda079c2f5030603cc21980fb067e031414982f3071228fa19fc4330026185c17a84e303061864329834b0c6e1dda07dc4330026185c17a84e309ce060c30c865305f203cc006806d008e0d2c0fd81fd0c22078407d819b05e6031418a86370e0231140b6842d09e604e422e8f511e760cbc4d742f58306186432982f901e60034036861108660fe422c834b0c2e004c17a833f159a17dc0f082f3018a18dc380816d085a158c09c84e91e7e35647a3433f808e0a941e542f58ca61844023834b0c2e004c0088571096e03c40b681bd0b1612146268d80830703cc219818301e2178a149c34b0c2e004c2ea85b8830715c407980cb001a01b421980470696185c009801103f618442a1849701fa07840f181830e0e1c2c062864f165619a417a816d162a1c6457d82e308ba26b44b289b1074226f20c1c5710dea0034036804703fa29645b78967132a271c4ec890d05260c3c2a584ad0f220df408a87d30b3e1fa41d28183067e04d419e862b1389125e079843301f6178a079c00d00da10cc023861703fa18440798571092e0a1c6d585c50d021c2c52c86351e6112d622e89ac892f125c2cb84b5001a01b4079857108660d2c798866b0bc629642ee89670ab218e6626816c892f165c25a800d0c2210cc1fc834b0c2e0be430c865302da125c33e8c4d0e01165e006806d01e610cc31c866715e2165a335c6170c221c2c5b685e28ccf031430b86110be2176c32987250caf18643854597801a01b407985710c22))) (q (ReplayFast.packedGroup 6 0x184430b870703f60b8c009801103661efc58b85a0824f052c1a58617002607ec0a781d70336049c11086d502ba2bec18a85e30b9a2a9a110c127029e075c0cd83ad0732065a093c14f03ae066c0e6814b0096185c009800d00221844110806d024e03fc2b8822b06f62e2c1b8815d075a1714383871a845707ec783861d1e19049e025800d024e31ec2324221829e075c0cd81cd0296012c30b8013001a07ec11582b30252119411083ad0daa057418e8afa844322042f141d78026075c00881bd04420e4c2ef81e7008e088400981d7002206f42ef834b02da2dbc30b861104fe1c1c2a8803a84ff053c0e7804b008e088400981d7002206f42ef83930f1609fc0b4831507c20572110c01303ae00440de834b0c2e184411087010bb230a40b642218026075c00881bd0442053c0e7814b00960d2c006861105f20a840b6816307f613d42d08293058e0a3c1dc892506e224344ea89c513b227444d681ef0b790b1e17c81fb02d20b1c8c78925138a187c02e41638096185c009800d0c22153c0b142a185f2004c00881bd0bb2168417f4221829e052c1a58013075207941b8816d0a0605720ebc14f039a073c02580470c2e0034008861503f607f43088199034a0cf426583ab070e0e04083869504de1c0c150414f808e0d2c622814f02da057c0798711070e07942e6819682bf004c0088ea4829f004c281815a8297011c0eb814b04421e241a5816d0f1606440a7804b002600440af82d503760d9c1888397064205a413f81e68643011c30b83150b5243ca188c34b008e004c0a5819100220b540dd83670ece053c0eb82210c2e151a16ac3110296075c110804706960b542c54311829e052c0eb8221069605b402387890c2e004c427852321f613c42b142d58296075c110834b179605b2163c61700260b541a6415f8322012c023834b0c2e004c008815f03660d9c3b383110b16329c16385b504fe0d3416a81688623185c009884f0a4643ec2798562858f00443c242218bbe17440af41d783ae0b1c11085d90b51088630b814f0c22088438181d7029606442d082ff0442053c2d082c70026185c271804b001a18441fd870303ae052c0c88047069605b40f382eb0622066c1498925138a27644e683a113a10a4e1498a2486230d2c0238013002206ec0ad804d0b150b1e110814f03ae0b1c2d0804b001a18441fd8047072e185c381814b03220d2c0fd82ff02da09dc2ab905d1d52402c165908485ff185c00985d309ce0bd6025800d0c220fec02381fd1d7a0efc844832f13c50b76025800d0c220fec0fd89ad045e3fcc16490208443075c0a5814f0c2e184417982210e1a0b1e2ec83c48443011c1a5861707620c5436c876683af053c1a581d702da08841e285a90443185c308870105f20bac2f141d78696011c0088013029606440d983670ece057c0a786170c2a18442f885cd0e02065c17c85a121d61b6419881531a1631743da806103022e2c2c881f68323011c0fe858c82bf011c009801103fa06d40de83670679052e0a7804b0696185c009800d002207ec0fe8611074e0ea41d5814b02be075c0b68289044209bc0cb85cd037a11b41c08107032207ac150c12906f6037415082b985de3eda150c04b03fa02cc4c18f5d049a3ef2144c013002217441c381bc84430eac1d483a70c2e004c008861104420e040de85cd0e1908860258617002600440fd861103d6178c2e681bd1d6a11b416e8191018307dc177800d0096004408381fb135a02cc14480c084030b244d641f7809607ec84081f720160b247f641d782be052c1a58047074e1d9c0258013002217c4100854f09e6075c653858b044206f20ebc14b02be08042a7834b008e0e9c3b38505002600440eb81b304430e042f142018be2057c0a5814f040200ec2b142018aa20802102c3890bc508060cb838d0bc5065e30b86110e020be42f1415f82960d2c02383a70ece0eac1d4814f0c2e004c00681fb03ca07840b6815f032e155c18486d90bfe35c20cbc15f02960ea445f415f8696011c1d38393071e07940b6838b029e0e140f0814b0ece0eac1d4812b02be0f142d4415f83f6088429d86170c221c0c35b804b002600340fe83fb0b42057c2ab884f0db20b7409a815b161e434c38a893f032e01141df88f4832f07f429e8f3c82bf14042b1414b8696052c0f287d082970d2c02383a70ece0ea40a7815f032e05b41008c5d04020d2c02383a70ece0eac1d4804b0c2e004c008861102a613fc2d681b3036a0cac2368381029508061a58047074e1d9c1d583a90096185c00980110c221b643fa872f02a20d442d681b3036a0cac1ce814b870e15942e687070b4206448399081103221dc402814b1f6d065e30b855b11a5057e1a587d1075217c489a414f818a065c5d481fb0d9e053c366815f0696065c100855d02da0ddc062804b001a07f44448a5f082a0f3c32e8455040a01840c08287057205a40f2878706f619b47e3861d1f45081602580470026003400881fd02ba019c2d985ad080a0eac19e8ea484030d2c2ae816d018a011c009801103f607f4341822300ca0eac1e7815d08aa0cf42d98ea4832f053c36683cc818303047cd41838096004430a8e8e8303012c006801103c603fa0b7c615017602e4331415f829e1b340fd86cf018a0d2c009801106ce0d6c0af81b30376) (q (ReplayFast.packedGroup 6 0x113a02ec06702960d2c30b80130022029402e80c50ac205b40af81e3037a17440888a8311b21f5a088c00d0096119430b8611038a1c2a02ec0670c2e184402e80bb8e0e1c0405cc3191ba10176025800d002202e402e81e1020d017605c83890722017205cc0a500be0be402ec5a100b9017e023801300222dbc466878880bb052c05d80a500ce185c02f89e3144202e40aa86d5142e1aec02e40b99442185c36b816280bf0294025800d0c220fec033834b002600440fd81a902da057c0f18181017243ac0de805f0af629ec49282f7231d02ee025800d0c220fec5098a2313f6275c08b8a30814b012c006861107f6052c30b80a5022203cc05d86191426288c4fd89d714621c1c08bc3d30dca4172088c06700960d2c0068011020e078c38f40f380da012c1c18279119502ee033834b0176078c3e840bb83fa011c02586110c2a185c05286190e0e02ec34a8383067a0d640368605147600341fd80670696132c0d4816d031e15ec09a83bf144224e44dc86bd022102ee0258047001a2dbc58b84cb08c90296033804b069600342b0816d022e078c2328383119619fc30c80670c22185c3aa406783f6029406280bb00ce088c036c04703fa043a033c0a50696019c31c80a5018a17c439280bb014a031402580470696185c0068611018201b423281170706132c465867f023e195a036c0a5018a0304006806700da02ec02580f3013e13642b8837b045503ce05280c5018202ec0a5804b008e18540fe8a5f01e60cf41ab866081e70034033806d0176012c1d5838102560aa43f34067814a019c07941178096011c00680110c2a18440f180ff08ca0e0c26588cb0ba220e2079c34b0aba05b4062804b001a1c94444841480cf0d2c052855d02da02ec062814b0096185c009800d0022185430880670e4a1c9c060811701e60eac1c383810706101434a870b0d4e17340b781b481e7011c30b801103fa0cf407983b306b20d5c36d8405078e031a08bc0a5018a0d2c2ae816d0e4a030439380bb0296012c30b800d0c2a119408c811d14761e6c36d83c70cc902ee05280c50696004c00880bb037a045c092816d01821c92092c0c50aba22fa08bc1fb044a004c00880bb037a012c05280c50296011c1a5800d0c22045c0b681e503c6177c2ec80c105e60fec0928ba909b215c452c89d913a2271411787311e850496025861503fa184434582870cda420417789cb121a275c4ec89c512ce274c4ca81ef061e0a5c1a3411798e2029205dc0a5069604ec1a580a5023e031405d82f30bc502ee006834b014a047c0258611018a185c05d846507120e4438581170be21c9208bc34b022e029205dc34b014a02ec2e88116817700341a580a5023e012c30883fb040a02ea08fc5cd024902ee1d58011002606cc0a5804b0c2a047c1bd85eb025202ec332411f8096184430a86950756004408f842f1f6621fc336411f872a012c30886150d2a0eac1b5814b008e004c006801103fa047c7de8fcb1f7e3f0c19785b108be430c4f681df0ffa235c870911a823f012c30886150d2a0622060c11f0096003444486170c22030208fc01314a503060f281e305e6134a052c14b00960d2c30b800d03f6184409380c1014a0e2c30c82f905e61b7c18b83150dae066c0f1816d0a760594069854f0aae32dc0368197023e2de40be8733137e26c431e814e82cb185c36b804b001a18447f581650a9e155c65b806d032e047c0be87331d523d020b2c16503a5066e17c86170c222ac45b6870082cb011c1109086829f012c75489b5137e26c4189849f10890296060812702960d2c30b8611014a066c2e9816d029e1b5c0b28b1501a610347f54165829e0d2c06080a50ba605b40cd81ad024e052c0238b6f03d60eb4206816483d7185c36b804b001a18441fd85a10f7e155c08f82dd02d6278c5108a2302c726e435e805c829f030405285d30336049c0a581fb05c609dc28e40a58182049c0a5861703f6029417186d504ee185c30881e50bbe07ac07982a0814b0304093814b0696185c00986110dae02942f885df0bb207ac27385a1054214341be40a58182052c30b804b024e011c1a58013001a07ec308816d04122dbc0b180a507f6139c2d081990526053c2ab8925231e08040b242098c2e18446148706814b14ec30b86d70096011c1a58013001a18445b7816307f6139c2d087bf1c52047c0a780a51442288c51289391372287435e888c817307ec0fe8363017243320a7c04b001a18441fd86170dae047c0b582dc8183049c0a5804b008e185c00980110c2a07f4308814f036a06f4265860506b20dc419e838707021c0c34a80c0829f053c1d68208844307f41978ebc83a716ec48741658c2e1b5402381fd1d7a3fac7f7832f0d25053e093814b029e05940e985e283af0b2453741d38c2e004c00886110c320be40d9870103ae2d9a0b2c14b024e053c006804b0c220fec0238617002600440fd85e30c320be445181b30e022c2c0e9838d07320b8c08f8169062e01b40cb8b7902ca1ccc0be8a3d1d5227ba0cbc1fb05c6012c006861107f625945248378829f185c00986110daa138c110827f0e0e053c0cb81a5008e004c00890ed049d09fe30b801309c6011c1a5861105f21c042e890ed0b15088630b8013002218442f1861905f206cc3808cc903af0e341d882f2829f) (ReplayFast.packedGroup 6 0x1164886405d89f630dc025c3cd086a0ff46354047976e22d2021cabb00d1004e2ad855700d100462778f7e801b004400680130086017c25c84bd00d612ec02e80670be6012c30a861100c20eac15381e7134a1a3c472804706f6215a030c04300be003400984b9097a01a43ab806a80230034009804300be12e425e806900d60c8c025801103f617f4080405f814a017a023c067134a1094472804b133a017402185f30936011c33680bb085625141bd89970b9202a202fc0430026017c02580b280bb004c03380430be6012c023800d002218540fd81fd0c2202e402e84b9097a01a4035832304460eac03682a7132e040434781e70f160dec3368fcb065e3ef202ec05d0126019c30a81fb03fa2aac4cd405d886a012c0098043016610d40524013808623cc34180431236011c02185f30c22012c05b86150d1e1a2c55786010c2e00340fd81fd002644d40c6832707720ec4302831f06321c1c02e826f0bce12e404b8013008618040c6861709b9017602185f3008e0d2c21f81c70c060512022c027002e05d2009c04b0c2a184405b868f008617cc0228d170b8a004c04e87e68027004c308804b0c2a1a3c02185f31a2e00440fe868b0722011c52a833d037a0d2c30b8571097210bc02e8060813b012c30a8611016e1a2c347839103fa01143a88043013a12e433140458182010c52785710972012c30a8611016e1a2c347839110ee031419780450322197a062c04703f641f410b900c808b23ac022890e813b012c30a8611016e1a2c7988611001a012c1fb80430c0217cc0238609018a02745dd891d13a605ac50f40c58c22003402583f7008618042f980470c1218ec04e8bbb1222271c0b589f28183010c05b80cb00961854308868f0cd2126c4bb88e10546030408a859f113a1a6a060c8e112ee010c30a81fb03fa15c425c829f155502de02188f303f6089403380430c0217cc02580470026003400881fd016e0304192846b11c225bc4bb828701e6340c07f81e112d225f413c874906e60ee44518961226a259c1a18905060a0bbc0f840c183f6089403380430be6012c0238013001a0044060846b1a061792060c0b703f6089402186010be6012c0238617001a184415480bb04f2340c1dc88a3226a030425c83f70ae23cc409c87250e4e15e40a140c1809607f405d828704f209cc2f340bb80960034008829b0cd902de48d804280cf010c025800d002209c4033891b0201019e138804b0c2a184403380b90d1e02da05cc043001a07ec25f84c3031601a419187b2816f019c13880430be6012c023800d03f602dc25c84bd00d201ac19182230756079c3c5837b0cda3eca05bc04b00ce010c05280b388221312052c9130085019e1388043009607ec11280b300be0294260806706f60aa44bb8be312dd019e02180a509721304138805f016618042f9804b0c2a079c5b683a90cda44d40338662814b09c4052805f016607ec11280430c0217cc02583cb097a15c489a83270752079c17d40b38086012c30a86110165029613880430096185430880a51e6602ce479868e814b1654784406783fa0a1c0258013001a00440fd8067044a0c94470896f08d6035c06e809f8c3a3ec2033c043093607ec0fe803913b60c240bf82ad04460ec4302831704de128415780930546044c34d40618096011c00980110c2a07f4308868b0d1e29541c8833d0ea206f40d9882d1991017e479804280bb13742c540438086019c1a5805f00ba2db403080a502d901862f88d970171017604f805d0c22185c030806700be1f5c383804b0c2a1a542d080a5031e0c7c0fb40a585d6019a04fc06700be010c5c582eb031d017e02f804300ce012c1a5861503fa18440c2818702da02cc1438a55013e177c1c7868b055605a204fc04303fa02cc52a82870696017c033818702da018402e814b0096185c30a861101721c2c2f0868b0af6027c0af815102a61b6c54180a481670d2c02f8067030e05b40c1806100960034308805d07f6010c30b80130022185405b80b3036a17442bd870b0d2a0efc50689a113fa2552059c34b00be019c0c3816d016e057c0c2813500960034308805d07f6185c0098615035a177c0608a3509ce02cc54186b7077e01740a58a231272289450e872b024502ce030804b001a184402e83fb0086168484080b3124a21dc14c8fb6816f0d2c02f8067030e05b40c2814b0c2e05440e781530db602dc0cc85df0182174c54182a0816f02dc05cc047002600440fe82890ba22aa205bc14b0c2e1b6c02e801309c60184033804b0c221c2c2f08a83034a02962d082f480c30174033814b0c2e004c00886110632029417c861905e61c041c585610fae06cc0a8815300c1029605c806680bf017403386170c22017c19380ba80c31b6c2c7405f80ce0d2c02f855b02da156c19891350c0a057a02fc0670ada185c0a58067064e1b5417c805d0752181418f805f01a61684842405d80ba019c009834b0aaa05b42ec80110b9a06f430281b50c2e02dc89a84e5183a14d202ec0130696019c2aa816d0bb200442e681bd0c0a06d41ac89350096184430a85d7008e132c34a806d0c16052c30b8b63016e0502021c0670096011c1a58013001a0044021855502da17642e688bd08c9010e033804b0696003402e855f02da078c0c080610086004c89a818d0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c402184bd059d0c9e79c80171f0d05de0bb80d3031604cc19380151736082a193c31b0316082e00880171e6a186c79842059e4a00647ed41d189fa0ebc0e383031a8a160a0bbc1d1064e40340bb811f0636299a0bbc18b02ee3dd400e80171fb614fc792417783160bbc0998177006614fc00a820b011a119c28d820482ef04cc0c58001041213f41d784350b06143c0bb8851045e401a193c18b0042007c00d8327023e00cc18d8324864f3bf40e9853f1ed2186c7b24283a02e186c80a41d183a20a0a15cd0410c3640ea141c625057107460c58021003e006c141813303a2046401983258c3e3cd20e8c62501ba074477c42b9857240120eacc3709f601ac1e68c8709720f9c0ea43218422322c10940b18066102c0d088c3002a12f40588c9484ab09540e8431d88fa083a18bc2d10421072618b861d03910a0e35686250636108c141431980ee3d52133c267158d0c5e81f861b20710c5603b807b00fa3d62141c283059d0b1e22583c88573187418b42558c1e13720e8c0dd09fa0ebc0e88c870a521f642c141a38c36187480b418b8316068c7d8861b09aa3ed20d1c2550346008c09982fe83470954313818b058e12bc03580dd034601c403b807d1eae3ea412e8b531a46084a12ac18b1f723ec41638255063a0ad630d8fb484ab3ec430d8fb50d5a2e6c0c082411f660ae47d4418b8316189c29583150316189c035818b00f60b1c0d1c6b10a56189c0d185651772137c0058cb709ee2b7c2c741a38f622154295862f0842116421a83f3079e1024408840708e1062e015818b09aa0b1c0c5825500f61ec442a8483056a0ef4312881d0632119c117861b086a0f2c0d182f907c60a1c26b904c86331acc18c84dd05de36647f442b58d663a1a12ac18b058e41ec01586b300f6120c3d8881d10aa13747f382ef1b3241e45d08321186d062e163802b0316095403584fb186e0f341f3856e84ab01ec3d8885509060ad430786250c36421c18c830f045e095482642b580f6120c30d908701ba0c3c826825f158238dc62b8645056a2292187c81d10120c3a0c5c07b0f62215483d818b20f201ac61b8625064310d41179076831741f403d87b110aa120c448818b0c4a41dc44c822f2096095621a81a2831741f406e8483103a01ec177818b185e3664161904b1fce084c10884fd04aa2bfc54d431d83a60eda18cc18120fd0c5e0358a64862b2b6c1db43138c3a402a163c2c706221ab40c0861d1f3a401c5598565026611ca188c61b0c3a4022187c32f17010c2630982e4831318fc0c441d18bf2074213cc12f04f10c1e27d8536860b110c1b241f38c4e07ca181c12f161d0c065a88d6285ff1ac4591406580ca3a7a17dc44318590bde097844e85eb189c1f642f386020ca2175c35f0929033e32080ce826304c41d142cf82660b3a163cfb100f6401401587ab21960b1c83b8ab30aca04cc2398d2520f232fc83d42c7a00a189403582c685bb0b1c80241fb83f6405216ac27b060d0b3e5e9857316c10b1e30f907885730cbc03e859d057230ba0e8c13303a213e2157c16d026615cc27085af15e50aae0438292827b146409e413f8a2e069209ec001027e2d64266813d19ad0aa623b8c18854f0f5c2748d588547186c814429980160a6213fc13304fd0a86525850106e9077e32081de853f0e7c11d429b810e07c214ccd6b1ab50a5e28b80a4852700d400a428f810e16040f181b485131d145f2874a82f707640bd427f869231b213cc33b0736051422785811a2d09ce046833b07363a64200423b8ebe1aac320833b0736292c3a3823b0f1909be6758be516d108ee32086ab0ebe2fba117c46715a5015e13184550f6a015c178422b88161ed2112c6af0c4e035a05fcd6715d602fc20042238b12359c19d839b080219743ae83910ca908862218d66842f01e42ce420b9ee600747eb4209894e3bec00c8f60840b3dbc00e8fce8403110c5c787eb0aca11641ed41fd8afa100a0fdc61f211504ee313813a83ef022c5e0804c835707dc65c844507e206ac69a41f7810a32e487683f10d0a10da0f8c031002907be0448281174907ae28581ae83bf115406741d389f630720d4c863035211ca0e5c45515e907162858227079e06c61fe84351ae906a628785ca834b11846a984e907ad06760648b131611066e28c8b408333009c5b541978ad618ba0c8c3d51681063e2878565177106361778bea83170bbc0158bea801b003423f4189801a14420c1c00d086106060068e8a82eb003455c416f801a2d220b5c00d036105960068c2682c70034737415f801a20320a9c00d060505460068c8e829f0034167414b801a42e20a1c00d0f5105060068d28827700346f64139801a2afa093c00d1a6d049600690ae82470034543411f801a204a08ec00d101d046600681ca822f00345724115801a21f2089c00d033900560068014822300b411d410188c2094a079c00d0c0d0376019836c80d701ac03640d7801a452a069c1dd0c7e22aa062c4e902ed030628b80bb88aa301a05cc00d1c9102de2998d1c80cb0b6c1138065164d02a6313840b006602a2059c627001602a61fc83530a5a00ea052cc21181a29fa04ec3b12275025e177834e80db0c6c2a48c370846082c1fd406b8a56149c29084fb0a6e14a40b6406985a22d6a033c00d21bd0186209852480bf) (q (ReplayFast.packedGroup 6 0x400c805802f06090d9e1b3837b06323e821b3c367151611847d0437d89d2039a1b1c3631f410dee44d80731ee10de65a385130afe10f2035c51f00d50dce7d38ad91f490dc6234885286cf00b42348a8a8247190c091419d8a2e15ac0ce41a38346401a1b1c1011f4d0c6e03e801906cd0b8e818861b205d0a367ce900d0ad610a20d2c51503490a0e5cf80e905ed068e0d18363051a04cc017828320220c6c0d4811906e50a361b8807d08c20d8c0d183d102660de40b5828d005e012c0d4828705c63e740bb837a86f301f4017804b1f9a00bc20d837886f709ec64c437988c20db2025c4fd00960f3a1bbc017163d0d8e80183631ff90dce03b8f6e86c70d8c1b8c1a320010dbe00b87ee86db01f41b3c7ef162632021b2d02508c22b621b1c07d06bf1184153c517054d0d5e00c8fdc860b14542218c068517005c10642018052005c052c5150149068e80383570346110c592828b04360c1480184431f9a2c447b68201019e4032100c01d00ea428c3d88217215621bc7ce808b04010d6e285817086af0884158c08f0561067e221819e86a71ab426e41a38346404c1a8c08f0fd6017e02f8b8e869f15945c741a38516068a182c02d00520d3a180c08f088a07340c989130f3d086e007821a85632e3c182830105620ecc3a982fa84b3110c61b8091060a166c12c434b805a0d2a1a7cf9d02a23c621a5c073003a029214fc08f169d0a6604787848517110c61b4285811e086e0fb8784841b00a41ff8a7e83331c242b5817589d20a1209cc21b051600d4005817500360d2410681390ad618747d8807b03310a2e1a4820d02ea0a2c14c861d1f62312403b807d1efe0cb4825424d849a206a14cc01b00f6009430e87b120fa21542b5804715f2189483b428b851618747f3815f1f610a2e106817500360d2403d80250f62215430e823520fa3f9c285856b050b44f41e7424b85de146405b420d82ea0d24106861d049601f4624424b846a0a7c825420d8c3a187c7f381eb20f105d60568a4c82ab142c3ff41399f7201ec1778519015e062a083c07b004a011e023862e81e304bc00a40b18066102c07883cb079a16ac05680dd04861894274801f0152418483481390162003c009834b1c9a0b3414c82c30086083408340b1815a00cc20583cb079a037409c801f02322b8c058855b0086086209cc40b044e0b32078c0ad200202b417f40af85de146401587ab018a3082009c013027102b605681750066102c1e684e9079610d406e824b00fa08b431285ab003e02a414c8155010e057c057834b020e164c10c803b179e156c1fa80f114d6116410f8bad083e2c740208851074e06e48718b671799041e043850104ee0a2c0f183f5020e205414283a707062d9c0db415581ba189420583cb086a0f3402182c5069e091c1078213043a055409488c2869f0d3c30d8fb117d241da1a7d07f17d23ed214cc0dd0c4a0772125c24b00ee0374312860f0c1a102c1e683cb086a02a40198299010e0d2c121904b209e186c28c904d01920a2482842998496024c20583cd0796010c121806c8497037431281dd04863dda0bac0ad069e05d4049807d081600cc14c8087002a02cc125429982ea024c1a94175869e05d4056422b9eda18747bf417580fa102c019822b010e057c00a83cd01660a640ba8010845708ac1a9434f815202b41a780770126092e11a8175881600cc1a983cd09d20f2c2d584350496057c280828b07ea143c0ba80c921123fbc1a8900c86a7102c1e681a1046a010e20580330956140402184bd02520ee41598c5d14d50d3e056840b00660d3c1e680a909d208ac7b68e711f0a0d461648e4c869f005408c808d1eed02b62058033003e0d3c03e83cd079602a406e906d0c1a183c31282c5015a021c708861b20e209dc144848903c641d4083832f078102b600f906f086a08b47d78a4508ce186c0569071065e0a2483a434f803e0d241a6c24320910d2e30084bd02710d2600f833e868f189c62f43459cc621421a1c087003e0fec07f81e31dd10a262d5850117c21d7c13b83f50b9a0a2219fd00306631874836430785ce22ea0bac175035d0bce831861d20010b7603e80771eed0b1e252904685530ee4142418b980a3fba0bbc1770592062a137c61b209508d618882dc83f7091c0294175902a09ba00fc175003d075601a82a88347068c0fd406da096186c826406b8ed608d200fc2f303aa01ac00f82cc80d701b4099806a83ab007c0ea82cc80d701ac27d8863060e148429383e7058e05b217fc61d20c50a8e1519026842f0cbc10b42cda0c60b2e30d906684ab095400c801d1e010ade104801d0021007e00f86b302660bf42c384f116c20abe20390b284ab3d9c00b8f1484133d8c00b8f1083a70824253801b00423be20e8c1770042062e166900882ef3f341658fea803f007c036c6270a5601b4358813305fe349427180090ae615ec27882af0b1e101c1f984870f1636041d48726803f007c0bb803303a6102c29f80dd183a0684306862509e2010c15b80bd1c3105de00f81770316034c12a81d11dee00647a941d1803a005c782401f82ee007c0e989f4803f05dc0c5801f03a20ca61948f0700423c12194c01b00323e5a00fc3290036007c77b43299e0e005c7aa42cf8d5a13ec099803c82ef05dc019840b01ba30740d0860f09fa) (ReplayFast.packedGroup 6 0x401c223900100f6189406e8f19068200940cc416182c20ac60f5823482c3058c7ff8161046a0ae4800850b190e0ac215cc235201a058c2b5807b1ffe2c9425584351e32108401288550f62005c0aa8f6c82c308d40b0835b200105868068ffd00f215ac35b8ffd164a142c21a832f0842032442890cb02c236d454c87350dce37ba158cb9d06f106663d8885510de0662133c1150f6a11540e680810186099c13a428d88a214241e742638c8a098a0e4c4470561058e02b900302c60ae40e4803d0c8e050414642b98392058c01e900d0902402c31186b71bde03ca0b1c1c902c6402c800802d0609058e01e816320010a8e00e83188393015c0e49002851b0d3c80541c9851a088401e846f05460d3c0e4428d80ae0b8c146805705320ae403c807b20210ae61b2836305450a3614682b884c7020c22a8aa504c60f3c06386650b5e0d643b342b9868a0a8c03d836305710d1602b82e2833f15ac1da405780ae00f41a28649033d0d16800834504690dee26a823486ef174c0f34373999e174c2c542238ad2166c111436780fa07421b2c03d206a40ec816834f2086186c093904086c7118c1b1427d981a09f20fec1fd00c10d3e231802d069d0d8e28b8b0686af145c20e434f8a2a0df46a941b18006000427d8c3703620f3215fc84110de0afa1a2c13308e90ca60398f8886331e9436190ab21de2cda17dc51704190afe6b08c0d16990ace1978206835718340d5423386063a4c0e342079012207415f8207046504c635684ff0261018e031882c82eb05d43844085810a205a153c55f08290a36048878484ff01f471a4051804a01cc0284273838e156c17640518216014212cc2ef049b126415e424b8c821aac0d7875f149609da111c2fb147215a210cc2ef18ea30aa10bc02f06d9081628b802f017507c603a81d083a701f40ce418d805e06320bcc32f02f107460178296813b0cf41aa809c82e7009c0be8172838301d412641a982fa2c820bcc0750d21039e43c8e3c80b308f433140478cd2011c02f804d916202c2023c05f02f2013407380471e323e7403d834900b206a20bcc04d008e088c800404d82f2039c0238ffd1e320d04026807d0f5a1ec4404889110aa3e74233829d045e19cc12384350d2e459a0d1ce29079d05e602382212001039e023805f01ce089411d8a6681cf3c647fe805f008e3a6c1a48225200201f40d440e589d6357a023c03d008e015e00f8ffe809b00947ce4047809a011c02f80b10ca20034205813701ca0f32023c34101ce017c0268047065a0702023cf19069240342b58ce91f3a0d24806856b006a015c31380270632011a086c02502f1039e801805f009a400478c900d00ae189c0f44057a016092c7e6404d807a01340e881a300ae074c07383490ad607c4197810d163613a4102821708520ca210bc3cd190e114c0f68b5e83e33f3c00c8f1a83a3105c0588fd120464074807856b065e043427484eb203e0f3c21a8b1b21820d1481041a3809a017c0d18349201a15ac0e88f1b19d23e7a0e8c32f0519068e02f804d201a3ff478c807d0692068c31381a99f9a312480541a3869201f42b580350253009c023405f807a3ffa026c03d00be04a40268298819b102c06e8c1d026e0332094d01b1fa602c400c8f1e81cf3f4400c8f1c80bf00f402f81a301cd0036019808f026e102c00683cd0796004c021812904320acc2ad8a6a834700f47ff8137011e202c0b882770561039e80d90111f4240b40588217004a3c7a02fc05f2001033630680e480bf00f40668ffe80af0d5c793403da00e017c0d1827f04e6017c0d1825900ae039c09986b10002000c025834f058a00f427b84f114a605b2073c13301120004001804b03e20d0202bc1330002000c0d482a700961184046801504c20d3c162805706e62ca4073881d09ee13c45b3816d0af606ec19581d1057d0d3e0e081d28683106c7e642a78002000c025816b065a074a139c1a300be09fc12c827300be068c1a081330d6200bc153811900ae07021a0c1a300be0cb42308133005e063c18cc0771ed9063e545818f0c5d09ce139825885e31ec4640885507fa29cc63c42a7854e118420b8367158618ba153c07b063109ce230900d15b2402a12cd0010346017c127c64504b1017e803805f049e400c139802f0a2e02ec8008461054e42a46ac8077107a13a470090e3035e35bc804427385e2400a127c21b00bf400c02f81a30682093c6a0856504e640040178e75027e01ec7d34341834601ae048834101223baa02fc06b0346017c80186af03ee0d8c1ef8d4110761594400833b073619d477a405fa006017c178d0011cea403202fc1a30112017c1784341869e3502178c1a301121faa0e0c4550f6a098c56a8ad705e105ee2fc85f10b1505e6039837680d7068c1bd806b02f61ca4017822d20664094177851f08c230ac1f781790fee20ec41e832b21de432c0e082bd0dd61afc1a087690eda40c43558ef50aca2be4413417b805e05ec8158461027e3504038807700f615947ba8fa506760e6c0de80f7023105ee0bd836388c240020bdc7f7065602340bd424f88c211a47d0417b9a8205ec6b4406b80d640d41b2903280d70e0c1c0836301120be41c18517201a0bbc1e885350ed601ac680832b049d0e0e8218e7520550e06017846915b240b403d813e86f7))) (q (ReplayFast.packedGroup 6 0x33411a815b035706bc283875f0a020dd41c0889682b70334312815b0313415c30e8ffe82b706ac1a881ab031207f483e856b0362056c7bf41fd83560624066861d201a15ac0ad8f6d03631ed41fe8b0883130bcc066c1ab0c4603340d88189070e41a4831851501a63dec0fe8f2d051608060388241058d07f60668387031206ac0d8862320d2034c7bd8515059a0d647f181fd06963eb20fec0cd070e06240d581b101a63dec16683591fc6007418382c703a106263078201031206c406681ab0c4641a410e81fd0c460334834886f103e087c1618cbc843f188c10080cd0c1e418c30d906705a643fc540421d835606c431180cd20d214548318fe306b2419c10e886711420bbc276421d84fa2d32100c1b1019a06ac311822120d2418c79682011fc60d6416542018a2a0a5441e90e303fb2d342748d11035e419a0c4c4431ac62f2c0fe85750ec606245b841b18c4a03341c39052819b06ac312862304020b1411380cd048641140ba905f04c2087410f81b90361098603e8211041e0b0c123881b065606c612581b082eb01f40ba40cd8c4618940d58201044e0984121904f00fa03347db80310736057c7c2838f1fd9033616283572112186c066908484c306ac100834f0c461894113826106b204bc57182b484c3090c162839904760984131861b03a63fac7f780cd873a0332131c399047604f2130cfdf071e3dda113d07b20ae0d3c7d88031060e0e6c16e815f1fce04f609e81d084470bbc71e4201844e06ac31181050476088c83d8f3104023dfa11dc07104820b72111c227035608ec0e881051dfa00747888359044508ee08281d10032005c10483590021089e312822704864112113c1ab0c46189403e8f2b20ba415c30d905b06b231247f042238c363cd210cc61b1fcd07b682b81b18c36416a0d5c1ab0362008400e900303d30e647be41b19fca06c419f41ab8662400c0d5834c836341b41ac81b0835706ac19890030c4a4154017837d20ea41b4307860d0c3641c421c8379065606bc3af82a0835701d403e8f7d035641820d8c61b20e1067e55a805682530b947bf412380d6399c09c410180f2318204bc07900f6411a035c09700ba007c313911500d641bc0f4906501623ccc00d82252106098c7c08077004e0662035c1ff00ba025c88a806b01620d24091822504c605c409481011e5a3c447848f351e7237e4233819e82534454112826302e207fc30f80350692189c83390871e6a3e0c2b580770251048e0ff805d00d60d240588097222a089414681d5064a006c080c61f1f6a02468338e1d210d017602e82ff012207fc111875f0469024602e82ff0122025c111880b171e110c2d382610ece2ec4091405d820201741c481ff08c208d40d784d509d2356419f418f87be41b202ec101012e187483e90570c3a07fc02e8e75067d01762308235036201740178fb102660cb40c780771efd040630e9076812f01ac04b813905fd025e30e907b0c3a415c30f806b012e0404832907f06a62c940f5815520de10d484181ed1f01040630e806b20c6025c30f806b045a118408080cb05f208641cf881d044e41c41778ad91ad21fdc6a082bd0b7e37aa113c535077e1184592822705de12e41608cf10656123c2ee85cf025e2b3210cc35315c22b64843410188c205dc080807b005a0d3c0e2907082ef0d4c23c8fb4812f01ac0bb90651fd2008416482ef005e025c5f583fd00ee1ed47c041778c3a01ac83181ff02ee08641df839f103a229c17782bd1a3a0b2411d8fee843307fc167817782ee08621cfc83f1855017603d802d00b904067da823b1f7204047d7424fa0b606bc82f406b80d611ec127406b83fe01ac19f417183fe0084251406b812207fc0358137101605c413b823480d701ac1c4c61d20ad072609b81c905b3202c13b8170826307340b581308343187402b40cd85a60b62021c1a1183a033402142d9847a0b641c4439d8672092a1b0c09103b508fe12f8ac10a822d9411f82e106c2222c33d866080c71bec135845500c61ed21cdc26b039604121ccc6fb04d6041422a87b515ea018a1cbc3b90ace0c821c9c44304460f3c76c81c28347068c1e5439198621e943d781fb8fba1f0c0fd438f803a07421c6cccf0b150e2e00e8d3e871305a411e90bc820b04140694037803e00dc08f4387811e076a1c2c46702190e0e3a681f9036d0e063bf837483b7190c22181da86fb0cbc1bcca6f16861eba18ac1cd01023adc0a2425b84b642fc034816884ff09fc18a43658a06321a0abc0c52161041622a826b0df62d948b380950451031e3ff845504d604140ab80c680ff01fc2268ae886c73d2430d8f4682b701dc0ce405b8b9e35741f0878f0792016c0ad42f5866e0bb40c2816883db01dc28a80c883ab07b401a862705ea07540b641758ad60c3c85d886d02e90ca600b8198862b0c541948fba86b7123464f41f1802e07c21acc06505590d1603b8ba2868735045de8adc857300d40af42ad95ee3a7c15c82ad15fd018603088ac801b03340064305806a0d0a171c01f0a5d0b6e00f8b5480a3005c02842c785ba0b1a09ec2ef027907ce09b81f284ff01e413f413983fe04e215cc2db164d058e00f8c4280af015c7ce41618692407202bc0572006058c0b082b91ffe011c80386470c4a045c11a42b982c63ffc0b0900d008e) (q (ReplayFast.packedGroup 6 0x2d41ae812f024a01bc02d81cd017a0bdc04e828f00fe05541f08232817b04bc0e681e3017a17e42fd83e103ad02f60f181cd017a01fc0b640bd817a01bc05a835d0bd2140c11940bd83c600dc05a835d025e016c0e683150b16019c0748192816b09b422a81c700b60734040812f0186046c08c83e101d20a3c19e82f680df0204063405b806e0734040812f00b60cb40378509017a0bdc0da833b066e02d42c540bd865a04bc08c805b006e073413c81cb066e29f405ac5f3017a443c05a825b1cb502f6196805700de0216285808280df04bc08c8303038e0c7c54783cc80b7016c2228a5a80b7021432880810afe016c0d68d170489016e042830105ee0cdc0978651066602fc777825702d202142bf8067039a020417a818502fe0c0c0378b470186048402d406f817a080c03740bf85ee08dc2228274810b04bc05f865100ce00dc0e6808102a2021407c82a501ee0bdc08f80eb046e323208fc4571ddd03de07b81ad032903e60da80f90a2500de27e803702620d4c0b34037806e071c12e8af705ae0a2a01bc1c706060c7c08f81cd010204bc01b8b9f04ea079c25e81b50af615cc1dd816c806f00dc1358130806f00dc17e812f038e0d7418a85730af60c0c08f81cd010201540c385390185085e8248d59208908365e0807283cf07340408b9f02e603a45eb9135075635da0eec61f00bd075e0f381250f39072e0e68081025e051417b85d30b1617e42d185a50606030c02a879c8263071c181831f022a04c4119915306aa0a0a0e0c093058e01cc825861d1ffa0d647ef904f015a312479441778d5606bc3208289019d05ce0978081173e015400a4167810208cc09781cd038e0e9c1aa82d8829301f4164802101220524195832f20be093c67584e90aca306c267886510de1f6c40f816682930b2401081c103ae206c7bc802704aa091c0e58f2a828f333c5ed413d865606ec0de81bf03b2051c15d8172820b42ec43684d0818b06fc5bf8b8902910246062905b012241fc100904d020a3cd40bb846f210a0774838822100e601f41a7809f053604f462841dd812241fc10b900902ee11bc84280c520b6041479a847b15c201cc7f583991f06147c00e889b05c905de062905b042e40240828f35040241340698f8300ea0774838829f00e604cc14d809f02ee00b41518fea83bb421c26380c520b6080482681d3050a01ca082c0c520b6085c8048039020a07748438f83002e0804826807500520df20eecf83002e0804826807500520774838907918de08320eec09120fe11bc0529084818b024483f862501ba3cd401381dd210a024483f862501ba3cd410b9009020a3e0c00b8201209a111c039807d0302007c83887b10f5621bc166851921620bbc7f58c5101890776048907f0c4a037479a8217201204147c1801704024134223807300fa007c8388347004e0772166c201209a024483f844700e601f400f9071004e066484386af1892421210bc61d20f10246048823483bb066484340918122085c82d81dd068e42120eec669042e416c16680b11e6a0804826807300fa007c83881dd1f060b5404f82b918923faa16ac27b07090b361108090855b1d8c0d14217812219a4100904d03ba3e0c156907108f62b840398feb08c2007410b42ad8402413433481dd1f0601d426382ad03ee0d7c03942ad8402413433481dd1f0601d404f802d0a2e04fc6038227888601ca048c201209a024404f822720e2007c82d829f00e601f4230816b1e6a00a4025831b1fd5089e100904d044e01cc0ba9086844f024404f81db8116076a048c09120e2089c14f8072844f007c82d8469005a080482680790cd2012c7f5836d003a089a048c0cb059a3cd4156829901210b368438201209a0b34039856b06ae0b5482d80a921090b363348392855b19a400b822783ba3e0a100c2430469020e0ff823480e70bfc80082cd010641840ff80731e5a0bcc7bd801720c60ab41008fe30872089c16e905303aa312483442dd802e0bea039c2ff200201940394083884e30dc22a82e705c2411a039cfe305ba411c0418f7b003a418c166861d20020b9c183842700e64182041d063208e020c049861d1b810b7616e82f3a0c618741cc900085bb0bfc80082e120c23dec00e84a505b90b960b5809e85c3007c82984a51ef60b341a984d51fc641ac00e802f06f908b611682c700f2052c04f4073813e01cc30e822705bb02c40e89052844f40047968243013e089c8239001004a1eb4263830f06f241ac195816504390b660dd837703650b4e249905885970b2c829846720b10b2e234846320c90aa61d482a8858341c415ec61b20d90956015809e83bf074409f8254817307940db409f9f62068413e8faf013e3ee41c38fad02ea090c7d4409f813e3e6413483871f5a09f47d78165017202c4784822503be3edc6fc8c4885130f1c225828882cb03340b240b99f5609a41c3827d1f5e02e40d780cd09d243e46ac409f84d2027c1ac805681cf147c17780e6856b0bbc46742a180ea005c013837c85170c245a98de909ba0b8213ec2cf04d33ed4131c61b1f61098604087f08497049c844422780f237f4823421f86420e5c170822916950876067844b0495073e3b2826905ae073c1b441fd863e0c8c10841b180720064104415b8042075a023c047200d04de09b82d8819b) (ReplayFast.packedGroup 6 0xce4109830b048e33fc02d80cd0efe0d6a02dc0730552040c22c87d5042d01662f985f1001210541e58435002607ac0488037044201cc121809f00b20b2c569884d2156016c169807e80b7186c0c740598be617c40048415079601441e684e9086a1604110807304861904066846f0efe14d401f85e108b2085c3468271161a316c2cc4051812a196c02d403f83ca177445b8a348013004c0f58091051a00dc110807304861904058834706ca0ae4157801102da021400481d9007e033451a8c7304a100fe1db809f006e0b1c02880a1002e042c36187cb01be0384522846708322dac8404009810a004c14682af06ca05b401b822103d60d1c00882b90162024403982430c82002419a803f02d2025402c8251086a028604f8037058e04bc1db8051002e1b0c877822f20de02bc840403f8012004c15c809f051a0abc1b2816d028e00dc11081eb068e00440588091025e090c1688b6503fa05641238113007e0f2c21a865b04a202fa01fc3eb231a0fa406b873f0bc1002600982b9013e0a34157836502da051c0f58347044202c40488243006e0b1c0978073037a002405082d1062e2d940fe815d042a02f41fe83c701861964128803e8187190432a865f0efe28e205ec3470c820f2c16d865d0c1e292a050c013055e0d940a3812f036e073c04282b9013e0a340b681eb068e08840588091048600dc1638073064208f40b482eb041e02541e6821504a20ff401fc03f00a10216009828d055e0d940b68147044202c401b83a907560ce43c180b9064208a432a82eb029a083a03fcf79021a3caa009c641014202d400986ab035e1d7c0b2811704ee16043a2877b0c5100c610481b10109004e05081ed048608841cc82c7012201cc00980bd00fe3df40188fe480ff00bc09f807e817b00bc0ef82bc802700bc048807308de00441df8219003a00c43d8886f184a41cc797801301cd02d62fd844b0346059406740a1855e02841a3822101620e6412180bd0c1e031c061809f010e00d41498177043e0e5c1d483b116ca0aa409690d501fa069c05a40c78c82033c1e582ad01a1030e0508347073210d406181af04ee05dc2c0800900162da40fc87de818702841a3822101620e641218091043e00445b28247017d02f60508347044202c41cc82430c82045c048821f072e00445b286a7025a091c05e865f086a114406180bf013d030e1248304817f211c02840a1844202c45d082e3043e2d9405083cf190e114432d825102d902861a380cd044202c41cc8ba105c60e5c09680c3043e0ec486a83a90302164c05f803b01420fe205fcba1068e0884058821f072e090c066839905c604b40618b65017a091c1d890d5056e0b1c3208557078e051c32f80bf06560edc3d78fdf20923ca4624904e8187122c18240bf819a19540db867d060a2db2050c00900162bcc3a182d880a30d8c02880a10c3614641778baf1e25014609780510143186c7a740518056032c13f861b00a23d2c7a28f3b1dfe1f34428880704f6119c071822f01420a72028c2ef0a3202fa01fc051004a186c7c58f911f263e54057851905de09ec233803f01c61f3405fd0e302ad02f63b1865d034502d632080b50706197469c40b583460f3c2d18c38813b186c82b4085803a3bf203fc61b20ed011635982cf0122137410c823500c6011423d8072808b0b3c134807b005a0a8c00840398c3a41f2018c077003a00bc3d290ab0d8643bc018804500de00e2022c16b166e09f2018c01d00ee00bc36190ef006205ac13e8a6d16260442018c077003a00bc3d290ab215200c4837801307b900c603b801d005e1eac8718c0b00ee00741fe8030807300bc1e88517077e41bc237907506fa0d32018c02f14fd004e00e807700fe415401786c321de001c86780cd07fa0f2c1e68435083e1084536845907a6159404f808700723cbc018801302121fb426d824720da084c36580668073021c09a8093007205f402281d901aa1f7a03fc01d019a0374797802702fa30c400387dd0f82433c029824700fe013c58987ec80ff0424085809f02c6021c599848b0a1e03fc0ec804480df118401782f080cf186c048405b841e2d941144055a00603ec7be4037825e016c02a8b9f15ce019c01b806f05da01fc0b982f7021e04ac04283a901790216037805505da05cc0e6812f00fe016c033809d05ed01be01b806700aa2b9c13a8b9f00b604bc04285a502da174c17b8b5d01de0eac0378173017a04aa037c06700b6021402a8ae7006e09d42d2816d0ba60bdc0378b5d06aa0b7c2858302806f09cc01b808580ce016c097814506aa0c5201bc03700aa019c13a844502f5019e04280670b020154573806f025e04641f0828302aa0cd4119408580aa2b9c033858100de0f840aa816680cf02040e6812f036a01fc02a806702320214181831f03cd0216037808500ad01fe02a8ae704ea2e7c0e382ed04e616ac0b9816d03c604ac1dc913480cf02040e6812f036a01545cf80e90229015622a807f00ce17c42f9806f025e02040e683a9018602d417680bd00aa1e7a05ec125226902d60aa915280ab015408c4067851a019c03f83a7016a0ce417b81e104cd019e037807f07520734040812f00ce2ffc2248ca70aee15fc06180ed096e01540b6830305da14148a9407f80fe099a05ac05b006e04bc2c5831480ff)))) (q (q (ReplayFast.packedGroup 6 0x7c12181dc80c7008c0168063013d014e35b84dd00a6221a031c08900290026004826080c30024116405d8012053a02cc009023100e600488ba802b002400a402780ba017a006cf7d006e3f92005c027000f0e1c0398039201a0034005800720bd002e005907480a7191411f404f83560872021cc4f0196015a006c00d015a417a006c00d0083027c01fc0090535003603d802d063200fc7f78021003a0034806403f80f6118c01681c50081009e16780408017002c1028f86801b034c7c3400b8082002c79c8039201a01947f7801d03a201c403a824120a1002e28b8017001600bc64e84e9079e110c039807707ae0294020824b2105002e43390ab052a41f2003cf39001e001c04f8071011a020404790511f0e01cc83e82d500ce420c1ac800d1fdd001e004800f013e007c00a8143000e008c0e4800b001201cc03d8f391f0e0c9c08586c30f8e2014121905105aa420c01382471976029c19581bf03760dcc0d94027863a084a003c009001e027c00a802302863ce41ac8fef000e08e4828400f80120aaa006c01f20ea049c6249088801700240a5803900ae00240a58062800f00240be8019026a007c03c803f000e0e4484187c10fb60cac09e844700a60e340628b7c8013003c00686270152002c0218059098e34ec1cc821b058e01cc0048f2920a23ddc013832880130164263821b00e6010c0058399058e003c00686271a7602a40ff800902ea009c7068f87064e30c40be90a301661f743e183fd01ca013c048810b0872075404f400d8016010c0068059098e413c10d807302ea0044844400b801a002c189800b0622003c005843903aa0682021c00d0016003c30d861d01220b9c88a900a801b010c006800f001601641778519098e1874008821b00ae403403981531b0e401a021c2e7001b002c02c861b0122131c0218061001a1b7c007805902723ff478c807d18923642021c043001d0036007800b0c3602440068043816203d4021400d87320044006800b00b2186c04882ef0a32414479c8f8706b201d40c5400d801e002c02c861b01220bbc36f84c7001a2a647bb821b0381003602c84c7103a21b40cd8060801701fc02c800b00e60034825817500d10036173807e8017003c006907b01523cc403f800b027603d40f9907d1efe110415081f5209501fe02c84c700c2016403f907d200a003c006907b01523cc400d80270c4e002c2b58199020e01f404f904b02a601aa03fc00f001a089483d400d801a01a6008907c801b01641778519001e04bc7f3800d016201cc79884a90335003602c82ef0a3204bc7f3800f098e111c0069077016e3cc2007c06920ae1874042800f00d201fc822408580d23ffa03fc06900b2131c10d807302ea004482f400f80d2003c1208ffe80d30164263806900c101be1ac806680d3004402c8517005e02ec0348077047608aa034c059005e067414b8e0d003a3e1a030c21b00e500ee00f803a80b304cc02c405b859e024202cc12f00b2016c030905504360b9c1cc8011016241247be907505423cba030c16100b70cfc7f2805b20de086c173801101a601cc8248f7d094a0074037405b8582016c0938e1080b70d34160816520ea2a6440e83991efa01d41c5405982660cc2028c32f00fa29ba022c0cd0c5100fe013801918621e940fd81008013105c058801f1e3205d40048f3880770b3c0f640138a3e00bc0c68a7f0d7e18c483c40118022187c01d8011044201cc09c803f008a004c82a805d208a02440a481eb1fc10116008801302ca020a008c03f0026004402b8fff010e00d4078804702ca299a01fc03b0026004432083d1046a0594314811680770044158803b035e140400980b504ee051c5ec403b802208d2009c37b0023004400f82cf012202740088c6d0a1e161c0998ae1048608841cc8045058e0474043816b004600c453f83fd0796112c3ef85d900750046121822100e6004c01b81eb058e0244004801100b2014402d803f08960f3c274861b20da3dfc79880171aa100fe1fe8037025e0f8415383cf02ba10d4161803f02be008c63580671efe3cc483b8017031a11bc83d405b87960f3422583e080b30a34162806080a3004c0f580910012027201fc09f17ce0244231861b20963dfc1b78f3080231604009812f04860144034829b00220a1c02c8213217a0b5c0dc803f02d101662c08265047a06e401fc78303ca0e5467782f880230024009812f00a20a6c04f802b00d216041218221006e0b1c0f580730c820334237877f00220efc17c8535007e178422c8059086a0f3c1e584e907fa085c02d824704ca08f40dc839504e20a4440190ab0f920f6407190550136308202dc0690b0200dc10990bd05ae0bac0dc80b902d101662c086410486004c0978051053603343bf803f001211bc29a85e108b20be41df8037044207ac0088669013e00ac03482c700e62b4c42688550f9201641238213217a0b5c0dc8169072a09c407180990f6101661108073002604bc14d809f0b02178422c8ad31096433c01b81eb002217c4034872704860b1c02c820f19222f546428c93155a1b8c53885f5209d01662c085b70e52099411e81b906d602e432a81bf0cb219740558d5506fe355a028c5810be217cc0048013006e04bc1218221082a0f2c1e6843509d2014402c808703c60a3c0de82eb0656) (q (ReplayFast.packedGroup 5 0x5404f802d070e01cc04b861b08c602440e28fdf07320c6400e8f76802b012c00a806f1d75005600a803f1e5100560258ebb000e019c7ef801903b60bec1cc82c6800f006c7fe80070013003c04f4007804e005402e800900e2004c039802b0c3602440088359000e02c40114027802600ac01980d900e6025c30d8091073200441ac8007004700c40cc401b804e014400d805500e602c403e8035013e04e430f80910022008c093800b065e081c2148b971e6500d600d803500aa01cc03e80510272189c00880230016041415940558c3e024400d808f026d01460098330804f1874025402380e615ac013401b8026006c03981f70036008614c80728037019c00d802300aa004c049807d001a008430f82c902b60244028804f8656013c00540558046004c0ff806900a9008e0098d65005a010200dc06700d6006c011802d0052027c02c803f1df9006e035807d00ce01ec03b807d003605c477e803f00d901ee060806680ef1eb4034820680d701ac033406d813e118c0e2808280d701ac013856b02f2202485d886d03223882035c0fb00d30cbc013406783120e1c03980110026019c024905480cf007c82240658022001a031c0130581012e00f904a809305d4005404388de001a01dc02f0f4a42ac69f88a70a3e0bbc0c687a70dd2300c318854d0d7e0c3431088ae80270a7c01d8013003e0b3c0364013859e01cc03e802f002600e411a4013859e08d4167809100e6004c30d8f3107323dfc00e816b1fce11e41314013859e007c048826f00e608d403e802f0026010c00c801707323e040258f62808701f401cc37d004f004400540138122186c03e839902de3dfc83d8345002e004c28f82ef0939007e121804307a2009c00f8201035600e4005401f80c6090c032820100860f441b08073003e027c231802700d2019c79b8253009101a602183d10486009c32581410401019e04f846300f6015c00d8197009306ac005401f8486019410086b700860f4400f836100e6019c02f864b019a2bb45bd828100160cac2b5851716362b7486e900b1bde1da4174870b0e0601242a9853080cf0194021801f06c201cc035864b019a2bb45bd828100160cac2b585170685018e031804280730194021836100e600e41ab809e80b700741ac8fe480a73e0401b8fe88087014c02d82430086020c02d836100e6014c121812300850196121801f067d016e046801480a7090c0c4401f8076007c02982cf03de024430f861b04be4012029c01f00b6014c32586ad0122187c30d812900ad016e04f836100e6014c35684790122186c03d802d05463f9a029c2cf0122014c11a401f80b6) (ReplayFast.packedGroup 4 0x4c839806307a201e40168045002a01cc0c1800b06fa0cbc02d83711efa0f0c8374015800e004c01680790632016c0f4400d870e01ca002c35900c5000e02b803f0003001421d80010006402c006819f00e500360098007200601f405240058026001c0008003000a3594006809f00f20c64010400d800e004c8398ab500e601f401d4005805e001c002800d07860d9c039400d800e004c7c2807506fa0192002c0a500460012001c00100060d0478c8017006e3db2001c013019a0e64018835900290006009803d001a0004797801703d100060018001004e3cdc799801f1a61009e0018001002e006401383991f09009e6988053003f0694113400d803e00bc0038135001a00dc0118f3703e23e12011c007014a01c403e820c801b001c0098d65001a01d401c401f80260f4400f82c30422008c7f28f2f077e0be429a8e11174e06a2011c01f0586084c01181d1000b001c28a800500fa01d415f8d3100e61f942228efd04463d8a011c013000e0f4479b8029077e301c0e881f101462dfc03e8f85032601ca00fc01f005e008c79b8a590499008e009800707a209641df8c0703a207c403e8f85088a01ca00fc01307a23f947978d6520e60efc0be82b4802b004435a80f2800f007c003400f801e015a003c0132092012c00380671d76))) (q (ReplayFast.packedGroup 3 0x1cc03e8bbe800708d40018047024e0002001c0570002000c004805e8007015c000800300130a340ea400380ce004c003800300e6400c00081d30085000e02b808b178100060008067001e0e1c003800100ce01cc030800300ce004c003800d00260d640268f2f1fca006400a802500110056003837d009e0de2006c17500c9000e000809100060054008800c802b004c15e400d800e002c1e784e900ce0184039804d0732070c1238bad0e1221a44378805041608c43d880db0011000e00380910002019c0308073086a186c031907b00221464064800a8003000c0008015007e027c006801306ae019200ac041000e) (q (ReplayFast.packedGroup 1 0x1f400083991efa00bc0028fe5003a0db4230906f08de0df40054005800a000a004c01300060004112800b01523cbc00480051fc900260038003070e) (ReplayFast.packedGroup 0 0x6c003800300020e1c039801100910006009800700060024033838700e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39271 : (runProg 6 (evenMask 217) (s39271,get4 s39271 0) p39271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h19 h25 h50 h66 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u19 := negOk (f:=f) (i:=19) (fun eq => h19 ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u25 (R u11 (R u1 Z420 1) 11) 25)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R (R Z7493 u19 19) u83 83),(R u1 Z3 1)⟩,⟨Z894,Z4598,Z894,Z894⟩,⟨(R Z1839 u34 34),Z5309,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2481 112),Z6124,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z3761,(R (R Z7628 u19 19) u83 83),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1190,Z4870,Z1190,Z1190⟩,⟨Z2017,Z5417,Z2017,Z2017⟩,⟨Z2823,(R (R Z6442 u19 19) u83 83),Z2823,Z2823⟩⟩,⟨⟨Z349,Z4050,Z349,Z349⟩,⟨(R u32 Z1414 32),Z4974,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u98 Z2176 98),Z5697,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3046,Z6727,Z3046,Z3046⟩⟩,⟨⟨(R u11 Z569 11),Z4318,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1599 96),Z5073,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u77 Z2337 77),Z5857,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3252,(R (R Z6967 u19 19) u83 83),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,Z7537,(R u1 Z43 1)⟩,⟨(R Z1036 u83 83),Z4682,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5342,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u54 54),Z6180,(R (R u50 (R Z2548 u34 34) 50) u54 54),(R (R u50 (R Z2548 u34 34) 50) u54 54)⟩⟩,⟨⟨Z263,Z3852,Z263,Z263⟩,⟨(R u32 Z1219 32),Z4915,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z5534,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2869 118),Z6492,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z392,Z4114,Z392,Z392⟩,⟨(R u96 Z1452 96),Z4996,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,Z5730,Z2217,Z2217⟩,⟨(R Z3099 u116 116),(R Z6800 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 Z652 77),Z4398,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1636 32),Z5128,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R (R Z5903 u19 19) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z154,Z3651,Z7565,Z154⟩,⟨Z1091,Z4739,Z1091,Z1091⟩,⟨(R u98 Z1955 98),Z5365,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6228,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z294 u66 66),Z3874,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4934,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2074 112),Z5580,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z6618,Z2962,Z2962⟩⟩,⟨⟨Z475,Z4190,Z475,Z475⟩,⟨(R u32 Z1520 32),Z5019,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z5780,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3147,Z6853,Z3147,Z3147⟩⟩,⟨⟨Z690,Z4462,Z690,Z690⟩,⟨(R u96 Z1656 96),Z5196,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2406 48),Z6004,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7143,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z185,Z3684,(R (R Z7605 u19 19) u83 83),Z185⟩,⟨(R u118 Z1130 118),Z4775,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1989,Z5394,Z1989,Z1989⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6402 u19 19) u83 83),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z322,Z3986,Z322,Z322⟩,⟨(R Z1356 u89 89),Z4951,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2131 u97 97),Z5662,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3005,(R Z6664 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z511 u66 66),Z4254,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1558 96),Z5050,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z5824,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z6903,Z3191,Z3191⟩⟩,⟨⟨(R u77 Z764 77),Z4526,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1796,Z5252,Z1796,Z1796⟩,⟨Z2453,Z6054,Z2453,Z2453⟩,⟨Z3427,(R (R Z7218 u19 19) u83 83),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z7498 u19 19) u83 83),(R u65 Z24 65)⟩,⟨(R Z904 u17 17),Z4614,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1846 98),Z5319,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2485 112),Z6142,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3780,(R (R Z7632 u19 19) u83 83),(R u65 Z232 65)⟩,⟨Z1198,Z4902,Z1198,Z1198⟩,⟨Z2021,Z5454,Z2021,Z2021⟩,⟨Z2833,Z6458,Z2833,Z2833⟩⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,⟨(R u32 Z1424 32),Z4979,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u98 Z2180 98),Z5706,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3050,(R (R Z6735 u19 19) u83 83),Z3050,Z3050⟩⟩,⟨⟨Z611,Z4338,Z611,Z611⟩,⟨(R u96 Z1603 96),Z5078,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2341 77),Z5863,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3260,Z6974,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7543,(R u1 Z92 1)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4702,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1911,Z5347,Z1911,Z1911⟩,⟨(R (R Z2626 u83 83) u116 116),Z6188,(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R u96 Z1235 96),Z4922,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z5544,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z6576,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,Z4130,Z403,Z403⟩,⟨Z1463,Z5001,Z1463,Z1463⟩,⟨Z2227,Z5747,Z2227,Z2227⟩,⟨Z3105,(R (R Z6806 u19 19) u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u77 Z658 77),Z4414,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1644 96),Z5147,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z5954,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,(R (R Z7095 u19 19) u83 83),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z160,Z3660,(R (R Z7571 u19 19) u83 83),Z160⟩,⟨Z1098,Z4745,Z1098,Z1098⟩,⟨(R u118 Z1960 118),Z5369,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2719 113),(R (R Z6352 u19 19) u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3878,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u25 Z1315 25),Z4939,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2084,Z5597,Z2084,Z2084⟩,⟨Z2976,Z6626,Z2976,Z2976⟩⟩,⟨⟨(R Z481 u9 9),Z4206,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1530 32),Z5029,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z5785,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,Z6866,Z3155,Z3155⟩⟩,⟨⟨(R Z695 u13 13),Z4478,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5201,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2410 48),Z6020,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3384,Z7167,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3701,(R (R Z7610 u19 19) u83 83),(R Z189 u66 66)⟩,⟨(R u118 Z1139 118),Z4787,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1996,Z5403,Z1996,Z1996⟩,⟨Z2787,(R (R Z6418 u19 19) u83 83),Z2787,Z2787⟩⟩,⟨⟨Z331,Z4002,Z331,Z331⟩,⟨Z1360,Z4958,Z1360,Z1360⟩,⟨Z2136,Z5668,Z2136,Z2136⟩,⟨(R (R Z3023 u51 51) u57 57),Z6696,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z521 11),Z4270,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨Z1570,Z5057,Z1570,Z1570⟩,⟨Z2307,Z5828,Z2307,Z2307⟩,⟨Z3211,Z6914,Z3211,Z3211⟩⟩,⟨⟨Z777,Z4542,Z777,Z777⟩,⟨Z1800,Z5256,Z1800,Z1800⟩,⟨(R u48 Z2460 48),Z6076,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3434,(R (R Z7223 u19 19) u83 83),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,Z7504,(R u65 Z29 65)⟩,⟨(R (R Z933 u66 66) u114 114),Z4638,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1857 98),Z5332,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2514 113),Z6156,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3824,Z7773,(R u65 Z239 65)⟩,⟨(R u32 Z1203 32),Z4906,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z5496,Z2025,Z2025⟩,⟨Z2837,Z6466,Z2837,Z2837⟩⟩,⟨⟨Z366,Z4082,Z366,Z366⟩,⟨(R u32 Z1431 32),Z4986,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u11 Z2193 11),Z5712,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3074,(R (R Z6751 u19 19) u83 83),Z3074,Z3074⟩⟩,⟨⟨(R Z616 u75 75),Z4358,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1607 96),Z5086,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2350 48),Z5868,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7016 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z7549,(R u65 Z115 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4722,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1922 u97 97),Z5355,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u50 Z2642 50),Z6204,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨(R u96 Z1242 96),Z4926,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z5560,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z6593,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1490 u13 13),Z5009,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2237 u75 75),Z5760,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3121,(R (R (R Z6812 u19 19) u83 83) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u77 Z664 77),Z4430,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1648 96),Z5171,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),Z5962,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,(R (R (R Z7101 u19 19) u83 83) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z164,Z3666,(R (R Z7577 u19 19) u83 83),Z164⟩,⟨Z1116,Z4760,Z1116,Z1116⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5375,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u113 Z2726 113),Z6372,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z306,Z3882,Z306,Z306⟩,⟨Z1347,Z4943,Z1347,Z1347⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5615,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2988,Z6640,Z2988,Z2988⟩⟩,⟨⟨Z497,Z4222,Z497,Z497⟩,⟨(R u32 Z1534 32),Z5035,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z5795,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3164,(R Z6873 u116 116),Z3164,Z3164⟩⟩,⟨⟨(R u77 Z704 77),Z4494,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨Z1765,Z5213,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z6032,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3393,Z7206,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z194,Z3708,(R (R Z7615 u19 19) u83 83),Z194⟩,⟨Z1148,Z4807,Z1148,Z1148⟩,⟨Z2006,Z5409,Z2006,Z2006⟩,⟨Z2807,(R (R (R Z6425 u19 19) u83 83) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z335,Z4018,Z335,Z335⟩,⟨(R u11 Z1379 11),Z4966,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u98 Z2164 98),Z5681,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3030,Z6708,Z3030,Z3030⟩⟩,⟨⟨(R u11 Z532 11),Z4286,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R u32 Z1575 32),Z5061,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2327,Z5833,Z2327,Z2327⟩,⟨Z3233,Z6951,Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4558,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1810,Z5279,Z1810,Z1810⟩,⟨(R u112 Z2473 112),Z6098,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,Z7262,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3557,Z7510,(R u1 Z37 1)⟩,⟨Z1008,Z4662,Z1008,Z1008⟩,⟨Z1873,Z5337,Z1873,Z1873⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6164,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z259,Z3829,Z7832,Z259⟩,⟨(R u32 Z1212 32),Z4910,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2029,Z5513,Z2029,Z2029⟩,⟨(R Z2861 u54 54),Z6480,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z380,Z4098,Z380,Z380⟩,⟨(R u96 Z1445 96),Z4992,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u11 Z2205 11),Z5716,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3081,(R (R Z6793 u19 19) u83 83),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z647 77),Z4382,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1631 32),Z5105,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2360 48),Z5872,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7040 u19 19) u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R Z7555 u116 116),Z141⟩,⟨Z1071,Z4734,Z1071,Z1071⟩,⟨(R Z1948 u54 54),Z5359,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2646,Z6218,Z2646,Z2646⟩⟩,⟨⟨Z287,Z3869,Z287,Z287⟩,⟨Z1250,Z4930,Z1250,Z1250⟩,⟨(R u112 Z2067 112),Z5565,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2957 50),Z6602,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z471,Z4166,Z471,Z471⟩,⟨(R u77 Z1508 77),Z5014,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R Z2241 u75 75),Z5775,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3135,(R (R Z6817 u19 19) u83 83),Z3135,Z3135⟩⟩,⟨⟨(R u77 Z668 77),Z4446,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u96 Z1652 96),Z5192,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),Z5982,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,(R (R Z7106 u19 19) u83 83),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z175,Z3675,(R (R Z7601 u19 19) u83 83),Z175⟩,⟨(R u118 Z1125 118),Z4769,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1977,Z5381,Z1977,Z1977⟩,⟨(R u118 Z2775 118),(R Z6380 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z317,Z3886,Z317,Z317⟩,⟨Z1351,Z4947,Z1351,Z1351⟩,⟨Z2116,Z5649,Z2116,Z2116⟩,⟨(R Z2996 u114 114),Z6648,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z506 u66 66),Z4238,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1548 96),Z5044,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z5813,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,Z6889,Z3181,Z3181⟩⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨(R Z1787 u33 33),Z5227,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2434 112),Z6046,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,Z7212,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3756,(R (R (R Z7620 u19 19) u83 83) u116 116),(R u1 Z206 1)⟩,⟨Z1163,Z4839,Z1163,Z1163⟩,⟨Z2013,Z5413,Z2013,Z2013⟩,⟨Z2819,(R (R Z6434 u19 19) u83 83),Z2819,Z2819⟩⟩,⟨⟨Z344,Z4034,Z344,Z344⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z4970,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2169,Z5692,Z2169,Z2169⟩,⟨Z3037,Z6714,Z3037,Z3037⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z4302,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u32 Z1579 32),Z5068,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,Z5842,Z2333,Z2333⟩,⟨Z3248,(R (R Z6962 u19 19) u83 83),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4578,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1815 u97 97),Z5298,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2477 112),Z6116,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,Z7288,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R (R Z7494 u19 19) u83 83),(R u1 Z4 1)⟩,⟨(R u50 Z896 50),Z4602,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1843,Z5311,Z1843,Z1843⟩,⟨(R u112 Z2482 112),Z6134,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7629 u19 19) u83 83),(R u65 Z226 65)⟩,⟨(R Z1195 u83 83),Z4875,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2018,Z5422,Z2018,Z2018⟩,⟨Z2829,(R (R Z6444 u19 19) u83 83),Z2829,Z2829⟩⟩,⟨⟨Z350,Z4054,Z350,Z350⟩,⟨(R u32 Z1418 32),Z4976,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u98 Z2177 98),Z5700,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3047,Z6729,Z3047,Z3047⟩⟩,⟨⟨Z591,Z4322,Z591,Z591⟩,⟨(R u96 Z1600 96),Z5074,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,Z5859,Z2338,Z2338⟩,⟨Z3253,(R (R Z6968 u19 19) u83 83),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7538,Z88⟩,⟨(R (R Z1037 u83 83) u116 116),Z4686,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5344,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),(R (R Z6182 u19 19) u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3854,Z265,Z265⟩,⟨(R u32 Z1221 32),Z4916,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z5538,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2870 118),Z6570,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z398,Z4118,Z398,Z398⟩,⟨(R u96 Z1456 96),Z4997,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,Z5731,Z2218,Z2218⟩,⟨Z3101,Z6803,Z3101,Z3101⟩⟩,⟨⟨(R u77 Z653 77),Z4402,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1639 32),Z5132,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),Z5919,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,Z7091,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z156,Z3653,Z7566,Z156⟩,⟨Z1093,Z4740,Z1093,Z1093⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5366,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6230,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z295 u66 66),Z3875,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1307,Z4935,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z5581,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2964 50),Z6620,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z478,Z4194,Z478,Z478⟩,⟨(R u32 Z1521 32),Z5020,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),Z5781,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3150,Z6855,Z3150,Z3150⟩⟩,⟨⟨(R Z692 u13 13),Z4466,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1657 96),Z5197,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2407 48),(R Z6006 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,Z7148,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z186,Z3686,(R (R (R Z7606 u19 19) u83 83) u116 116),Z186⟩,⟨(R u118 Z1131 118),Z4776,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1990,Z5396,Z1990,Z1990⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6404 u19 19) u83 83),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z323,Z3990,Z323,Z323⟩,⟨(R Z1357 u89 89),Z4952,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2133 u97 97),Z5665,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3006,(R Z6668 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u11 Z518 11),Z4258,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1559 96),Z5053,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,Z5825,Z2292,Z2292⟩,⟨(R u118 Z3192 118),(R (R Z6904 u19 19) u83 83),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u77 Z765 77),Z4530,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1797,Z5253,Z1797,Z1797⟩,⟨(R u48 Z2456 48),Z6066,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3428,(R (R Z7219 u19 19) u83 83),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z7499 u19 19) u83 83),(R u65 Z25 65)⟩,⟨Z920,Z4618,Z920,Z920⟩,⟨(R u98 Z1848 98),Z5327,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2487 112),(R Z6146 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R Z7675 u116 116),(R u65 Z233 65)⟩,⟨(R Z1199 u83 83),Z4903,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2022,Z5466,Z2022,Z2022⟩,⟨Z2834,Z6460,Z2834,Z2834⟩⟩,⟨⟨Z354,Z4070,Z354,Z354⟩,⟨(R u32 Z1425 32),Z4981,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u98 Z2182 98),Z5707,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3051,Z6739,Z3051,Z3051⟩⟩,⟨⟨(R Z612 u75 75),Z4342,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1604 96),Z5080,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z5864,Z2342,Z2342⟩,⟨Z3261,(R Z6976 u116 116),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3614,Z7544,(R u11 (R u1 Z99 1) 11)⟩,⟨(R Z1041 u116 116),Z4706,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1918 u97 97),Z5349,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2639 50),Z6198,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z271,Z3860,Z271,Z271⟩,⟨(R u96 Z1236 96),Z4923,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z5545,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),(R Z6580 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,⟨Z1466,Z5002,Z1466,Z1466⟩,⟨Z2229,Z5748,Z2229,Z2229⟩,⟨Z3108,(R (R Z6809 u19 19) u83 83),Z3108,Z3108⟩⟩,⟨⟨(R u77 Z659 77),Z4418,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1645 96),Z5154,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z5956,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,(R (R Z7098 u19 19) u83 83),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z161,Z3661,(R (R (R Z7572 u19 19) u83 83) u116 116),Z161⟩,⟨Z1100,Z4746,Z1100,Z1100⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5370,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u113 Z2720 113),Z6356,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u25 Z1316 25),Z4940,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5610,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2982,Z6628,Z2982,Z2982⟩⟩,⟨⟨(R Z483 u9 9),Z4210,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1531 32),Z5030,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z5786,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,(R Z6870 u116 116),Z3156,Z3156⟩⟩,⟨⟨Z697,Z4482,Z697,Z697⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5202,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2411 48),Z6022,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3385,Z7169,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3703,(R (R Z7611 u19 19) u83 83),(R Z190 u66 66)⟩,⟨(R u118 Z1140 118),Z4798,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2001,Z5404,Z2001,Z2001⟩,⟨Z2795,(R (R Z6420 u19 19) u83 83),Z2795,Z2795⟩⟩,⟨⟨Z332,Z4006,Z332,Z332⟩,⟨(R u25 (R u11 Z1363 11) 25),Z4960,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨Z2146,Z5669,Z2146,Z2146⟩,⟨(R (R Z3025 u51 51) u57 57),Z6700,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z522 11),Z4274,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1572,Z5058,Z1572,Z1572⟩,⟨Z2312,Z5830,Z2312,Z2312⟩,⟨Z3222,Z6915,Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4546,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1801,Z5257,Z1801,Z1801⟩,⟨(R u48 Z2465 48),(R Z6078 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,(R (R Z7224 u19 19) u83 83),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3533,Z7505,(R u65 Z31 65)⟩,⟨(R (R Z934 u66 66) u114 114),Z4642,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1859 98),Z5334,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2515 113),Z6158,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3826,Z7792,Z247⟩,⟨(R u32 Z1206 32),Z4907,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2026,Z5498,Z2026,Z2026⟩,⟨Z2838,Z6468,Z2838,Z2838⟩⟩,⟨⟨Z377,Z4086,Z377,Z377⟩,⟨(R u32 Z1432 32),Z4988,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u11 Z2202 11),Z5713,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3075,(R Z6758 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z617,Z4370,Z617,Z617⟩,⟨(R u96 Z1608 96),Z5087,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2351 48),Z5869,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7023 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7550,(R u65 Z118 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4726,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1923 u97 97),Z5356,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u50 Z2643 50),Z6206,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z281,Z3864,Z281,Z281⟩,⟨(R u96 Z1244 96),Z4927,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z5562,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2936 113),Z6594,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4154,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u77 Z1500 77),Z5010,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2238 u75 75),Z5764,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6814 u19 19) u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z665 77),Z4434,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1649 96),Z5182,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z5974,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,(R (R Z7103 u19 19) u83 83),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z165,Z3668,(R (R Z7597 u19 19) u83 83),Z165⟩,⟨(R Z1121 u54 54),Z4762,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u98 Z1968 98),Z5376,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2762 118),Z6374,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨Z1348,Z4944,Z1348,Z1348⟩,⟨Z2110,Z5624,Z2110,Z2110⟩,⟨Z2991,Z6642,Z2991,Z2991⟩⟩,⟨⟨Z498,Z4226,Z498,Z498⟩,⟨(R u32 Z1535 32),Z5036,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z5801,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3165,Z6884,Z3165,Z3165⟩⟩,⟨⟨(R u77 Z705 77),Z4498,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1770,Z5214,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z6034,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,Z7207,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3710,(R (R Z7616 u19 19) u83 83),(R u1 Z195 1)⟩,⟨Z1151,Z4817,Z1151,Z1151⟩,⟨Z2007,Z5410,Z2007,Z2007⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6426 u19 19) u83 83) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4022,Z336,Z336⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4967,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2165,Z5683,Z2165,Z2165⟩,⟨Z3031,Z6710,Z3031,Z3031⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z4290,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u32 Z1576 32),Z5064,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u77 Z2328 77),Z5834,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3234,Z6955,Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4566,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u97 97),Z5286,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2474 112),Z6102,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3454,Z7263,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3559,Z7531,(R u1 Z38 1)⟩,⟨(R Z1014 u19 19),Z4666,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5338,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6166,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z260,Z3830,(R Z7838 u116 116),Z260⟩,⟨(R u32 Z1215 32),Z4911,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z5524,Z2030,Z2030⟩,⟨(R Z2864 u54 54),Z6484,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z383,Z4102,Z383,Z383⟩,⟨(R u96 Z1446 96),Z4993,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u11 Z2207 11),Z5724,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3082,Z6794,Z3082,Z3082⟩⟩,⟨⟨(R u77 Z648 77),Z4386,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1632 32),Z5106,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2361 48),Z5875,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7049,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z147,Z3645,(R Z7556 u116 116),Z147⟩,⟨Z1077,Z4735,Z1077,Z1077⟩,⟨(R (R Z1950 u34 34) u54 54),Z5360,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2647,Z6222,Z2647,Z2647⟩⟩,⟨⟨Z288,Z3870,Z288,Z288⟩,⟨(R u25 Z1255 25),Z4931,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u112 Z2070 112),Z5573,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,Z6604,Z2958,Z2958⟩⟩,⟨⟨Z472,Z4170,Z472,Z472⟩,⟨(R u77 Z1512 77),Z5015,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨Z3138,(R Z6823 u116 116),Z3138,Z3138⟩⟩,⟨⟨(R u77 Z669 77),Z4450,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u96 Z1653 96),Z5193,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),Z5994,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,Z7110,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z176,Z3677,(R (R Z7602 u19 19) u83 83),Z176⟩,⟨Z1126,Z4771,Z1126,Z1126⟩,⟨Z1978,Z5389,Z1978,Z1978⟩,⟨(R u118 Z2776 118),Z6388,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z319,Z3974,Z319,Z319⟩,⟨Z1353,Z4948,Z1353,Z1353⟩,⟨Z2121,Z5652,Z2121,Z2121⟩,⟨(R Z2997 u114 114),Z6650,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),Z4242,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1549 96),Z5046,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z5815,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3182 u54 54),Z6893,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u11 Z741 11),Z4514,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5229,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6048,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3412,Z7213,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3758,(R (R (R Z7621 u19 19) u83 83) u116 116),(R u1 Z207 1)⟩,⟨Z1164,Z4843,Z1164,Z1164⟩,⟨Z2014,Z5414,Z2014,Z2014⟩,⟨Z2820,(R (R Z6436 u19 19) u83 83),Z2820,Z2820⟩⟩,⟨⟨Z346,Z4038,Z346,Z346⟩,⟨(R (R Z1411 u75 75) u83 83),Z4971,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u98 Z2170 98),Z5693,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3038,Z6717,Z3038,Z3038⟩⟩,⟨⟨Z565,Z4306,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5069,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2334 77),Z5849,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3249,(R (R Z6963 u19 19) u83 83),Z3249,Z3249⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4582,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u97 97),Z5299,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2478 112),(R (R Z6118 u19 19) u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3464,Z7290,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3521,(R (R (R Z7495 u19 19) u83 83) u116 116),(R u1 Z8 1)⟩,⟨(R u50 Z898 50),Z4606,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1844 u34 34),Z5312,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2483 112),Z6136,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R (R Z7630 u19 19) u83 83),(R u65 Z227 65)⟩,⟨(R Z1196 u83 83),Z4882,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2019,Z5448,Z2019,Z2019⟩,⟨Z2830,(R (R Z6446 u19 19) u83 83),Z2830,Z2830⟩⟩,⟨⟨Z351,Z4058,Z351,Z351⟩,⟨(R u32 Z1419 32),Z4977,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2178,Z5702,Z2178,Z2178⟩,⟨Z3048,Z6731,Z3048,Z3048⟩⟩,⟨⟨Z605,Z4330,Z605,Z605⟩,⟨(R u96 Z1601 96),Z5075,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2339 77),Z5861,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3254,(R (R Z6969 u19 19) u83 83),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z7539,(R u1 Z89 1)⟩,⟨(R (R Z1038 u83 83) u116 116),Z4690,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1899,Z5345,Z1899,Z1899⟩,⟨(R u113 Z2613 113),(R (R Z6184 u19 19) u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3855,Z267,Z267⟩,⟨(R u96 Z1229 96),Z4920,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z5541,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2876,Z6572,Z2876,Z2876⟩⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,⟨(R u96 Z1457 96),Z4999,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,Z5743,Z2223,Z2223⟩,⟨(R Z3103 u116 116),Z6804,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 Z654 77),Z4406,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1642 32),Z5137,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R Z5930 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7093,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z158,Z3654,(R (R Z7569 u19 19) u83 83),Z158⟩,⟨Z1094,Z4742,Z1094,Z1094⟩,⟨(R u98 Z1957 98),Z5367,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6232,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z296 u66 66),Z3876,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u25 Z1309 25),Z4937,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2079,Z5585,Z2079,Z2079⟩,⟨Z2965,Z6622,Z2965,Z2965⟩⟩,⟨⟨Z479,Z4198,Z479,Z479⟩,⟨(R u32 Z1522 32),Z5023,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z5782,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3152,(R Z6857 u116 116),Z3152,Z3152⟩⟩,⟨⟨(R Z693 u13 13),Z4470,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1658 96),Z5198,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2408 48),(R Z6008 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3372,Z7156,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z187,Z3697,(R (R Z7608 u19 19) u83 83),Z187⟩,⟨(R u118 Z1134 118),Z4778,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1992,Z5397,Z1992,Z1992⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6414 u19 19) u83 83),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z326,Z3994,Z326,Z326⟩,⟨(R Z1358 u89 89),Z4956,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2134 u97 97),Z5666,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3009,(R Z6672 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u11 Z519 11),Z4262,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1560 96),Z5055,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨(R u118 Z3193 118),(R Z6911 u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u77 Z766 77),Z4534,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1798,Z5254,Z1798,Z1798⟩,⟨(R u48 Z2457 48),Z6070,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3430,(R (R Z7220 u19 19) u83 83),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R (R Z7500 u19 19) u83 83),(R u65 Z26 65)⟩,⟨(R Z931 u114 114),Z4626,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1851,Z5328,Z1851,Z1851⟩,⟨(R u113 Z2511 113),(R Z6148 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z3821,(R Z7676 u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1200 u83 83),Z4904,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2023,Z5467,Z2023,Z2023⟩,⟨Z2835,Z6462,Z2835,Z2835⟩⟩,⟨⟨Z359,Z4074,Z359,Z359⟩,⟨(R u32 Z1426 32),Z4983,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2185,Z5710,Z2185,Z2185⟩,⟨Z3052,(R Z6742 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z613 u75 75),Z4346,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1605 96),Z5082,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2348,Z5866,Z2348,Z2348⟩,⟨Z3262,Z6980,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z7545,(R u1 Z101 1)⟩,⟨Z1042,Z4710,Z1042,Z1042⟩,⟨(R Z1919 u97 97),Z5350,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 Z2640 50),Z6200,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨(R u96 Z1238 96),Z4924,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z5547,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z6586,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,⟨Z1481,Z5004,Z1481,Z1481⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨Z3109,(R (R Z6810 u19 19) u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u77 Z660 77),Z4422,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1646 96),Z5156,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),Z5958,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,(R (R Z7099 u19 19) u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z162,Z3663,(R (R Z7575 u19 19) u83 83),Z162⟩,⟨Z1101,Z4751,Z1101,Z1101⟩,⟨(R u98 Z1963 98),Z5371,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2724 113),Z6368,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z302,Z3880,Z302,Z302⟩,⟨(R u25 Z1317 25),Z4941,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5611,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6632 u116 116),Z2984,Z2984⟩⟩,⟨⟨Z492,Z4214,Z492,Z492⟩,⟨(R u32 Z1532 32),Z5031,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z5787,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3157,(R Z6871 u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z702 77),Z4486,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5203,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2428 112),Z6026,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3386,(R (R Z7202 u19 19) u83 83),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3704,(R (R (R Z7612 u19 19) u83 83) u116 116),(R Z191 u66 66)⟩,⟨(R u118 Z1141 118),Z4799,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2002,Z5405,Z2002,Z2002⟩,⟨Z2796,(R (R Z6422 u19 19) u83 83),Z2796,Z2796⟩⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,⟨(R u25 (R u11 Z1372 11) 25),Z4961,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨(R Z2158 u34 34),Z5671,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3026,Z6704,Z3026,Z3026⟩⟩,⟨⟨(R u11 Z530 11),Z4278,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1573 32),Z5059,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2318 u13 13),Z5831,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3228,(R (R Z6946 u19 19) u83 83),Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4550,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1808,Z5262,Z1808,Z1808⟩,⟨(R u48 Z2471 48),(R Z6080 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,(R (R Z7225 u19 19) u83 83),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3542,(R Z7506 u116 116),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z989,Z4646,Z989,Z989⟩,⟨(R Z1869 u116 116),Z5335,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2517 113),Z6160,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z249,Z3827,Z7794,Z249⟩,⟨(R u32 Z1209 32),Z4908,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z5505,Z2027,Z2027⟩,⟨Z2839,(R Z6472 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z378,Z4090,Z378,Z378⟩,⟨(R u96 Z1440 96),Z4990,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,Z5714,Z2203,Z2203⟩,⟨Z3077,Z6760,Z3077,Z3077⟩⟩,⟨⟨(R u77 Z645 77),Z4374,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1624,Z5092,Z1624,Z1624⟩,⟨(R u48 Z2352 48),Z5870,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7025 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7551,(R u65 Z127 65)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4730,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1924,Z5357,Z1924,Z1924⟩,⟨(R u50 Z2644 50),Z6208,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z282,Z3866,Z282,Z282⟩,⟨(R u96 Z1245 96),Z4928,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z5563,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2942 u89 89),Z6596,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,⟨(R u77 Z1502 77),Z5011,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2239 u75 75),Z5767,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6815 u19 19) u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z666 77),Z4438,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u96 Z1650 96),Z5189,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),(R (R Z5977 u19 19) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,(R (R Z7104 u19 19) u83 83),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z172,Z3670,(R (R Z7598 u19 19) u83 83),Z172⟩,⟨Z1122,Z4767,Z1122,Z1122⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5379,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2770 118),Z6376,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨Z1349,Z4945,Z1349,Z1349⟩,⟨Z2113,Z5642,Z2113,Z2113⟩,⟨(R Z2993 u114 114),Z6644,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z501,Z4230,Z501,Z501⟩,⟨(R u96 Z1546 96),Z5041,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z5803,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3179 u54 54),Z6887,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u77 Z706 77),Z4502,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1783,Z5216,Z1783,Z1783⟩,⟨(R u112 Z2432 112),Z6035,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,Z7208,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3733,(R (R Z7617 u19 19) u83 83),(R u1 Z200 1)⟩,⟨Z1152,Z4818,Z1152,Z1152⟩,⟨Z2009,Z5411,Z2009,Z2009⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6428 u19 19) u83 83) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z341,Z4026,Z341,Z341⟩,⟨(R (R Z1408 u83 83) u89 89),Z4968,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2166,Z5684,Z2166,Z2166⟩,⟨Z3032,Z6712,Z3032,Z3032⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z4294,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u32 Z1577 32),Z5065,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,Z5836,Z2329,Z2329⟩,⟨Z3235,Z6957,Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4570,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1813 u97 97),Z5292,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2475 112),Z6114,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3455,Z7276,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3560,Z7532,(R u1 Z40 1)⟩,⟨Z1027,Z4674,Z1027,Z1027⟩,⟨(R Z1893 u33 33),Z5339,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6168,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z261,Z3831,(R Z7840 u116 116),Z261⟩,⟨(R u32 Z1216 32),Z4912,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z5526,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2865,Z6486,Z2865,Z2865⟩⟩,⟨⟨Z385,Z4106,Z385,Z385⟩,⟨(R u96 Z1450 96),Z4994,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u11 Z2208 11),Z5727,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3088,Z6797,Z3088,Z3088⟩⟩,⟨⟨(R u77 Z650 77),Z4390,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1633 32),Z5107,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2362 48),Z5879,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7082 u19 19) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z152,Z3647,Z7562,Z152⟩,⟨Z1083,Z4736,Z1083,Z1083⟩,⟨(R u98 Z1951 98),Z5362,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2648,Z6224,Z2648,Z2648⟩⟩,⟨⟨Z289,Z3871,Z289,Z289⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4932,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2071 112),Z5574,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R Z6608 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z473,Z4178,Z473,Z473⟩,⟨(R Z1514 u89 89),Z5016,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2243 48),Z5778,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z6827,Z3141,Z3141⟩⟩,⟨⟨(R u77 Z670 77),Z4454,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u96 Z1654 96),Z5194,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),Z5998,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,Z7114,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z177,Z3680,(R (R Z7603 u19 19) u83 83),Z177⟩,⟨Z1127,Z4772,Z1127,Z1127⟩,⟨Z1981,Z5390,Z1981,Z1981⟩,⟨(R u118 Z2780 118),Z6390,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z320,Z3978,Z320,Z320⟩,⟨(R Z1354 u89 89),Z4949,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2122,Z5658,Z2122,Z2122⟩,⟨(R Z2998 u114 114),Z6652,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z509 u66 66),Z4246,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1556 96),Z5047,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z5816,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3184 u54 54),Z6897,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u11 Z742 11),Z4518,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5239,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z6050 u19 19) u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3417,Z7214,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3759,(R (R (R Z7622 u19 19) u83 83) u116 116),(R u1 Z213 1)⟩,⟨Z1172,Z4848,Z1172,Z1172⟩,⟨Z2015,Z5415,Z2015,Z2015⟩,⟨Z2821,(R (R Z6438 u19 19) u83 83),Z2821,Z2821⟩⟩,⟨⟨Z347,Z4042,Z347,Z347⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z4972,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u98 Z2171 98),Z5694,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3042,(R (R Z6718 u19 19) u83 83),Z3042,Z3042⟩⟩,⟨⟨(R u11 Z567 11),Z4310,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1581 32),Z5070,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z5851,Z2335,Z2335⟩,⟨Z3250,(R (R Z6964 u19 19) u83 83),Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4586,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5300,Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R (R Z6120 u19 19) u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3465,(R (R Z7489 u19 19) u83 83),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3522,(R (R Z7497 u19 19) u83 83),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u50 Z901 50),Z4610,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 Z1845 98),Z5317,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2484 112),Z6138,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z3764,(R (R Z7631 u19 19) u83 83),(R u77 (R u65 Z231 65) 77)⟩,⟨(R Z1197 u83 83),Z4900,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2020,Z5453,Z2020,Z2020⟩,⟨Z2832,(R (R Z6448 u19 19) u83 83),Z2832,Z2832⟩⟩,⟨⟨Z352,Z4062,Z352,Z352⟩,⟨(R u32 Z1420 32),Z4978,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u98 Z2179 98),Z5704,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3049,Z6734,Z3049,Z3049⟩⟩,⟨⟨Z606,Z4334,Z606,Z606⟩,⟨(R u96 Z1602 96),Z5076,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u77 Z2340 77),Z5862,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3256,(R (R Z6970 u19 19) u83 83),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3595,(R Z7540 u116 116),(R u11 (R u1 Z90 1) 11)⟩,⟨(R (R Z1039 u83 83) u116 116),Z4694,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1905,Z5346,Z1905,Z1905⟩,⟨(R u113 Z2615 113),Z6186,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z268,Z3856,Z268,Z268⟩,⟨(R u96 Z1232 96),Z4921,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z5543,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2891 u116 116),Z6574,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z401,Z4126,Z401,Z401⟩,⟨(R u96 Z1458 96),Z5000,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z5744,Z2226,Z2226⟩,⟨(R Z3104 u116 116),Z6805,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u77 Z656 77),Z4410,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1643 96),Z5138,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),Z5942,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7094,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3656,(R (R Z7570 u19 19) u83 83),Z159⟩,⟨Z1095,Z4743,Z1095,Z1095⟩,⟨(R u118 Z1958 118),Z5368,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u113 Z2718 113),(R (R Z6350 u19 19) u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3877,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u25 Z1312 25),Z4938,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨Z2973,Z6624,Z2973,Z2973⟩⟩,⟨⟨(R Z480 u9 9),Z4202,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1523 32),Z5028,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z5784,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3153,(R Z6863 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z694 u13 13),Z4474,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u98 Z1749 98),Z5200,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2409 48),Z6018,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3375,(R Z7159 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3699,(R (R Z7609 u19 19) u83 83),(R Z188 u66 66)⟩,⟨(R u118 Z1137 118),Z4779,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1993,Z5402,Z1993,Z1993⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6416 u19 19) u83 83),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z330,Z3998,Z330,Z330⟩,⟨Z1359,Z4957,Z1359,Z1359⟩,⟨(R Z2135 u97 97),Z5667,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u11 Z520 11),Z4266,(R u11 Z520 11),(R u11 Z520 11)⟩,⟨(R u96 Z1561 96),Z5056,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2306,Z5827,Z2306,Z2306⟩,⟨Z3207,Z6913,Z3207,Z3207⟩⟩,⟨⟨(R Z775 u75 75),Z4538,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1799,Z5255,Z1799,Z1799⟩,⟨(R u48 Z2459 48),Z6074,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3433,(R (R (R Z7221 u19 19) u83 83) u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,Z7503,(R u65 Z28 65)⟩,⟨(R (R Z932 u66 66) u114 114),Z4634,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1853,Z5330,Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3823,Z7685,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1201,Z4905,Z1201,Z1201⟩,⟨Z2024,Z5470,Z2024,Z2024⟩,⟨Z2836,Z6464,Z2836,Z2836⟩⟩,⟨⟨Z360,Z4078,Z360,Z360⟩,⟨(R u32 Z1430 32),Z4985,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z5711,Z2189,Z2189⟩,⟨Z3054,Z6750,Z3054,Z3054⟩⟩,⟨⟨(R Z614 u75 75),Z4354,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1606 96),Z5085,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2349 48),Z5867,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7007,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3616,(R Z7546 u116 116),(R u11 (R u1 Z103 1) 11)⟩,⟨Z1044,Z4718,Z1044,Z1044⟩,⟨(R Z1920 u97 97),Z5353,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u50 Z2641 50),Z6202,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z276,Z3862,Z276,Z276⟩,⟨(R u96 Z1241 96),Z4925,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z5550,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z6592,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4142,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u25 Z1484 25),Z5006,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨Z2236,Z5751,Z2236,Z2236⟩,⟨Z3115,(R (R Z6811 u19 19) u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z663 77),Z4426,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1647 96),Z5164,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),Z5960,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,(R (R Z7100 u19 19) u83 83),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z163,Z3665,(R (R Z7576 u19 19) u83 83),Z163⟩,⟨Z1103,Z4754,Z1103,Z1103⟩,⟨(R u118 Z1966 118),Z5372,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2725 113),Z6370,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨Z1333,Z4942,Z1333,Z1333⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5612,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6638,Z2985,Z2985⟩⟩,⟨⟨Z495,Z4218,Z495,Z495⟩,⟨(R u32 Z1533 32),Z5033,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z5788,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R Z6872 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z703 77),Z4490,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5205,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),Z6030,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3392,Z7203,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3706,(R (R Z7614 u19 19) u83 83),(R Z193 u66 66)⟩,⟨Z1142,Z4805,Z1142,Z1142⟩,⟨Z2004,Z5407,Z2004,Z2004⟩,⟨Z2797,(R (R Z6424 u19 19) u83 83),Z2797,Z2797⟩⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,⟨(R u25 (R u11 Z1376 11) 25),Z4965,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R Z2162 u34 34),Z5679,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3028,Z6706,Z3028,Z3028⟩⟩,⟨⟨(R u11 Z531 11),Z4282,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1574 32),Z5060,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2319 u13 13),Z5832,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3232,Z6947,Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4554,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1809,Z5277,Z1809,Z1809⟩,⟨(R u112 Z2472 112),Z6092,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,(R (R Z7226 u19 19) u83 83),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3555,Z7509,(R u1 Z36 1)⟩,⟨Z1005,Z4650,Z1005,Z1005⟩,⟨Z1871,Z5336,Z1871,Z1871⟩,⟨(R u113 Z2519 113),Z6162,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z258,Z3828,Z7830,Z258⟩,⟨(R u32 Z1210 32),Z4909,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z5508,Z2028,Z2028⟩,⟨Z2840,Z6478,Z2840,Z2840⟩⟩,⟨⟨Z379,Z4094,Z379,Z379⟩,⟨(R u96 Z1444 96),Z4991,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u11 Z2204 11),Z5715,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3078,Z6761,Z3078,Z3078⟩⟩,⟨⟨(R u77 Z646 77),Z4378,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1627 32),Z5096,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z5871,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7039,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z3620,(R Z7553 u116 116),(R (R Z139 u75 75) u83 83)⟩,⟨Z1070,Z4733,Z1070,Z1070⟩,⟨(R Z1946 u34 34),Z5358,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2645,(R Z6212 u116 116),Z2645,Z2645⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨(R u96 Z1247 96),Z4929,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z5564,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,Z6600,Z2946,Z2946⟩⟩,⟨⟨Z470,Z4162,Z470,Z470⟩,⟨(R u77 Z1506 77),Z5013,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R Z2240 u75 75),Z5774,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3134,(R (R Z6816 u19 19) u83 83),Z3134,Z3134⟩⟩,⟨⟨(R u77 Z667 77),Z4442,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1651 96),Z5191,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2401,(R (R Z5978 u19 19) u83 83),Z2401,Z2401⟩,⟨Z3333,(R (R Z7105 u19 19) u83 83),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z174,Z3672,(R (R (R Z7599 u19 19) u83 83) u116 116),Z174⟩,⟨Z1124,Z4768,Z1124,Z1124⟩,⟨(R u118 Z1970 118),Z5380,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2774 118),(R Z6378 u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z310,Z3885,Z310,Z310⟩,⟨Z1350,Z4946,Z1350,Z1350⟩,⟨Z2115,Z5647,Z2115,Z2115⟩,⟨(R Z2994 u114 114),Z6646,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z504,Z4234,Z504,Z504⟩,⟨(R u96 Z1547 96),Z5042,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z5806,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3180 u54 54),(R (R Z6888 u19 19) u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z723,Z4506,Z723,Z723⟩,⟨(R (R Z1786 u33 33) u51 51),Z5225,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6036,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,Z7211,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,(R (R (R Z7619 u19 19) u83 83) u116 116),(R u1 Z201 1)⟩,⟨Z1162,Z4820,Z1162,Z1162⟩,⟨Z2010,Z5412,Z2010,Z2010⟩,⟨Z2818,(R (R Z6433 u19 19) u83 83),Z2818,Z2818⟩⟩,⟨⟨Z343,Z4030,Z343,Z343⟩,⟨(R (R Z1409 u75 75) u89 89),Z4969,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u98 Z2167 98),Z5686,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3035,Z6713,Z3035,Z3035⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z4298,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u32 Z1578 32),Z5067,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2330 77),Z5837,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3236,(R (R Z6959 u19 19) u83 83),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4574,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1814 u97 97),Z5293,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2476 112),Z6115,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3456,(R Z7280 u116 116),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3561,Z7536,(R u1 Z41 1)⟩,⟨Z1029,Z4678,Z1029,Z1029⟩,⟨(R (R Z1894 u33 33) u53 53),Z5340,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6178,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z262,Z3832,Z7852,Z262⟩,⟨(R u32 Z1218 32),Z4913,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5529,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2866 u54 54),Z6488,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,⟨(R u96 Z1451 96),Z4995,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u11 Z2209 11),Z5728,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3094,Z6798,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z651 77),Z4394,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1634 32),Z5114,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2363 48),Z5883,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7083,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z153,Z3649,Z7564,Z153⟩,⟨Z1090,Z4737,Z1090,Z1090⟩,⟨Z1954,Z5363,Z1954,Z1954⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6226,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4933,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u112 Z2073 112),Z5576,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2961 50),Z6614,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z474,Z4182,Z474,Z474⟩,⟨Z1519,Z5018,Z1519,Z1519⟩,⟨(R u48 Z2247 48),Z5779,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3144,(R Z6850 u116 116),Z3144,Z3144⟩⟩,⟨⟨Z671,Z4458,Z671,Z671⟩,⟨(R u96 Z1655 96),Z5195,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),Z6002,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,Z7141,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z184,Z3682,(R (R Z7604 u19 19) u83 83),Z184⟩,⟨(R u118 Z1128 118),Z4774,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1988,Z5391,Z1988,Z1988⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6392,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z321,Z3982,Z321,Z321⟩,⟨(R Z1355 u89 89),Z4950,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2130 u97 97),Z5661,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2999,(R Z6660 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u66 66),Z4250,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1557 96),Z5048,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z5823,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3189 118),Z6899,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z748 u13 13),Z4522,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5240,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R (R Z6052 u19 19) u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3424,(R (R Z7215 u19 19) u83 83),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3760,(R (R Z7627 u19 19) u83 83),(R u65 Z221 65)⟩,⟨Z1184,Z4868,Z1184,Z1184⟩,⟨Z2016,Z5416,Z2016,Z2016⟩,⟨Z2822,(R (R Z6440 u19 19) u83 83),Z2822,Z2822⟩⟩,⟨⟨Z348,Z4046,Z348,Z348⟩,⟨Z1413,Z4973,Z1413,Z1413⟩,⟨Z2172,Z5695,Z2172,Z2172⟩,⟨Z3044,(R Z6725 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u11 Z568 11),Z4314,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u32 Z1582 32),Z5071,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2336 77),Z5852,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3251,(R (R (R Z6965 u19 19) u83 83) u116 116),Z3251,Z3251⟩⟩,⟨⟨Z883,Z4594,Z883,Z883⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z6122,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3488,(R (R Z7492 u19 19) u83 83),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39271 ok39271)
