import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s18334 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 945833992576573454) (lf 90119) (lf 90119)) (node (lf 137451571470490) (lf 130851950936086) (lf 137451571470490) (lf 137451571470490)) (lf 14832853205) (lf 3285391)) (node (node (lf 81605370723245044522893318) (lf 1125974681821003784) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12027664488512367419398) (lf 108862791794726) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16846282987) (lf 9298239956233342550032)) (node (node (lf 85837127663781805736230924) (lf 7748515293456293724172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695823) (lf 130857722298476) (lf 1695823) (lf 1695823)) (lf 14020102025499227553884) (lf 7600959364060951412764)) (node (node (lf 130304812884109) (lf 882783600209592334) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916693) (lf 8707809069770579001418) (lf 14295916693) (lf 14295916693)) (lf 3178789) (lf 8855392010868080934952))) (node (node (node (lf 4764803079) (lf 5534653800828964536328) (lf 4764803079) (lf 4764803079)) (node (lf 1564735) (lf 8560235088593331830806) (lf 1564735) (lf 1564735)) (lf 6375989279) (lf 3416479)) (node (node (lf 1220629) (lf 9224416946743304585224) (lf 1220629) (lf 1220629)) (node (lf 57729259970569) (lf 8707755006783841157158) (lf 57729259970569) (lf 57729259970569)) (lf 62129856700463) (lf 8855193843688383250456)) (node (node (lf 8191075032088930599054) (lf 8781695091172493295628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 113813078204559) (lf 1044943972181000242) (lf 113813078204559) (lf 113813078204559)) (lf 1056889) (lf 9298239962830412316700)) (node (node (lf 3288719401) (lf 7305586274501646270484) (lf 3288719401) (lf 3288719401)) (node (lf 8191327264458147414166) (lf 9224435013918372233320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424567) (lf 7896134300734210031662))) (node (node (node (lf 13490135177) (lf 82472499068936) (lf 13490135177) (lf 13490135177)) (node (lf 17114325167) (lf 137449289236506) (lf 17114325167) (lf 17114325167)) (lf 1827037) (lf 7600743184681767469072)) (node (node (lf 100615985504407) (lf 7748308127873434304524) (lf 100615985504407) (lf 100615985504407)) (node (lf 1663051) (lf 966706) (lf 1663051) (lf 1663051)) (lf 132507057856689) (lf 7896161310237346398232)) (node (node (lf 12148121765) (lf 675618017350172686) (lf 12148121765) (lf 12148121765)) (node (lf 14027448521) (lf 1071984262045827122) (lf 14027448521) (lf 14027448521)) (lf 3514795) (lf 7600959365160463040542)) (node (node (lf 29140480991253) (lf 9933078548) (lf 29140480991253) (lf 29140480991253)) (lf 16711885013) (lf 3260743) (lf 9298113876334496874550))) (node (node (node (lf 42334217707533) (lf 108860778528776) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105529) (lf 108862657576996) (lf 2105529) (lf 2105529)) (lf 1908841) (lf 7895963147455695224848)) (node (node (lf 7969822190145161576584) (lf 108861046964236) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 59928551661581) (lf 137452242026566) (lf 59928551661581) (lf 59928551661581)) (lf 8523800631) (lf 7822176177757792567324)) (node (node (lf 97318121824421) (lf 129751902421006) (lf 97318121824421) (lf 97318121824421)) (node (lf 14363033811) (lf 1062957272118689860) (lf 14363033811) (lf 14363033811)) (lf 3277077) (lf 7379517376979811090472)) (node (node (lf 3825655849) (lf 84672461881366) (lf 3825655849) (lf 3825655849)) (lf 138003676356819) (lf 3490133) (lf 7896134317226884448332)))) (node (node (node (node (lf 1351817) (lf 1318962) (lf 1351817) (lf 1351817)) (node (lf 8389107765) (lf 909809593067388950) (lf 8389107765) (lf 8389107765)) (lf 14832804045) (lf 3408241)) (node (node (lf 113260302041231) (lf 7748524298456525225992) (lf 113260302041231) (lf 113260302041231)) (node (lf 118211393167559) (lf 11141038118) (lf 118211393167559) (lf 118211393167559)) (lf 1941613) (lf 7895909108658213191704)) (node (node (lf 8117414157133615939732) (lf 8560181039900245147660) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 43435743043599) (lf 137454926381166) (lf 43435743043599) (lf 43435743043599)) (lf 16980599021) (lf 9298059818845317169180)) (node (node (lf 1433647) (lf 7748542316153569624078) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 1044946172144058442) (lf 65426781003847) (lf 65426781003847)) (lf 3309861) (lf 9298122875837170237480))) (node (node (node (lf 2617434119) (lf 5534662808028219293704) (lf 2617434119) (lf 2617434119)) (node (lf 8523341879) (lf 1062931983351250966) (lf 8523341879) (lf 8523341879)) (lf 17114587355) (lf 3539325)) (node (node (lf 1243039680132513813) (lf 78074720927756) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 128106595147973) (lf 8781695105466144456742) (lf 128106595147973) (lf 128106595147973)) (lf 132507192058063) (lf 7379517368183718068248)) (node (node (lf 270365) (lf 1125976880844816396) (lf 270365) (lf 270365)) (node (lf 131406606491791) (lf 1126008766681628722) (lf 131406606491791) (lf 131406606491791)) (lf 2105593) (lf 6715371534432717832222)) (node (node (lf 7583703081) (lf 7305649324896429572116) (lf 7583703081) (lf 7583703081)) (node (lf 5973401673) (lf 1126029657402949740) (lf 5973401673) (lf 5973401673)) (lf 3440961) (lf 9298113871936450363438))) (node (node (node (lf 1006739467) (lf 8707538817509052563464) (lf 1006739467) (lf 1006739467)) (node (lf 1056825) (lf 909811795043631130) (lf 1056825) (lf 1056825)) (lf 1810641) (lf 6198808649475800924176)) (node (node (lf 117659959230615) (lf 84671790792716) (lf 117659959230615) (lf 117659959230615)) (node (lf 1486237360290619402) (lf 115461874925636) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1007735) (lf 9298122867041077215256)) (node (node (lf 1324083581899038726) (lf 8781388847497343172622) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14027432081) (lf 129750291808306) (lf 14027432081) (lf 14027432081)) (lf 3293449) (lf 7896161313535881281566)) (node (node (lf 12148056213) (lf 1071938082557018132) (lf 12148056213) (lf 12148056213)) (lf 16711884953) (lf 3539273) (lf 7896107285733515526202))) (node (node (node (lf 10537279629) (lf 129751499767816) (lf 10537279629) (lf 10537279629)) (node (lf 1459212463857270853) (lf 130852890460196) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1621361843598065704) (lf 9297942718657935556624)) (node (node (lf 10404369013426366930954) (lf 129751768203276) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 130305886871749) (lf 130855440597066) (lf 130305886871749) (lf 130305886871749)) (lf 16712016089) (lf 7895981168451274506268)) (node (node (lf 128105521160359) (lf 882783596854001678) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734814781461) (lf 8560199086184591867974) (lf 46734814781461) (lf 46734814781461)) (lf 3293463) (lf 9297978760649094119464)) (node (node (lf 12416639157) (lf 91269531746326) (lf 12416639157) (lf 12416639157)) (lf 138003407855819) (lf 3318163) (lf 9371909873022863589454)))) (node (node (node (node (lf 1613965) (lf 14093918290) (lf 1613965) (lf 1613965)) (node (lf 12685107381) (lf 1071939182068645910) (lf 12685107381) (lf 12685107381)) (lf 16980353181) (lf 3539313)) (node (node (lf 9346855575561) (lf 891787500929466376) (lf 9346855575561) (lf 9346855575561)) (node (lf 126457663258823) (lf 909818389160411174) (lf 126457663258823) (lf 126457663258823)) (lf 1639378441399271468) (lf 6862900447727854010392)) (node (node (lf 17044242358287) (lf 7748542315054057996300) (lf 17044242358287) (lf 17044242358287)) (node (lf 100949364644900102929465358) (lf 945863679390810162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 115457138711704186097745982) (lf 8855364982673246896156)) (node (node (lf 105015105872015) (lf 945833994992893966) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748167) (lf 1126010965705277514) (lf 119311441748167) (lf 119311441748167)) (lf 3227943) (lf 9372080988917983051816))) (node (node (node (lf 22541666230281) (lf 7231763262812585050120) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819325111) (lf 10335174682) (lf 12819325111) (lf 12819325111)) (lf 14967038111) (lf 3441023)) (node (node (lf 1237015) (lf 8707502790911056789516) (lf 1237015) (lf 1237015)) (node (lf 119310502125705) (lf 1125991174495977510) (lf 119310502125705) (lf 119310502125705)) (lf 62129856946281) (lf 7600959361861928157208)) (node (node (lf 1319069) (lf 7453151216593801478158) (lf 1319069) (lf 1319069)) (node (lf 5436465225) (lf 1071967769371164722) (lf 5436465225) (lf 5436465225)) (lf 3227907) (lf 7895963155152276619294)) (node (node (lf 16174686383) (lf 9932521492) (lf 16174686383) (lf 16174686383)) (lf 5973385241) (lf 3178821) (lf 9298239972726016966702))) (node (node (node (lf 5033287691) (lf 6125057697579801018376) (lf 5033287691) (lf 5033287691)) (node (lf 1564861) (lf 1125984577426210842) (lf 1564861) (lf 1564861)) (lf 1917158) (lf 7895909104260166680592)) (node (node (lf 13745439023113) (lf 738667312621846540) (lf 13745439023113) (lf 13745439023113)) (node (lf 128656686547147) (lf 13154304068) (lf 128656686547147) (lf 128656686547147)) (lf 1007667) (lf 7600770212876601507868)) (node (node (lf 126456052383911) (lf 8781397854696597929998) (lf 126456052383911) (lf 126456052383911)) (node (lf 8855378520966094717072) (lf 7748524331441874059332) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293453) (lf 9371909846634584522782)) (node (node (lf 65424633258023) (lf 7748524305053594992660) (lf 65424633258023) (lf 65424633258023)) (lf 50033349713947) (lf 3293515) (lf 9298086864632337252424))) (node (node (node (lf 13758734477) (lf 882780298319118344) (lf 13758734477) (lf 13758734477)) (node (lf 117111747322053) (lf 90167872733220) (lf 117111747322053) (lf 117111747322053)) (lf 1117024664621465800) (lf 7896107262643771342864)) (node (node (lf 119857371906203) (lf 882782497342373900) (lf 119857371906203) (lf 119857371906203)) (node (lf 130306155323589) (lf 129756465823826) (lf 130306155323589) (lf 130306155323589)) (lf 139105067163867) (lf 9297942725255005323292)) (node (node (lf 59926672416805) (lf 1044913185855258638) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200348022960848916) (lf 8560235114981610897478) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3244315) (lf 8855337967672552390696)) (node (node (lf 16711622837) (lf 7748380190965030502422) (lf 16711622837) (lf 16711622837)) (lf 8191345281055680184474) (lf 3473761) (lf 9371909876321398472788)))) (node (node (node (node (lf 882795696851353736) (lf 945864778902454305) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 12685058205) (lf 882787998256103446) (lf 12685058205) (lf 12685058205)) (lf 6376054863) (lf 3187075)) (node (node (lf 114908697059469) (lf 909801899438981128) (lf 114908697059469) (lf 114908697059469)) (node (lf 44535120453701) (lf 91267384360998) (lf 44535120453701) (lf 44535120453701)) (lf 1080994218401956012) (lf 9297870665461944008728)) (node (node (lf 105014031999119) (lf 8560235083095773691916) (lf 105014031999119) (lf 105014031999119)) (node (lf 131405666967751) (lf 107760058925106) (lf 131405666967751) (lf 131405666967751)) (lf 1153061709118423230) (lf 9371900838335818137628)) (node (node (lf 1071961176731410574) (lf 1125977980356444174) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976631447) (lf 1071972167954841682) (lf 122609976631447) (lf 122609976631447)) (lf 3457321) (lf 7600959373956556062766))) (node (node (node (lf 9740061028098951421958) (lf 5534689829625983565832) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12819292335) (lf 127553684439066) (lf 12819292335) (lf 12819292335)) (lf 778329) (lf 5756068777307456864272)) (node (node (lf 47832447049751) (lf 7453151215494289850380) (lf 47832447049751) (lf 47832447049751)) (node (lf 8560262142083443769540) (lf 14093533234) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192107241) (lf 9298059816646293913624)) (node (node (lf 160531650773029) (lf 6124994650483552600078) (lf 160531650773029) (lf 160531650773029)) (node (lf 7583965257) (lf 1071972167417741362) (lf 7583965257) (lf 7583965257)) (lf 3318163) (lf 7379517371482252951582)) (node (node (lf 16174686377) (lf 115458653700116) (lf 16174686377) (lf 16174686377)) (lf 14564384969) (lf 3342661) (lf 9298086854736732602422))) (node (node (node (lf 42332338626571) (lf 8781397851398063046664) (lf 42332338626571) (lf 42332338626571)) (node (lf 1548473) (lf 8781397866791225835556) (lf 1548473) (lf 1548473)) (lf 16040911047) (lf 7379409277394614468624)) (node (node (lf 101715094462601) (lf 7305658327697637818380) (lf 101715094462601) (lf 101715094462601)) (node (lf 59928551710789) (lf 127556637229126) (lf 59928551710789) (lf 59928551710789)) (lf 16913465524) (lf 9371657643955939688476)) (node (node (lf 57727112241161) (lf 108861181181966) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 8560235113882099269700) (lf 6107619411) (lf 6107619411)) (lf 3457297) (lf 7379481348182792060968)) (node (node (lf 101717107859607) (lf 909808496508747796) (lf 101717107859607) (lf 101717107859607)) (lf 138003542139091) (lf 3375445) (lf 8855401035659521736776))) (node (node (node (lf 25840603766799) (lf 1044909887320375304) (lf 25840603766799) (lf 25840603766799)) (node (lf 47834058006599) (lf 1071946879187402788) (lf 47834058006599) (lf 47834058006599)) (lf 1117024664621220008) (lf 9298086833846011674640)) (node (node (lf 15944730714125) (lf 1062926485121548300) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707800064226900869260) (lf 129757942218856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1144052860663447738) (lf 7896026204447548293148)) (node (node (lf 130304007577765) (lf 1125977980355887118) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785989) (lf 1062958371630317638) (lf 121510330785989) (lf 121510330785989)) (lf 3490077) (lf 8855364989270316662824)) (node (node (lf 138001394393243) (lf 108861718052886) (lf 138001394393243) (lf 138001394393243)) (lf 8389369941) (lf 3178857) (lf 9298239994716249522262))))) (node (node (node (node (node (lf 17314168838) (lf 945833995731091470) (lf 17314168838) (lf 17314168838)) (node (lf 137451705688218) (lf 10067296278) (lf 137451705688218) (lf 137451705688218)) (lf 14832853197) (lf 3309935)) (node (node (lf 96217938927759) (lf 7305793433487435923464) (lf 96217938927759) (lf 96217938927759)) (node (lf 1468216364308684806) (lf 127554489745446) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16040943819) (lf 5829873772398985314328)) (node (node (lf 86322065875085) (lf 882782500697964556) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535523139599) (lf 15838658668) (lf 44535523139599) (lf 44535523139599)) (lf 14020102025499227422780) (lf 7822320292945868685340)) (node (node (lf 846773498580074636) (lf 7453376396575170412558) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832803989) (lf 8781596046065551425610) (lf 14832803989) (lf 14832803989)) (lf 3195173) (lf 9298113868637915480104))) (node (node (node (lf 1543626759) (lf 6124949611188743929864) (lf 1543626759) (lf 1543626759)) (node (lf 8523341883) (lf 945838393039405078) (lf 8523341883) (lf 8523341883)) (lf 8523603999) (lf 3441021)) (node (node (lf 29139004497941) (lf 1062924286769856520) (lf 29139004497941) (lf 29139004497941)) (node (lf 99135754527527676485877768) (lf 8781541983078813581350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826438094895) (lf 9297915701458217795608)) (node (node (lf 8191210140627843104918) (lf 8781713105571002810380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 122609439694991) (lf 1062958370958917682) (lf 122609439694991) (lf 122609439694991)) (lf 1056881) (lf 9372026939125384740892)) (node (node (lf 7583703087) (lf 7748308132271480815636) (lf 7583703087) (lf 7583703087)) (node (lf 999917878962077846) (lf 1071984262582747240) (lf 999917878962077846) (lf 999917878962077846)) (lf 3350935) (lf 9298086850338686091310))) (node (node (node (lf 13490266249) (lf 675614714251886600) (lf 13490266249) (lf 13490266249)) (node (lf 17114325151) (lf 909811792090644506) (lf 17114325151) (lf 17114325151)) (lf 1827033) (lf 7822104113566684741648)) (node (node (lf 118208171548823) (lf 8707538819708075819020) (lf 118208171548823) (lf 118208171548823)) (node (lf 12175256455500821782538) (lf 16778215474) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 9445818464107210014896) (lf 8855392002071987912728)) (node (node (lf 98967590600869) (lf 84671925010446) (lf 98967590600869) (lf 98967590600869)) (node (lf 16174948559) (lf 127551268519986) (lf 16174948559) (lf 16174948559)) (lf 3547567) (lf 7822320294045380313118)) (node (node (lf 33538661720085) (lf 137448886583316) (lf 33538661720085) (lf 33538661720085)) (lf 14564368537) (lf 3293511) (lf 9371900852629469298742))) (node (node (node (lf 9887797112474236461066) (lf 111059801817096) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 2105521) (lf 111061680865316) (lf 2105521) (lf 2105521)) (lf 62129453998121) (lf 8855193839290336739344)) (node (node (lf 7969822190145161560200) (lf 111060070252556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 114912724082885) (lf 115462277578826) (lf 114912724082885) (lf 114912724082885)) (lf 69826975031351) (lf 7895963154052764991516)) (node (node (lf 92919941079177) (lf 130851414065166) (lf 92919941079177) (lf 92919941079177)) (node (lf 14631469267) (lf 1071964471373447236) (lf 14631469267) (lf 14631469267)) (lf 3293461) (lf 7822239234749645635624)) (node (node (lf 3825655833) (lf 7748326147769501958166) (lf 3825655833) (lf 3825655833)) (lf 122610245066907) (lf 3539285) (lf 7896161339924160348238)))) (node (node (node (node (lf 1613961) (lf 1056818) (lf 1613961) (lf 1613961)) (node (lf 4094009373) (lf 945838390623223830) (lf 4094009373) (lf 4094009373)) (lf 14832803997) (lf 3457393)) (node (node (lf 113261375783055) (lf 8560181037701221892104) (lf 113261375783055) (lf 113261375783055)) (node (lf 127008023060679) (lf 137450094542886) (lf 127008023060679) (lf 127008023060679)) (lf 62129722466349) (lf 8855139800492854706200)) (node (node (lf 8117414157133615939724) (lf 8707754992490189996044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 52232104534031) (lf 16778215542) (lf 52232104534031) (lf 52232104534031)) (lf 16980484285) (lf 9371846795140289593372)) (node (node (lf 34637770711055) (lf 8560199055398266290190) (lf 34637770711055) (lf 34637770711055)) (node (lf 47834326425623) (lf 8781713139655863271498) (lf 47834326425623) (lf 47834326425623)) (lf 3326245) (lf 9371909852132142661672))) (node (node (node (lf 4764917767) (lf 6124958618387998687240) (lf 4764917767) (lf 4764917767)) (node (lf 4228243487) (lf 1125982378402955286) (lf 4228243487) (lf 4228243487)) (lf 14967070879) (lf 3359103)) (node (node (lf 12147990677) (lf 7305550241306580729868) (lf 12147990677) (lf 12147990677)) (node (lf 128107132035271) (lf 1044926380934758438) (lf 128107132035271) (lf 128107132035271)) (lf 132507192058031) (lf 7600878297068635340824)) (node (node (lf 270361) (lf 81373390077966) (lf 270361) (lf 270361)) (node (lf 8781587041621250719886) (lf 945866977925742642) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2105585) (lf 7379454321087469649950)) (node (node (lf 7583703057) (lf 91269397528596) (lf 7583703057) (lf 7583703057)) (node (lf 5973401625) (lf 1126030756914577518) (lf 5973401625) (lf 5973401625)) (lf 3473729) (lf 9371900848231422787630))) (node (node (node (lf 1812045835) (lf 675614718815289352) (lf 1812045835) (lf 1812045835)) (node (lf 401441) (lf 945840592062660634) (lf 401441) (lf 401441)) (lf 1777873) (lf 7379400270195359711248)) (node (node (lf 963870386419859607) (lf 7231862344203410636812) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 120410416455883) (lf 127556503011396) (lf 120410416455883) (lf 120410416455883)) (lf 974931) (lf 9371909843336049639448)) (node (node (lf 1324087979945549830) (lf 738668412133474318) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 16174948553) (lf 130849803452466) (lf 16174948553) (lf 16174948553)) (lf 3326217) (lf 8855392005370522796062)) (node (node (lf 846777897163456660) (lf 7748515297854340235284) (lf 846777897163456660) (lf 846777897163456660)) (lf 1794139) (lf 3162443) (lf 7600977402648716738632))) (node (node (node (lf 13758505101) (lf 130851011411976) (lf 13758505101) (lf 13758505101)) (node (lf 178125984563269) (lf 11006820388) (lf 178125984563269) (lf 178125984563269)) (lf 136905372803303) (lf 9297978747454954586128)) (node (node (lf 10404369013426501148682) (lf 130851279847436) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 112713566560397) (lf 13556957258) (lf 112713566560397) (lf 112713566560397)) (lf 1153058409375531192) (lf 7600842270470639566876)) (node (node (lf 128104447402121) (lf 891790796242960398) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972254741) (lf 8707773038774536716358) (lf 48933972254741) (lf 48933972254741)) (lf 3408153) (lf 9371765736944066543656)) (node (node (lf 12416639129) (lf 747680004871340054) (lf 12416639129) (lf 12416639129)) (lf 120410684874907) (lf 3375457) (lf 9298239990318203011150)))) (node (node (node (node (lf 1351829) (lf 966689) (lf 1351829) (lf 1351829)) (node (lf 12685107373) (lf 82471291338774) (lf 12685107373) (lf 12685107373)) (lf 1826911) (lf 3252619)) (node (node (lf 82209907429036952849072140) (lf 7748542312855034740744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 126458200129735) (lf 1044926379994791974) (lf 126458200129735) (lf 126458200129735)) (lf 139104396091597) (lf 7379409281792660979736)) (node (node (lf 52228882915343) (lf 8560199054298754662412) (lf 52228882915343) (lf 52228882915343)) (node (lf 100949364644900102929432590) (lf 1044942872669356082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 115457138711701987074490430) (lf 7896161312436369653788)) (node (node (lf 131403384938639) (lf 8707908115977032499214) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 8707908153360427843666) (lf 119311441748119) (lf 119311441748119)) (lf 3260711) (lf 7896161321232462676012))) (node (node (node (lf 40133852274697) (lf 7305550239107557474312) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819325103) (lf 107762474844186) (lf 12819325103) (lf 12819325103)) (lf 17114587343) (lf 3473791)) (node (node (lf 30238650343447) (lf 639588120819515404) (lf 30238650343447) (lf 30238650343447)) (node (lf 128106595147913) (lf 13153894450) (lf 128106595147913) (lf 128106595147913)) (lf 111225898279995991998988336) (lf 7822320290746845429784)) (node (node (lf 1319065) (lf 7748299121773691174926) (lf 1319065) (lf 1319065)) (node (lf 7583965263) (lf 111058593857586) (lf 7583965263) (lf 7583965263)) (lf 3260675) (lf 8855193846986918133790)) (node (node (lf 11879686313) (lf 107762072190996) (lf 11879686313) (lf 11879686313)) (lf 8120901705) (lf 3195205) (lf 7600959377255090946100))) (node (node (node (lf 5033385995) (lf 90169080578056) (lf 5033385995) (lf 5033385995)) (node (lf 1564857) (lf 91270471270436) (lf 1564857) (lf 1564857)) (lf 16040927463) (lf 8855139796094808195088)) (node (node (lf 84628054252200188107210772) (lf 91268860657676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128657491853515) (lf 137452107808836) (lf 128657491853515) (lf 128657491853515)) (lf 679987) (lf 7822131141761518780444)) (node (node (lf 1384489) (lf 747675611388231694) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 891820486278299716) (lf 1728595) (lf 1728595)) (lf 3326221) (lf 9298239963929923944478)) (node (node (lf 65424633258007) (lf 8707754996888236507156) (lf 65424633258007) (lf 65424633258007)) (lf 67626072629275) (lf 3342667) (lf 7896161336625625464904))) (node (node (node (lf 112711552966797) (lf 891787497708077064) (lf 112711552966797) (lf 112711552966797)) (node (lf 14295867589) (lf 882795694837497892) (lf 14295867589) (lf 14295867589)) (lf 1117024664621465768) (lf 8855337954478412857360)) (node (node (lf 119859250954395) (lf 891789696731332620) (lf 119859250954395) (lf 119859250954395)) (node (lf 130306155323533) (lf 130855977467986) (lf 130306155323533) (lf 130306155323533)) (lf 140204578660539) (lf 7379517370382741323804)) (node (node (lf 59927477723173) (lf 1062927584633176078) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544200349672429617172) (lf 8707809067571555745862) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3277083) (lf 9298059825442386935848)) (node (node (lf 16711622809) (lf 747680009434742806) (lf 16711622809) (lf 16711622809)) (lf 9224371956933029609626) (lf 3490145) (lf 9298239993616737894484)))) (node (node (node (node (lf 1006706695) (lf 945864782056669254) (lf 1006706695) (lf 1006706695)) (node (lf 16980091061) (lf 7748524306153106620438) (lf 16980091061) (lf 16980091061)) (lf 8523604055) (lf 3219847)) (node (node (lf 114908697059465) (lf 8560235080896750436360) (lf 114908697059465) (lf 114908697059465)) (node (lf 57729259987013) (lf 1125991174495420454) (lf 57729259987013) (lf 57729259987013)) (lf 1135037413930401964) (lf 9371657641756916432920)) (node (node (lf 122606218043535) (lf 8707809035685718540300) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912858267791) (lf 1126007667169984562) (lf 114912858267791) (lf 114912858267791)) (lf 1153061708313116862) (lf 8855401011470265925660)) (node (node (lf 1071961176664227982) (lf 6051207677487115059220) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 1126015363751788626) (lf 118211661586583) (lf 118211661586583)) (lf 3522857) (lf 7822320302841473335342))) (node (node (node (lf 9740205152083120300038) (lf 81372987424776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12819292319) (lf 129752707727386) (lf 12819292319) (lf 12819292319)) (lf 778273) (lf 5829855753602429288464)) (node (node (lf 10256777031044749778950) (lf 7748299120674179547148) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 7969930299079227113608) (lf 15570108466) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192107217) (lf 7822347312344609701912)) (node (node (lf 160532187643941) (lf 82472901722126) (lf 160532187643941) (lf 160532187643941)) (node (lf 5436416017) (lf 115456640434226) (lf 5436416017) (lf 5436416017)) (lf 3326211) (lf 7600878300367170224158)) (node (node (lf 16174686353) (lf 127553281785876) (lf 16174686353) (lf 16174686353)) (lf 16711885015) (lf 3162439) (lf 9371873831031705026614))) (node (node (node (lf 42334217674763) (lf 747672312853348360) (lf 42334217674763) (lf 42334217674763)) (node (lf 1548465) (lf 747687706016137252) (lf 1548465) (lf 1548465)) (lf 16040911015) (lf 7822131135164449013776)) (node (node (lf 119307280507017) (lf 747674511876603916) (lf 119307280507017) (lf 119307280507017)) (node (lf 42336231399437) (lf 129755660517446) (lf 42336231399437) (lf 42336231399437)) (lf 16644735156) (lf 6715371533333206204444)) (node (node (lf 57727112224777) (lf 111060204470286) (lf 57727112224777) (lf 57727112224777)) (node (lf 1522266157846528083) (lf 8707809066472044118084) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3490065) (lf 7822203205952626606120)) (node (node (lf 105015642742935) (lf 9224416953340374351892) (lf 105015642742935) (lf 105015642742935)) (lf 121510733439131) (lf 3391829) (lf 9298122893429356281928))) (node (node (node (lf 43432789811215) (lf 1062924286098292744) (lf 43432789811215) (lf 43432789811215)) (node (lf 43435608825863) (lf 1125990074984349732) (lf 43435608825863) (lf 43435608825863)) (lf 16040960235) (lf 8855391997673941401616)) (node (node (lf 33537051025421) (lf 1071933684510507020) (lf 33537051025421) (lf 33537051025421)) (node (lf 8707854109071898132620) (lf 130857453863016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1144052860663316666) (lf 8855256896282189807644)) (node (node (lf 130304007577741) (lf 7453367389375915655182) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 1071965570885075014) (lf 14832804051) (lf 14832804051)) (lf 3359007) (lf 9298086847040151207976)) (node (node (lf 138001528610971) (lf 111060741341206) (lf 138001528610971) (lf 138001528610971)) (lf 6241820701) (lf 3309929) (lf 9372081014206750490710))))) (node (node (node (node (node (lf 1155209) (lf 945837291111456788) (lf 1155209) (lf 1155209)) (node (lf 1548349) (lf 137449020801046) (lf 1548349) (lf 1548349)) (lf 16980353243) (lf 3342703)) (node (node (lf 113811198828687) (lf 7748515291257270468616) (lf 113811198828687) (lf 113811198828687)) (node (lf 1468220762355195910) (lf 129753513033766) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846250187) (lf 6715317487938654404632)) (node (node (lf 121506572230797) (lf 7453376395475658784780) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535523106831) (lf 137454792163436) (lf 44535523106831) (lf 44535523106831)) (lf 114852675792889672121417788) (lf 7896107269240841109532)) (node (node (lf 1062952877965025444) (lf 7748524301755060109326) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14295802005) (lf 945866980341727306) (lf 14295802005) (lf 14295802005)) (lf 3227941) (lf 9371900844932887904296))) (node (node (node (lf 2617368583) (lf 76974940848136) (lf 2617368583) (lf 2617368583)) (node (lf 4228309039) (lf 1044917584841736214) (lf 4228309039) (lf 4228309039)) (lf 14967070935) (lf 3473789)) (node (node (lf 46731190542357) (lf 1071931486024613896) (lf 46731190542357) (lf 46731190542357)) (node (lf 114912455614661) (lf 891803993603883046) (lf 114912455614661) (lf 114912455614661)) (lf 1648386740299874350) (lf 7895981166252251250712)) (node (node (lf 8191210140627843104910) (lf 1062926485793112076) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 122609439662223) (lf 1071965570347876402) (lf 122609439662223) (lf 122609439662223)) (lf 2105599) (lf 9372080982320913285148)) (node (node (lf 7583703085) (lf 675621315885056020) (lf 7583703085) (lf 7583703085)) (node (lf 1777753) (lf 1126027458379694184) (lf 1777753) (lf 1777753)) (lf 3375425) (lf 9371873826633658515502))) (node (node (node (lf 110511187435657) (lf 7305586267904576503816) (lf 110511187435657) (lf 110511187435657)) (node (lf 516129) (lf 84670314594330) (lf 516129) (lf 516129)) (lf 1827025) (lf 7895891089861657165840)) (node (node (lf 118209782210711) (lf 675616917838544908) (lf 118209782210711) (lf 118209782210711)) (node (lf 1486230763086635018) (lf 108864805060676) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 9445818464107209818288) (lf 9298113859841822457880)) (node (node (lf 1368103) (lf 90169483231246) (lf 1368103) (lf 1368103)) (node (lf 14027432137) (lf 1126027458379579442) (lf 14027432137) (lf 14027432137)) (lf 3178761) (lf 8855337962174994251806)) (node (node (lf 12685058213) (lf 891794094777843732) (lf 12685058213) (lf 12685058213)) (lf 16711885001) (lf 3342663) (lf 9298239977124063477814))) (node (node (node (lf 9887797121270329483274) (lf 115457848393736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9445588753034933305504) (lf 127554355527716) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1621361844068098088) (lf 9297915697060171284496)) (node (node (lf 1269787) (lf 115458116829196) (lf 1269787) (lf 1269787)) (node (lf 130306155323595) (lf 127556905664586) (lf 130306155323595) (lf 130306155323595)) (lf 2039929) (lf 9297915703657241051164)) (node (node (lf 128104447402149) (lf 9530425358) (lf 128104447402149) (lf 128104447402149)) (node (lf 14631485651) (lf 1126007667170394180) (lf 14631485651) (lf 14631485651)) (lf 3326229) (lf 7896026211044618059816)) (node (node (lf 8120639543) (lf 7748371183765775745046) (lf 8120639543) (lf 8120639543)) (lf 138003676356811) (lf 3359063) (lf 8855392031758801862734)))) (node (node (node (node (lf 1220749) (lf 2105394) (lf 1220749) (lf 1220749)) (node (lf 8389107757) (lf 1044917583901769750) (lf 8389107757) (lf 8389107757)) (lf 16980353229) (lf 3482023)) (node (node (lf 927837191354318991) (lf 8707754990291166740488) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 127008023109831) (lf 882796790993535014) (lf 127008023109831) (lf 127008023109831)) (lf 1639378441600868396) (lf 6198817661073102192664)) (node (node (lf 8117414157133615890572) (lf 8781541968785162420236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 61028197556239) (lf 891820483057057842) (lf 61028197556239) (lf 61028197556239)) (lf 9445872513899808129212) (lf 7822347314543632957468)) (node (node (lf 61026049777679) (lf 909805197973864462) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 1062960570653573194) (lf 65426780905495) (lf 65426780905495)) (lf 3162407) (lf 9298239969427482083368))) (node (node (node (lf 4765048839) (lf 78074452492296) (lf 4765048839) (lf 4765048839)) (node (lf 8523341871) (lf 91269800181786) (lf 8523341871) (lf 8523341871)) (lf 14967038159) (lf 3383707)) (node (node (lf 14295474325) (lf 7453124193896525578252) (lf 14295474325) (lf 14295474325)) (node (lf 114912455614601) (lf 1062940779444273190) (lf 114912455614601) (lf 114912455614601)) (lf 132507191861423) (lf 9297978751853001097240)) (node (node (lf 270353) (lf 7231790287708884205582) (lf 270353) (lf 270353)) (node (lf 8781650092016033906830) (lf 1044946171204288562) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3162371) (lf 7600815249972386922526)) (node (node (lf 11879702701) (lf 7305658332095684329492) (lf 11879702701) (lf 11879702701)) (lf 5973385289) (lf 3522881) (lf 9298122879135705120814))) (node (node (node (lf 5033271307) (lf 9224047651573859532808) (lf 5033271307) (lf 5033271307)) (node (lf 1056817) (lf 8707908122574102265882) (lf 1056817) (lf 1056817)) (lf 9445732885817342951584) (lf 7600761199080276983824)) (node (node (lf 117659959279767) (lf 7453223273088327909388) (lf 117659959279767) (lf 117659959279767)) (node (lf 129207314784459) (lf 129755526299716) (lf 129207314784459) (lf 129207314784459)) (lf 974899) (lf 9298239960631389061144)) (node (node (lf 1324087980348203014) (lf 91268994875406) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14027399313) (lf 1126030756914511922) (lf 14027399313) (lf 14027399313)) (lf 3178765) (lf 9298113863140357341214)) (node (node (lf 1499191) (lf 882786898744475668) (lf 1499191) (lf 1499191)) (lf 51133398212635) (lf 3195211) (lf 7822347338732888768584))) (node (node (node (lf 112711552868493) (lf 9127772168) (lf 112711552868493) (lf 112711552868493)) (node (lf 178126521434181) (lf 137449960325156) (lf 178126521434181) (lf 178126521434181)) (lf 136904835915977) (lf 7600959357463881646096)) (node (node (lf 120409073885339) (lf 9396207628) (lf 120409073885339) (lf 120409073885339)) (node (lf 130306960629963) (lf 137452510462026) (lf 130306960629963) (lf 130306960629963)) (lf 2056315) (lf 7822203199355556839452)) (node (node (lf 8560118009301034123428) (lf 909805195020877838) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12544200349672429731908) (lf 8781560015069509140550) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3424537) (lf 7600959370658021179432)) (node (node (lf 16711622839) (lf 7231871356900223533078) (lf 16711622839) (lf 16711622839)) (lf 138003407855771) (lf 3408225) (lf 8855401042256591503444)))) (node (node (node (node (lf 1613973) (lf 1319030) (lf 1613973) (lf 1613973)) (node (lf 12685107357) (lf 1125982378402398230) (lf 12685107357) (lf 12685107357)) (lf 6376087639) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 8560199052099731406856) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 126458200178887) (lf 1062940778772709414) (lf 126458200178887) (lf 126458200178887)) (lf 1135039063399416012) (lf 7600770210677578252312)) (node (node (lf 86441664369572614550765582) (lf 8781559983183671934988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 114912858300615) (lf 1062957271447273522) (lf 114912858300615) (lf 114912858300615)) (lf 140204578824383) (lf 8043735265026314502172)) (node (node (lf 1071961176731410598) (lf 1044913186795225102) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119311441649815) (lf 1044950570190569554) (lf 119311441649815) (lf 119311441649815)) (lf 3309863) (lf 9298122878036193493036))) (node (node (node (lf 40134926016521) (lf 7748272096877392019464) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819325087) (lf 108861986488346) (lf 12819325087) (lf 12819325087)) (lf 17114587295) (lf 3506559)) (node (node (lf 47830836387863) (lf 81373255860236) (lf 47830836387863) (lf 47830836387863)) (node (lf 128107132035269) (lf 13288128562) (lf 128107132035269) (lf 128107132035269)) (lf 111225898279995991730552880) (lf 7896107267041817853976)) (node (node (lf 1319057) (lf 8781316789903305113614) (lf 1319057) (lf 1319057)) (node (lf 5436465169) (lf 1126010965704917042) (lf 5436465169) (lf 5436465169)) (lf 3285391) (lf 9297915704756752678942)) (node (node (lf 11879686289) (lf 108861583835156) (lf 11879686289) (lf 11879686289)) (lf 5973286937) (lf 3227973) (lf 7896134304032744914996))) (node (node (node (lf 1155085) (lf 91268592222216) (lf 1155085) (lf 1155085)) (node (lf 1564849) (lf 747687701452734500) (lf 1564849) (lf 1564849)) (lf 15638257863) (lf 9297861653864642740240)) (node (node (lf 84628054252200188107210760) (lf 747674507313201164) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128657491869899) (lf 111063962566726) (lf 128657491869899) (lf 128657491869899)) (lf 16711852213) (lf 7895918118056491204636)) (node (node (lf 22542605918217) (lf 9529868302) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618231379) (lf 7748542345840383574084) (lf 50033618231379) (lf 50033618231379)) (lf 3244303) (lf 9372026940224896368670)) (node (node (lf 65424633159703) (lf 891794097999233044) (lf 65424633159703) (lf 65424633159703)) (lf 104576584825608357357961242) (lf 3359055) (lf 8855392028460266979400))) (node (node (node (lf 918828892453732493) (lf 909801896485994504) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 116561924391109) (lf 9224416962136467374116) (lf 116561924391109) (lf 116561924391109)) (lf 1080992019110232232) (lf 9298059812248247402512)) (node (node (lf 119859250970779) (lf 909804095509250060) (lf 119859250970779) (lf 119859250970779)) (node (lf 130306960629901) (lf 14093828178) (lf 130306960629901) (lf 130306960629901)) (lf 138004481663163) (lf 7600878299267658596380)) (node (node (lf 59926403915789) (lf 1071934784022134798) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307530437) (lf 1044943973120802886) (lf 119311307530437) (lf 119311307530437)) (lf 3326235) (lf 7822347321140702724136)) (node (node (lf 1531963) (lf 10066739222) (lf 1531963) (lf 1531963)) (lf 6241869909) (lf 3514795) (lf 9372026969911710318676)))) (node (node (node (node (lf 1543577607) (lf 5239505895649074839560) (lf 1543577607) (lf 1543577607)) (node (lf 12684992669) (lf 8707754997987748134934) (lf 12684992669) (lf 12684992669)) (lf 6376054815) (lf 3375485)) (node (node (lf 7674638256168252850316) (lf 8781695088973470040072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 40136939708425) (lf 882796794349125670) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 6715371531134182948888)) (node (node (lf 122608365592719) (lf 8781596011980690964492) (lf 122608365592719) (lf 122608365592719)) (node (lf 131405666967695) (lf 909835981346619442) (lf 131405666967695) (lf 131405666967695)) (lf 1056895) (lf 9298122869240100470812)) (node (node (lf 1450033) (lf 6124994653782087483412) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 8781713156148537688168) (lf 122609976533143) (lf 122609976533143)) (lf 3457325) (lf 8855337970971087274030))) (node (node (node (lf 9740205152083657170950) (lf 666607519560531976) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 17114325175) (lf 130852219371546) (lf 17114325175) (lf 17114325175)) (lf 663585) (lf 6420151563962208682000)) (node (node (lf 10256777044238889312262) (lf 666609718583787532) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8560262142083443769480) (lf 15838576690) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507192107185) (lf 7896134288639582126104)) (node (node (lf 160532187676709) (lf 675618012786769934) (lf 160532187676709) (lf 160532187676709)) (node (lf 7583965201) (lf 1126015363751493682) (lf 7583965201) (lf 7583965201)) (lf 3350935) (lf 7822239229252087496734)) (node (node (lf 3691421747) (lf 129752305074196) (lf 3691421747) (lf 3691421747)) (lf 14564384921) (lf 3211591) (lf 7896161326730020814902))) (node (node (node (lf 24740957921293) (lf 9127215112) (lf 24740957921293) (lf 24740957921293)) (node (lf 2105533) (lf 11006263332) (lf 2105533) (lf 2105533)) (lf 15503777959) (lf 7379454313390888255504)) (node (node (lf 7969714099905612644488) (lf 9395650572) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 59929625469003) (lf 130855172161606) (lf 59929625469003) (lf 59929625469003)) (lf 16913170612) (lf 7379454319987958022172)) (node (node (lf 89464347826477860678582280) (lf 115458251046926) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 120410953392339) (lf 8781596042767016542276) (lf 120410953392339) (lf 120410953392339)) (lf 3522833) (lf 9297942731852075089960)) (node (node (lf 104465954168998) (lf 1062930883839623188) (lf 104465954168998) (lf 104465954168998)) (lf 138003542139035) (lf 3424597) (lf 9371909869724328706120))) (node (node (node (lf 43433863553039) (lf 1071931485487251464) (lf 43433863553039) (lf 43433863553039)) (node (lf 47833655336967) (lf 11140481062) (lf 47833655336967) (lf 47833655336967)) (lf 16846266603) (lf 9298113855443775946768)) (node (node (lf 51129237069837) (lf 76973733199884) (lf 51129237069837) (lf 51129237069837)) (node (lf 8707854107422429315212) (lf 15570223208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135045110511911098) (lf 9297978754052024352796)) (node (node (lf 130304812884133) (lf 7748515294555805351950) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916741) (lf 1126008766682021958) (lf 14295916741) (lf 14295916741)) (lf 3490079) (lf 9371873823335123632168)) (node (node (lf 104466222637210) (lf 127553416003606) (lf 104466222637210) (lf 104466222637210)) (lf 6241755165) (lf 3244397) (lf 9372081028500401651824))))) (node (node (node (node (node (lf 1220745) (lf 409633) (lf 1220745) (lf 1220745)) (node (lf 4094074925) (lf 882787994900512790) (lf 4094074925) (lf 4094074925)) (lf 14832853149) (lf 3375473)) (node (node (lf 95668115996815) (lf 7453376393276635529224) (lf 95668115996815) (lf 95668115996815)) (node (lf 1468220762757849094) (lf 130853024677926) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1126030764565946570) (lf 7822122132363240767512)) (node (node (lf 8117288054694580748428) (lf 7748524300655548481548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 61028197556295) (lf 15972876398) (lf 61028197556295) (lf 61028197556295)) (lf 14020102025498287898684) (lf 8855337961075482624028)) (node (node (lf 1062952877965025420) (lf 891790799464349710) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1761367) (lf 8781695125257353756746) (lf 1761367) (lf 1761367)) (lf 3260709) (lf 8855401018067335692328))) (node (node (node (lf 4764852231) (lf 7748263089678137262088) (lf 4764852231) (lf 4764852231)) (node (lf 4228309023) (lf 8781713111068560949270) (lf 4228309023) (lf 4228309023)) (lf 14967070927) (lf 3506557)) (node (node (lf 1243039680132481045) (lf 1125974681821560840) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 119310502125765) (lf 909818392113397798) (lf 119310502125765) (lf 119310502125765)) (lf 140203907735783) (lf 7600842268271616311320)) (node (node (lf 270367) (lf 1071933685047869452) (lf 270367) (lf 270367)) (node (lf 131405532684431) (lf 108859570569266) (lf 131405532684431) (lf 131405532684431)) (lf 2105597) (lf 6420223629252828135454)) (node (node (lf 3288670225) (lf 84672327663636) (lf 3288670225) (lf 3288670225)) (node (lf 5973401685) (lf 1071986461606002796) (lf 5973401685) (lf 5973401685)) (lf 3408193) (lf 7896161322331974303790))) (node (node (node (lf 900812294652559497) (lf 7453160220494521352200) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 466993) (lf 1125984577425653786) (lf 466993) (lf 466993)) (lf 1810649) (lf 9297843639466133225488)) (node (node (lf 117658348617879) (lf 6125012663782550487052) (lf 117658348617879) (lf 117658348617879)) (node (lf 1486237360156401674) (lf 111063828348996) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9445818464106941382832) (lf 8855401009271242670104)) (node (node (lf 30239724216359) (lf 738668407570071566) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174948557) (lf 1071986461069115442) (lf 16174948557) (lf 16174948557)) (lf 3211529) (lf 9371873817837565493278)) (node (node (lf 12685058197) (lf 909808493555761172) (lf 12685058197) (lf 12685058197)) (lf 14564270233) (lf 3490121) (lf 9372026953419035902006))) (node (node (node (lf 9887797121271134789642) (lf 127552476479496) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1613893) (lf 129753378816036) (lf 1613893) (lf 1613893)) (lf 1621357445551554600) (lf 7379481334988652527632)) (node (node (lf 10404368998033204142090) (lf 127552744914956) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 121509793849541) (lf 129755928952906) (lf 121509793849541) (lf 121509793849541)) (lf 13872528070710259286072) (lf 9371702679952213475356)) (node (node (lf 128104984289447) (lf 137448483930126) (lf 128104984289447) (lf 128104984289447)) (node (lf 1744981) (lf 7748542346939895201862) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 8855256902879259574312)) (node (node (lf 3825541145) (lf 738672810179985430) (lf 3825541145) (lf 3825541145)) (lf 138003676356763) (lf 3359067) (lf 9298122896727891165262)))) (node (node (node (node (lf 1351821) (lf 14093533217) (lf 1351821) (lf 1351821)) (node (lf 8389107741) (lf 1062931982679687190) (lf 8389107741) (lf 8389107741)) (lf 14832738461) (lf 3506545)) (node (node (lf 113261375897743) (lf 8781541966586139164680) (lf 113261375897743) (lf 113261375897743)) (node (lf 117661570236615) (lf 891803990382493734) (lf 117661570236615) (lf 117661570236615)) (lf 1639371844329504812) (lf 6420178589958019465240)) (node (node (lf 1302559) (lf 891789699952721932) (lf 1302559) (lf 1302559)) (node (lf 61028197523471) (lf 909834881834975282) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711704186634616894) (lf 7896134290838605381660)) (node (node (lf 97318524477583) (lf 8707809036785230168078) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215052822) (lf 1071967769908330570) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211559) (lf 9372026945722454507560))) (node (node (node (lf 1122313) (lf 639585917232857096) (lf 1122313) (lf 1122313)) (node (lf 8523341855) (lf 747682203894595610) (lf 8523341855) (lf 8523341855)) (lf 17114587351) (lf 3408255)) (node (node (lf 954862087519273109) (lf 7748272099076415275020) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 128107668906183) (lf 1071947978699030566) (lf 128107668906183) (lf 128107668906183)) (lf 140203773452495) (lf 9371765728147973521432)) (node (node (lf 1319071) (lf 7305577264003856629774) (lf 1319071) (lf 1319071)) (node (lf 1712209) (lf 1062960569982206002) (lf 1712209) (lf 1712209)) (lf 3195139) (lf 7822176178857304195102)) (node (node (lf 11879702673) (lf 747678909923115028) (lf 11879702673) (lf 11879702673)) (lf 8120901717) (lf 3547567) (lf 9371909855430677545006))) (node (node (node (lf 1812062219) (lf 84671522357256) (lf 1812062219) (lf 1812062219)) (node (lf 96718788214909369626001440) (lf 1062934182374506522) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1925351) (lf 7822122127965194256400)) (node (node (lf 1253401) (lf 8707601870102859120652) (lf 1253401) (lf 1253401)) (node (lf 119860593524939) (lf 130855037943876) (lf 119860593524939) (lf 119860593524939)) (lf 1007699) (lf 6715326497336932417564)) (node (node (lf 126455515512999) (lf 747675606824828942) (lf 126455515512999) (lf 126455515512999)) (node (lf 16174948497) (lf 137447141720114) (lf 16174948497) (lf 16174948497)) (lf 3244301) (lf 9298122870339612098590)) (node (node (lf 30239992635415) (lf 7453376399873705295892) (lf 30239992635415) (lf 30239992635415)) (lf 52232909840411) (lf 3244363) (lf 8855365006862502707272))) (node (node (node (lf 13758603405) (lf 137448081276936) (lf 13758603405) (lf 13758603405)) (node (lf 178126521466949) (lf 1071946878650040356) (lf 178126521466949) (lf 178126521466949)) (lf 136904835915945) (lf 7822320286348798918672)) (node (node (lf 120409073901723) (lf 137448349712396) (lf 120409073901723) (lf 120409073901723)) (node (lf 130305886871693) (lf 127557442535506) (lf 130305886871693) (lf 130305886871693)) (lf 8523833435) (lf 7895990175650529263644)) (node (node (lf 1417261) (lf 945833992576712718) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429731860) (lf 909835984299442246) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3522841) (lf 7896107275837910876200)) (node (node (lf 12416622761) (lf 7305658333195195957270) (lf 12416622761) (lf 12416622761)) (lf 138003407790235) (lf 3440993) (lf 9298122900026426048596)))) (node (node (node (node (lf 1613989) (lf 2105462) (lf 1613989) (lf 1613989)) (node (lf 12685058221) (lf 7305793441184017317910) (lf 12685058221) (lf 12685058221)) (lf 6376087631) (lf 3473785)) (node (node (lf 82209907429036952849055752) (lf 8781559980984648679432) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1646665) (lf 1071947978161668134) (lf 1646665) (lf 1646665)) (lf 1135039063399415980) (lf 7822131139562495524888)) (node (node (lf 87421577519247) (lf 909804098462236684) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912858300559) (lf 1071964470836232242) (lf 114912858300559) (lf 114912858300559)) (lf 140204578693311) (lf 8855392004271011168284)) (node (node (lf 1071953480082833550) (lf 1071934784559497230) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976631495) (lf 8781713144053909782610) (lf 122609976631495) (lf 122609976631495)) (lf 3326247) (lf 7822239238048180518958))) (node (node (node (lf 40134926082057) (lf 639585921796259848) (lf 40134926082057) (lf 40134926082057)) (node (lf 17114325179) (lf 115459056353306) (lf 17114325179) (lf 17114325179)) (lf 778333) (lf 3539327)) (node (node (lf 47832447000599) (lf 7305577262904345001996) (lf 47832447000599) (lf 47832447000599)) (node (lf 128107668906181) (lf 13556596786) (lf 128107668906181) (lf 128107668906181)) (lf 111225898279994892218925104) (lf 8855337958876459368472)) (node (node (lf 1351717) (lf 666610818095415310) (lf 1351717) (lf 1351717)) (node (lf 5436448841) (lf 1044950569250865202) (lf 5436448841) (lf 5436448841)) (lf 3293443) (lf 7379481342685233922078)) (node (node (lf 16174686381) (lf 111060607123476) (lf 16174686381) (lf 16174686381)) (lf 14564384981) (lf 3293509) (lf 7822347328837284118582))) (node (node (node (lf 24740152582155) (lf 747672308289945608) (lf 24740152582155) (lf 24740152582155)) (node (lf 2105535) (lf 7305658340891777351716) (lf 2105535) (lf 2105535)) (lf 15638257831) (lf 6198817656675055681552)) (node (node (lf 84628054252200188107194376) (lf 7231871351402665394188) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1679437) (lf 115462009143366) (lf 1679437) (lf 1679437)) (lf 16913465556) (lf 8855148809891132719132)) (node (node (lf 57727112241189) (lf 107761669537806) (lf 57727112241189) (lf 57727112241189)) (node (lf 6107603027) (lf 909834884787814468) (lf 6107603027) (lf 6107603027)) (lf 3440913) (lf 6715398561528040243240)) (node (node (lf 93696104730989123407757334) (lf 8707773011286746021908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 121510733439179) (lf 3277139) (lf 9298113886230101524552))) (node (node (node (lf 1171471) (lf 945830694041829384) (lf 1171471) (lf 1171471)) (node (lf 1630279) (lf 1062939679932645412) (lf 1630279) (lf 1630279)) (lf 1117020816129196200) (lf 7896134284241535614992)) (node (node (lf 1286173) (lf 945832893065084940) (lf 1286173) (lf 1286173)) (node (lf 8117504253868195217548) (lf 137453047332946) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1144052860663447770) (lf 7822239228152575868956)) (node (node (lf 11068532865974057410572) (lf 78073244827662) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14564368595) (lf 8781713137456840015942) (lf 14564368595) (lf 14564368595)) (lf 3391773) (lf 7896134297435675148328)) (node (node (lf 67623924949019) (lf 107762206408726) (lf 67623924949019) (lf 67623924949019)) (lf 8389369947) (lf 3539297) (lf 9372081013107238862932)))) (node (node (node (node (lf 2617319431) (lf 5460866824533992112136) (lf 2617319431) (lf 2617319431)) (node (lf 16980091037) (lf 909809596020375574) (lf 16980091037) (lf 16980091037)) (lf 8523604047) (lf 3391869)) (node (node (lf 7674638256168252833928) (lf 1044909888260341768) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 57729259986953) (lf 7748524314949199642662) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574799) (lf 7895963151853741735960)) (node (node (lf 7010483411371519295630) (lf 945832895481266188) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 122609439695047) (lf 945864778902454322) (lf 122609439695047) (lf 122609439695047)) (lf 1056893) (lf 9371909845535072895004)) (node (node (lf 3288719405) (lf 82473304375316) (lf 3288719405) (lf 3288719405)) (node (lf 999917878962176198) (lf 1062977063327989864) (lf 999917878962176198) (lf 999917878962176198)) (lf 3359031) (lf 9298059828740921819182))) (node (node (node (lf 10268844169) (lf 6124994647185017716744) (lf 10268844169) (lf 10268844169)) (node (lf 12819226783) (lf 10335731738) (lf 12819226783) (lf 12819226783)) (lf 106390194915959185433296928) (lf 7379382255796850196496)) (node (node (lf 10256777044239291965446) (lf 82472767504396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8560262142083443753096) (lf 15972810802) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057856721) (lf 8855364980474223640600)) (node (node (lf 99517413531813) (lf 7305586271203111387150) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027448525) (lf 1062977062656868402) (lf 14027448525) (lf 14027448525)) (lf 3482023) (lf 9297978755151535980574)) (node (node (lf 1482805) (lf 130851816718356) (lf 1482805) (lf 1482805)) (lf 14564368585) (lf 3227975) (lf 8855392018564662329398))) (node (node (node (lf 42333143965709) (lf 107761266884616) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515697) (lf 107763145932836) (lf 1515697) (lf 1515697)) (lf 1071984270166769830) (lf 7600815242275805528080)) (node (node (lf 7969822190145161576596) (lf 107761535320076) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 59928551710733) (lf 13288521798) (lf 59928551710733) (lf 59928551710733)) (lf 8121147447) (lf 7600815248872875294748)) (node (node (lf 89464347826477860678565896) (lf 127552879132686) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119861130461395) (lf 945863681806843972) (lf 119861130461395) (lf 119861130461395)) (lf 3178773) (lf 9371729708147047514152)) (node (node (lf 104465954168982) (lf 1071938083094380564) (lf 104465954168982) (lf 104465954168982)) (lf 122610245066955) (lf 3473749) (lf 9298239987019668127816))) (node (node (node (lf 43433863667727) (lf 74774709944328) (lf 43433863667727) (lf 43433863667727)) (node (lf 47834057990151) (lf 107763280150566) (lf 47834057990151) (lf 47834057990151)) (lf 15906726091) (lf 9298122862643030704144)) (node (node (lf 85837127663781805736280084) (lf 1125976880844259340) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8707854109071898083468) (lf 137454523727976) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2072701) (lf 9371765730346996776988)) (node (node (lf 130303739076749) (lf 8707745986390446866446) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 8560235117180634153034) (lf 117112149942421) (lf 117112149942421)) (lf 3522847) (lf 7896161319033439420456)) (node (node (lf 137451705696443) (lf 129752439291926) (lf 137451705696443) (lf 137451705696443)) (lf 8389369885) (lf 3309933) (lf 891789700690919436))))))
set_option maxRecDepth 524288 in
private def p18334 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x235a62ac45718a93166014814a98af007c2944c5582ca053a2d2c5a50a21314e1c3829298a311541484c4d87361e6414983411899313e1b38362989b0a4c1b282af1875312e2988c370b9e17e2624c36306c20e4461d4319863230ca623c4fd09f208f42634c45852e302a621c3030a59310615582af18760d941b1839706f6113261fcbeb04dd17e614b85f8987b0f2c1c3836498770f641f0844c98730df41b0416988ae05a261bcbeb04d505a60b481d902a112c62588466986b0754014814c98670a941484c1b88aa0aa41484c1982aa04e260bc021107d30561e582c8981700b41424bfb97820b125f5c5b100052f1614f82849737009c1848bc505892cf6068801d017a2f7429946a7803614e2208c1f903f6099210fc411043e0432347c61f0a0505860b0814e8c370b6413546198122019230ac02b0509184e0df84da8bf317e4148460d82b604e22d4c1a30b51180600e85388bfb064c0a745f986020b122fac52717620a122f7c0270bdd17c616f82c48bdf0c2414345ed89661786305843e820304a408045258a4a178207fc12901fd17ae34786a68bd304a45f545c78762306a282c51f0a0914862918c148a1f147428745118a3a1442273c52109cd025e0968096812704b404944b78a4612da06bc12b01ad035609580d48a07147c28145078a3e141a280c51f0a0112ce29184b28b4717d42e3457d8bea15f2294c5a30a5115d62d185748acb168c2b245538b46154a2a5c5a30a9515a62f485688ac717a42b145518bd215422a4c5e90a911676306859c8bbb18542ee45a18c2a16822b9c6010ae5158630085608b57184c2fe454f8c26153a2a3c61b0a8d14ee30c85f8887f17c421f452f8bde10fa296c5ed087d14ae2f5843e849f16ac12740038a5a000a294c53b0005149e2978002812b04b404a4115824e045219cc3391831131e2928c168263148c605409f826a027a084c1310211027609a809c820f04c4083410b8262042a091c12f0245131629584c6898714ac26241338a56130a071c13301c5037609980dc81bf04cc06f451b8a4a146a275c52909d504860978120824b04bc09245198a4a1462286c5270a1917de10e8bfa8b5b093c21f85f70b5916be12785af0b592cee08b8088864f11641938294865b045c07a432b86560cb45a784d317350cb626784d116750cae26584cd09922cf20cdc32d088a0caa0cbc19704aa066a618cbb10b05165e0168596978f009c5e345338a66000a617cc0f050530b60ac814a98570fac16a4c298b1e16ca613c05307a60b22612c14d0a6f000c29b85949847045c0664c21850e16f600185bd0c3614ba60fc3010591307614d826a983704a405281e701ad306629181a908c612da60bc4290a35304e217839e8c5b0d14201844c896b148c25a410d82620432282c20f0a09178621a82430a3517261dc842d068211322acc43f18260452069c43f0ab2034a2cbc597029515762ae85af0b9115fe307855b8bea156a2bcc00f039504061ff81010af2141a07fc3ff041e141c07f85798c4e17d42bc42bf88aa0afa2a1c5430afd166630685988ad704ac2b5456d8c2a15b22d4c5a9049d155e2b686150aad15062a085e08b3f18b42cf4c15834612da080c20f0201304e2bd85ea8ab315b430a85ee8a7f14fc2ac4c058c0e15ee316857a9807300c2ee456b81ae15ac08046218a8615722bbc26b180a04e22b5c5770c4215aa305c53f0c15166e2a1859a98230a14607c26d181b16c42dd4c0b83560cf425b461f8c42187a603cc0704dd30260df84d8980f16e42c5813c97a32f440a54c058b1216de2f485b698071854311456f8a8615ba600c05105892ffe08b80f097fb000c01e85450a592f8e2c685458c3215122cbc59717c60a123ccc39b05291dae292843308991d061b083f08d1f01f403d868e830f06b40c346a78d2a01e435345a78b4e093a39bc74100fa01ec39b47418e8201e43cc45a58b4a093a081c103138117de2a185f68eaf1dac116875697f704c420780730215176e31085da8be715042f9843e8b4b1694315c62d0c552fe622e8450836711f424d413f8366085c09f818297ef115c228480d88fa11422e0c3090505159e406880904c914d62b385350b820a125fac48117e12fce1be836281c304cc070411f825e08d408f4bf188b211425f5c20f17d516462c885558c2615525f7c38106c52fb624084508a2714742894beb8a3e0ffc12781010b4e18842bb448d8a3e148c2464be983aa2b022f3c43f0bce18b42f545e58c5a17925f3c6070bab18b42ea45938b262f7630085668b8717a42e14bd397a60b22298c53100052f462c0858c8ae32f740018bd10ae114e600185378a7214da2e6c5cd050514f629e859697cb165c1438be38a7a17125f0c39b0199173e30985ce8b1714f42c54bb980062ee409e455f8c32157a5efc04b17bb03e407445d78c02175a5edc025031a05325ecc29b05052f5e07c80a88b0318642c0454d8c3215325eac2c717a7000c2e78bd18c2614c25e7cbc104d517462f485d0979b0b641634bcb80a60b225e4c307178f0b245e2c2870b9b2ec42e64bc3858e09bc5e0c5cb0b6318642d84bbf805207540a54bbd82762eee0018bb98b0218642964bb780a605d416f8bb581f2019a5d9c2d904dd2ec630d85bc975f0e6c1b2458f8c36163a5d6c307050d) (ReplayFast.packedGroup 6 0x36060fb8ae0979b014c1e88bcc9a4f014c6934d7f85be2f526bec2df176e31c41634ced80a60c246a78cec978f0c245e34a73899a29ca6bdc4d315912f065e08c1c92c325842fe8b00871700ac2de838a8b9b1734162456597ae15941374d798aa216226bbc04d187d35d614d8c369ae7134c4dc4d7189a6358a6b7cc9102ae16362c685811ac135b60ba8bb880cf0b840ba806698d7012c63549038996240a308c2e1009630fa2cdc04b0a5115be2b7862882bb05742cd86109ad72a140ba88d29ad3012429c4d3586ce34d26b3c3ef05a93596266886c9ac7133457a4d61838204ea63fc29d18fd351e0108d469abf352c6aecaf51ab7133455c4d59804230da6abc1c11771355658884cd16bd205e14d85c50b720a0c40b8c1c9aa70ddc1af4d51861e3082646c027191932460e78c909a9f009c67d416382c617f26a6c04f18ed352e2698d4989962b0263fcc7f1981351e01588429a8b134c6a1c4cb163134e60108d389a83134c4b545778542056c2bb4995899a26524bcc97913331334268899892f325e426489769a7f25bc69ec4cd132134ee26584d312ed161e2c380a69a730a741414d3787a234846764d35853a30ba2a5c4cb16a500f60ad801d01a20a84688854b007908fe11f81229303132c4c04d33853616042d8853b02723074245846687170e2c30a42f585ea0992698c42718f934be029894284bf0a6c12f4d1785b230da649c5490b111a16093868484bf00ac68b416784aa097c0b38c92821303b40844d2d8462080a684c29d1a11042610a8108885b0b5467a842c9a5716e41364d29885604820c0c18102f6080a693c3d1058d349615783950525348e200840905a5348602985289a3f0a6c6054d1d87260d8268dc3e918ba329e65382d49a330acc1494bd587a2014c5ea4d1780a617d2687ccb905a91a1628e86848b33148c2cc415f825a057a2f6c12d0bd933860288ce0990f00a46434c4988aa3122173c2a505cd2e6e0288b9a8203083c0804d0b88a6343a2f0c1ab1a15068e0d185e097b3009c5ec40ff8a3e03fa259c33d096531762428c5c8a0b00b40a4421d87fe1412039c21d00e5345622e829499c711546714d1388ba0a4a64fc34f193d037e0f980de999308dc6644d11854209b2687c4b908e534360e281429a170cf4049857f0965178625084b48a0f0ffc28343f787ee14022ccc33d0bc204c2127c47b08a1057e0d3803103ce093c2cc815e9a1300841424d0788f63192259c1ab096517b60d5833d0bd908be211822e9a0b12142284d0399f200b42e28282880f101c0844d0182963164016801f108933fe1e180e28217101c08545198a32328c28d407380e6103a67ec1b5013d33ee027852899f300b42944cf785260d0414a4cf585a60cfc16a4cf388fa142427e42fb88060bea678c4a906861312677c01b061a2f4a676c5d3059133ae1f58364857f110c2228295057e0a3a653c33f189a0d9465383628b0f15842c34ce982ca11d209ac175027104be09a812f06420222673c29d02aa15da672c5450005338e159829099c3009c1848c2097b30c3c5ec4cdf83560cf425a45578aae025266ec0790456045208fc11f046a04941cc842b06c9336e1df83b7052505f60be81790405336623f845099af0c8416845fd88b617f266ac45708e915962b285b899a7115c0a8497592ea3346668830d061e2c72668cb3106122c92667c243086a0492666c4050a19332e28684dc92eb25d44b5830712d9332621484f30a3132e62128cb8998f0b6c1354cc585b62fec137440f881e04322bac5750ba5330e048803a9643152c01d42fd96420a7458942f985fa112417c454b8a9616e2660c29d04d532fe068803c995b32b42344cbd87d20d9265dc16b029d32e61dc85c8996f0c341644cb58b6a173c6004cb388060bda173c2e7054e0992658c16508ae11da657c29b08ce0a0c656c5c30bf532ae227849b092e0d1c2624ca988620482653c3b7085b10b41324c87839e321a652c3bb09d5328e2408c648a5f0ba42974ca1879207cc0714c9f8376027a06fc3c901bd327600380050219326e10d84510902143262ec3e905a53136201840906c5126625c849884af095c62e4c4184ae3102624c257189930ee12b8c488c5b095c61d441184ae10422e4c2570c59113612b85c884cb095c226420384ae0992100c20104a2080a5f5cbeb04d932660138282902f0b5c18082d08d9f0c8416a422f845e1442342c423045e16b22cbc6d501661a222b3c6cf016a1a12175c3ed01e1098e398877700f61982130c1550b2d097617582d084af098c130825d04ae205c26685668d1f1a3c2964c9782ae052264ac1110101324e0ef81509923055c62c4c8f831a00940a44c8d809e14e2645c3331913187c296461980921862643c537029518ce3058632990b11fc17782d09907008463b4c81853609ac63fcc0d050514be23f82d0887f07b42754247825a10fc297853f0ada025412380d698fb10041f94c7b8362130a63cc3ed06c531de2de8282835f06bc04f4c75803e00a44224c73860e0b12638c5530ba5169e30f85a698df0b6413782c718db0d9c1e5836298d703e4033854f0a6131a603e809498cf0d9c1b04c6588a61142631c36706bd31861f6836498bf048c0474c5d842e06b41324c5b88b20a42478c2df05b223c246bc2df05b2)) (q (ReplayFast.packedGroup 6 0x2cc05a87648d1b1cc434680b70e5116a629185a89c570cf47154e3f94c22b6c0ba88e09c7b0e5c5d7842b018d38ee1088233040512e622984b8980b075443f4aa9980a045252ccaa902b6296271cc87f099621da17ec2fd053e0a845864e3782aa20e24f9cd8913a127be4f789f3071227c271aca9d099a2a322c6c58d0295048609081249c67134c57b48cd962a0b6c59748cb91960b644664e31919205d451d4097806a025a717c4d311e938b657382db159938ae0d580949a63109c15f43c388ba345467b842704c907ae06380cd078607aa692c117018d07fe078821503fd1e6622a8799175e0e6c6248d25084e2f9467b83db04c9164e01481cf029a164c05f4be586c234c41b2450597ca1412319c211040510b6319842c85a718cc1694e1d8c6638725f1c63317c50bd631982f49b6718cc6d94d9f8c66367a68dc6331a350606319818082fb18cc0be4cb98c6632e2173c63305cd095e3198256988318cc6204c498c66312261dc633187518b6319862c882318cc20845c98c661722226c63308991dae319876a84cb18cc13242038c66080a714c2e305a1389e0138c8099fb01b467e45bd804e16f2662c04d1989389606381eb83d6038a701c239011935e66bc8618983f14c42e78c1e8b2f165c37c4dbd861230026b4c2e908fe1252696c2d7187d348e0b781b29a0711ac2754ce587a6184a5f8c47b17e117c602685f0999b012c29c4caf99ca00ea64cc30d179531ee3ae877b00fe1cd240ac2d71785204e0e08bd684e709cc1b1480f82aa2ef2404c3070b99201e1c385f48c87116c12746339012133440a45bd8b7a326230bc47d1bad170601385c0896b007c701443d806e190a21dcd6703f90ef614d8c10857b0b6c5e142b9999a06942864289877a0f0c1b0423b86820a2415c800b0579048611d80c902410a8e0648122849709e41514245887a092c122843b093e12d431985108b3b113c24a44e786920bda26fc3d101cd11a60128d68875f203c2658812840f201c2668812834b0dec1b14177805a055c14d8c81195e31ec1418c2f0b7617142c0853b0a7a04ec234814b040e07941d78d0300b605dc30b84df09cd05de0d2859d02ed31ee640848b195d2f8e0f48d2c82c3063c0b044ad8a1211f467984f9085210041f84159985a05645f18dbc885b348c2164343868612b463d4e2388060b2c1f94e2188060fca1a7c34f0989387e26e84d7078a329e0f884ea85a7113c65382d2885b0edc2164c83853e320a70ec401076e10941324e1b809a0b6c1634e1994fa385e2668a889c2b132c4764e13899622ca708c0490a6d383e0c68abe881f115422840ab80de02ac2074e0d88aa2bf2130c29d04c12f1e0288bc682cf115c0b34599825a16622f6c5230bd9373e5288dce9a37121468d41018a3e0402697c0511a5d068e19981a29a4b11546924d1988aa3462705c47d17f1084e10981fc89ef142427b4d1182b2321a614cc291a2136ae14b8daa99870a840ad8cc280c3018401d4e0982ae37a2703c34b07720aea702c4571a09054622b816b02a1380e5dd8c189c030c8414a41b38a1206ca69bc053060e34da6ffc495094e13da6fec509092d36662428d989acf12146b34b2789a62c9a669c16519a534ae00788fc88ef11dc0dc84c299f333e46954dfb8b2a323a6fcc509092937de028804911e92f2e1e88bca9957142467984f91956095426344b9897211d25edc2430a3514de29b8bda9baf14246eb8cf29beb142426e4df383a22f6a6f8c01d01a202f2616c01f185937be029804f131137b62f2838e99df014467748c385b6230a6f5c9f3099a27aa6f4cbd10271379e0278da09bcb343c55c4de3899a2c2a6c3c4cd143e27646b78b88954f2a9c54845878b0e04ea687cd711a9117e62dc85d30bf118de0278023022218dc2994613809e008c0888d870a6513962728612918f132c5a5463797ba02fa2a1c04d118d144e28981150a8618da097c12f0642343c66b4de189a636426efcdc316552eae266883c94a313342688baa8bf30b6402985f8948b291426684d114a137762668afc9bb713346ecc4d116152cd659a84c91665375e27b8dd5846e146a65fc01d197d36f600e8dbc9ba7137426b8ca583e232925fec01d01a20a845fe4b39967213345cc4daf9b5e26c26e8cac1153313245614a159426132450a4a479536132454c4a45948a13245234dcf969613245a64c258052073c6124dcd86d20f445e14dcb9a22315c2dc4da182ae00946d04dc9899a280a6e3c02519f534f62698d3c9b8b134c6e1c4cd1709296e2668a6a810306340404a5594aa133452d4dc18542007461b494b899a252a17ac2f305e9159616d85649b7f014c55b4dbd854232fa6ddc4cd160536e626884cd175136de2668aac9b6b13345754db384ca18b41bd835e97f72fec1354db1899a25926d7c4cd138136b60ad8d60954f13345534953899a254a6d5c2d704d536a62688a8a9b4f13444e14da5899a27626d1c4cd15bd368629b8c8e9b3f0c9418d82649b37366c5184d9d8b6e17442fcc5f904d5366e2668a3e9b330fbc16940af81ee02ba6cbc4d3163936562698b229b27012c4564d9189962cca6c7c2e1009230fa6c6c029187d25de2658976964f132c5934d8b8996276249bc4cb126d362626589d49b0f15cc0754d85804633ea6c1c1cf17b5) (ReplayFast.packedGroup 6 0x3922106c4410806375a105c0b9034507ee120825682bb07840a3815c838f11f428481b70822080c27e84f90a2a145c1ee81c7089612fc27541c7864a13120dcc47d0a1213e427b8403085603bc1f8419f88061094132410b89ee33cc28b8632821317ac320863b00fe18f205bc5970ace02e405b8682812f0fe41b98c030a0101766a5805c80d7005400b81ca80bb11f4228847d0a12125c26b846b00ba13f465584f880bb142426b847d092e11ac0f9805d070e01ac1b08df50392084428484d708fa125c23581b3068e07c40df848909da042412a823703f608d42628cf109ee116c22c84eb0806110c1f882ef021608c41c380cb012e282c4f28a21144627c450d802d16c904266fa82110a12135c23e849708d606cc0f88203097a071c1a381fd002a332204bc3a5078a067a035c1b31bea142426b847d092e108c1e5821103ea11ac02e838703e2072c04b83c9002e042425e84a908b611641018be3082208d4065806a833f067c05c80b70d2a1a4c341816d0d31067e2b3819f083a02d434d86a90d561ab428e833109cd067e39d87390e7e05b620c83310a3e139a035c443070e003c004806b047e0d840b6819f13de286c4d188c119fa278a0cfc38d16a22c7c54f8b711112392c4f9416d9322288c3098a4a8213100c1a3800f05ee0fbc72d40979bea142426b847d092e11ac653405d88fa142424b84d71bea07c402e8d03101901760d9847d0a12125c1a384d71bea13a402e825b0422131427c84a708a101766fa850909ae11f424b816d0846203428484d707760f141e484e9074a06cc201847d092e0d1c6fa81f1091213b465584f9021201741018cf117c638ec2628235093a025c3f787f10f261e9c3e986c10e261f8c3de8749041e067c1ff81b8812f169411780970e3a1c7c38286890dd21bbc38786f90daa08340cf81b98662078c34240978252029435a86cb0d921af428e85010be6189a02ec19d037206c40dd84ab0b4a025c3ed87950d921e2433f871d03ce00dc02e820b014a15aa04bc51f0a02188c31286290bba14fc1b780970d121ba437186ef025608340f385af045a1c7a04bc0a50d6a1a94322869f00ba0cec04b44ab8fde22743f887930efe1e9c36087130a3e08340f3822d0b4e0872211c1f108fa13dc67982370422080c26084bd038f13ac2218dd682db05b41d28e5482db395c6fa81c9038e02840d9847d0a12125c1a384d703e212242768e590806099427483c9077600541b08451195613e466483f11cb60bbc24e845b097a12ac085816d0406088411a8423045e16961fd83f90e3908be117836e88471e9c34b87ef0e921fc43bf86c10f260684106842303ce1692117c5d90a8218ac31385010e9e08bc3fd4e5b898a09540fe4cc988060fbc00682f6995711f428484971992129c6554e599bea071c23e8509092e135c0f884f719e608dc10184bd0a35395e2218e5588fa142424b84d71bea07c4681845099270fe46494e5386f20f8c1324e51853a302a727c021053a0c1c63b4e4d853612c2725c1cf02b1317622e814e8af300342bc4a5983a2052a277c4ef09491abe62e848507d20b5c16a8301190108fe044823f011518660ba82df0c311a6e35780b90d3526864d08a591349392619d852c98d31bdc38984e30e3129661c489a28d2f049c0958696913b04b4094864e862708ac189416d837205b23afc1a1006231a23abcd4b1135169628e85a48837106420d877c83e70f240f984ea844b1d5c11482250ebd0a8e61182a2887b227421e866e913b00d401886b290b305540ab88668433086452c8858843305540ab889c8157086405543a1888a112c1d04e47885e13da30acc1d181a1852722c31b054a0a3a721c4d310c913de23e84f69c5313444374315862a38a230ac29b0c290de61b28363072e0de41324571809615c2676c86f099221b2631c17f05e606ca607c29b181e347a196c341069a0222164c3d119d909ce1be827304e90a0614e802105020b241c383cb18c609b210ac8b9050904365ff832d042a043226fc129024e137a654cca906c9390621283f29c57134c4174d599aca21722e6c30705b217326a0cd41130932de0288cb699fb012c016857099bf0d9414ac361052a33dc213840119b60992660c29d1ab1324e2818c0306dd2f8e1088be29913109c19f8264873b0e7418f828e97f70b6c5fd4be785c23302251c30d05b630020a4c4a302912f460e88c2c8077324c01d4b6582ae0744554cbd10275230e16c88c291730e1c633826c903f13442668b648ecb287c1cd8b6e8a270e0463c44a380fa00ea1dac3e906c5048e121812283af07840a381d681a704ac1fd80a501a5057619c803508c60572189c42300fe128c28941a3834601fc1158aa8844f0ccc25081a317ce0c4a06ac22708420452019c03303c60ed406a4729861a01440118bd28aff0de41b1455780a6012c45c424d803e05540e8858c81470ee4132405f80be028c40f424999be15fc7154247848e092412680d78aae035a34ec38106c1141e10785068be7107c19885f289cf04a41ff8c8904390c962748264857f0aec19282be886b10ac0924335824e0cd403d82ff88421562035c44b088e01ac2738cfd05fe327c23f849681c307cc1e480e0824710d4091440988120d14132468d869233f2059c68d01661a7c05c869c8167))) (q (q (ReplayFast.packedGroup 6 0x1224276852503f610bc6098265074631e41978349016217dc059c0b3086e02d4304861f0a021dec2108734816b02d4210865f02621de205ac7330a421c9a059c0b30dbe1db432f87790eea1dec1ff83ad0b3102ce05a80b30f1a1d740d18734816b1cbc3ad81a30f0102ce09183dd045a18741d6857b0e561d6466e865c80e700c428484d708fa01cc236845080e702d42848df508fa135c0f8803119aa12e403f8461092a017424484ed014a01cc1978349016607ec091812d0eee1cc43b7877f0f121084095412d825a106420e872c825b04b4253877b0f1a1dcc3ae8c7b04f2089a096c7630e5e1d6c3ba820b0f01048e093812d0cad02ce039832f016600c425c80a50a1237d423e84d703e2335403f8461092a017424484ed09f203e40768225027e106c25481230a3e05b427186db0ec2108c3b1416d897a1e1209fc7770f161dbc3bf87890f0e091420f812b875a08b2039c031097211d405280730166142423e8495022a37d426b81f119aa01fc22a84e900ba12242768265082610a41f384f90bee03e411284a905ee0154036822f011a02840958777099a25d2095c12302021b9c27186da82471e44271876880e714246fa847d09ae07c40188cd5097201fc24a805d001600543468072816700c425c80a50a1211f424a81151bea135c0f88cd500fe017427b8cf31bae08dc222810b030206d417b800b002a01ce65080b300e5045623e820c814b142423e84950a4a0d840dc407f988e08c40ee4073816a00c423a845519aa142423e849500ba135c6fa81f1091213b4065807309f213dc20180ed06c203e403f808d127501fe03b826300fe106c0848c7b014a0eac28f832f09ce0e3a07cc23304ad0296131810918f602941d580a1002a0e3c08080d780aa0bda039c3611bea142426b81f100ba07ec04680cb006211d422a8cd509d211f424a8217091213b403f80d70406145c17a8183039201cc052893a81af14240188df509ae07c402e80b508fa125410b825502f614642208445034102d6018850909ae13a423e84951bea017410b82e505da359c13283e509ee33cc28b81fc814b042413183ab13420e3c0b680a5031a1d6a03fc93913de098a018c50908fa12546fa805d042e135c0f8848909da13ac0f98ca51c3e112c22183a5022a07ec0d581d705de32f46b385f700fe00c409f838f02da12745ed851b04aa08f40c180cb016607244cf88bf01f22782018c5f702a6011c01880d7025600dc05a81230486079c20c8331045a0a8c34041e78e22079c3f542a38256106411687210f620fec052807d048d090e38d87f903cf171c2b7821c824719ec38b87f30fda1f9419d851f024502d601b80b481af054c02382cb0676035c34386c30d8a1b0435d85230247106427340d7867604b406b86cd0d8e0c1435f40d7806a02d62318756806317dc01882cb0d661ae435a86b70d6204b41b9407f836a02741018243011d00c609585f700fe12ac018845108b62f6a03fc12b0bee12ac01882430246333c0ee82a2806300c43ea866f0fa61f343eb879b0e86148c1ff807e80630fec05280310ce61f643ef87cf0f3a1d1428f807f845602d419a40318a4600c4333866d0cb20ccc115807f0ce204ac20c80b50ab100c60d481e700621cdc19e80d68957192c38387010e0a1c243818373867a0c1620c84a682db0e3c0b6865d0ee61dbc3b8876d07fe0c120b6c16d06e60cec28f850709ce189430584b30f0e10643bc416d8cc2197c0b68664871f1b7c36e86490dc21b8c3728419066204b411643738f061e243bd878d07f60c1620c85ec8597191431c86410c7e05b432341ab8a1237d426b81f109d611f424a81ab09fa0b2c0ebcdf500ba085c28484d703e201ac2bc83728357045428484d71bea07c42758443046e146c257824e822b37d428484d703e2017423e849509d613e40d581d70229083e37984e30e1504566fa850909ae07c402e847d092a32942758447088613dc0d58115042e05040c141d784aa084a0d5c4f70a1211f427c8df500ba085c26b81f107de1044035817b06e503b607685f6834301ac17b411585de1d0206fc3a707ba1874315857b0b3e179428780df0342049c05c8115045a0e3c0eb83050f49068628f86d90eaa12ac3a340df8a3e1eec37f84ab0f8d01c610b81f10406088403880b101be0f7430e862b0af6143c3f487510f5e01fc08a40df8f5a1d3c3fd83130fcd01c610b80df039201c40c1415d83560572049c3dd0202189438786ef0ca21b54382853f00fe068419d809283c3085c0f882030442159c26087490fde1fb43de8713024e147c28381a903c2083c2d345678ace07842b5850f0e321eac3fb87f5041e075c2d081290b5115ae31786310c3e16840eb86ed043a1ea22b3c7c30e7a1e5c18987b68983085c0f88203044202c406f80a10392060c02a806d09821bdc08087c0898302e40f0865b0da61d343a581ab0bd112a6260877f0ec61cbc05c84a8898312f4287862f0c6a187c2be83dd0f121da439a8c7b0ef602e406a44bd8f161e443be878f0dce0e9c28f84ab8666139a254c7850e5e1d6c189877480f31b4432680790dd5129e1d3822c88470eb427343dd87f21402116c51f07f208b21b9c44708960bda192c1b70989090620183f1088a0bda117c21702fe072a116c52d0c3e1402108c12d0752) (ReplayFast.packedGroup 6 0xc3c1848b8a81672354055c4cd11b502960ba8b00813b0ee41a68264812f133444f4095805a141201bc089065200da049c4cd106d023e26989c8811b06ec1a7407d899a2d4a03dc30918ed01ce618813880e318b41b2405d9bda14aa01bc31d04c900ce2698b168063142423e84d700ba00c40db803308a211ac67840339bea017401881b70a12135c0f88217040601c411b84f7038e203423584eb194a111c2218033006d01c623e850909f21454228846b098a112c2754033842e07241b08183190a0fc2018c5091bea11f426b80311a0e12542748033022a13f427c84c704aa017410b82f500e207240c14071842e07c401b406d885608d40778124806737d428484d703e2017401980a1042e00de0a081ca806b10bc6ea40338062341c23e8037006613dc2178dd6806700dc28484d71bea07c402e821708fa125401884e9016601cc07c806d08a2115c683807f08da103c05a803308c21224276819f084a13cc076832f073e0e8c1a98c79016200d4038813100fa0fec03d80c3011a0dbc2f185df0c42182c04786810f621d7c366408d87620eb435c407b811a01ea03ec7d70fe61f0433e815d0f5101ee09483fb00f606a4069860f0a820dbc1d6879f00fa19d203dc7530fbe1a043d887fd045601ec1d6851d05fd01c6058848907fe087430e86230c4a15ec2ee860b00f2023c038836f08720eb4339879d19ba1d12038c7e50e961efc038867a80f308d41094035816201e40618235023e080c03b819d01261c4439087230e0e194c38b868b083e0eb401a83f9048d024e25b86070c1e1824315855b0c3e02541ee809302610256327843d0129024e39286fd0452107c24f851080f3023403c809302621954390807d0de1024e28083dd086e1c5c38686ed03461b4a03cc61d0c4a15ec3058079011f06a425b40798e221bec36b865300e301ec06a40378a12135c6fa81f100ba085c23e8495006213a4059807301f201b422884571a0e01fc230848909da02e401b832f088a0b941798dd709e603b4038807918d20f74312860b0e8210440ce84b70e461bec271871a80f3142423e849509ae00c427480b300e637d40f8805d042e03e40368d07006e0b942228dd70172122403c40718a1211f424a84d7006213a405980731bea07c402e821700da341c052808d1bae114422b807f081e02d401982d70912023c544807100f303fc072874080e30234038898716de2dec0c6830d0dd501c60468071171e265c184807880e300b4038898d060e0134404864d0e221bd40ae86ea811f040449388db121e22cc038c18d061e1baa01bc50909ae37d40f8805d042e11f424a803109d202cc03980f900da02e422884571a0e01fc23680b50066122427682650826023c04b842907ca03b401b800b008e0bdc02a818102f6088403881e101be024a038c1010a3e01c201bc05d0a1211f424a809701da00c405984d709d209941f28429011e104c6fa81f1042e01cc07c806d0172147c22884571a0e01fc23680b500661224276809d002a0bdc02a818102f60404110803710da01c663483dd07f2024c312861f041e182c19c82110ca500de01b80b1019602ac2b380df00e102ae0808c6907ba024c312820f0c160ce401a8652806f040404680e1016e10f449d809301be042401b820e813b0174284847d092a025c01880b309ae13a413283e507ce18b46fa81f1042e08bc0358240812f142423e849509ae00c427480b300e637d40f8805d042e03e40368265011e02e422884571a0e01fc236840f016a00cc24484ed09ee042c28b817b02f2047417b8267001600540558ca1019a027406b8623016e17741ff80ff0aae26ac41d843d02aa025c1b889a9075a0e2a08ec50908fa125426b803109d202cc0398df500ba085c21d40d7933a38dc4cd409d87ee0f742838714811f341c292842b09ed01b61a481b500da02741328203023a023a05ccdf50a12135c0f8805d01f211f4018845108ae341c03f846d092a13a40598073016a00cc24481310172099420980d681731224284847d092a135c01884e9016601cc6fa805d016a00cc228846d03e2115c683807f01f204c42078461065e11141728dd7014a13cc04681230ff21ec43e287530ffa02e42718312824706a409584b70c1e168c091807d894201f4096824912a207240aa894882631f443dc87a30cf205743f540d78062142426b847d08a211b424a84e9016601cc05a803308c2035c3ef86810ff21fcc3d883ad066200d40d3807d0496157404a40d78a1237d423e84d703e200c422884571a0e01fc236840f092a13a40598073016a00cc230848903520ccc069860f0b4604ac06b8d69002a02940448123025b128403e8934825719d433f866b0cd209e40a384a11545035e0d480d30c1e168c30385d50666035c091c7a90f5a1e7c1d380350495035e19984a100fa0c442f082c101ad045627e842909f1034e19984b6816b11f423784508167341c08a4073867e32243b584f68067142426b803109d2118423e84951bea017410b81f1091213b40398451081e341c22b846d00fe045405a84f909ee03e4076819f084a0cbc1a483a3016202cc06182350406067401981230f061e443b987690dca1a8c28e83ad03c61dec20f80d282470f7428386e08067188c312856d0c1612dc3b886a10cc600cc3b340b588c2)) (q (ReplayFast.packedGroup 6 0xc40fa83670c2603ac074826f04da0d6c08983fd099601721b7c44d0a52174c70d8d9681430f7422685290ba602841ca8907130a2d9c16d83cf079a30fc61b83ad06ce206440d803106de2dcc2ed8c430be10e561e88d9680bb0cdc1d4805c83af0f742268395004a075c4c18985125e0b6c6e6439587ba1134001854d0abe0fec235846d120e2d9c5db82db072a2dca236c3d106d224145eb81c1163911ae4e783d113a10fee22685290ba6000c2af83fb08d607045dc846d09a6241a236cbd702ea0d9c1b4803116e511ae4e789d1116e2f3416d89d3026235da226c053009e364a1fdc3fb089a00940eb8983130a24bc16d846386d22f0a226cb1d11e62c7c4e282db06d235da21fc1cf0c6d10f6002886488770b54682443982ea35e405c406f80de2ffa21bc2b10b9110ce6518af2812b0c040c48094885f10bc0ab8183026a2af2217cabb15f210b60e08d6c87870f0c47b442b91ba10a626688ec808f0a5c0234061805a149c2a38155053a12d40308cc0884f2acc1548aca8847055c09a4421905e02e44b9441f99462b3a20ece51181a0c120a4c02d02aa34e414e814888370c7c435416f82de114220cc3670c21104e2698aba82df00c4284836707820b5c0d9859d02de11ac6048bb8872b04c461f40db872a036c0904411803e38aa1f2cad1043227da1eecd4b07b90b9e42f8acf0762255a097c4850d9e0f94117832119ae04bc173828e8813055c0128de70a722c1c55f859514b11016025804f1151100e2298b7a8803134c47943ff86d2204a1fdc04b009e22aa1fcc45315b90fde4b58873009e0ec21f3c4cd11210f7668d8d5c8787133448f431f809e0bba0bdc509036616740bd8cf085ab0fa41e1848505aa33d4146831f1b650f0e1c88d528783013c0128c3e876305543538dfa875707445ca4359860e30841ac8bd2874f0f2c5d743a5870200c2165c0cf05950dce61c837317e50e86183833a873f16741e58814873b0134464438f853a0cfa1c5c213052e01ea1b9c38707962f220f3c1e70c190dc62e98e1a86bf05ac06982b319c60d0c23a434f82ea301a1a0cc1d0b6a173c1838c730002320219fcc2f05060d9c2df83630b9e305219ecbb11a710cee6108c3d17a50ce601181c8866b014400d81c88667056c00d8bbc865f05d425a4329803e203a154c157037b14e45de85950379084e1be8273187209d42128e2081bf0aa41be82131836037c13a432386fa30e45f982351c8108b61be822d18750bd617a8c38837712e46d581ba863b0b646de43198542007c61b429382ea04f2148c29105250c5e1cd8294862b00940f0431387123422188c30f031a0252182c29d04d90bfe22b816508e6381c65841e383c6139409142f786ce304209dce51186204ea17ac39707220df411a822d04c90bbe012853685db30a4616429185560a4214ac295175d068e0d18a4285cb0f640d242d3870e30e205ec01f029616542a4856901790b2e0e085868187109406140a3884a028a15fc1c1135d07fe0ff80f4855f055c57e42ab8722367a153c4d114550a962688a04854734a465441218242031a144c363085a0d92138c4f70866185a128c2ad04c9037614480dc830b06b40ca82510309098e1be8c39089a09d212ec2b504e906de18b81b684af0f5c2bf42498492335a066ce250199095644c80d113b107c612284eb04b207c4665424589b6091426b424b8d9e09262278e00848f2ad46c08a34848b086c286424386fa0d7a120c2ab027e099462682ce847b08fc04e8290846b374c2028bf2845b0a9413a833f186504be24283150d9e0c8466b812f084a0fbc12e822d0016027a109c2a904e506be11b8212813f08fc04f81af04aa317a119c455101908c613a834105a108be66b84030d9d08b6190839d05c60a3c1ca826484570df4018422984ca18b41cc8364838f174c0e3412b88ba0d840958364841b115467b820d0525089e1f582d2844b008c00e882c844305d4472413f87be04fa10ec2ed05ca099210cc1d50c6d085e2698a368423120c228413b82aa04ea107cd451591083615782648417092424740bd803a32fc068829718a602f20fec2d9092107ee6458502806700cc5ae41f3965e134c5c041238246079e61880ec83c7056c14f8cad01d90786028853880f7009c028807a837b06f40a541d7804a00b445541a9870e3112094cc3917e60e1c1e58bc6824f06346c185910351039e093812901cd072e14e8c76808f033c02341c98a6214a42e781c78b7231ba0ddc47b093106e6010802d10a106de1918264836b29ac2668a5c83570a9c1c882928353013c0118c94834f06a401481a6835306a449c801f105106a60128023003620fa0d3c023003a20aa0d1c4cd149106862668a4e826706c4099419d899a2b420c1c157177635820bcc4cb16c105b62668b5682bb350c5884147803e074408f414188ee11c209fc3d704c904c61b38030825b136426e83c1087d047e0aa8aa881ab0354138811e8257100466d83c2824b013416d8dc08247056c09d411f888a0afa08ec4ad0061045600d8cc2821700947084109826e0862080c04d17f503fe0108c7e81f3014c26f40ef88ae33a2076c0211789038622c831881bf109c71140d78806322206ac3bf0811034e22b8cba81970e8470e40c38776099205cc175183102de6d88954816b) (q (ReplayFast.packedGroup 6 0xa5c403416d8612013c012833a82170c2419d40f981f22ad400583dd00662adc02780250a4e163c55d8c971c1e2fc40854135804a2ebc18b83cb08b232dc7078c97168103e6005803307ba03e208ec1c9164503e6012804f0a5203e455a8799046634641c3811d038e0f9208ecb03043227fa089c1c71589042e55981c9157903e658e87991a320e1c50482191665023e240840e806700cc6ae406795de2ae40b68af4806734ec1ee803305923782019c03300ce34fa019c3dd00ce37bc019808f004a2ae41548aee811f37bc21983b10879019e69d803300ce023c593804f004a14a42e985330ae614e42fd85950b120f7408580f91932044c08e8bcb06060c2c5ea82dd0016216409c817102e6122c2098c9705521194233814b0316202c1d981e50b5904765fa8b0082270f74085804f004a14a42e98113179a109a089c04f004a2be41548abc8217013c0128ae505522ada047c08f0022013c01285290ba63264089804f004a14a42e98c990215044e5e6841e8217328c580408f87ba3782033c3dd00ce2c9c047804f004a14a42e98c99009e2fc42048afa814313345c4408f95ca379c5f88ae880cf08cc593403387ba11340198067011e02844c7810b001620d2085c32f115d0286047806700660f7422680250142042c089811d11ee0aa448c411d804a047416f84390016226c1548876823b2dfc0ab8bbb0269044e5c98de717ea2e5a085c00b15e2042c41383b119462472085c17502160b7c21c8864821712d444940a1920e2dcc0ba8025163e2ee40e0801513a1023e0338033011e0f740058411089a22a429c85890016134c210408f80ce00cc1ee844d004a14e429485950ba6023c050810b022632645fa8921055223ea089c11317ea2452085c0250a7216542c4810b17ea00946bf85290ba632642698b468217044c5fa8b8b08462e1a050c0250a7216542c4800b02160284207848111d5028600580250142103c6bf848116010286050815501722cbc52c8b8c8217009429485d319320ec42698874811f009403383dd089a023c08588f305522422085c0250a7216240858d7f1b29042e5b5842316d103ee2668b78811f0094651808f01f62432047c44d004a14a42e9808e81f72db46bf8b76811f326418f8b6f03a22c72033c0671a7e019c01983dd089a023c1e183dd089a11f45f8840f1672368408583ab166d023e0128907163e000c2af803106ce0e1440989d080cf0f7422680671c26009429485d30802023c64c8bf111f61334493408f922e133447a40679a7600cc1ee844d004a14cc29485730ba6019c07d8c9907a20394018811d17e20e140fa8bdf011d03ee2348595046603ea0b6c15714b103ee5f880fb022736845968df3171103ee59880e9899a2e3a050c875099a2262033c44d004a14cc2b9805d07a20394018811d070a07d45ef8d8880bb2dbc2668b1c80670f74226805d0066019c4808b5512fa2d6c16f8439110a0094001854d176e001c4e54067889a240c033897b12fe0b7c0ba8d27096a172c418854d176e001c4964067804a2b1c6bf8178806701741ee844d00662d444be802508fa103c5ac82a9162100ce02e898100ba0f7422680250a52174c2a5806719322fc4019406782da2c3a02ec05d07ba113403380e9014203ec45789111236009416c8529186e174c14b8c0106020c3462d891c81f70f7422680fb115a22c416c8bd5003e001c40e40fb804a14a42e98e2f179a32645fa8922814312240508113115d02861ee816f089a03ec16b8e13004a02820b7c47d089a22b4012816f17e2244c6d0891481d3019c07481c303ae34fc0eb84690b1207ca0fdc209192507ce5788007017221920ebc2db17aa009469d41c385b603ec69f82db02620f0207dc3dd089a0f440988bc281d3019c02e83dd089a03a44c480fb170211f4012816f17e22dfc6d08b8281f711a42c480b9000e224a074c3dd01d2019c02e83dd089a03ec4b684cd131903ee29c858901f602e407ec00710c503ee0f9813107820b5c05040e787622cc2050c47d01ca05bc01880e70a122fc41c181b3092a02841f8406787ba019c01280fb126622bc4c480fd0aca07044b740fd86ce03f4018898f176e31c470d40fd879a0f3c16d8801100613b41b3836b0062263c5db81750a9e15442a685850bfe172c09e848f03fa17c40e181fa81f700941ee844d1c26009407483d105b6118c49b40e9804a075a033c05d07ba113429480e900ce22ec47b89110306246422a85f9101a246a033c3dd089a14a42e980030a9a14e42ff84ed15c60b6c61f8c37075a0d5c2f88bb702ea019c163848d0662105c40281fd01fa03ec347435787ba2b8c16d8c3f064b0d9c11bc03115e1044e48d847d17ea103c48e8de7123103a61ee844d00ba03a408980eb1c29044e22681131c5d075e269896c8227000c2af854d0226075c0ba82e1176a26da0ebc9d707fe2cba089c0e5023a07d42b88d8a81d714a41b840e987ba11341e88e2f07a20f2c00185b10abe0d5c137861105ae03a423e80e7081e25b44988183131503a64eb88131199039e23e816f101a2fc427b8cf30a1206cc2ce82370a360286222832480bb075c02e80251a8101761ee844d0a52174c050805d120e386c5b3405d889a14cc2b980e70a52174c2eb80030b6203941b789050ffe22ac5e6890b023a) (ReplayFast.packedGroup 6 0xb6c09e8c3f02ea0d9c1b48c790649018e0b88072807301cc1ee803900c3237c471806111ce055c028802503790186028802509a623940e488e9194608cc47583a111c100e603083dd0066366c039811508d21654012803900c62b2c0ab8a5915a1018e2348595009200946cd82db187e0d9c63c84d300cd00e6039819d07ba00cc6cd8073022a012401280030a9a151429485b90ba613b416d84a304d630fc1b38c790296023c0aa8091101e00e403181bf019e02ba0a5c3af075a009429485d30612338414c82c3082a0d541fa83d51022179a047c00710d6023c43041158a263712030c06100e6133445e4061831601240128469000616242a280b91366018408a89bb029626d20c5c07307ba36945d580730316012401284cd0385062e03980331b360124012818b136a33841c38c611ae5062e29485d319c60c042f8814b88aa20344de407392aa01cc1ee80331b362adc6a48abd157231e4028802506fa04d60e48ab281f70c341e58bd280e703ec0198d9b00e625c469d896f18f20d9c630838707da00d45f8822b12d6303c4b4407382e603ec0198d9b1a922aec0c58ab917e208ac5598073156903ee651813502e600cc6cd814b12aa352455f8abd1572318407d838702aa2e6c42e82d900162aca0a5c95502e604d41ee8d491c1e014455a8ab9157a2b041048799156627d40e3853d186904d61ee80331b3605cc651813512ee05244b74135826a09dc0cd814b0317052455c414b957e05140c68309032e2b041c48bc70f420f2c01a414987da318401accf3006a13da09ac47d081e2ad2093cd91165504866f08dde823b0c346004113853a14a42fa85b902130e1c633830481f30c1c19f40e9805a06f2073c375045102865d7839b07c20d8409081eb19fe094c21a409782aa007c0de4033816e028407c804f004a00cc1ee85290b8a039c04b80e9021205e42f74109804a149c2c7810902aa29642a385290b8a05245ab837f06c20e1c0768b888213009408580250a4e163c44a815714b22262074c04f004a149c2c785470a5217141ee801501d205540a48a5902162d5a074c025009e0f740858025009e149c2c78ca3112e37cc44c409781ce03e401980e9012e0094027814a812f013c01285270b1e044c08e810908b20c5c04b8157192229644254109828a042452c88a4823b013c01285270b1e36846f9889e8227013c01285270b1e222c0ab8a59112103a6073804f004a028407c803307ba005407483b1023a044c1198ca303e5044e01285270b1e055452c83b108062034012852902262b6a08ec04f07ba03a41d883dd19462ba2074c015004a013c074811d046605da08ec0250a4e163c44181c9111a341c4478df303ad03a644387990316211a073c0a101f200cc1ee80e7009e0094293858f0a8e14a42e2801501d205240858b0e81d3013c012810b10e9039e02780250a4e163c29485d30066028407c83dd01d22adc0738ab502aa04d40b640e787ba00cc07c80a101d2013c01285270b1e039a074c04f004a149c2c7801501d207940aa811d04661e6409381c916322efc5034127941e2efc5a4411d824e2c34683811c83e70b9c0e48b0083cb0054074804f004a21cc4388233039221ea0bbc85f039221a2074c04f004a149c2c7887502aa2c743cc8a09177e2cca05dc1eb06c1028605d80f90142013c01280e9029705540de40e9809e0094266889f030620f2050c04f004a0284019810b006603a40a58ab508b20c5c02780250a4e163c0aa816d95822efc4fa414b809e0ec455f40e9809e0094293858f017603e401980e781ce21f4439887908b2055c18b814b180a210a073c04f1b4221e2050c3dd0176013c01280a1156d02ee07c804f004a00cc1ee80bb01ce042c07440e7817600cc0b680e681f7323c1888595070e17441b283cb196d039e07c8ca3009e0f7407383dd10e902ee07c803307ba02ec0748177194608243cc8233009e009426681e50392286407d8b6283cb013c0f980fb174d05de651804f099a075a074c04f194605dc44c83b101d105de01285270b1e37cc07440bb81f200cc1ee80bb03ca05dc0fa820988aa08b20fac03301f207d4651804f05ce013c01281c904662d220fac03301f2328c1198025009e07d40f981c913ed07d602780250a4e163c0ea8bbf02aa106a0f9c8490762289a0f2c3dd00661e640bbcca302ed075e44883b116f505de07c812787ee2c9205dc04f004a2c7422a8799024e287c088853317ba337c1c382550175049e02780251412149c2c78bbf02aa21d207cc00701f103ee186812681f305dc07c804f004a00cc1ee80fb021613340eb804f004a149c2c781e503e632440c189a483e72dd45d18a2508b210fc1c38cde83cb0094293858f1b42360c51241d7809e371c26685d3004a075c0f9818313aa07944ef41f396ea2e8c0f2c459062d075e6d08cb7074e2dd20e1cafd0306270207dc025009e042c07d804f004a149c2c781c3087e360c1c38d1919462b720e1c1c3194628020e1c025009e149c2c78df3140503ee0278dc70f32002c08981c307f2203407d41c3804a013c293858f1be62b7a0c5c43f02f30e1c34e40a18a4e163c050815714b2060c4ec417781f205c61ee8db481f30f74019817101f101ce0ab8309053605dc03985c082e70f7455b4171809e00940858ab682df))))) (q (q (q (ReplayFast.packedGroup 6 0x692033c881099221fa02ecb1909922c6a02dc94f004627aa01dc03b105e008c421403b8036007449e403388b2117454b40018002016c02e8ddc800300cc1ee800101fa00bc1ee8033000200344718015007500ce00080a900ce016a000c15700b600cc0578001005a01cc0568068800302bc03980f707361a7401980af00e603dc5d783e107da0e6c1ec83dd0e82039c1b383cb0192007c00080a900b6133405f82bd139903de6d1805a819301cc057815700b603245d783ed1b36014c0de40c9815e02a402d89b5001a2b7c0e88e09074a38fa039c0731b92016a05fc83d000a22f2056c053055102a6039815700b60f740e08d61099a16242b180a9015a02fc064802d003e1d9463080f71b3503260ab8d610b062ec426681c10b1a073406483870eca048c68f889900162d5a064c36101920d9c16540bf80b613341ee8a1e815b02b4054c05b099a01cc0ab80af015200b400f80bf1b360fb45018baf15bd02fe6b085890ac615440e080bf01ef2b7c1cd836106ce21b45eb80cf800a23b205fc84b000a23145db8bd7026228a2054c0af00b6055c6b085890ac613340e080730066060c0298d9b07da31e41b380a901ee2ffc50140af9ae2016a056c05b1a960f746e1407382ae016c02e83dd0162321c6b78073015a02fc6cd804b015e238a05fc3ed17de26da057c00d1b0d02b6057807380b632442ca85690052073c0ab8c871ade352c029804d1b3601cc6308387017e043c17584cd0206144c45a407393720034472405b80b601cc05680cf11ba003400889b115662fa40ac40ad9bca016c039802907ba2adc09d8147156501ce03989f480d3366c1f68c6118f20e1c056806880e704e46f2805b02ae00cc0b9819b00e6366c1f68c6118f20e1c034419b801a2372039c17300e600b41ee8ab700a62374002811310b905ce0198055033605cc0e1801502e62aca0e1c04b005a01744d88ccd0b1210bc1158ab282e7012c016817305b635d20cdcd9b032f0fb463c810d815a043209cc1391b3637941f68ab5175e27d209ccde500b605cc019813913ea014c55a839b06c20d9c07380cf1b962aca09cc1731bca27d40298033156a0e6c5d7836107960d9c07382bd1565039e5d783d907363914073405b80ba2aea02cc80d0a1212ec2ce4057809a239a01dc15707ba2b1c431801f0542065c02b85770272016401d405780b6015c590826a832f2b1c18c84b505ae0b846918e2c82db239c00288668277055c01480b10022237402685390b2a05b2067c0cf10b904861198dba820308cc55e409595d613340b9405d80ba357c2898094815b02b45ff409580ba357c1f68bf3020201746af8c6118f20e1c1f6803307ba052c09081971aca00b40aa8069012a073c130858d136502564fb899f038204ea034c11717fe04340348087012a02220cbc03300ba357c1f68c79000a31841c3810107ba052c0908197009a10a20cbcd5f005a0e840e1841e828f013405e412186ce2acc0908005083a2172090c36711ba043402682db1b1a27d2086cbff08160432080c1010066357c0908d6500fa26d40e0814715bd04066af8033032e0acc08041978066357c6d1812180fa2ad2067c00511b902be1ee812080cf0f746d2405d80ce366c0cb805d07ba02bc029802d19460e840cd40af805a005455b89b70382002c431880f009602ba02ec067032e0f741048d9b00ba014c55a800b019d065e1ee8d9b1a96019c571800b00a62ae404b886480cf065c6af80671b3600b41ee8ac700a60e8420f41979abe019c6cd818b00a600b41d081c90226065c01680530742070e00281151a0e066e55f84cd160d065e4358d0710d1062e1ee814a82e3012c471414b9b6a2ada084c5c30b6e0424728413d88fa00c428483671a5a1252033c033027a019c03ec45505ca31041484067827a01f40338d4b1aaa352c6cd845510ca007c40680530a5217e4578413d80fa366c0338ab500a6033e04b83e680fb352c01980cf00fa0acc564810188aa040203ec0cf00fa2c32067c0331a96033c6d18455056604046b14115817a072447440cf80ce00cc55a84550566033c080c2e50521033e6718301000a366c6a5845500a613b4472823305b604045788d9d0bf208842c485ff198a154c09e81fd075a2edc0fd40bd8a52174c16d8e1b18da30fa033c17107ba352c067886315c62b54119801f02aa312422a8ae713f62bac0ea8de9017a05d403389c6819f352c1ee8d9b00662b1c5718ad504663124671800515ce27ec18d88e30052106461d40af8022238a039cab300222372033c00d11c5018e02488e2807300344d9403380ce00cc6cd80730072134c2668063015e3382031c3dd15d500e603980630072014401284cd055e06f201cc03900e600cc6cd84d3099a033c1048af4819f2b5c047c37d18f100e601c80679b6201ca030c95912ba312449d4039807201cc030805100ce07042668329011d02be1c38c6115e9023e002886c80cf133400689c080c30f7401c807300c207040028863028e2baa030c03907ba00344db403980e6009401c806300a2060c18a858903820f740198d9b011e2b2c0338060811f01cc1ee806100e600e4012806300a214a42e283150b12070426680331b36019c04780af158a17bc1c38c6116bd02be0e0802508aa2ee440681751599023e269807280cf) (ReplayFast.packedGroup 6 0x31841cb8391004a144c03489c10522099401e82ad10d9036e2068dd281630b6c5e78e1a8103020407b40ad80a6037a040c02508ba337c1cb80e505ca0aac040829081432bac4368afd024a23b2040c09d047d01fe0ce8ab280e70a3c1ef843680db0124464403985ea0df461c81bd07220e5c1458265007207c2012c02500da346c6e8402580da009455b406d9bb6009468d8db480c32cd402ec4d1099a2e42023c48517f100ee26688a68067207c02e4025804a25546d880258076018411580250066020406d806d16320384023406d804a00cc040803b00c208cc23e8051028a01fc284807300da280a03fc1cf05de2c1a039c07f0259009626680a10066020401d806108fa00940f080730c060734284806d14220c340c684e10949028601981d501021334039c02503c2165405840618102036c0198061002e028403940479696011c509407380a2009429480730ba6011c08e8a2905b22862050c08101b600cc028802503c216540398d8301c22c62030c03b00a200cc01280db002e02b4030839b175e31841b0869d05ca0f2c1f080a106ee09941568c1f051d0186028802500c102b6040803303aa009426680ac81032fd401d4061899a281c0e48a0e808f009402885310aaa0bbc04081cd021e2f8201dc047007600cc5d783cb00a2009429485d3196e373a023c0471bb62852023c0330076011c02880250a5203ec0ea8b4b169e063403040fb80a200cc1778dce81c3014401285290ba607842ca80b103aa2d2c2518d2a81630094707814c808f02c402880e1006500ee02380fb00762aca07dc81f0077116401d82f4808f03ec54c826700a200cc0128459093a011a07dc033004a1164028824f039236ea06dc03301ee000406d8947006603dc00080db129502060288025061a020206dc03301fa03dc0008051004a036c08089e714f203ec5d741018002297402881d105de29a206dc03301fa03dc000805101b600cc07b80fd03aa014400082ef099a29ba06dca7101b629e207ecbf501ed00ee22a803a81bf2b440e48b028077037c0d5803a81c30a9452880db831a3092057c2d901f902b602882ef168e072458b40a7888e110c1c8820c80c30c342e9860509de32da02dc04d00a222a201dc0e1015d00e61788274806700cc07b803900b600ec4aa8db10077117417a8061014e11740288317001200ec09a40a788ba203455e406188ba0bd422e831700c20024056805103920672030c45d101a36ea02dc03301ee00e402d806112aa36c4030c45d05ea382c18b8061157a27d402880230269011e02381c91631018622e82f5062e01842668a03099a014401180a703922b42053c051004614a42e98e0b099a2e9c5b08a770e52128c1e5892517de27740e08333000a228a039cb6303922e9a030c45d17d9016e019845d01ee0c5c01c8e0b05ea016c4b88a0d167e0184589405b932a117417a8e0b062e2b2c028805b0206072202dc4cd173d011e5a5824f169100ce049803301520404011801b00b6029c0238073011b133454e405b8036014401c80db011a016a06dc01b004601442668deb10b60e6c5d78c6106c20f2c1f080db06ce36cc15e8bc311b60b646318aac820300cc0808121002e2a32090c0330202133400b8a9c820302a40198a7d00a2072429485d317ea13345578aad023a128c16b88db02fe06ca07eccb504d500ce0198092808f0e6c0058c61002a0282019ca550072011c09180fd151a0bd4005803310ae33bc1e58243051609ca07ec051099a2a74005885b002a0afc19940a7834e002c4f64047808e024e4a9894e80db0e6c5d78be118c2333c03684f8808f29540238a7c811b0e6c18b8baf10ae31841b083cb07c2036c1b38db3055a0a3c5e182bd05ae0b6446a817b1529011e04980a9007202341cd8047004637aa023c0510392011c1d28db6811b014401c8c610d3a011c011801b099a37ac42d8317175e036c1b0807107960d9c1568bc3057a0a3c16b82d911b605ec556404780a207840e485290a6616242dc8561099a2ab44d7803117e207046b08367027a0ccc0a9826d014e0234023885a812700e40914073951a002c42b406180a20ce201cc03901fa01cc0078cd308aa05940a7823902ce077c12c81e903da050c0c38d0b033100e607b80fd0072082403081011566024c0e4410180a22552049c23302b2312401d4061820200e601c823302b20824624827713fe0d4c03089f7066a210201cc23302b2082401c8a67044a251452f8051039100e609082090466056401c8d9b033a014c119815908aa0b640e38c4b1b0a00740494039807201446d84039844a31841c38531039205dc2a7895715a218640e988df167a00e207ec0f70412312411981d71b3627a4119820900a62a1453f80fd1299075e63c8367150a29fc4f4894d05b2008c0288c3e8387002417f40db8886036a0dec37d0469047e00f811e834b0b8c11840d5877e03520cdc4251a61060e1dc823a82e7014c1ce415988ae0d7a09dc47d1bf9032e1ae80ca800304dc000407f83d201fa09cc2db1aed048e54984cd1555040e4af802313f902a608180a91535040e2688a4681fb36140e340ad804602b207bc0c91616133456140c98992134456040bf95fe132457e40af9ca60f6c1bc40ad899a212c00d89408153133455840738736115414a406987b6)) (q (ReplayFast.packedGroup 6 0x9c67d85c517b2219c7028e288297013c01380150022020441d8825085a21a209fc13f042d05161878d38827f00e409f8e4309a62b2414e807515e6050622d8210827f005401c8e43042e32342c484d3137236b457784d11c0a2bda09ece0515f904d6010882882670c24613406582ea0b8403240919636133c588408b803601240488cae8073022c011cab5011600e200ec023003a20ca097cbad050a21ac14e8ace8243032c431408f804a2ad2045cd5f00fb00946d140459abe009403e8ab501ee040c03e8d5f0116001446e812100162acc16d804d14ba03dc0228abf1b3631cc1a085cb1576153406d8abd000e2edc4d8408b80fa03dc0458103157d022e03e885d1abe03dc090808f15660364065808a81af008417e8282811f01f40908d5f0022237402680d680fb357c0128da301ee040c26680f70242357c0da808f000a011403e8d9b160e23b4183800b15a2331416d836718e600c42e58b03000e15345db8dae811f13346af808f1b36014c58380d710d9023e6af83ed17e621b40658ad0808b00140128c6118f20fb40038197008a0edc1d1808f03f2110464e40d7860e035a096c12f09922d0c58c812d11f904be5a288ff163604b616d8340825704ac264887f004203641b98b188257220401083731102036458d4123804214a2090c18b01ed032e14e8021019504661be8bf318720b346e982750572086c1dc825909d6136a08ac2cd04ba04fa087c45b17da0caa082c3070be1040e22d8bec81eb013446e40f390e200841ac404581e6011407a410186ce0c1207ec4c915bd03ee029817081f328e451889a71b5a213a071c5351be101061e3804101c503c61e98e1b0aea2f7a073c02b1a41039614d821481c30fac14440ad8b8a174c2dc828080df01bc05640df86ee347206dc45710190366010829d01f1035e010833a81ab0a742de40c786ca031c1b140cb98c231e4063c38705ed01be1f5806f17fd02b61f580ab821a0d8a037c06f020a33ac1678393036d01d60138074814f009c6a840a19ace3664180809f85ae03fa04ac34901ae2cea047c0cb074610c4078408b80a6366a043c44b056e13a40a0408185d2095c131852e80eb0c3c6a6407387d62fca022c21f0a4a13ea021ca6700022c1201ccd49007100fe2698039804a356c57a802580720e6c012803f00860c84124828f01aa0d82021c039073630e4040803f80e6009401c839b008600fc022407380720e6c0128321049601cc124404580ea2ebc1b08be518fa0a3c08d8e3d17c203640228e0303b900fe08b8d251846036401f81dd0472021a021c0390736344c68a80250086010462e8085018d020603a8039073600945d7869d06c2066c63e811703d501d621d814b00720e6c1b283d906c20ddc11480251b3e0a3c0738075001e318418b844f06960d146fc8367079605cc0408ab317860af447888f88103009401c839b18c20d941e5836101ce01d4007836702e6067415e842880eb10ec04a802500720e6c1938c6106ca04ac34e83d906c20ddc6cf8229051e0d341a282ad03d6046418b844f069637e403a80e706ce0f2c21d80811b36014c045800114be2f0c15e88cb119d022e53f8bc3057a235c47c408180720e6c1b283d906c20ddc11480251b3e0a3c156869d03d604641a2834d02563184193808100eb022c0c2819500ea096c2034081807200941cd836101ce31846cd805306ce0d941e58081000229cc15e84cd11a1020601c802507360d840738c611b36014c1b38365079604ac53f82bd015501f602688ec808f0134469403d809a237a01cc039007a01f46e8403d8072133401e807d054d00f62668081007200f40148dd915d608cc104800115a229ac00788ed009a045201ec025014e11541908e0118a20e5c1204039807a00e45fa8dd0807b00e45fa8dda8073023c01e8a7d008e00e4000801714b9023e023809f011e00e204fc047007202040238025025e002c2668a03147e036c57e4081807a385a023c04713ea011c040809f158207546e88ab3157631e4056836705da2172040c09f008e2b040ea8a31157602046df80df10ba028454c40df985a18042ca40a18002002452e409f808e00f453e4047808e3722040c09f014100d601a8364808f00f404080471bb600940348c6118f20e441cb82ab06ce099406f8291099a2a247068ad110da073c17640df870e0274196808b021e06242c98e16808f01a40038009008e13345448e0d138235bc53540ad80d2011c1138025000a31841f68391072e0a34145803504ca0be404d808b02660d42040c081015a027e227802506421b3c11782d105aa0f7c11f8349027e0e441bb828f05620f1404f8c85048902b6040803d015a13345448a3f1c1a036e575886d00a63442056c03d1bb613345448001001229aa040c081014300941908e01072e08f41eb837b01b60b3a040cdb5007a376c40684cd151228fc01480ac807b020401e8dd0810300f46ed4047808e337a01ec03d13ea372401ec07d08ba0bd401e407d80fa0092023c397072200941288290807b011c040845d004a028455b8a31156600f403e8aba807b00f452e800f00122374092885c807b31e41b38c61072e0e44012851300d226c41488265007a0ab442e40a1810200942668a3f15a201f40238afd01be29ac00780090141037e22e8c7906ce) (q (ReplayFast.packedGroup 6 0x13415e4045808a01ca027c44b01290076015801c808b013c0364039808a00e2045c59b00a101ee040837d17e6069412b8245018630e203ac959105a078c4af4073880a250a033c02516f901462dc85c501c900e60da803912aa36c401cc09f0c8601ec01c80670116027c028807300ea02440b3827712ea029422b816b02a2034c11c8199036211d414b80ac814b001405240ad804e30bc1b3836106c60e1c1e58bc7156d02966e7812d00c101d604f864300f6014404f8039004e019c05280f31b3614a42e980ad02d6054406980db047206640d88cd5052e01d45a68133166102b601385290b8a043a052c02701f214a42e280a508fe035a052c0270a52171406d810e80f701440458ab280e73794028c09f0c8601ec039809f0072009c0458067014a014408540a5899a00e406a8b57171e029406d805c814b009c29485c517b22b9203dc073013e022c0338039015a134c266820f014a009c29485b9170a01ec14d8b9502d6054406984b91a1606ec0f68239052e060466388e4815b01cc04f8039004e02b426984cd014a14a42e280cf101a0caa067c45717322f645ca407380e6116c127809e80e7027c0338d71019e11fc00280e100e5033e067809f08fe00e40138529022613342288457102e2e8a089c0270a5217145ec84cd09a204f458540cf811635ec053cd1b103d027e0678d5f0072022c033809f01e62af401385290ba62acc18e8ab6813f2af40a08005013e2acc0538dd0821f2afc5ec8aba81af035c5ec8dce81f3013c51840f3800a37da06bc0d717ee2d0a06bc4c917ee2d12067cdbb01ae13340338039019e035401385290ba60c7457540cf9abe019c01c84d1099a2c2c1f484cd019e2fbc6d740a7804e001465e83b5070e0d9c0538112819f009c0e080f9019d035e045819c81ab0144024800511c502b6045820e814b0144571409f80922372045c00b00cd01ce202806c80cf04844aa80670c8600e4045814500720294090807300ce022c04f830900a203540288b1701e62c4204fc02700a221f41ac8877029204aa045c0670c860294045806700e600e4013812104ee027c056829d01ae3344617836718f22cd206bc47f023a30ac2d98301067902b60488b0e813f029443a809188fe0382045c12101160504093408b80ce01cc09080a5007238e4048829d01160caa048cb0f029a0242045c02704ee00c40a78367185d019e0398039004e0484052808b00a20c2404f8067015a0e3c58a40ad8072029409080730116027c03380ad1565019e438887b05b236f42e585b117660d9c63c8066813f0c2402880271c72027c0e58b14813f02b40ae408b8242022c0a08ab6811701cc0908039014a027c045885d00c2009c1f58365070e035c1438285061e0a7458b40d78b7616c408e8ab28117217468d808a813f0cac0398121014a00e413b814f10ba035c5988b17013e366206bc039156e09dc0a78e051b320bf406b8abb05ae16ec0ad8e270a7612c458a408b81962c3a039c03900e604a4087803900e60484028802715720d644634073814a022c1be807318f20182045c32b0242022c01c414f8602359c668408b9c72049c70280111576022c46e41218242029401c814f1a7a05644bc41678c8605220acc82d0196255a0a7c121029e0df40528c7912f1053e69e8121807235c40a28d71014a00e4268814f0242059c187815915d9059e0a78121004e01841f5836315a634d4437415982822c22090cd1b02422b1a0a7c07306fa31e402e414d87de359c0a0827082970124053414586120144013833a823b0fac62783048227363c47540f9809235b2057ccf3035e13da056c309053a02ba052c0a5146202944aa80a5007202b4013804f156e0c2407c8ab30396217207cc0f91a9e05342e98abf0266040c56140f985922ae2056c039014a21740568ab301f22ae40278027022503e60568ab31a9e17141898ac0815b352455c8141029a2afa045c29f011502960528039015a256c4168d2f0042134c4ae899902060e844b140ad814a00e4056882d133200841f48e0517e6257c3578956815b34f4052c03901f2366c0a5802719f616e42e9804f014a02b408e813310de0a740ac861b0c862c1208ec04f004e33ec02e80ad8ba617140a78309023a02b4081886a823b05145ec811d10ce0b6406d8868829f218c0a2814e814b009c67d85d3014a0174099838b15a50296013804f02ce05c40818acf002a08ac00880a482e3009c02783a082cf2b1c0a6814f82062ba20a5c03901f2009c6cd8cfb0ba6053c6cd814b004e33ec2dc8dc509a6219414e83050c360c920a5c02719f6174c0a5814f9b8a04cc719414b9b8a052c08182c915e5052e1038027009e14cc2b08cfb0ba601d40538d37196e04741d4833710222b241e783cd002a14b44dc85db002207041b68bd711c904fe14e886281f3052c09f8039004e053c5198141109e28f40a28a450b760fa4702858117de03e20a7c015002202044d3806d1c62355a0a5c039004e013c09f814b0226053a0acc02719f617140a28a50829f00e46468589004e33ec2e2814f02b22b3c2418bf7159636b40768179136505660a7804f061e320c5658e05103d053e0278027002a0044040814d028202964df88eb038202945dc414d809e0b4c053408b82b6022a0a5c14b028221aa0a5c14b10be) (ReplayFast.packedGroup 6 0x27a46d48ca3002a31845418a85070e0b6430a406981ae01a40e782a480d3035c6d380d70382047c0028cec80af042c53e402980160124034805713ea29f401488dc80d3009454089f911c200a6014814680af015c4f480a511a5015e06b802d028e0252024ca7f1566035c40f401f8116037407e803f001600945f7800d0796001c024801f156603ac46e401f97de0f2c00680dd007e0094024801f00f603ac412401f8d3a0e1c006838101ba00fc005802500ae341c00f405780362fbc1f1869d070e00341c080dd007e01a4012805708a60e8c1dd80a31936135a02bc00b004a007e00f81e31506015c04b40dd8072022e011808b14fa034608180f68117008c04589e902060a92045c01b0116040c6ed408b8046002c0128a8114fe02a40158ca318c231e4541838706ce0ef201fc03f010e040c030403f956e00ce01c8aa701ae017200dc00b021e008c00d801300662a9c0d181630bfa03ec0a98165136e2b1c4fd886317fa2b92019c10f007e006c011800b01ba00cc53f89e900560382019c0130016190c0b185fd0206003c0b2803300a60344039808b0056345a06ec10f007e008c0058a2d13c228cc321802b1476003c03181c881a3230c6608843107221340718820807f043c011803f01a2006c087800b004a058c0c9800f18aa007c43040d1804a2b5200dc02501a22b54068810f004a34bc06e864302060024123801b016e039c5708ce51469039e0058025142e072450e40dd81ea034608780dd01a1038669080e081bb34bc0128009003603b2068c2a3021e008c553895b034627ec0818111001208040098aed10c6037455b89b703ee034434840e181c2039a07ac02501e902b626880ac821f00e408740e7804a2a9c54089e9150a014c07381c6821f03f470c810b800203da07ec09b14a5022e0128adb13fe2be4474802b011503d607e80ac81e3055c14d8d331c9a16ec2fd8d1f0b6e22e2076c10b016d00fe012803e81d32f0416240e383ee03c2069c021001e208a05cc30719010296015814681470ddc26d83bb06c1027e01580e2813b12045fb408780462a9a040c4cd09a20004585407b8016217a03ac0530b9901ae0058ab2803b01f4047401b824201dc013801d00362112027ca2f0096235201dc4bf065a03ba00ac015023a386200fcac515b227e409288e0802b059c6af40118936125c1a38cb28017005c03d803b156e007c01d8c39002a13b41be800b042632e41b1400b807201ec00f82d7007630e4012801100162fcc03583cb058e173c03a8393033e013c03d8025156a04a44aa407580ce14c2024c09f1502027c024401f802e00e461c837d04ea0a5c5f9800b002200ec1c38015004a01d415a80a300d2018c2688a7d003e17d455a407598722fcc212837d04ea0ee401283a30016005c01d8387002a13b40de81830646027459d81b500f62adc55a812900e901ee268801480d703d455b4067813e351c547403b802a13b4040807b09062fcc01d8118809300ac60b403b802a13b4040807b0076113c0434015802a005c01c403b86fa045403d401580762a2c01d800b0022005201fcaa5099a2a3a00acd1b04560df463c8015004a005c5f9836105ca366c1e58387007e028c15a8039154e049c0248067037205ba033cd6b10aa079c541403f804a2fcc1e58d1b06fa31e400b8d9b0456005401c8aa7007e012655088d9135a034c52b403f802e346c1be827517e631e401c82d707962a9c03182c710aa048c2e9403b8046044c012803b1652019c01dc03b0016229c26688808077008c0da801106fa00ec2e2803f187206a413a403f86fa03a401f804906c60bc40cf8c3880930adc274827509ae01ac26d403f86fa00ec2e2836301d200fc1b0838718160a5c13a82fb089603a401f837d007617141b18361070e302c14b8275189a084c01280a5009202e4561403f86fa020401f807b089e021c08a836281d32b0c00a8da7002a0df4017812b0b8a043c16980ec81730554074403b805a002c561803b013614f42c5815514b224a405c8c57175201340408b908257008c09589db174a29d412688a0825714f41b083870076008c5e881e314f5049e029854280cb05d403240e3871a074c07140eb809a03aa090c01d026a24fa08ec023022700040da40fb801e03ea056c0ad150103960ec80e4821f2d141268ba481f32a4c5488a8f151a097c4f540f395f60a6c56740e583b605f2070cd0700a22a0a06bc00101ab008c52d40d380a635f2067c44f1bfd02b60118a6100022b8204dc02303690196170820b00c901ae285849300d607bc23c409980d2026a01bc00500d2045c05d83990726099404c8036813702ac08b83e301be099404d8036814b109413283a3009e0972011c00f004502861b38268803f00b400f8860813f00b463a40238012008a033c4cd00cd024646f804b1465008e0488023002e2aca048c017099a008c568404991de01244b3403d807a2b1a01fc48318c9008e0488023007e133456f80919ab20244215409589a213344944091812203dc065809500c6025414e826719820b84716813119f1025614e802d07d2031a048c32b1a1e025457188e510ca013414e8090812b0cac68788e510ca028414e8a37009602460168cf9186e0d9c170823680e70a6c14e886680c703ec0b981a280b7016c031895a80db)))) (q (q (ReplayFast.packedGroup 6 0x402a8963147a02ac500802b02710046004800707020b841b38037136e004402b8ab714c607041a74011802e2ada004c0090536004c0088ae480270004004829b14720b84003836704de16d42e7805504ce0b0470d8dbd020a0f2c4af801301e50026170800706ce09bc2da85cf0b662ec4000805500120b0470d8dbd020a0f2c1b28387181600540688afb12c6185450080ab147900565168093150e004e055801a8023346c05f4009800e000402a8009018e009c01580b70022043407b8d1b0345002600484c9002600bc0d14009947e0fac57540078002001c1b183cb016200b2003c01f09fe0a6c14e82e106c600c42488175000e0b0400a88670012299200ac00d007a13c42438057002a214a003c2e109fe00c4248817506c600040038035007b2fdc0da80230012215201ac4f101ed00c61b183cb000217fc2e88e1b005a0d8a00fc01f0ba200041b183cb1c3600b60168a3f03461324017c3e9148100b663c83eb00c1007e1b18001053a366c1f6858909ba06fc1498ced002b00240da401387da007a003cae507d628e2000c0130002001c53e4013800e003455e80131a360b8400a800700962aec01c8ab701d20c1c02b8abe802b004c003804b1c0a00e455b800917ee217424080d9157d004e6e8800781ee0004003803d0096005401780bd0026021c541848518ca005a009cddd013a004a00ac001000e00f401080091ac9001e00081370072385a000c0c9004600540008a6d07ba298a000c0c900620b84016800102ea339c4378c6b000e270a018c023001a010a00ac02d009602f2008c00313e9003607b800b008e00c41bb800d002a015c008803518c618b200ac3e9197a391c0224011802a0044001803106ce0104006802308fa009402b8063006a0f2c0248bf7009e23cc0368b1c809f000c6a3802f157501260128aa7152e019c1d0808e802300c41bb850905ca0e9423e800d04521114631804500ae00d41ae801103d611f400a804e8083003423e80150082011c1d280310a12003c01a835d07d2004402480bb009f149403c84f88093000c559404780120032020c00d004611f4228845b151a0034011847d08a2116c046400d801a06d201ec03914a900360208055007200540008047009200340278d1b154e0144406845300620ddc01e862d006901460238041007200040248d1b00a2014c00d83cb0069014e553800d004a01b41b38361070e03e2024c049008e0104000803900a2012c17280df006a08a41f4803d154d014600a8d9a8093011c00080410072005401882e501be0d9c11484450976011409d8aa7009201b2023c039000229fa020c1b5000200e471a81b5007200540008d9b00620b941bb804104ca18b47238070808311140228aa700a60102022c03106ee142440683e9043a033c01a4041807a016417980b2807b00c41b38509101a009422f8035097e0e7a01dc137007200ce0148e16802f005c014c023010206d200fc3eb15d9005e70b80138072000c004845702d2005c0078c55007a02dc020802502c200a4022803b0026207c0488acf003e0e84019403b801e00246698c5507320e4c062826500760cb40778c9f06860222009c013006f346c07b40138072000c009803d016e010400780250012115c0b0816918aa00a4022810702ca334c00b846100c602ec060811b0a4a020c042803706c2036c1b2836717ee13d41028039026e0714023829717d600846b2404785f2011c0288beb053a09e419d886280a3008413f827d0e0219b43d987cb00be1ac2023c0470042014413d87dd0ede1f2433886b50a3a088c0af40518e1e1f843da86bd00be19da023c527176204bc09f85f4808b05940048cd3002e111c22482bb01de130c0728d0c8083000c66981db001e004c004801702d201bc08b819703fe0f6c0228d25019a01041e48cb0808b00940e180c317ee00ec243403d800600e466981db001e059462a845700ee009c0cc81b1035a03bc2398143052e13541b18361070e17d402d83eb0089000e0068039001e000c005819c8067002c7028ac6800700f4019800d0072011c028805d001205946e4807d0056000c2d8800d00f6218c5f38ae680f714c42e782db18e636f40e4896080bb011c03e8dc9005600f40178033017a2b92028c00d00fa00e40238dc9005600f40198009099a190c57585310b9e000c2d882db01d631cc1e5886b06c60a740504047807a00cc6e4800d00fa00ac266802f000616c401c8afd08ae002466c886d17ce2c0a01ec03d1a36376a01ec03d00660134006807d0072018c00488630196017201ec00d0072011c00b803c808f003401c8017014d00ce006807d0072372400488250016004c46f88b5053a027c476402f8a520142014c18f0322080a006c00d09a20f746f1400d801a0094056400d9c2e003406b802909a200144374029804600a4019400d9b9201ec00d800b005e00ac00681cf01aa05542c68c590b2a170c2db812f070e1a741b08101136500360058a7f150e0a747278047001a26ac04f8a8880f7021c5538dc9039e00bc012800b036a0554680859502122b1a034cd1b0151015e06880231c3101261e580ae807f36dc54a403787e60d9200fc00b004a2b14010807a8033002c01b80990031006e06e800b009200fc06e808b01fa007c014801b004a015c056805700d2) (ReplayFast.packedGroup 3 0x2afa004c00300020024008c00f0071002600882d9000a004c04d8a5301a600245434013868200ec55f4011954e00a455b400985b202e2001c0030002003400788e88007003401c803f001a00a455e40018002001c0068abc8003001c000800d09a2002414d81a1000e003400180550022346c0cb80b700b602d42de4011800e00346dc4009801a00445268ba118c20e1c0044011801a005c5ce400980060154006849d0296005c4c98ba1032e2932003c2e1000e0d9c13785b50b56173c2a7800100aa0e04004846100220b040268e1b1b7a04141e5801300ae006c6cd8039003206d400a89651256255412680648027)) (q (ReplayFast.packedGroup 2 0x2400180688013002408581b48013000c000801d002e008c53e400380160044000801d002e003455e8ab3000e2372000c001004a2ad403e8001801601fc0048afb001e000c000800502da01cc01080c7017e0fa41f68d9b00ea2b92004c009001f000421540098012346c0018011001e06d46ed8a7d01e2) (q (ReplayFast.packedGroup 1 0x29f2002c0010065000e085809a800300e402b8001003a005c035801d0006000400b800d00122a5454b800711aa002c55382d9060e03fc00288568017) (ReplayFast.packedGroup 0 0x357c00180050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18334 : (runProg 6 (evenMask 217) (s18334,get4 s18334 0) p18334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h85 h89 h114 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s18334 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6141,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7339 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u112 Z2375 112),Z3823⟩,⟨⟨Z326,(R Z6838 u89 89),Z326,Z326⟩,⟨(R Z1787 u33 33),(R (R Z7569 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2718 113),Z4899⟩,⟨⟨Z697,Z6994,Z697,Z697⟩,⟨Z1977,(R (R Z7678 u21 21) u85 85),Z1977,Z1977⟩,(R Z3179 u58 58),Z5149⟩,⟨⟨Z1141,(R Z7135 u123 123),Z1141,Z1141⟩,⟨(R u122 Z2172 122),Z7798,(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3488,Z5399⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6715,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1572,Z7377,Z1572,Z1572⟩,(R u48 Z2410 48),Z3875⟩,⟨⟨Z459,Z6873,Z459,Z459⟩,⟨Z1834,Z7600,Z1834,Z1834⟩,Z2797,Z4948⟩,⟨⟨Z772,Z7023,Z772,Z772⟩,⟨Z2016,(R Z7699 u89 89),Z2016,Z2016⟩,(R u48 (R u32 Z3283 32) 48),Z5188⟩,⟨⟨(R u32 Z1206 32),Z7179,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2237,Z7836,Z2237,Z2237⟩,Z3575,Z5560⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R Z6767 u21 21) u85 85),(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u96 Z1607 96),(R (R Z7433 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2472 112),Z4743⟩,⟨⟨Z544,Z6925,Z544,Z544⟩,⟨Z1871,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z1871,Z1871⟩,Z2879,Z5036⟩,⟨⟨(R u66 Z926 66),(R Z7066 u123 123),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u112 Z2061 112),(R Z7719 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3337,Z5269⟩,⟨⟨Z1315,(R (R (R Z7236 u21 21) u85 85) u123 123),Z1315,Z1315⟩,(R u112 Z2280 112),Z3647,Z5691⟩⟩,⟨⟨⟨Z263,(R (R Z6820 u21 21) u85 85),Z263,Z263⟩,⟨(R u96 Z1654 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2628,Z4793⟩,⟨⟨Z616,(R (R Z6973 u21 21) u85 85),Z616,Z616⟩,⟨Z1943,(R (R Z7659 u21 21) u85 85),Z1943,Z1943⟩,(R u57 Z3012 57),Z5081⟩,⟨⟨Z1016,(R (R Z7113 u21 21) u85 85),Z1016,Z1016⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z7761 u123 123),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3417,Z5353⟩,⟨⟨(R u32 Z1418 32),(R (R Z7295 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2333,Z3713,Z5790⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u32 Z1532 32),(R Z7345 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2385 112),Z3827⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z6849,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1796,(R (R (R Z7576 u21 21) u85 85) u123 123),Z1796,Z1796⟩,Z2734,Z4915⟩,⟨⟨Z720,Z7003,Z720,Z720⟩,⟨Z1990,(R (R Z7684 u21 21) u85 85),Z1990,Z1990⟩,(R u122 Z3189 122),Z5155⟩,⟨⟨Z1148,Z7145,Z1148,Z1148⟩,⟨Z2203,(R Z7806 u123 123),Z2203,Z2203⟩,Z3495,Z5406⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6732,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1579 32),(R Z7390 u123 123),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2430 112),Z3879⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6889 u21 21) u85 85),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1847,Z7619,Z1847,Z1847⟩,Z2819,Z4992⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7036 u123 123),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2023,(R Z7704 u89 89),Z2023,Z2023⟩,(R u112 (R u96 Z3309 96) 112),Z5196⟩,⟨⟨(R u32 Z1219 32),Z7206,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2247 48),(R Z7848 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3616,Z5570⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1638 32),(R Z7466 u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2478 112),Z4752⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6934 u21 21) u85 85),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7645 u21 21) u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u57 (R u49 Z2904 49) 57),Z5045⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7091,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u112 Z2071 112),(R (R Z7725 u89 89) u123 123),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3357,Z5292⟩,⟨⟨(R u122 Z1353 122),(R Z7244 u89 89),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u112 Z2287 112),Z3660,Z5711⟩⟩,⟨⟨⟨(R u66 Z284 66),(R (R Z6824 u21 21) u85 85),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7508 u21 21) u85 85),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z2652 u50 50) u51 51),Z4824⟩,⟨⟨(R Z643 u9 9),(R (R Z6977 u21 21) u85 85),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1956,(R (R Z7663 u21 21) u85 85),Z1956,Z1956⟩,(R u122 Z3092 122),Z5096⟩,⟨⟨Z1024,(R Z7118 u89 89),Z1024,Z1024⟩,⟨Z2145,Z7770,Z2145,Z2145⟩,Z3428,Z5361⟩,⟨⟨(R u96 Z1440 96),(R (R Z7320 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2338,Z3756,Z5827⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z6467 u21 21) u85 85),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1546 96),(R Z7349 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2390 112),Z3832⟩,⟨⟨Z354,(R Z6854 u123 123),Z354,Z354⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7580 u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R (R Z2759 u50 50) u53 53),Z4926⟩,⟨⟨Z735,Z7009,Z735,Z735⟩,⟨Z2001,(R Z7690 u89 89),Z2001,Z2001⟩,Z3235,Z5168⟩,⟨⟨Z1191,(R Z7156 u123 123),Z1191,Z1191⟩,⟨Z2217,(R Z7817 u123 123),Z2217,Z2217⟩,Z3501,Z5417⟩⟩,⟨⟨⟨Z158,Z6738,Z158,Z158⟩,⟨(R u96 Z1599 96),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2434 112),Z3883⟩,⟨⟨Z512,Z6896,Z512,Z512⟩,⟨Z1853,(R Z7632 u123 123),Z1853,Z1853⟩,Z2841,Z5013⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7045,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2035 48),(R Z7708 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3321,Z5202⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2255 48),Z3632,Z5582⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6793,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1643 96),(R Z7488 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z4762⟩,⟨⟨Z567,(R Z6957 u123 123),Z567,Z567⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z7650 u21 21) u85 85) u123 123),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u57 (R u49 Z2911 49) 57),Z5065⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z7103,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2079,Z7734,Z2079,Z2079⟩,Z3378,Z5302⟩,⟨⟨Z1375,Z7258,Z1375,Z1375⟩,Z2313,Z3668,Z5766⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z6829 u89 89),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1749,(R (R Z7520 u89 89) u123 123),Z1749,Z1749⟩,(R Z2675 u114 114),Z4862⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6982 u89 89),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1962,(R (R Z7668 u21 21) u85 85),Z1962,Z1962⟩,Z3139,Z5113⟩,⟨⟨Z1108,(R Z7122 u89 89),Z1108,Z1108⟩,⟨(R Z2161 u58 58),Z7776,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3445,Z5378⟩,⟨⟨(R u96 Z1452 96),Z7325,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2343,Z3761,Z5842⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z6573,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u96 Z1557 96),(R Z7360 u123 123),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2406 48),Z3866⟩,⟨⟨Z383,(R Z6861 u123 123),Z383,Z383⟩,⟨Z1819,(R (R Z7586 u89 89) u123 123),Z1819,Z1819⟩,(R Z2783 u114 114),Z4935⟩,⟨⟨Z767,Z7016,Z767,Z767⟩,⟨Z2009,(R (R Z7695 u89 89) u123 123),Z2009,Z2009⟩,(R Z3260 u123 123),Z5177⟩,⟨⟨(R Z1198 u85 85),(R Z7172 u123 123),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2228,(R Z7828 u123 123),Z2228,Z2228⟩,Z3512,Z5543⟩⟩,⟨⟨⟨(R Z162 u2 2),Z6748,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u96 Z1603 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2457 48),Z4733⟩,⟨⟨Z531,Z6909,Z531,Z531⟩,⟨Z1865,(R (R (R Z7636 u21 21) u85 85) u89 89),Z1865,Z1865⟩,Z2867,Z5019⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7055,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2047 48),(R Z7714 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3326,Z5248⟩,⟨⟨(R u96 Z1245 96),(R (R Z7231 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2273 112),Z3641,Z5685⟩⟩,⟨⟨⟨Z251,Z6814,Z251,Z251⟩,⟨(R u96 Z1648 96),Z7497,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2613 113),Z4774⟩,⟨⟨Z599,Z6962,Z599,Z599⟩,⟨Z1930,(R (R Z7654 u21 21) u85 85),Z1930,Z1930⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5072⟩,⟨⟨Z999,(R (R Z7109 u21 21) u85 85),Z999,Z999⟩,⟨(R u57 Z2095 57),Z7748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3395,Z5330⟩,⟨⟨Z1394,(R Z7270 u123 123),Z1394,Z1394⟩,Z2327,Z3707,Z5775⟩⟩,⟨⟨⟨Z308,(R Z6833 u89 89),Z308,Z308⟩,⟨Z1770,(R Z7562 u123 123),Z1770,Z1770⟩,(R Z2680 u114 114),Z4881⟩,⟨⟨Z676,(R Z6987 u89 89),Z676,Z676⟩,⟨Z1973,(R (R Z7673 u21 21) u85 85),Z1973,Z1973⟩,(R Z3153 u121 121),Z5132⟩,⟨⟨Z1134,(R Z7127 u89 89),Z1134,Z1134⟩,⟨Z2167,(R Z7789 u123 123),Z2167,Z2167⟩,Z3456,Z5393⟩,⟨⟨Z1502,(R (R Z7334 u21 21) u85 85),Z1502,Z1502⟩,(R u48 Z2360 48),Z3793,Z5858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z6143,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R (R Z7341 u21 21) u85 85) u123 123),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2376 112),Z3824⟩,⟨⟨Z334,Z6839,Z334,Z334⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7572 u21 21) u85 85),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 Z2719 113),Z4904⟩,⟨⟨Z702,(R Z6999 u123 123),Z702,Z702⟩,⟨Z1981,(R (R (R Z7680 u21 21) u85 85) u123 123),Z1981,Z1981⟩,(R Z3181 u58 58),Z5150⟩,⟨⟨(R Z1142 u85 85),Z7137,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u122 Z2181 122),Z7799,(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3489,Z5401⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1576 32),(R Z7381 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2411 48),Z3876⟩,⟨⟨Z471,(R Z6876 u123 123),Z471,Z471⟩,⟨Z1843,Z7601,Z1843,Z1843⟩,Z2807,Z4950⟩,⟨⟨Z773,Z7027,Z773,Z773⟩,⟨Z2018,(R Z7700 u89 89),Z2018,Z2018⟩,(R u48 (R u32 Z3284 32) 48),Z5189⟩,⟨⟨(R u32 Z1210 32),Z7181,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2240 u123 123),(R Z7838 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3613,Z5564⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z6768 u89 89),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u96 Z1608 96),(R Z7436 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2473 112),Z4744⟩,⟨⟨Z545,Z6927,Z545,Z545⟩,⟨(R Z1893 u33 33),(R (R (R Z7642 u21 21) u85 85) u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z2888,Z5038⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7070 u21 21) u85 85),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u112 Z2064 112),(R (R Z7721 u89 89) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3339,Z5270⟩,⟨⟨Z1324,(R (R Z7237 u21 21) u85 85),Z1324,Z1324⟩,(R u112 Z2281 112),Z3649,Z5692⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z6821 u21 21) u85 85),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1656 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2647,Z4795⟩,⟨⟨Z617,(R (R Z6974 u21 21) u85 85),Z617,Z617⟩,⟨Z1951,(R (R Z7660 u21 21) u85 85),Z1951,Z1951⟩,Z3018,Z5082⟩,⟨⟨Z1018,(R (R Z7114 u21 21) u85 85),Z1018,Z1018⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7764 u123 123),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3418,Z5356⟩,⟨⟨(R u32 Z1419 32),Z7300,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2334,Z3715,Z5817⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u32 Z1533 32),(R Z7346 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2387 112),Z3829⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z6850,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1799,(R (R Z7577 u21 21) u85 85),Z1799,Z1799⟩,Z2750,Z4917⟩,⟨⟨Z721,Z7004,Z721,Z721⟩,⟨Z1992,(R (R (R Z7687 u21 21) u85 85) u123 123),Z1992,Z1992⟩,(R u122 Z3202 122),Z5156⟩,⟨⟨Z1165,Z7146,Z1165,Z1165⟩,⟨Z2204,Z7808,Z2204,Z2204⟩,Z3496,Z5407⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1580 32),(R Z7397 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2431 112),Z3880⟩,⟨⟨(R u66 Z502 66),Z6892,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1850,(R Z7621 u123 123),Z1850,Z1850⟩,Z2820,Z4994⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7041 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2026,(R Z7705 u89 89),Z2026,Z2026⟩,(R u112 (R u96 Z3310 96) 112),Z5198⟩,⟨⟨(R u32 Z1221 32),(R (R Z7215 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2249 48),(R Z7851 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3617,Z5571⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6777 u123 123),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1639 32),(R Z7472 u123 123),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u112 Z2481 112),Z4758⟩,⟨⟨(R Z563 u67 67),Z6949,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1899,(R (R Z7646 u21 21) u85 85),Z1899,Z1899⟩,(R u57 (R u49 Z2907 49) 57),Z5046⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7093 u123 123),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u112 Z2073 112),(R (R Z7728 u89 89) u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3359,Z5294⟩,⟨⟨(R Z1354 u89 89),Z7250,(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2295,Z3661,Z5753⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z6825 u21 21) u85 85),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7510 u21 21) u85 85) u123 123),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2659,Z4847⟩,⟨⟨(R Z644 u9 9),(R (R Z6978 u21 21) u85 85),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1957,(R (R (R Z7665 u21 21) u85 85) u123 123),Z1957,Z1957⟩,(R Z3103 u123 123),Z5107⟩,⟨⟨Z1025,(R Z7119 u89 89),Z1025,Z1025⟩,⟨Z2151,Z7771,Z2151,Z2151⟩,Z3433,Z5362⟩,⟨⟨(R u96 Z1445 96),(R Z7321 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2339,Z3758,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1547 96),(R (R Z7351 u89 89) u123 123),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2401,Z3854⟩,⟨⟨Z377,Z6856,Z377,Z377⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7582 u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2774,Z4927⟩,⟨⟨Z739,Z7010,Z739,Z739⟩,⟨Z2002,(R Z7691 u89 89),Z2002,Z2002⟩,Z3236,Z5172⟩,⟨⟨Z1193,Z7158,Z1193,Z1193⟩,⟨Z2219,Z7818,Z2219,Z2219⟩,Z3503,Z5488⟩⟩,⟨⟨⟨Z159,Z6739,Z159,Z159⟩,⟨(R u96 Z1600 96),(R (R Z7424 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2435 112),Z3884⟩,⟨⟨Z518,(R Z6899 u123 123),Z518,Z518⟩,⟨Z1854,(R (R (R Z7633 u21 21) u85 85) u89 89),Z1854,Z1854⟩,Z2864,Z5014⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7046,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2038 48),(R (R Z7710 u89 89) u123 123),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3323,Z5204⟩,⟨⟨(R u96 Z1238 96),(R (R Z7228 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2259 48),Z3633,Z5609⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6794 u21 21) u85 85),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1644 96),(R (R Z7489 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2602 113),Z4764⟩,⟨⟨Z588,(R (R Z6959 u21 21) u85 85),Z588,Z588⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7651 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u57 (R u49 Z2913 49) 57),Z5066⟩,⟨⟨Z989,(R Z7105 u123 123),Z989,Z989⟩,⟨Z2083,(R Z7739 u123 123),Z2083,Z2083⟩,Z3380,Z5308⟩,⟨⟨Z1376,Z7260,Z1376,Z1376⟩,Z2315,Z3670,Z5768⟩⟩,⟨⟨⟨Z293,(R Z6830 u89 89),Z293,Z293⟩,⟨(R u66 Z1756 66),(R Z7529 u123 123),(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R Z2676 u114 114),Z4864⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6983 u89 89),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1966,(R (R Z7669 u21 21) u85 85),Z1966,Z1966⟩,Z3147,Z5128⟩,⟨⟨Z1113,(R Z7123 u89 89),Z1113,Z1113⟩,⟨(R Z2162 u58 58),Z7777,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3446,Z5380⟩,⟨⟨(R u96 Z1458 96),(R Z7330 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2345,Z3762,Z5848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1558 96),Z7363,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2407 48),Z3868⟩,⟨⟨Z386,Z6863,Z386,Z386⟩,⟨Z1821,(R Z7587 u89 89),Z1821,Z1821⟩,(R Z2785 u114 114),Z4936⟩,⟨⟨Z768,Z7017,Z768,Z768⟩,⟨Z2010,(R Z7696 u89 89),Z2010,Z2010⟩,(R Z3262 u123 123),Z5179⟩,⟨⟨(R Z1200 u85 85),Z7174,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2230,(R Z7832 u123 123),Z2230,Z2230⟩,Z3515,Z5544⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z6752 u21 21) u85 85),(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u96 Z1604 96),(R (R Z7429 u21 21) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2460 48),Z4734⟩,⟨⟨(R Z534 u9 9),Z6910,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1866,(R (R (R Z7637 u21 21) u85 85) u89 89),Z1866,Z1866⟩,Z2869,Z5029⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7056 u21 21) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2048 48),(R (R Z7716 u89 89) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3327,Z5250⟩,⟨⟨(R u96 Z1247 96),(R (R Z7232 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2274 112),Z3642,Z5686⟩⟩,⟨⟨⟨Z257,(R Z6816 u123 123),Z257,Z257⟩,⟨(R u96 Z1649 96),(R Z7499 u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2614 113),Z4777⟩,⟨⟨Z600,(R Z6969 u123 123),Z600,Z600⟩,⟨Z1931,(R (R Z7655 u21 21) u85 85),Z1931,Z1931⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5076⟩,⟨⟨Z1005,(R (R Z7110 u21 21) u85 85),Z1005,Z1005⟩,⟨(R (R Z2105 u9 9) u33 33),Z7749,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3397,Z5333⟩,⟨⟨Z1403,Z7282,Z1403,Z1403⟩,Z2328,Z3708,Z5777⟩⟩,⟨⟨⟨Z309,(R Z6834 u89 89),Z309,Z309⟩,⟨Z1772,(R Z7566 u123 123),Z1772,Z1772⟩,(R u113 Z2708 113),Z4885⟩,⟨⟨Z679,(R Z6988 u89 89),Z679,Z679⟩,⟨Z1974,(R (R Z7674 u21 21) u85 85),Z1974,Z1974⟩,(R Z3154 u121 121),Z5134⟩,⟨⟨Z1137,Z7129,Z1137,Z1137⟩,⟨(R u122 Z2168 122),(R Z7792 u123 123),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3460,Z5395⟩,⟨⟨Z1508,(R (R Z7335 u21 21) u85 85),Z1508,Z1508⟩,(R u48 Z2361 48),Z3799,Z5862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z6205,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1519,(R (R Z7342 u21 21) u85 85),Z1519,Z1519⟩,(R u112 Z2377 112),Z3825⟩,⟨⟨Z346,Z6841,Z346,Z346⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7573 u21 21) u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2724 113),Z4909⟩,⟨⟨Z706,Z7001,Z706,Z706⟩,⟨Z1984,(R (R Z7681 u21 21) u85 85),Z1984,Z1984⟩,Z3182,Z5151⟩,⟨⟨(R Z1143 u85 85),Z7138,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u122 Z2182 122),(R Z7801 u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3491,Z5402⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6719 u21 21) u85 85),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1577 32),(R Z7386 u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2428 112),Z3877⟩,⟨⟨Z472,(R Z6879 u123 123),Z472,Z472⟩,⟨Z1845,(R Z7603 u123 123),Z1845,Z1845⟩,(R (R Z2813 u51 51) u53 53),Z4960⟩,⟨⟨Z774,(R Z7029 u123 123),Z774,Z774⟩,⟨Z2021,(R Z7701 u89 89),Z2021,Z2021⟩,(R u112 (R u96 Z3300 96) 112),Z5192⟩,⟨⟨(R u32 Z1216 32),(R Z7186 u123 123),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2242,(R Z7842 u123 123),Z2242,Z2242⟩,Z3614,Z5565⟩⟩,⟨⟨⟨Z185,Z6770,Z185,Z185⟩,⟨(R u32 Z1630 32),(R (R Z7442 u89 89) u123 123),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u112 Z2474 112),Z4745⟩,⟨⟨Z557,(R Z6930 u123 123),Z557,Z557⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7643 u21 21) u85 85),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2890,Z5040⟩,⟨⟨Z936,(R (R Z7083 u21 21) u85 85),Z936,Z936⟩,⟨(R u112 Z2067 112),(R Z7722 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3351,Z5273⟩,⟨⟨(R u122 Z1351 122),(R Z7239 u89 89),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u112 Z2285 112),Z3651,Z5703⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z6822 u21 21) u85 85),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1658 96),(R (R Z7506 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2650 u50 50) u51 51),Z4797⟩,⟨⟨Z618,(R (R Z6975 u21 21) u85 85),Z618,Z618⟩,⟨Z1953,(R (R Z7661 u21 21) u85 85),Z1953,Z1953⟩,Z3052,Z5086⟩,⟨⟨Z1019,(R (R (R Z7116 u21 21) u85 85) u123 123),Z1019,Z1019⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z7768 u123 123),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3420,Z5357⟩,⟨⟨(R u32 Z1420 32),Z7313,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2335,Z3716,Z5819⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u32 Z1534 32),(R Z7347 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2388 112),Z3830⟩,⟨⟨(R Z351 u67 67),Z6851,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1808,(R Z7578 u89 89),Z1808,Z1808⟩,(R (R Z2756 u50 50) u53 53),Z4921⟩,⟨⟨Z723,Z7005,Z723,Z723⟩,⟨Z1993,(R Z7688 u89 89),Z1993,Z1993⟩,Z3208,Z5165⟩,⟨⟨Z1167,(R Z7150 u123 123),Z1167,Z1167⟩,⟨Z2209,(R Z7810 u123 123),Z2209,Z2209⟩,Z3498,Z5413⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6736 u21 21) u85 85),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1581 32),(R (R Z7411 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2432 112),Z3881⟩,⟨⟨(R u66 Z503 66),Z6893,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1851,(R Z7625 u123 123),Z1851,Z1851⟩,Z2823,Z5000⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7043,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2029,(R Z7706 u89 89),Z2029,Z2029⟩,Z3317,Z5200⟩,⟨⟨(R u96 Z1229 96),Z7218,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2253 48),Z3619,Z5575⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6778,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1640 32),Z7474,(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2487 112),Z4760⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6951,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1905,(R (R Z7647 u21 21) u85 85),Z1905,Z1905⟩,(R u57 (R u49 Z2908 49) 57),Z5052⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R Z7095 u21 21) u85 85),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u112 Z2074 112),(R Z7729 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3372,Z5296⟩,⟨⟨Z1360,(R Z7255 u123 123),Z1360,Z1360⟩,Z2304,Z3663,Z5761⟩⟩,⟨⟨⟨Z289,(R (R (R Z6827 u21 21) u85 85) u123 123),Z289,Z289⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7511 u21 21) u85 85),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2662,Z4860⟩,⟨⟨Z654,(R (R (R Z6980 u21 21) u85 85) u123 123),Z654,Z654⟩,⟨Z1958,(R (R Z7666 u21 21) u85 85),Z1958,Z1958⟩,Z3105,Z5108⟩,⟨⟨Z1037,(R Z7120 u89 89),Z1037,Z1037⟩,⟨(R Z2157 u58 58),Z7772,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3434,Z5374⟩,⟨⟨(R u96 Z1446 96),Z7322,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2340,Z3759,Z5839⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u96 Z1548 96),(R Z7352 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2402 48),Z3861⟩,⟨⟨Z378,Z6857,Z378,Z378⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7583 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R Z2781 u114 114),Z4929⟩,⟨⟨Z749,Z7012,Z749,Z749⟩,⟨Z2004,(R Z7692 u89 89),Z2004,Z2004⟩,Z3252,Z5173⟩,⟨⟨(R Z1196 u85 85),(R Z7161 u123 123),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2224,(R Z7821 u123 123),Z2224,Z2224⟩,Z3505,Z5497⟩⟩,⟨⟨⟨Z160,Z6741,Z160,Z160⟩,⟨(R u96 Z1601 96),(R (R Z7425 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2437 112),Z3885⟩,⟨⟨Z519,(R (R Z6905 u21 21) u85 85),Z519,Z519⟩,⟨Z1856,(R (R (R Z7634 u21 21) u85 85) u89 89),Z1856,Z1856⟩,Z2865,Z5015⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7049,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2039 48),(R Z7711 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3324,Z5206⟩,⟨⟨(R u96 Z1241 96),(R (R Z7229 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2260 48),Z3635,Z5626⟩⟩,⟨⟨⟨Z247,(R (R Z6806 u21 21) u85 85),Z247,Z247⟩,⟨(R u96 Z1645 96),(R Z7490 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2604 113),Z4766⟩,⟨⟨Z590,(R Z6960 u89 89),Z590,Z590⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7652 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u122 Z2988 122),Z5067⟩,⟨⟨Z992,(R (R (R Z7107 u21 21) u85 85) u89 89),Z992,Z992⟩,⟨Z2084,Z7741,Z2084,Z2084⟩,Z3385,Z5309⟩,⟨⟨Z1380,(R Z7263 u123 123),Z1380,Z1380⟩,Z2318,Z3680,Z5770⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6831 u89 89),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7556,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R Z2677 u114 114),Z4866⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6984 u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1970,(R (R (R Z7671 u21 21) u85 85) u123 123),Z1970,Z1970⟩,Z3151,Z5130⟩,⟨⟨Z1114,(R Z7124 u89 89),Z1114,Z1114⟩,⟨Z2164,(R Z7785 u123 123),Z2164,Z2164⟩,Z3449,Z5390⟩,⟨⟨Z1466,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1466,Z1466⟩,(R u48 Z2349 48),Z3763,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z6713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1559 96),Z7365,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2408 48),Z3873⟩,⟨⟨Z403,Z6870,Z403,Z403⟩,⟨Z1822,(R Z7595 u123 123),Z1822,Z1822⟩,Z2787,Z4940⟩,⟨⟨Z770,Z7018,Z770,Z770⟩,⟨Z2013,(R Z7697 u89 89),Z2013,Z2013⟩,(R u48 (R u32 Z3274 32) 48),Z5181⟩,⟨⟨Z1201,Z7175,Z1201,Z1201⟩,⟨Z2233,Z7833,Z2233,Z2233⟩,Z3531,Z5547⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z6762 u123 123),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u96 Z1605 96),(R (R Z7430 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2469 48),Z4737⟩,⟨⟨(R Z536 u9 9),(R Z6915 u123 123),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1869,(R (R (R Z7638 u21 21) u85 85) u89 89),Z1869,Z1869⟩,Z2870,Z5030⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7057 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2050 48),(R Z7717 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3328,Z5251⟩,⟨⟨(R u57 Z1258 57),(R (R Z7233 u21 21) u85 85),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u112 Z2275 112),Z3644,Z5687⟩⟩,⟨⟨⟨Z261,(R (R (R Z6818 u21 21) u85 85) u89 89),Z261,Z261⟩,⟨(R u96 Z1651 96),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2617 113),Z4789⟩,⟨⟨Z613,(R (R (R Z6971 u21 21) u85 85) u89 89),Z613,Z613⟩,⟨Z1932,(R (R Z7656 u21 21) u85 85),Z1932,Z1932⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5078⟩,⟨⟨Z1014,(R (R Z7111 u21 21) u85 85),Z1014,Z1014⟩,⟨Z2110,Z7750,Z2110,Z2110⟩,Z3399,Z5338⟩,⟨⟨(R (R Z1408 u89 89) u123 123),(R Z7285 u123 123),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,Z2331,Z3710,Z5778⟩⟩,⟨⟨⟨Z310,(R Z6835 u89 89),Z310,Z310⟩,⟨Z1774,(R (R (R Z7567 u21 21) u85 85) u89 89),Z1774,Z1774⟩,(R u113 Z2712 113),Z4887⟩,⟨⟨Z680,(R (R Z6990 u89 89) u123 123),Z680,Z680⟩,⟨Z1975,(R (R (R Z7676 u21 21) u85 85) u123 123),Z1975,Z1975⟩,(R Z3156 u121 121),Z5136⟩,⟨⟨Z1139,Z7130,Z1139,Z1139⟩,⟨(R u122 Z2170 122),(R Z7796 u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3465,Z5396⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R (R Z7337 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2363 48),Z3813,Z5871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u32 Z1530 32),(R Z7343 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2378 112),Z3826⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z6848,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7574 u21 21) u85 85),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R Z2731 u85 85),Z4914⟩,⟨⟨Z719,Z7002,Z719,Z719⟩,⟨Z1989,(R (R (R Z7683 u21 21) u85 85) u123 123),Z1989,Z1989⟩,(R Z3184 u58 58),Z5153⟩,⟨⟨(R Z1145 u85 85),(R Z7143 u123 123),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2189,Z7804,Z2189,Z2189⟩,Z3493,Z5404⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1578 32),Z7388,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2429 112),Z3878⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z6883 u123 123),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1846,(R Z7610 u123 123),Z1846,Z1846⟩,Z2818,Z4971⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7032 u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2022,(R (R Z7703 u89 89) u123 123),Z2022,Z2022⟩,(R u112 (R u96 Z3306 96) 112),Z5194⟩,⟨⟨(R u32 Z1218 32),(R (R Z7190 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2243 48),(R Z7844 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3615,Z5566⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6771,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1636 32),(R Z7443 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2477 112),Z4749⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6933,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z7644 u21 21) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2891,Z5043⟩,⟨⟨Z941,(R Z7084 u89 89),Z941,Z941⟩,⟨(R u112 Z2070 112),(R Z7723 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3352,Z5291⟩,⟨⟨(R u122 Z1352 122),(R Z7240 u89 89),(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u112 Z2286 112),Z3658,Z5704⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6823 u21 21) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1712,(R (R Z7507 u21 21) u85 85),Z1712,Z1712⟩,(R (R Z2651 u50 50) u51 51),Z4816⟩,⟨⟨(R Z640 u9 9),(R (R Z6976 u21 21) u85 85),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1955,(R (R Z7662 u21 21) u85 85),Z1955,Z1955⟩,(R Z3075 u58 58),Z5087⟩,⟨⟨Z1022,(R (R Z7117 u21 21) u85 85),Z1022,Z1022⟩,⟨Z2136,Z7769,Z2136,Z2136⟩,Z3427,Z5359⟩,⟨⟨(R u32 Z1430 32),(R Z7318 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2337,Z3733,Z5826⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z6465 u21 21) u85 85),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u32 Z1535 32),(R Z7348 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2389 112),Z3831⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z6852,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7579 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z2757 u50 50) u53 53),Z4923⟩,⟨⟨Z724,(R Z7007 u123 123),Z724,Z724⟩,⟨Z1996,(R Z7689 u89 89),Z1996,Z1996⟩,Z3234,Z5166⟩,⟨⟨Z1180,Z7153,Z1180,Z1180⟩,⟨Z2214,(R Z7813 u123 123),Z2214,Z2214⟩,Z3500,Z5414⟩⟩,⟨⟨⟨Z141,(R Z6737 u89 89),Z141,Z141⟩,⟨(R u32 Z1582 32),(R Z7412 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2433 112),Z3882⟩,⟨⟨(R Z508 u73 73),Z6894,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1852,(R Z7628 u123 123),Z1852,Z1852⟩,Z2830,Z5001⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7044,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2030,(R Z7707 u89 89),Z2030,Z2030⟩,Z3319,Z5201⟩,⟨⟨(R u96 Z1235 96),(R Z7225 u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2254 48),Z3620,Z5576⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6781 u21 21) u85 85),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1642 32),(R Z7481 u123 123),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2511 113),Z4761⟩,⟨⟨Z565,Z6954,Z565,Z565⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7648 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u57 (R u49 Z2910 49) 57),Z5061⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7096 u89 89),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u112 Z2076 112),(R (R Z7732 u89 89) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3375,Z5301⟩,⟨⟨Z1374,Z7257,Z1374,Z1374⟩,Z2310,Z3665,Z5764⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z6828 u21 21) u85 85),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7518 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2663,Z4861⟩,⟨⟨Z660,(R (R Z6981 u21 21) u85 85),Z660,Z660⟩,⟨Z1960,(R (R Z7667 u21 21) u85 85),Z1960,Z1960⟩,(R u57 Z3117 57),Z5109⟩,⟨⟨Z1095,(R Z7121 u89 89),Z1095,Z1095⟩,⟨(R Z2159 u58 58),(R Z7774 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3439,Z5376⟩,⟨⟨(R u96 Z1450 96),Z7323,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2341,Z3760,Z5841⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u96 Z1556 96),Z7353,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2403 48),Z3862⟩,⟨⟨Z379,Z6859,Z379,Z379⟩,⟨Z1818,(R Z7584 u89 89),Z1818,Z1818⟩,(R Z2782 u114 114),Z4930⟩,⟨⟨Z761,(R Z7014 u123 123),Z761,Z761⟩,⟨Z2007,(R Z7693 u89 89),Z2007,Z2007⟩,Z3253,Z5174⟩,⟨⟨(R Z1197 u85 85),(R Z7168 u123 123),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2226,Z7823,Z2226,Z2226⟩,Z3506,Z5525⟩⟩,⟨⟨⟨Z161,(R Z6746 u123 123),Z161,Z161⟩,⟨(R u96 Z1602 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2456 48),Z3886⟩,⟨⟨Z522,Z6908,Z522,Z522⟩,⟨Z1858,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1858,Z1858⟩,Z2866,Z5017⟩,⟨⟨Z883,(R Z7051 u123 123),Z883,Z883⟩,⟨(R u48 Z2041 48),(R Z7712 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3325,Z5225⟩,⟨⟨(R u96 Z1242 96),(R (R Z7230 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2269 112),Z3639,Z5680⟩⟩,⟨⟨⟨Z250,(R Z6807 u89 89),Z250,Z250⟩,⟨(R u96 Z1647 96),Z7492,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2605 113),Z4768⟩,⟨⟨Z591,Z6961,Z591,Z591⟩,⟨Z1924,(R (R Z7653 u21 21) u85 85),Z1924,Z1924⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5069⟩,⟨⟨Z993,(R (R Z7108 u21 21) u85 85),Z993,Z993⟩,⟨(R u57 Z2089 57),(R Z7746 u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3394,Z5328⟩,⟨⟨Z1385,Z7267,Z1385,Z1385⟩,Z2326,Z3703,Z5772⟩⟩,⟨⟨⟨Z300,(R Z6832 u89 89),Z300,Z300⟩,⟨Z1765,(R Z7559 u123 123),Z1765,Z1765⟩,(R Z2678 u114 114),Z4877⟩,⟨⟨Z671,(R Z6985 u89 89),Z671,Z671⟩,⟨Z1972,(R (R Z7672 u21 21) u85 85),Z1972,Z1972⟩,(R Z3152 u121 121),Z5131⟩,⟨⟨(R Z1119 u21 21),(R (R Z7126 u89 89) u123 123),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u122 Z2165 122),Z7787,(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3452,Z5391⟩,⟨⟨Z1485,(R (R Z7333 u21 21) u85 85),Z1485,Z1485⟩,(R u48 Z2351 48),Z3764,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6714,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1561 96),(R Z7375 u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2409 48),Z3874⟩,⟨⟨Z405,(R Z6872 u123 123),Z405,Z405⟩,⟨Z1828,Z7598,Z1828,Z1828⟩,Z2795,Z4946⟩,⟨⟨Z771,(R Z7020 u123 123),Z771,Z771⟩,⟨Z2014,(R Z7698 u89 89),Z2014,Z2014⟩,(R u48 (R u32 Z3280 32) 48),Z5182⟩,⟨⟨(R u32 Z1203 32),(R (R Z7176 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2236 u123 123),(R Z7835 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3572,Z5549⟩⟩,⟨⟨⟨(R u66 Z178 66),Z6766,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u96 Z1606 96),(R (R (R Z7432 u21 21) u85 85) u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2471 48),Z4741⟩,⟨⟨(R Z538 u9 9),(R (R Z6920 u21 21) u85 85),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1870,(R (R (R Z7639 u21 21) u85 85) u89 89),Z1870,Z1870⟩,Z2878,Z5032⟩,⟨⟨Z920,Z7059,Z920,Z920⟩,⟨(R u112 Z2058 112),(R Z7718 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3335,Z5256⟩,⟨⟨Z1307,(R (R Z7234 u21 21) u85 85),Z1307,Z1307⟩,(R u112 Z2279 112),Z3645,Z5689⟩⟩,⟨⟨⟨Z262,(R (R Z6819 u21 21) u85 85),Z262,Z262⟩,⟨(R u96 Z1652 96),(R (R Z7502 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2626 u123 123),Z4791⟩,⟨⟨Z614,(R (R Z6972 u21 21) u85 85),Z614,Z614⟩,⟨Z1934,(R (R (R Z7658 u21 21) u85 85) u123 123),Z1934,Z1934⟩,(R u57 Z3003 57),Z5080⟩,⟨⟨Z1015,(R (R Z7112 u21 21) u85 85),Z1015,Z1015⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7752 u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3412,Z5339⟩,⟨⟨(R (R Z1409 u89 89) u123 123),(R Z7288 u123 123),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,Z2332,Z3712,Z5784⟩⟩,⟨⟨⟨Z320,(R (R Z6837 u89 89) u123 123),Z320,Z320⟩,⟨Z1783,(R (R Z7568 u21 21) u85 85),Z1783,Z1783⟩,(R u113 Z2713 113),Z4892⟩,⟨⟨Z694,(R Z6991 u89 89),Z694,Z694⟩,⟨Z1976,(R (R Z7677 u21 21) u85 85),Z1976,Z1976⟩,Z3158,Z5137⟩,⟨⟨Z1140,Z7132,Z1140,Z1140⟩,⟨Z2171,Z7797,Z2171,Z2171⟩,Z3467,Z5397⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7338 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2364 48),Z3816,Z6067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18334 ok18334)
