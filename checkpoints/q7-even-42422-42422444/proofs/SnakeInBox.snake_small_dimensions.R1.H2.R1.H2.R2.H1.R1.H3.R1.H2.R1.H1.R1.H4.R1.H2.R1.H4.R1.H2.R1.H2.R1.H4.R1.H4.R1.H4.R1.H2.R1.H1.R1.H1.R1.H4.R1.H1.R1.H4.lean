import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s24964 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9372026936926361485336) (lf 122889) (lf 122889)) (node (lf 105015642742935) (lf 9372081014206750490710) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961242) (lf 9224281846451064619030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067245805)) (node (node (lf 117659959279767) (lf 9372080982320913285148) (lf 117659959279767) (lf 117659959279767)) (node (lf 12685107381) (lf 11141128230) (lf 12685107381) (lf 12685107381)) (node (lf 106390194915959185433296928) (lf 111061815083046) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007)) (node (node (lf 3691372583) (lf 7600959370658021179432) (lf 3691372583) (lf 3691372583)) (node (lf 1486237360290627659) (lf 4563566600) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091597) (lf 14093533252) (lf 139104396091597) (lf 139104396091597)) (lf 3359063)) (node (node (lf 8781505959783715651750) (lf 8855337975369133785142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 185823505596499) (lf 9076707889463073259534) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 9224444023316650246252) (lf 66528440148023) (lf 66528440148023)) (lf 3383707))) (node (node (node (lf 13758734481) (lf 9371657643955939688476) (lf 13758734481) (lf 13758734481)) (node (lf 16711622839) (lf 137449758998536) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 9076563780872066908186) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 140204578889967)) (node (node (lf 102265185861787) (lf 7379517371482252951582) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 17248436274) (lf 8523341855) (lf 8523341855)) (node (lf 2900074) (lf 8707664936990316838954) (lf 2900074) (lf 2900074)) (lf 3260715)) (node (node (lf 1044936280432255142) (lf 8043618180232095678508) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12249124504285802504260) (lf 1071950177184858120) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503584177088541573166) (lf 115462277578826) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309923)) (node (node (lf 11879686313) (lf 7896134307331279798330) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 1125991174495322132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144050661371592886) (lf 9371648630159615164432))) (node (node (node (lf 113811198828687) (lf 6862999529118679597084) (lf 113811198828687) (lf 113811198828687)) (node (lf 67623924883483) (lf 137449758998548) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353243) (lf 9224281848650087874586) (lf 16980353243) (lf 16980353243)) (lf 2105593)) (node (node (lf 34636696870927) (lf 8043681222930297585694) (lf 34636696870927) (lf 34636696870927)) (node (lf 1056825) (lf 15570575464) (lf 1056825) (lf 1056825)) (node (lf 1621361843598065704) (lf 137450362978346) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3408193)) (node (node (lf 33538124898341) (lf 9150422825756193669166) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967755) (lf 15972810760) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991998988336) (lf 135255500439656) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3457393)) (node (node (lf 31339638579237) (lf 9371864833728054919240) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631447) (lf 16509747220) (lf 122609976631447) (lf 122609976631447)) (lf 9445854496202495295672) (lf 9371900831738748370960))) (node (node (node (lf 46731190542357) (lf 9371783744745506291740) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109979) (lf 1157540563290570778) (lf 138001260109979) (lf 138001260109979)) (node (lf 14967070927) (lf 14093533220) (lf 14967070927) (lf 14967070927)) (lf 3490065)) (node (node (lf 270361) (lf 8043564134837543878696) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 1157555960211685458) (lf 2105505) (lf 2105505)) (node (lf 7449960491) (lf 115460666966066) (lf 7449960491) (lf 7449960491)) (lf 3293515)) (node (node (lf 61026184060971) (lf 9150548926545760272430) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436448841) (lf 7748380186566983991310) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 8707908148962381332554) (lf 68727329169461) (lf 68727329169461)) (lf 3506553)) (node (node (lf 65424767508531) (lf 9372081008709192351820) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564384981) (lf 93468555034646) (lf 14564384981) (lf 14564384981)) (lf 139105067032763) (lf 7895963151853741735960)))) (node (node (node (node (lf 319503) (lf 6641539521041959993372) (lf 319503) (lf 319503)) (node (lf 9076653869361651925142) (lf 9372081032898448162936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 9224443976037650251798) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513900345131196)) (node (node (lf 84628054252200188107194376) (lf 8043537107742221467678) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058221) (lf 1157554857747251238) (lf 12685058221) (lf 12685058221)) (node (lf 2105567) (lf 130853024677926) (lf 2105567) (lf 2105567)) (lf 3195173)) (node (node (lf 12282306727) (lf 8855364989270316662824) (lf 12282306727) (lf 12282306727)) (node (lf 120410416455883) (lf 134148203380744) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573168844) (lf 16375513156) (lf 138554573168844) (lf 138554573168844)) (lf 3318163)) (node (node (lf 3288719405) (lf 7896134305132256542774) (lf 3288719405) (lf 3288719405)) (node (lf 14631485651) (lf 10066509844) (lf 14631485651) (lf 14631485651)) (lf 1684412239320891446) (lf 3506559))) (node (node (node (lf 13758734493) (lf 8043537106642709839900) (lf 13758734493) (lf 13758734493)) (node (lf 16711622825) (lf 9529729038) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 8781451904489196240922) (lf 6241869909) (lf 6241869909)) (lf 140204578824383)) (node (node (lf 119859250970779) (lf 9297978755151535980574) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325179) (lf 1157560356110778418) (lf 17114325179) (lf 17114325179)) (node (lf 2023663) (lf 909820588183814186) (lf 2023663) (lf 2023663)) (lf 3457325)) (node (node (lf 58827831877675) (lf 8043708252224643252268) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738507) (lf 909824986230177800) (lf 14832738507) (lf 14832738507)) (node (lf 16175194319) (lf 134153975529546) (lf 16175194319) (lf 16175194319)) (lf 3309929)) (node (node (lf 16174686353) (lf 9298086856935755857978) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 1125993373518610452) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 113643749955258445950812216) (lf 8043492064049366286352))) (node (node (node (lf 927837191354318991) (lf 8043600157037493141532) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 103916399648923) (lf 1044923634303172630) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 9224480007033692536858) (lf 1826911) (lf 1826911)) (lf 3318163)) (node (node (lf 87421577519247) (lf 8043708244528061857822) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564849) (lf 17248927854) (lf 1564849) (lf 1564849)) (node (lf 15638012073) (lf 8781713122063677227050) (lf 15638012073) (lf 15638012073)) (lf 3522881)) (node (node (lf 11068532865974057410596) (lf 8855337970971087274030) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 131405532717199) (lf 1071967769371164680) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 135255768875116) (lf 132507192107217) (lf 132507192107217)) (lf 3178869)) (node (node (lf 64324987412501) (lf 9371873840927309676616) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571222) (lf 1098989367538040852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69827377979451) (lf 7895909108658213191704))) (node (node (node (lf 1237015) (lf 7896134290838605381660) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 91262015537185) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 16375513124) (lf 17114587351) (lf 17114587351)) (lf 3293461)) (node (node (lf 1319065) (lf 9371729708147047514152) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 1126027460996972648) (lf 178126521466949) (lf 178126521466949)) (node (lf 1941613) (lf 134152364916786) (lf 1941613) (lf 1941613)) (lf 3490125)) (node (node (lf 61026049810447) (lf 9150666020136072118318) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965201) (lf 9224137726864941989902) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 9224434997425697816650) (lf 139104933028053) (lf 139104933028053)) (lf 3244411)) (node (node (lf 65424633258007) (lf 9150548944137946316878) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368585) (lf 97866601611286) (lf 14564368585) (lf 14564368585)) (lf 1144052860663316666) (lf 7379517368183718068248)))) (node (node (node (node (lf 4899151881) (lf 7526983236581629083676) (lf 4899151881) (lf 4899151881)) (node (lf 3825639449) (lf 137449759055994) (lf 3825639449) (lf 3825639449)) (node (lf 122610245066907) (lf 6567788572444494970906) (lf 122610245066907) (lf 122610245066907)) (lf 2089087)) (node (node (lf 32437673631771) (lf 7822203200455068467230) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 11409825834) (lf 4228341815) (lf 4228341815)) (node (lf 2105565) (lf 8781559997477323096102) (lf 2105565) (lf 2105565)) (lf 3326245)) (node (node (lf 22542605918217) (lf 8855401018067335692328) (lf 22542605918217) (lf 22542605918217)) (node (lf 14631420107) (lf 91262015537160) (lf 14631420107) (lf 14631420107)) (node (lf 1135039063399170220) (lf 1062960569982206020) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3473761)) (node (node (lf 7583703085) (lf 9372026953419035902006) (lf 7583703085) (lf 7583703085)) (node (lf 51132995625029) (lf 10334978068) (lf 51132995625029) (lf 51132995625029)) (lf 140204444672183) (lf 6715299469142098378768))) (node (node (node (lf 25840603766799) (lf 9297933718055750565916) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232283) (lf 1044923633766301710) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241820749) (lf 111061009776666) (lf 6241820749) (lf 6241820749)) (lf 9445881518900173848766)) (node (node (lf 10478164998020239958042) (lf 7600896314765679738910) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819226783) (lf 141302814277700) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 1125993373518823466) (lf 1908841) (lf 1908841)) (lf 3227955)) (node (node (lf 1342130966965370923) (lf 6863008546213539004462) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1695823) (lf 129749620391944) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 129756465823826) (lf 132507191861423) (lf 132507191861423)) (lf 3244399)) (node (node (lf 168228903354419) (lf 8855419042361449857082) (lf 168228903354419) (lf 168228903354419)) (node (lf 134155184308437) (lf 557076) (lf 134155184308437) (lf 134155184308437)) (lf 136905775554777) (lf 9371729694952907980816))) (node (node (node (lf 10035389081661512728584) (lf 7527109337371195686940) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 105015911276715) (lf 1071945232067444758) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087583) (lf 1071947978161569828) (lf 6376087583) (lf 6376087583)) (lf 3482023)) (node (node (lf 122606218043535) (lf 9298122870339612098590) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548465) (lf 17248993398) (lf 1548465) (lf 1548465)) (node (lf 136904835670185) (lf 9224443987032766529578) (lf 136904835670185) (lf 136904835670185)) (lf 3260741)) (node (node (lf 130304812884139) (lf 7896134300734210031662) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071971074416656526) (lf 909805195020632078) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 137454926381166) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3211639)) (node (node (lf 134702591025331) (lf 9298122893429356281928) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401673) (lf 6272586621870053474326) (lf 5973401673) (lf 5973401673)) (lf 69827243630683) (lf 6862900447727854010392))) (node (node (node (lf 47832447000599) (lf 8043735265026314502172) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 1318948) (lf 4094124061) (lf 4094124061)) (node (lf 17114587295) (lf 7748398214159633039398) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 1315079681447624741) (lf 9150404808059149271080) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127557846040777) (lf 1157562559026380908) (lf 127557846040777) (lf 127557846040777)) (node (lf 68727060930637) (lf 8707773027779420438578) (lf 68727060930637) (lf 68727060930637)) (lf 3227987)) (node (node (lf 97318524477583) (lf 9371765743541136310324) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 115458251046926) (lf 14027432137) (lf 14027432137)) (node (lf 138555110105300) (lf 9224480033421971603530) (lf 138555110105300) (lf 138555110105300)) (lf 3375485)) (node (node (lf 101717107859607) (lf 9150566958536455831630) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 127553416003606) (lf 16711884953) (lf 16711884953)) (lf 68727732084845) (lf 9297978751853001097240)))) (node (node (node (node (lf 40134926082057) (lf 8043492070646436053020) (lf 40134926082057) (lf 40134926082057)) (node (lf 8120639513) (lf 141302814277640) (lf 8120639513) (lf 8120639513)) (node (lf 138003407855819) (lf 765696603612069914) (lf 138003407855819) (lf 138003407855819)) (lf 115457138711704186634747966)) (node (node (lf 1270064576834273307) (lf 9371729702649489375262) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228309023) (lf 1157554858015686698) (lf 4228309023) (lf 4228309023)) (node (lf 1777825) (lf 9224443984833743274022) (lf 1777825) (lf 1777825)) (lf 3424553)) (node (node (lf 57728185999369) (lf 9372026945722454507560) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458688581) (lf 909818389160312840) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856700463) (lf 1071986461069115460) (lf 62129856700463) (lf 62129856700463)) (lf 3162467)) (node (node (lf 11879702701) (lf 8855337977568157040698) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 945847186716147732) (lf 64327135158293) (lf 64327135158293)) (lf 17114783959) (lf 5829873768000938803216))) (node (node (node (lf 5301854223) (lf 8043564128240474112028) (lf 5301854223) (lf 5301854223)) (node (lf 67624193450011) (lf 1157559254183215118) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241755165) (lf 130852219371546) (lf 6241755165) (lf 6241755165)) (lf 1056889)) (node (node (lf 1302559) (lf 8855274911780210950174) (lf 1302559) (lf 1302559)) (node (lf 516145) (lf 17248632906) (lf 516145) (lf 516145)) (node (lf 66527500509225) (lf 129753781469226) (lf 66527500509225) (lf 66527500509225)) (lf 3391797)) (node (node (lf 11678351531) (lf 7527109347266800336942) (lf 11678351531) (lf 11678351531)) (node (lf 61028197556239) (lf 13556596744) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 137453047332946) (lf 140203773255855) (lf 140203773255855)) (lf 3342703)) (node (node (lf 12215287987) (lf 9150666026733141884986) (lf 12215287987) (lf 12215287987)) (node (lf 65426781003799) (lf 15570108436) (lf 65426781003799) (lf 65426781003799)) (lf 136904835801273) (lf 8043681215233716191248))) (node (node (node (lf 11879456911) (lf 8043618171436002656284) (lf 11879456911) (lf 11879456911)) (node (lf 138001528610987) (lf 141297579491354) (lf 138001528610987) (lf 138001528610987)) (node (lf 8523604047) (lf 945853783786012708) (lf 8523604047) (lf 8523604047)) (lf 3375377)) (node (node (lf 8191210140627843072142) (lf 9371927861033094037534) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515681) (lf 1157552661139882058) (lf 1515681) (lf 1515681)) (node (lf 7315742795) (lf 1071954575231582258) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 1062952877965025450) (lf 9298086850338686091310) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5436465229) (lf 84671925010446) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 8560235117180634153034) (lf 2007157) (lf 2007157)) (lf 3408249)) (node (node (lf 134152768102578) (lf 9372062992111659581512) (lf 134152768102578) (lf 134152768102578)) (node (lf 5973385241) (lf 9224065673668950442006) (lf 5973385241) (lf 5973385241)) (lf 13946306041455445885018) (lf 8043492068447412797464))) (node (node (node (lf 100066162573463) (lf 8855419025868775440412) (lf 100066162573463) (lf 100066162573463)) (node (lf 8389107765) (lf 141302814277668) (lf 8389107765) (lf 8389107765)) (node (lf 761945) (lf 1062940778772856870) (lf 761945) (lf 761945)) (lf 3391773)) (node (node (lf 1368103) (lf 8043618178033072422952) (lf 1368103) (lf 1368103)) (node (lf 127557846040777) (lf 1126035157578367094) (lf 127557846040777) (lf 127557846040777)) (node (lf 13429788193594314408012) (lf 8560235103986494619698) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3375445)) (node (node (lf 131403384971407) (lf 9150539922645040398388) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618231379) (lf 134149948997646) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982617780) (lf 9003074072938827055186) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3473789)) (node (node (lf 135802505322675) (lf 9372062995410194464846) (lf 135802505322675) (lf 135802505322675)) (node (lf 67626072694859) (lf 135249997512726) (lf 67626072694859) (lf 67626072694859)) (lf 114852675792889672658419772) (lf 7896134288639582126104))))) (node (node (node (node (node (lf 188425) (lf 6198817663272125448220) (lf 188425) (lf 188425)) (node (lf 135801968320663) (lf 9372081016405773746266) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 8560235088593331830806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067245789)) (node (node (lf 1253401) (lf 6715371534432717832222) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 17248337958) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 115459861659686) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 1324087980348211239) (lf 7896107275837910876200) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1486246156383649867) (lf 163848) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 139104396091565) (lf 15570108484) (lf 139104396091565) (lf 139104396091565)) (lf 3473751)) (node (node (lf 8781505959783715651726) (lf 9150485880549023481910) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120410953392339) (lf 9224281842053018107918) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 9224471046013926146158) (lf 69826975031351) (lf 69826975031351)) (lf 3408255))) (node (node (node (lf 1417373) (lf 6862945485923151052828) (lf 1417373) (lf 1417373)) (node (lf 12416622761) (lf 141296773922830) (lf 12416622761) (lf 12416622761)) (node (lf 8191345281055680184474) (lf 801725400631099418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 140204578889951)) (node (node (lf 119857371906203) (lf 7600878300367170224158) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325111) (lf 1157552659529269298) (lf 12819325111) (lf 12819325111)) (node (lf 1958121) (lf 8781451913285289263146) (lf 1958121) (lf 1958121)) (lf 3309867)) (node (node (lf 127555698294953) (lf 8043699245025388494892) (lf 127555698294953) (lf 127555698294953)) (node (lf 130306155323595) (lf 1098971775351734280) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666798638) (lf 127556905664586) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3342691)) (node (node (lf 11879686289) (lf 8043708259921224646714) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400518164) (lf 11408850964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2039929) (lf 6862900443329807499280))) (node (node (node (lf 95668115996815) (lf 8043591149838238384156) (lf 95668115996815) (lf 95668115996815)) (node (lf 94905178124558541550665770) (lf 1157516373765963798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832804045) (lf 9224434971037418749978) (lf 14832804045) (lf 14832804045)) (lf 2105585)) (node (node (lf 52228882915343) (lf 8043699237328807100446) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 17248878696) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16712081641) (lf 8707773023381373927466) (lf 16712081641) (lf 16712081641)) (lf 3440961)) (node (node (lf 59926403964965) (lf 9297996778346138517550) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300559) (lf 16375513096) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991730552880) (lf 137454523727976) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3482023)) (node (node (lf 33538661834773) (lf 8855365006862502707272) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164759) (lf 16778215444) (lf 135804116164759) (lf 135804116164759)) (lf 2056315) (lf 5829873772398985314328))) (node (node (node (lf 46732801155093) (lf 7896107269240841109532) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260044443) (lf 1157554856941944858) (lf 138001260044443) (lf 138001260044443)) (node (lf 17114587355) (lf 15570108452) (lf 17114587355) (lf 17114587355)) (lf 3522833)) (node (node (lf 270353) (lf 8855220874082240544808) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 1157554862176436328) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8255266891) (lf 127555295051826) (lf 8255266891) (lf 8255266891)) (lf 3342667)) (node (node (lf 34637770743847) (lf 9371909855430677545006) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436448785) (lf 93468018163726) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768820) (lf 8781695125257353756746) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539321)) (node (node (lf 65424767508503) (lf 7896161339924160348238) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384969) (lf 7748398205363540017174) (lf 14564384969) (lf 14564384969)) (lf 140204578660539) (lf 6715398552731947221016)))) (node (node (node (node (lf 319511) (lf 6715326497336932417564) (lf 319511) (lf 319511)) (node (lf 9076653869361651826838) (lf 88520216551438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 747682203089272858) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345000124)) (node (node (lf 972878685320454294) (lf 6862963501421172195358) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091061) (lf 1157555957258895398) (lf 16980091061) (lf 16980091061)) (node (lf 1826977) (lf 134151559610406) (lf 1826977) (lf 1826977)) (lf 3227941)) (node (node (lf 12282355879) (lf 9150512894450206359592) (lf 12282355879) (lf 12282355879)) (node (lf 119860593524939) (lf 82467935666184) (lf 119860593524939) (lf 119860593524939)) (node (lf 138554573168812) (lf 16509747268) (lf 138554573168812) (lf 138554573168812)) (lf 3375457)) (node (node (lf 3288719401) (lf 7896161326730020814902) (lf 3288719401) (lf 3288719401)) (node (lf 1744981) (lf 945838390622994452) (lf 1744981) (lf 1744981)) (lf 1684415537855774774) (lf 3539327))) (node (node (node (lf 112161730035856) (lf 6862963500321660567580) (lf 112161730035856) (lf 112161730035856)) (node (lf 16711622809) (lf 10805690382) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 10335322138) (lf 6241869901) (lf 6241869901)) (lf 9445881521099734106334)) (node (node (lf 1286173) (lf 9371765731446508404766) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 557089) (lf 12819292335) (lf 12819292335)) (node (lf 1958055) (lf 1062942977796112426) (lf 1958055) (lf 1958055)) (lf 3506477)) (node (node (lf 1342104577880981547) (lf 7896161321232462676012) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15906480331) (lf 945853783786012680) (lf 15906480331) (lf 15906480331)) (node (lf 16175194287) (lf 135253487173706) (lf 16175194287) (lf 16175194287)) (lf 3178861)) (node (node (lf 1466419) (lf 9371873833230728282170) (lf 1466419) (lf 1466419)) (node (lf 120960776315090) (lf 11945787412) (lf 120960776315090) (lf 120960776315090)) (lf 113643749955258445145505848) (lf 7822203192758487072784))) (node (node (node (lf 113261375897743) (lf 9297978754052024352796) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001394393267) (lf 1157552657650221078) (lf 138001394393267) (lf 138001394393267)) (node (lf 6376087639) (lf 91264028819492) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 105014032031887) (lf 7896161313535881281566) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 16375619700) (lf 1564833) (lf 1564833)) (node (lf 136905372803273) (lf 9224434979833511772202) (lf 136905372803273) (lf 136905372803273)) (lf 3547567)) (node (node (lf 11879686315) (lf 9150485876150976970798) (lf 11879686315) (lf 11879686315)) (node (lf 131406606491791) (lf 1126010965704917000) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507192107185) (lf 137454792163436) (lf 132507192107185) (lf 132507192107185)) (lf 3277173)) (node (node (lf 64325524299813) (lf 7896161336625625464904) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108007568621101206) (lf 1126010965704917012) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 68727732002907) (lf 8043483061248158040088))) (node (node (node (lf 2080579607) (lf 8043708243428550230044) (lf 2080579607) (lf 2080579607)) (node (lf 9224227824150619963546) (lf 91268122460196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967038111) (lf 16509747236) (lf 14967038111) (lf 14967038111)) (lf 3326229)) (node (node (lf 1319057) (lf 7379517376979811090472) (lf 1319057) (lf 1319057)) (node (lf 57730333745221) (lf 1157555961956515948) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478797) (lf 135251876560946) (lf 68726792478797) (lf 68726792478797)) (lf 3359055)) (node (node (lf 97318524510375) (lf 9298239972726016966702) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 97866064740366) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 9003083075740035301450) (lf 139104933028021) (lf 139104933028021)) (lf 3277179)) (node (node (lf 101717107957927) (lf 9298122896727891165262) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 10066886678) (lf 16711885013) (lf 16711885013)) (lf 138555311210682) (lf 7600878297068635340824)))) (node (node (node (node (lf 22541666230281) (lf 7600770212876601507868) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639541) (lf 270344) (lf 8120639541) (lf 8120639541)) (node (lf 138003676356811) (lf 91269800181786) (lf 138003676356811) (lf 138003676356811)) (lf 69827243729007)) (node (node (lf 50029859676187) (lf 7895990176750040891422) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 11409563690) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 9224281855247157641254) (lf 1810593) (lf 1810593)) (lf 3162407)) (node (node (lf 57727112241189) (lf 9150548923247225389096) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 294920) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1071967769371164740) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 3288670225) (lf 9372062982216054931510) (lf 3288670225) (lf 3288670225)) (node (lf 51132995624981) (lf 294932) (lf 51132995624981) (lf 51132995624981)) (lf 16712130775) (lf 7600743184681767469072))) (node (node (node (lf 43432789811215) (lf 6715398554930970476572) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576115755) (lf 1157552657113350158) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 115459056353306) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 10478164998020239958036) (lf 7822257243650597011486) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 17114325167) (lf 141304022384708) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 111062083518506) (lf 66528037642313) (lf 66528037642313)) (lf 3277107)) (node (node (lf 102816082665643) (lf 7822239238048180518958) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028331806795) (lf 130849266237448) (lf 61028331806795) (lf 61028331806795)) (node (lf 17114718415) (lf 130855977467986) (lf 17114718415) (lf 17114718415)) (lf 3260783)) (node (node (lf 168229171789875) (lf 9150566947541339553850) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 111055641018388) (lf 1761367) (lf 1761367)) (lf 136905641238745) (lf 7822239221555506102288))) (node (node (node (lf 10035389090458612408334) (lf 7600896313666168111132) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 105015911276699) (lf 1098966829831716886) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054863) (lf 11408850980) (lf 6376054863) (lf 6376054863)) (lf 3514795)) (node (node (lf 7010483411371519295630) (lf 8855419026968287068190) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 16778535034) (lf 1548449) (lf 1548449)) (node (lf 1117024664621220008) (lf 9224471008630530801706) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3293509)) (node (node (lf 15906218155) (lf 8043708253324154880046) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297806) (lf 1125977980355641358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107209818288) (lf 135256305746036) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3252619)) (node (node (lf 134702859460787) (lf 9150666034429723279432) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901719) (lf 84672461881366) (lf 8120901719) (lf 8120901719)) (lf 69827243630651) (lf 7379409281792660979736))) (node (node (node (lf 3691241495) (lf 8043744272225569259548) (lf 3691241495) (lf 3691241495)) (node (lf 8389107771) (lf 1056804) (lf 8389107771) (lf 8389107771)) (node (lf 778333) (lf 97867675353126) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 160531650773029) (lf 9371765736944066543656) (lf 160531650773029) (lf 160531650773029)) (node (lf 14497218761) (lf 1157560360137310318) (lf 14497218761) (lf 14497218761)) (node (lf 68727060930605) (lf 8781560004074392862770) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 105015105904807) (lf 8043618184630142189620) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948557) (lf 127552879132686) (lf 16174948557) (lf 16174948557)) (node (lf 138555110105268) (lf 8707908153360427843666) (lf 138555110105268) (lf 138555110105268)) (lf 3391869)) (node (node (lf 135802102669463) (lf 9298140911126400680014) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 129752439291926) (lf 1794139) (lf 1794139)) (lf 68727329366109) (lf 9371765728147973521432)))) (node (node (node (node (lf 1286289) (lf 8855148809891132719132) (lf 1286289) (lf 1286289)) (node (lf 12416639157) (lf 130852689133576) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 93468823470106) (lf 120410684874907) (lf 120410684874907)) (lf 115457138711704186634616894)) (node (node (lf 1270064576834289691) (lf 6862999530218191224862) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341879) (lf 1157555957527330858) (lf 8523341879) (lf 8523341879)) (node (lf 2105553) (lf 801734196724121642) (lf 2105553) (lf 2105553)) (lf 3162411)) (node (node (lf 89464347826477860678582280) (lf 9372062974519473537064) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710789) (lf 1125991174495322120) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324271) (lf 1108015258624950340) (lf 69826438324271) (lf 69826438324271)) (lf 3195235)) (node (node (lf 11879702697) (lf 9371846811632964010042) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610181) (lf 1062940778772611092) (lf 64327403610181) (lf 64327403610181)) (lf 17114783927) (lf 6862891436130552741904))) (node (node (node (lf 5301985295) (lf 8855220867485170778140) (lf 5301985295) (lf 5301985295)) (node (lf 32439015923739) (lf 1157560353694859278) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369885) (lf 134150754304026) (lf 8389369885) (lf 8389369885)) (lf 1056881)) (node (node (lf 17044242358287) (lf 9150422816960100646942) (lf 17044242358287) (lf 17044242358287)) (node (lf 499769) (lf 14093533217) (lf 499769) (lf 499769)) (node (lf 1621361844068098120) (lf 130853293113386) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359035)) (node (node (lf 12483657899) (lf 7600896323561772761134) (lf 12483657899) (lf 12483657899)) (node (lf 61029271330831) (lf 14093533192) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144046262788145326) (lf 129757942218856) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3375473)) (node (node (lf 12483723443) (lf 9298239979323086733370) (lf 12483723443) (lf 12483723443)) (node (lf 12617996333166656897046) (lf 15838576660) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9445854497302812360920) (lf 9371864802941729341456))) (node (node (node (lf 14026940559) (lf 8855274910680699322396) (lf 14026940559) (lf 14026940559)) (node (lf 138001528610971) (lf 10805788698) (lf 138001528610971) (lf 138001528610971)) (node (lf 6375989279) (lf 1044932977064558628) (lf 6375989279) (lf 6375989279)) (lf 3408145)) (node (node (lf 1318945) (lf 6862972514117985091624) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 1157555959674814538) (lf 2105529) (lf 2105529)) (node (lf 7315742763) (lf 1107983372787417138) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 1433647) (lf 9371873826633658515502) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 747675606019506190) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 8707809069770579001418) (lf 68727597867093) (lf 68727597867093)) (lf 3424633)) (node (node (lf 134153036538034) (lf 9372081006510169096264) (lf 134153036538034) (lf 134153036538034)) (node (lf 8120901705) (lf 747680004066017302) (lf 8120901705) (lf 8120901705)) (lf 13946306041455445884986) (lf 9297870665461944008728))) (node (node (node (lf 117658348617879) (lf 9150566931048665137180) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094009373) (lf 1157522971909570598) (lf 4094009373) (lf 4094009373)) (node (lf 761937) (lf 1071947978161815590) (lf 761937) (lf 761937)) (lf 3440925)) (node (node (lf 30239724216359) (lf 8855274917277769089064) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557846040777) (lf 747675606019325960) (lf 127557846040777) (lf 127557846040777)) (node (lf 13429788193594314407980) (lf 9224317890641246437426) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3391829)) (node (node (lf 105015105872015) (lf 7600896327959819272246) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 135249460641806) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 9003083080138081812562) (lf 2023543) (lf 2023543)) (lf 3506557)) (node (node (lf 100617327796375) (lf 9298122900026426048596) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 137449020801046) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658288700) (lf 7896161310237346398232))))) (node (node (node (node (node (lf 319497) (lf 6346391615862070296604) (lf 319497) (lf 319497)) (node (lf 7010591510958326464662) (lf 9298276037806919712880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 8781596017478249103382) (lf 121510733439179) (lf 121510733439179)) (lf 139105067180253)) (node (node (lf 84628054252200188107210772) (lf 6862945487022662680606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 1157536166049300518) (lf 12685107357) (lf 12685107357)) (node (lf 1827033) (lf 127554489745446) (lf 1827033) (lf 1827033)) (lf 3522847)) (node (node (lf 100617059377319) (lf 9371846801737359360040) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246157188956235) (lf 127550328307720) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507057627309) (lf 15838576708) (lf 132507057627309) (lf 132507057627309)) (lf 3359067)) (node (node (lf 8781505959783715618958) (lf 9371846809433940754486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14363033811) (lf 8560235084195285319694) (lf 14363033811) (lf 14363033811)) (lf 1684415537923154006) (lf 3441023))) (node (node (node (lf 1679517) (lf 7600815248872875294748) (lf 1679517) (lf 1679517)) (node (lf 12416622745) (lf 1157516373229092878) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 97866870046746) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204578889919)) (node (node (lf 981886983952629915) (lf 7822239229252087496734) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 1157554858552557618) (lf 12819325103) (lf 12819325103)) (node (lf 2023657) (lf 9224173771055123808298) (lf 2023657) (lf 2023657)) (lf 3326251)) (node (node (lf 1400875) (lf 9371864818334892130348) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 97861098684424) (lf 14027432139) (lf 14027432139)) (node (lf 13503584176538449985582) (lf 129755928952906) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3178857)) (node (node (lf 16174686381) (lf 8855364999165921312826) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 909820588183601172) (lf 134704738771155) (lf 134704738771155)) (lf 66528440393833) (lf 7822131135164449013776))) (node (node (node (lf 113260302041231) (lf 6863008536317934354460) (lf 113260302041231) (lf 113260302041231)) (node (lf 94905178124558541550665754) (lf 10805755926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 9224443978236673507354) (lf 16980353237) (lf 16980353237)) (lf 3187075)) (node (node (lf 52231030431771) (lf 7822347315643144585246) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564861) (lf 15839010924) (lf 1564861) (lf 1564861)) (node (lf 16175145161) (lf 8781559999676346351658) (lf 16175145161) (lf 16175145161)) (lf 3473729)) (node (node (lf 59927477723179) (lf 9371783754641110941742) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405666967695) (lf 16509747208) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279994892218925104) (lf 130857722298476) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506545)) (node (node (lf 29140480991253) (lf 9150512912042392404040) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568621101266) (lf 1062960569982205972) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 69827377979499) (lf 6715317487938654404632))) (node (node (node (lf 1243039680132481045) (lf 8043681221830785957916) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 7010609527555859234970) (lf 1157555956453589018) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14967070879) (lf 15838576676) (lf 14967070879) (lf 14967070879)) (lf 3178773)) (node (node (lf 1319071) (lf 9150368779262130241576) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 1157555961688080488) (lf 178125984563269) (lf 178125984563269)) (node (lf 8255266859) (lf 129754318340146) (lf 8255266859) (lf 8255266859)) (lf 3391821)) (node (node (lf 25841409253391) (lf 9298140893534214635566) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 7453250295785603809294) (lf 7583965257) (lf 7583965257)) (node (lf 1675405039931916340) (lf 8781713139655863271498) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3187075)) (node (node (lf 65425170161715) (lf 8043744299713359953998) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711885015) (lf 8781415873493153955862) (lf 16711885015) (lf 16711885015)) (lf 139654890217690) (lf 7600842268271616311320)))) (node (node (node (node (lf 1179963994568507400) (lf 6862900449926877265948) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 3825655833) (lf 10805583892) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066955) (lf 10335059994) (lf 122610245066955) (lf 122610245066955)) (lf 9445872513899808129212)) (node (node (lf 118759605141657) (lf 8043555122140730982430) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091053) (lf 1157560355305472038) (lf 16980091053) (lf 16980091053)) (node (lf 1810649) (lf 135251071254566) (lf 1810649) (lf 1810649)) (lf 3260709)) (node (node (lf 100067236446375) (lf 9298086847040151207976) (lf 100067236446375) (lf 100067236446375)) (node (lf 13826097355) (lf 10066509832) (lf 13826097355) (lf 13826097355)) (node (lf 131957301805228) (lf 16778215492) (lf 131957301805228) (lf 131957301805228)) (lf 3408225)) (node (node (lf 3288719377) (lf 9371900852629469298742) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369477) (lf 765696601867108372) (lf 48933972369477) (lf 48933972369477)) (lf 17114800375) (lf 5829855753602429288464))) (node (node (node (lf 1171471) (lf 7895981168451274506268) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9530515470) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 1071941381092048922) (lf 8389369947) (lf 8389369947)) (lf 9445881521099733975230)) (node (node (lf 33537051025429) (lf 7379535385880762466334) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292319) (lf 1056836) (lf 12819292319) (lf 12819292319)) (node (lf 2023591) (lf 1071950177185071146) (lf 2023591) (lf 2023591)) (lf 3162419)) (node (node (lf 1342130966160048171) (lf 9298122878036193493036) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 15906513101) (lf 557064) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 137452510462026) (lf 140203907735759) (lf 140203907735759)) (lf 3244397)) (node (node (lf 32439284441139) (lf 8043735281518988918842) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154915848402) (lf 909824986230177812) (lf 134154915848402) (lf 134154915848402)) (lf 113643749955257345633878072) (lf 7895990169053459496976))) (node (node (node (lf 44531361898505) (lf 9371765730346996776988) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001394393259) (lf 1062938032812687382) (lf 138001394393259) (lf 138001394393259)) (node (lf 6376087631) (lf 11140382756) (lf 6376087631) (lf 6376087631)) (lf 3416479)) (node (node (lf 122606218076303) (lf 8043735266125826129950) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105535) (lf 17248977012) (lf 2105535) (lf 2105535)) (node (lf 136905372803241) (lf 9003083058147849257002) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 130304007577771) (lf 9371846805035894243374) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071978771065200842) (lf 1126029657402867720) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507057856721) (lf 134156391448686) (lf 132507057856721) (lf 132507057856721)) (lf 3309941)) (node (node (lf 64324987297813) (lf 8855401035659521736776) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1126030756914511892) (lf 1777753) (lf 1777753)) (lf 68727732002875) (lf 6198817661073102192664))) (node (node (node (lf 30238650343447) (lf 9298086840443081441308) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 4563697697) (lf 4094124085) (lf 4094124085)) (node (lf 17114587343) (lf 16778215460) (lf 17114587343) (lf 17114587343)) (lf 3408153)) (node (node (lf 29140078370853) (lf 7896026211044618059816) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 1157560360003092588) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 137450899849266) (lf 68726792478765) (lf 68726792478765)) (lf 3457359)) (node (node (lf 97318524510351) (lf 9372062977818008420398) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948559) (lf 9530015758) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 9076870052035007725642) (lf 136905641074869) (lf 136905641074869)) (lf 3309947)) (node (node (lf 101717107957911) (lf 9371909873022863589454) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 111060741341206) (lf 14564368537) (lf 14564368537)) (lf 139654822838458) (lf 7822239225953552613400)))) (node (node (node (node (lf 40133852274697) (lf 7822131141761518780444) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541145) (lf 1318920) (lf 3825541145) (lf 3825541145)) (node (lf 122610245001371) (lf 8781397861293667696666) (lf 122610245001371) (lf 122610245001371)) (lf 69827243728991)) (node (node (lf 50031738724379) (lf 8043564129339985739806) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 17248370730) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 8781596026274342125606) (lf 1777873) (lf 1777873)) (lf 3211559)) (node (node (lf 57727112241161) (lf 9298122875837170237480) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 801731996492808200) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574799) (lf 1107996566926999620) (lf 69826572574799) (lf 69826572574799)) (lf 3514795)) (node (node (lf 7583703081) (lf 9372080996614564446262) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 91264028819476) (lf 64327135158341) (lf 64327135158341)) (lf 16712130743) (lf 7822104113566684741648))) (node (node (node (lf 43433863553039) (lf 6862972507520915324956) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638576050203) (lf 1157554856136638478) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 127553684439066) (lf 6241820701) (lf 6241820701)) (lf 1056895)) (node (node (lf 14832345243) (lf 7896044219945569435678) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 13556596769) (lf 17114325151) (lf 17114325151)) (node (lf 66528037642281) (lf 115460130095146) (lf 66528037642281) (lf 66528037642281)) (lf 3309875)) (node (node (lf 102266259734699) (lf 7896026214343152943150) (lf 102266259734699) (lf 102266259734699)) (node (lf 61029271330891) (lf 134148203773960) (lf 61029271330891) (lf 61029271330891)) (node (lf 17114718383) (lf 134154512400466) (lf 17114718383) (lf 17114718383)) (lf 3285391)) (node (node (lf 168229171806259) (lf 9298140900131284402234) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426915254355) (lf 13556596756) (lf 65426915254355) (lf 65426915254355)) (lf 136905641238713) (lf 9371765723749927010320))) (node (node (node (lf 82209907429036952849072136) (lf 7822257242551085383708) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610995) (lf 1125988427595989014) (lf 138001528610995) (lf 138001528610995)) (node (lf 8523604055) (lf 11945787428) (lf 8523604055) (lf 8523604055)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 9150566932148176764958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105533) (lf 17249026170) (lf 2105533) (lf 2105533)) (node (lf 7449976939) (lf 11945934898) (lf 7449976939) (lf 7449976939)) (lf 3342661)) (node (node (lf 15906250925) (lf 8855364992568851546158) (lf 15906250925) (lf 15906250925)) (node (lf 1071978771065200782) (lf 82472901722126) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 9445818464106941382832) (lf 137455329034356) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3277175)) (node (node (lf 103366442524850) (lf 9298239987019668127816) (lf 103366442524850) (lf 103366442524850)) (node (lf 5973401625) (lf 7748326147769501958166) (lf 5973401625) (lf 5973401625)) (lf 69827243499579) (lf 7600770210677578252312))) (node (node (node (lf 47832447049751) (lf 9298122869240100470812) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 2105380) (lf 4094074925) (lf 4094074925)) (node (lf 778329) (lf 11140628518) (lf 778329) (lf 778329)) (lf 3277083)) (node (node (lf 160532187643941) (lf 7379535391378320605224) (lf 160532187643941) (lf 160532187643941)) (node (lf 15570960585) (lf 1126030759531855982) (lf 15570960585) (lf 15570960585)) (node (lf 62129722466349) (lf 9076707909254282559538) (lf 62129722466349) (lf 62129722466349)) (lf 3293523)) (node (node (lf 96218744414351) (lf 7822320306140008218676) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 129751902421006) (lf 16174948497) (lf 16174948497)) (node (lf 136355885252788) (lf 9224416987425234813010) (lf 136355885252788) (lf 136355885252788)) (lf 3416479)) (node (node (lf 105015642841255) (lf 9371927887421373104206) (lf 105015642841255) (lf 105015642841255)) (node (lf 51133398278219) (lf 130851950936086) (lf 51133398278219) (lf 51133398278219)) (lf 68727329366077) (lf 8043618169236979400728)))) (node (node (node (node (lf 1417361) (lf 9150296715071022415900) (lf 1417361) (lf 1417361)) (node (lf 12416639145) (lf 134151224066056) (lf 12416639145) (lf 12416639145)) (node (lf 138003407855771) (lf 8707628899397204787226) (lf 138003407855771) (lf 138003407855771)) (lf 115457138711704186097745982)) (node (node (lf 120409073885339) (lf 8043591150937750011934) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 1157562554597195818) (lf 4228243487) (lf 4228243487)) (node (lf 1712289) (lf 97867943788586) (lf 1712289) (lf 1712289)) (lf 3195179)) (node (node (lf 101166882300070) (lf 9371765739143089799212) (lf 101166882300070) (lf 101166882300070)) (node (lf 59929625469003) (lf 11408850952) (lf 59929625469003) (lf 59929625469003)) (node (lf 69826438094895) (lf 1126029657402867780) (lf 69826438094895) (lf 69826438094895)) (lf 3228003)) (node (node (lf 11879702673) (lf 8043699252721969889338) (lf 11879702673) (lf 11879702673)) (node (lf 64327672045637) (lf 1071947978161569812) (lf 64327672045637) (lf 64327672045637)) (lf 140204310192311) (lf 7822122127965194256400))) (node (node (node (lf 43433863667727) (lf 9297942725255005323292) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949035) (lf 1157562552718147598) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853205) (lf 135250265948186) (lf 14832853205) (lf 14832853205)) (lf 2105599)) (node (node (lf 34636696870935) (lf 9297996769550045495326) (lf 34636696870935) (lf 34636696870935)) (node (lf 499761) (lf 14093918290) (lf 499761) (lf 499761)) (node (lf 1621361844068098088) (lf 134151828045866) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3350935)) (node (node (lf 12483674283) (lf 8043618181331607306286) (lf 12483674283) (lf 12483674283)) (node (lf 100949364644900102929465358) (lf 15570108424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 130857453863016) (lf 1974385) (lf 1974385)) (lf 3408241)) (node (node (lf 12483739827) (lf 9372062984415078187066) (lf 12483739827) (lf 12483739827)) (node (lf 12618104422856315822102) (lf 15972810772) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 9445854497302812229816) (lf 7822347307946563190800))) (node (node (node (lf 936845490254913678) (lf 9150422815860589019164) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 102816351084699) (lf 17248239642) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523603999) (lf 557092) (lf 8523603999) (lf 8523603999)) (lf 3440913)) (node (node (lf 270367) (lf 7379481348182792060968) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 1157562556744679498) (lf 1450145) (lf 1450145)) (node (lf 8255299691) (lf 1125997771565334578) (lf 8255299691) (lf 8255299691)) (lf 3195211)) (node (node (lf 26941189349415) (lf 7896161322331974303790) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965263) (lf 9529753614) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 8781596046065551425610) (lf 68727597867061) (lf 68727597867061)) (lf 3449251)) (node (node (lf 134153036562613) (lf 9372026965513663807564) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973286937) (lf 10066624534) (lf 5973286937) (lf 5973286937)) (lf 13946297033705294348346) (lf 9371657641756916432920))) (node (node (node (lf 117659959230615) (lf 9298140883638609985564) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107757) (lf 11140382753) (lf 8389107757) (lf 8389107757)) (node (lf 1056857) (lf 1098969576328691750) (lf 1056857) (lf 1056857)) (lf 3473693)) (node (node (lf 3154452519) (lf 9150422822457658785832) (lf 3154452519) (lf 3154452519)) (node (lf 1663051) (lf 9529573384) (lf 1663051) (lf 1663051)) (node (lf 13429734148749316948012) (lf 9224434984231558283314) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3424597)) (node (node (lf 131403384938639) (lf 8043618185729653817398) (lf 131403384938639) (lf 131403384938639)) (node (lf 185823237144659) (lf 137448483930126) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 9224444009022999085138) (lf 69827109511255) (lf 69827109511255)) (lf 3539325)) (node (node (lf 135801968418983) (lf 9371909876321398472788) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694811) (lf 8707773012386257649686) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672121417788) (lf 9298122867041077215256))))) (node (node (node (node (node (lf 188431) (lf 6420178592157042720796) (lf 188431) (lf 188431)) (node (lf 9076653869361651925158) (lf 9372063014101892137072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 9224317875248083648534) (lf 138003542139091) (lf 138003542139091)) (lf 139105067180221)) (node (node (lf 84628054252200188107210760) (lf 7895963155152276619294) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 1157552658723962918) (lf 16980091067) (lf 16980091067)) (node (lf 1827025) (lf 129753513033766) (lf 1827025) (lf 1827025)) (lf 3178789)) (node (node (lf 11745435815) (lf 9371864816135868874792) (lf 11745435815) (lf 11745435815)) (node (lf 1486246157188972619) (lf 129749619998728) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139104127393965) (lf 15972810820) (lf 139104127393965) (lf 139104127393965)) (lf 3391835)) (node (node (lf 1450033) (lf 9371864823832450269238) (lf 1450033) (lf 1450033)) (node (lf 14631469267) (lf 9224443971639603740686) (lf 14631469267) (lf 14631469267)) (lf 1684415537923153974) (lf 3473791))) (node (node (node (lf 1679533) (lf 7895963154052764991516) (lf 1679533) (lf 1679533)) (node (lf 16711622837) (lf 1157522970298957838) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029609626) (lf 8707664928194223816730) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 140204578824415)) (node (node (lf 119859250954395) (lf 8043600158137004769310) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325087) (lf 1157555958064201778) (lf 12819325087) (lf 12819325087)) (node (lf 1908903) (lf 11409063978) (lf 1908903) (lf 1908903)) (lf 3391789)) (node (node (lf 32438747504683) (lf 7896134299634698403884) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306960629963) (lf 11945787400) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114734831) (lf 130855440597066) (lf 17114734831) (lf 17114734831)) (lf 3211625)) (node (node (lf 16174686377) (lf 9150512904345811009594) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206611) (lf 1098971775351734292) (lf 134705007206611) (lf 134705007206611)) (lf 66528440295481) (lf 7895918111459421437968))) (node (node (node (lf 113261375783055) (lf 7896026204447548293148) (lf 113261375783055) (lf 113261375783055)) (node (lf 103916399648939) (lf 17248206870) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 9224470999834437779482) (lf 16980353181) (lf 16980353181)) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 7896134291938117009438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564857) (lf 17248911468) (lf 1564857) (lf 1564857)) (node (lf 16175145129) (lf 9224281857446180896810) (lf 16175145129) (lf 16175145129)) (lf 3506497)) (node (node (lf 11068532865974057410602) (lf 7600959373956556062766) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 122609439694991) (lf 16778215432) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107241) (lf 134156257230956) (lf 132507192107241) (lf 132507192107241)) (lf 3539313)) (node (node (lf 64324987412517) (lf 9298086864632337252424) (lf 64324987412517) (lf 64324987412517)) (node (lf 999917878962176150) (lf 1071967769371164692) (lf 999917878962176150) (lf 999917878962176150)) (lf 69827377979483) (lf 6862891440528599253016))) (node (node (node (lf 1243039680132513813) (lf 8043699236229295472668) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9224227824150620029098) (lf 1157562553523453978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967038159) (lf 15972810788) (lf 14967038159) (lf 14967038159)) (lf 3277077)) (node (node (lf 1319069) (lf 9297942731852075089960) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 1157560359734657128) (lf 178126521434181) (lf 178126521434181)) (node (lf 7181262891) (lf 130853829984306) (lf 7181262891) (lf 7181262891)) (lf 3457357)) (node (node (lf 61026049810471) (lf 9371927869829187059758) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 8781415869095107444750) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 9076861044835752968266) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3219847)) (node (node (lf 65424633258023) (lf 8855401038958056620110) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384921) (lf 9224137731262988501014) (lf 14564384921) (lf 14564384921)) (lf 139654890217658) (lf 7895990173451506008088)))) (node (node (node (node (lf 1677860873) (lf 7379409283991684235292) (lf 1677860873) (lf 1677860873)) (node (lf 3825639465) (lf 134151224172660) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356819) (lf 6272640667264605274138) (lf 138003676356819) (lf 138003676356819)) (lf 9445872510601273245884)) (node (node (lf 1269787) (lf 6862972508620426952734) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 11408850977) (lf 16980091037) (lf 16980091037)) (node (lf 1810641) (lf 137450094542886) (lf 1810641) (lf 1810641)) (lf 3309861)) (node (node (lf 1384489) (lf 7896161319033439420456) (lf 1384489) (lf 1384489)) (node (lf 14631403723) (lf 10334978056) (lf 14631403723) (lf 14631403723)) (node (lf 138554371571884) (lf 1044946171204288580) (lf 138554371571884) (lf 138554371571884)) (lf 3440993)) (node (node (lf 3288702993) (lf 9150666024534118629430) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369429) (lf 801725399422943252) (lf 48933972369429) (lf 48933972369429)) (lf 140204444672215) (lf 6420151563962208682000))) (node (node (node (lf 2080514063) (lf 8043555121041219354652) (lf 2080514063) (lf 2080514063)) (node (lf 33539064487979) (lf 17248141326) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 1125984577425801242) (lf 6241869853) (lf 6241869853)) (lf 9445881521099197104318)) (node (node (lf 51129237069845) (lf 7527109338470707314718) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325175) (lf 2105412) (lf 17114325175) (lf 17114325175)) (node (lf 135255904026790) (lf 1107978974740906026) (lf 135255904026790) (lf 135255904026790)) (lf 3195187)) (node (node (lf 1342130966965354539) (lf 9298140892434703007788) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 15906611405) (lf 127550328700936) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735727) (lf 127557442535506) (lf 140203907735727) (lf 140203907735727)) (lf 3211631)) (node (node (lf 1378133375436881971) (lf 8043744288718243676218) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134155184283858) (lf 1125997771565187092) (lf 134155184283858) (lf 134155184283858)) (lf 136905775554793) (lf 8855220860888101011472))) (node (node (node (lf 10035244966473436872712) (lf 7379535384781250838556) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 138001394393243) (lf 1157554856673509398) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604059) (lf 909818389160312868) (lf 8523604059) (lf 8523604059)) (lf 3449251)) (node (node (lf 105014031999119) (lf 8043744273325080887326) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 16510099574) (lf 1548473) (lf 1548473)) (node (lf 132506789159081) (lf 9076870034442821681194) (lf 132506789159081) (lf 132506789159081)) (lf 3227973)) (node (node (lf 12684992683) (lf 7822347324439237607470) (lf 12684992683) (lf 12684992683)) (node (lf 999913480378728590) (lf 9529622542) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057856689) (lf 135255903092846) (lf 132507057856689) (lf 132507057856689)) (lf 3342709)) (node (node (lf 93091568025198314593337364) (lf 9150548940839411433544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 1126034055449444372) (lf 5973401685) (lf 5973401685)) (lf 68727731871803) (lf 6420178589958019465240))) (node (node (node (lf 47830836387863) (lf 7896161312436369653788) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 294945) (lf 4094124077) (lf 4094124077)) (node (lf 14966972575) (lf 93469628776486) (lf 14966972575) (lf 14966972575)) (lf 3424537)) (node (node (lf 1315079681447624741) (lf 8855256902879259574312) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101460473106039078920) (lf 1126029660020228204) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 59930564993069) (lf 8560199075189475590194) (lf 59930564993069) (lf 59930564993069)) (lf 3162451)) (node (node (lf 131403519221931) (lf 9372080992216517935150) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448465) (lf 111060204470286) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 9224444004624952574026) (lf 139104664330421) (lf 139104664330421)) (lf 3342715)) (node (node (lf 135802102669491) (lf 8855419053356566134862) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885001) (lf 115458787917846) (lf 16711885001) (lf 16711885001)) (lf 2072701) (lf 7896026202248525037592)))) (node (node (node (node (lf 40134926016521) (lf 7895918118056491204636) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639529) (lf 2105352) (lf 8120639529) (lf 8120639529)) (node (lf 138003676356763) (lf 9224119719063502241818) (lf 138003676356763) (lf 138003676356763)) (lf 69826975227999)) (node (node (lf 50031738740763) (lf 8855220868584682405918) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 1157536166317735978) (lf 8523341883) (lf 8523341883)) (node (lf 2105561) (lf 9002956955159259398182) (lf 2105561) (lf 2105561)) (lf 3227943)) (node (node (lf 57727112224777) (lf 9298239969427482083368) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 11140382728) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574767) (lf 1126010965704917060) (lf 69826572574767) (lf 69826572574767)) (lf 3539297)) (node (node (lf 7583703057) (lf 8043681238323460374586) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 11140382740) (lf 46734814781461) (lf 46734814781461)) (lf 136905775308983) (lf 7895891089861657165840))) (node (node (node (lf 3154370575) (lf 7895990175650529263644) (lf 3154370575) (lf 3154370575)) (node (lf 67624193450027) (lf 1157555955648282638) (lf 67624193450027) (lf 67624193450027)) (node (lf 8389369933) (lf 129752707727386) (lf 8389369933) (lf 8389369933)) (lf 1056893)) (node (node (lf 990895282853224602) (lf 8043618172535514284062) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516153) (lf 13557047370) (lf 516153) (lf 516153)) (node (lf 62129453998121) (lf 127554758180906) (lf 62129453998121) (lf 62129453998121)) (lf 3326259)) (node (node (lf 102266259734699) (lf 9150404811357684154414) (lf 102266259734699) (lf 102266259734699)) (node (lf 52232104534031) (lf 135247849619464) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040714415) (lf 135254024044626) (lf 16040714415) (lf 16040714415)) (lf 3309935)) (node (node (lf 102816619602099) (lf 9371927876426256826426) (lf 102816619602099) (lf 102816619602099)) (node (lf 65427317907539) (lf 14093533204) (lf 65427317907539) (lf 65427317907539)) (lf 136905641107641) (lf 8043618164838932889616))) (node (node (node (lf 10035389090458612408328) (lf 7896044218846057807900) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 105015911211163) (lf 1157518573057687578) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054815) (lf 909824986230177828) (lf 6376054815) (lf 6376054815)) (lf 3424519)) (node (node (lf 8191210140627843104910) (lf 9298140884738121613342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515697) (lf 1157540566511796298) (lf 1515697) (lf 1515697)) (node (lf 8255283307) (lf 909824986230325298) (lf 8255283307) (lf 8255283307)) (lf 3375433)) (node (node (lf 15906349229) (lf 9150512897748741242926) (lf 15906349229) (lf 15906349229)) (node (lf 1071978770998050958) (lf 7748308128972945932302) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9445818463007429755056) (lf 137455463252086) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3375481)) (node (node (lf 1098981675520925874) (lf 9372026963314640552008) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120901717) (lf 8781343815899115896854) (lf 8120901717) (lf 8120901717)) (lf 67627146502203) (lf 7822131139562495524888))) (node (node (node (lf 118209782210711) (lf 9371909845535072895004) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 141300800765988) (lf 4094074909) (lf 4094074909)) (node (lf 778321) (lf 945847186716393510) (lf 778321) (lf 778321)) (lf 3293467)) (node (node (lf 160532187676709) (lf 7600896320263237877800) (lf 160532187676709) (lf 160532187676709)) (node (lf 15571026121) (lf 1157562559160598638) (lf 15571026121) (lf 15571026121)) (node (lf 68726792233005) (lf 9224281861844227407922) (lf 68726792233005) (lf 68726792233005)) (lf 3342675)) (node (node (lf 105015105904783) (lf 7822347327737772490804) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 130851414065166) (lf 1728595) (lf 1728595)) (node (lf 138554908508340) (lf 8781713144053909782610) (lf 138554908508340) (lf 138554908508340)) (lf 3441021)) (node (node (lf 105015642841239) (lf 9150666037728258162766) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905995) (lf 134150485868566) (lf 52232909905995) (lf 52232909905995)) (lf 114852675792889672658419804) (lf 7896107267041817853976)))) (node (node (node (node (lf 1679505) (lf 9297870667660967264284) (lf 1679505) (lf 1679505)) (node (lf 12416639129) (lf 135250735710216) (lf 12416639129) (lf 12416639129)) (node (lf 138003407790235) (lf 8781415875692177211418) (lf 138003407790235) (lf 138003407790235)) (lf 115457138711701987074490430)) (node (node (lf 120409073901723) (lf 6863008537417445982238) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 11946696754) (lf 8523341871) (lf 8523341871)) (node (lf 9445732885817342951584) (lf 7453286339975785627690) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3244331)) (node (node (lf 1044936280432255142) (lf 7527109346167288709164) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 12249124504285802504266) (lf 1044928579017981960) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503584177088541573198) (lf 1126035154961088580) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3260771)) (node (node (lf 16174686383) (lf 9298077849736501100602) (lf 16174686383) (lf 16174686383)) (node (lf 64327135043605) (lf 1098969576328445972) (lf 64327135043605) (lf 64327135043605)) (lf 16577650871) (lf 8043483056850111528976))) (node (node (node (lf 113811198713999) (lf 9371729701549977747484) (lf 113811198713999) (lf 113811198713999)) (node (lf 67623924949019) (lf 111061479538708) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853197) (lf 137449289236506) (lf 14832853197) (lf 14832853197)) (lf 2105597)) (node (node (lf 52228882915351) (lf 9371783745845017919518) (lf 52228882915351) (lf 52228882915351)) (node (lf 466993) (lf 17248698450) (lf 466993) (lf 466993)) (node (lf 1621357445551554600) (lf 135251339690026) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3375425)) (node (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 12322920488879407095822) (lf 15838576648) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129856946281) (lf 134155988795496) (lf 62129856946281) (lf 62129856946281)) (lf 3441009)) (node (node (lf 1482805) (lf 9372080998813587701818) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 16375513108) (lf 119311441748119) (lf 119311441748119)) (lf 9445854497302006923448) (lf 7896134284241535614992))) (node (node (node (lf 29139004497941) (lf 9297996768450533867548) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 1157536165243994138) (lf 138001260109995) (lf 138001260109995)) (node (lf 14967070935) (lf 13556596772) (lf 14967070935) (lf 14967070935)) (lf 3457297)) (node (node (lf 270365) (lf 7895990182247599030312) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 1157552661676752978) (lf 2105521) (lf 2105521)) (node (lf 7449960523) (lf 111062620389426) (lf 7449960523) (lf 7449960523)) (lf 3244363)) (node (node (lf 26941189349391) (lf 8855401021365870575662) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465169) (lf 91268994875406) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 9224317903835385970762) (lf 66528305913909) (lf 66528305913909)) (lf 3473785)) (node (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 91269531746326) (lf 8120901657) (lf 8120901657)) (lf 13946306040904549089338) (lf 6715371531134182948888))) (node (node (node (lf 963870386419859607) (lf 9371927859933582409756) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 11141390374) (lf 8389107741) (lf 8389107741)) (node (lf 1056849) (lf 1125991174495567910) (lf 1056849) (lf 1056849)) (lf 3490077)) (node (node (lf 3691323431) (lf 9371783751342576058408) (lf 3691323431) (lf 3691323431)) (node (lf 58829979623499) (lf 91262015406088) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788191944845393964) (lf 13556596804) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3490133)) (node (node (lf 7010555477762724118670) (lf 8855274924974350483510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 185823505580115) (lf 8781559984283183562766) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 9224480037820018114642) (lf 69827109511223) (lf 69827109511223)) (lf 3359103)) (node (node (lf 135801968418967) (lf 9150666042126304673878) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072629275) (lf 8781559988681230073878) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792886373586534460) (lf 9371909843336049639448))))))
set_option maxRecDepth 524288 in
private def p24964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125c3da49938d860b0a3dac2f30f692646070808900ae1bfe337875d0cb9194e32986fe8ce31c54338498d95062a540b38ac8930f190c320863d140e27e44b685191591261613f80b2920b15746fc484d920a2aba3adc75b02452006321863d100212cc42648018c8618f440089d6924b1a04385465f890219bc3ae870e8ca3194432f46818f021a021edc08907b602ca48ec7670ea11916322868701e524665278aa505b60b341048aed120f07a40774905942e0bb4561484d89722462400c4b512091eee2598ac28f6b190c32084d30c7a281c400891913ae12e400c8a188eb70b7c16d811c8eb31cfc172474185d21cfe55880f48cc7195433146d98c7a0b6c36c82df0e7e241c08ec4a702391cfe0878dd70db3190431e89df0c86277436c8e4d120e12d46c2801d1382286400b87ba8db338e431e864113be18fc4f0864313ba0b7c16d892509e62b8c25a8123120d1a4636682e88cf31c64250464f89423704181464d85ca2ac407943db8cf21dd433643658ca21d020c8c7430db103c616f82db023d03be348863d0c86264432089931156261425983db06ca18fc4ca8633092e0b8416d855901de24740c884f30a8a1cfc327875b14ea16b2077c0ef0c82190c45584a709a60b6c71940ef8ab21d641c5863d0c86264432089931156261425983db01de18fc4ca8ae309e613c448e8987004200a43da884d0c9a085c10980f08eb318f432089930c7e26544c6855b0eb22b32455c49709360bca3acc6410c7e15c2326c63f0c7a265413f843b0c8626441b4819701c619044c9863305c216b43ac875b0c9a193c33c865d0e1e02c40298481011e030c0168e311155394e25882fa9c97038c7254e4f892e0b8416d808c9c970da402b4ad787fe2b5a705c19706d215126fcc2790bfd29d610c8e0a91e709fc21d85ad0bfe1d643b9c7750ee503be321863f0a12142c72584e90c7a19044c989910c6603bc4798217032a393c6fc8a750b59393e31f863d0c82264c4ca8497092215642ad83b11319382e04687f29bf318f432089930936125c1ed82f3130929d63ad864f0e7e15141b480210f69192632482e88da712846fc87188c931b546ff80f681df190c31f85090626142c09f8641021e1a442b88573071606fc53a80ef0d1e192436982e9155d2ac634789718e121b4a348c63d05b60b5472781dd12e103c653c8ab101e21a4470582e89c9f18f432089930c7e393c4ca4e5189920bc2727c55d1599393616f82db024519ce32a86729c9718f432189910c82264c259898509623612724c0950b9e299a366c4a10d9a391e3b287189c8b09840de4e4389be128254cca9915d6059c5444e418192028a71fc01b014538f60e680f69c77139c2504e398c8618fc2844e37899a170271ac1a11c4d38ce0d0811c906338cc139826f106138ce415827d10bd0f4e31c83d3089612021b8c37105e538c6166848901ad1bee24086fb074538be240861b0efe1c2a716c385084538ae01a80330f9d155e32185568fcb1f5401887e48d831b041614d95894236540964e298a7e148a713c11d094e048a710ce210585389632a87169c47193c3ad46a78eea1a9a37dc70d0eea1bea389c6530e261202374c7150dd1388635f877f8f021dfa70fc30908451ae63ba86b8993708fc64d4e1d84aa386e0fa81bc9c3313442e041d78512075a70bc28903420b8a350c7350d4136c61818db1025d3856152826a81a7039415380d29c27380c378476d8e121db235dc7810d75384612f813c8c3f18d430f4a038c6e10ec16180b30d8226fe3ba867891fb0b0c3a087430d8923ee31b863b09f523d6378873b8ea61da2382c4810e0a1e0438547018f021c02395c73b0baf1e0437545d38eca1caa2e6c71b0941171631f863d0b8a17342e985d714051746321864111fa23d425988fa8b8b18fc31e85c5136e172c4df45c58ba217144da4e0f82ca04c2180c6430c7e0c1c18084d90626142454c4e0d8172026a702c6430c823812325c64b0d49382e32586d49c13001450b4e0789ce0c1c6d88130931f190c32084b70972263a702c4b7097227fa701c7530dbd191e34f80f30c8e1a2a700c3951bc937fe32586909bfb13846d04dfb86260ba26fcc6450d0e03da6fbc0f71beb372c34d4df3865614226f8c37f1bdf0ba46d186ee8ccb1d943324ded8c8218fc6f6837f071615c45664ded8c8218fc37a86490d6a06cc0df8573159937ae0df8ddc9bd315742ad8ddd836637741bf4de78e121bd26f1cde309413796250837f1bc71c7c379c7350de5378611d8dba9bbf0e040da8ddd8dea1c2435a4ddb822603d26ecc1e71b7712846dd81b49baf190c320849b092e0bcc2694dd5801228ba6e9c71f094137460e38dc51b9f03dc6e6c6ad1b971d943434dc99b8a371e6dd84a09b8b071c0d94dc389b236b26e0cd930dbd36fe0e48dbd894206cc6ddc71f1b731cd43594db79b2e04ba6dac58312d936ce6d583069b631a8c6d7c7090dc129de53b811315b136b66d583049b1313846c44dab9b361b7a6d4c31b1b4f0c146d2c2e90db6368e3b286cc9b4312846ca81309b3f1d4c34f4d9d94ca2b6c1fd8ae09b37191c6ccc71d094136266c48d978942365634f8d938ea61c726c8c00b148d363e3b386949b1b059c6c5c4e1026136260b381309b0f0d940ca84b70a85361624d849705e1) (q (ReplayFast.packedGroup 6 0x32405446a585e22532180c41b060113c64aa82d5059a09ac278872b15aa2b2452e84ad048212c4320863d0936125c56886130d491dbe4b088df096a257a395c4f109620b54166826b12aa190c32082df05b6060456a899f0e56250449f84b5023e236a395c95513191b6625886410c7a126c24b86a58f6a26f425982f1133518ce41f86430c7a269428b89aa89e313c430ac4a71585150e35285df0d7a1dba278c4f1094a2b0a278c2df059a25540c082d504d62b544c6863d15a2267c4a28613159104763da811d0c8618fc28486d909e22a621aec2cd05b6081c321863f0c7a25144a1893f1262171c49e83090a1224e4278891e82bb0b3416d82070c7a0cf452b815d1516184c41f89aa867b190c320863d127625144a0893f126215fc28a8af282bb0b3416d82070c8618cc52b816702ba2a9c0f380ef12fe25ec30a835d0a861cac19e49558956251e7048a82926b378c1c049099c9e01ea475c6430c8223ac4c78981096a260a478c4e51b4123be6ea8a2491d7190c32088ef11e212cc475402980522a523ddc909128d1716170849705b6023403c417f819217140214029957200a43dd8a2f05be0b340bf84ad0302126c244834d14b2242e6c88a829213298c28b890913ee12e44e149019212242c25989009237190431e880112351eee273802902fe28bc49a84a713ae1eec56889550216041c4ab8a050379261e309852492af0b54166826713522b544838ac911ff184c47f823d154125564eb84a7092e122452c83cb05ee04246c28ad51592184c4c38ac285ef190431e82f6928f190c320895712aa12cc4a347bb894e190431e8ad515a23614564883f0c2627e43da87bb1391261e4008986920f2b945258aa30c26241a531c6410c7a20044fc496393da145c4f34935805205fc51786410c7a126c24b848905be0b6c1668181069a29641e5820b131a2b4417bc2f712c615fc2be893492c718f432082f701de16044b14a598192012a397c7670e5d295e5798167151905fe0bf8ab893ab12cc4894301892e12241c480a901920f2a0bfc17f0602056c29b8ad509ce12a42558da1045a08f44ea8aa0940b08b46d049d585b60b340de820b135303242e280448e471c8c250430186022ae236fc5830bbd171600d80a08603190c31e853b066212ac25184e706021b7c4d480f10b8a38ec390871d0e121d4c370869f060604bc6c28ac70c86190431f84f709ea245e5028917097227522e2c5c51b6d26a6321863f0a12142c189813f1b61247e5448aed03ce2a9236fc4e70dbe20ee2ea85cf02391b7e6da83068b8b2b8c0a18a788603190c31f8dab06060c4c2848af106362aca014c029152a1244244842705aa0b34135830115ba297c2e282411b410c0656a84e7133e3682014c4910912109c16a82cd04d6056c0148a9d152e295c2e283ff10762a6c41f83010dbe1d4c38e8a9b1c862a5a41dc6430c7a14ec1988dab060100a60ad82d5059a09ac321863f123e26a42738a590a12142c18980291b5620ea4d4c4910912109c56e8a5f15b609040b3883f150a275c4d44a59923e1244244842705aa0b34135849b1b822b544cf8a59107e0d344d44a598c8618fc5758a65124226c427989b4935318fc31e89a31356171c4d4499f8482297248fc15b05aa0b3413586430c7e18f424d849705be0b6c25184ab0a760cc448f850906260bc408f892315ba297c56c8a8514ee09042e8491f923e2ae2491c4e70c9d247e251815b0c8618f429d833105aa0b341358dc1123e139c491491f89221224213849b092e0bc448f8ad5133e2ae42e28a591b6d267e31f86d9133e171c4ce4a598c86190452c83ff136226cc4cb84f509662b8a52ccdd714c5247e2488489084e049c56a824114be298c52c831b123e1b626ebc31b14b1370616a82df02b136c62738db092cf136c6db48978c7a04744b385cf12891ebe28a87af0066225a4ebc49b091212ac1a649238626193a48fc91f0baa248a497c9210b9224ba41dc2fd0922122421384e7060a0c0c532883b107f147428c87b49077190c41f8515127e20ec2ea89d694cb29941ff8af69b6b139c6d5434f806600d444a417f893612241a7817e959b251c4e48517138505fe321863d05be0b3429d84ab02fd2ac606f8061042a0222557c015031e264239bc4df0a460c0c6d78736926f118c31842f7926e36d44b042f585ea125417b4a878c76150a53ac56f088a182a533c63f044e15ac2de4a4f84fe17f250cc6810ee1249606e8359007a120449280c6942f18e41eb84809413037c13d80b2940f071c0e68baa93c32b940b38a8693bf05d409e49db947228cc2d28a3a936f018421a83da90ff106c1e246618e2a1982179c19706d2014a08ec49b092e0bcc32082db10fe190c16f811d09a521fe31e863f10fd261625683ca92df06fc2b9487f8c8228243da849b092e0bc43dd89da90c305d40254821887626142ff877b0cff1c5433f46858d0a21fc430809710411a164b788bf012626da32ac6550d09085e25a821711fb23f42a248ff8f6a190431e89bd096a23fa4b7c0950122236241fc63d12de20fa4eec241025d25be31f863d12de259c724894493af0254533420585b60b3410284ad041127060db8268932b038421d805f13090f6e07083da8d870b0c04386c30cdf1d7433747b585be0b6c3ad8e4f0936) (ReplayFast.packedGroup 6 0x3be320863f0c7a27b44f489eb01de2bcc5538ae115ee15fc102411d928e047409e810b0379047608e8489128e12b424d8029005a12ac1aa84a70c8618fc248825d084a0c44184861511c604cc28588ef15862b54563890b11fd238e31f863d12b625644a985c715a918562448491084a125c1e286430c8218f40ad861515aa242c4f889ef13ea15f428b8af28c2b03bc30a8af68b8b19042e248dd8c86190448048938ba2190431f89070b9223dc25a89a6909b190c31f89e713d613cc49347ad805a0b8424d82df12a2224c019805d0f590c261848ac88db3365c70745c58b8a1b6447284b311b91a9612e81bc8c2b18fc31e8491091227b44f588e30b92109412e89a081e31904078890286bb050c097430986722ae208ec63f0c7a097c2f340f18c821a9470289d4805328bc31e863f023a17944a384ab005205d409c80f1083223aa078c947095a2b444a384ab095a00a40788ac90212129c6c28175027221340a9830881e300a4078894686132b0c24b8489078a190c32084f106ba2b1c2be853f13a50c066e681b2823b251c25684ab0052126c24482db05aa0b3448b891902ea04e409e82690c2a047410480c914b2010c184834c823b12b42558497091204741e5830111d5185648b82d5059a00a44a3891902ea04f413484ad092e122416d83c5126218541044931928e246401480f182ea03c2494c2df05b6247e091810c923707143694919922e251c25684ab094e190c320863f147a289c51b8a331476137430987b50a7e28d4285813f14461b4c0df81c70ae628e248bc947095a12ac25386430c8218fc48b8a3d146e28cc51d84dd0c261ed429f8a350a1604fc51186d3094206fc38d857303721d9c4ed81df0ea2161a48bc94700520b8424482cd02ea04e409e825d122e07ec06a801d0085240e35289cf096a240a48bc2db1c6a0432489c027061d24462508e470d0d24363098ad49217242c56b8a6092170ff41fc8a5e921313546e94907921a12dc4e348ff8a7e27ba477c6430c7e367457589f313de13cc49448eb893612241a688e9803a011a473c6430c7a2b32471c63f0c7a27ac4f685c713c923863a9873091bf137430983fd1001236e26e86131001225e30985de90ff138c1ff8306907712e44fb48018bbe1dbe6cd87688b8b190c32085c48c2b032448442058b8e377a0bfc76f15a103be321863d12c62542014ca95005212b44a340298052251c1028a2f092e122407783c50956129c3208d8515922b4430a88010216041c27888eb0b0605fa400c0f103f604241ae876f957e0ee4523435d89e20d7428b86a58c861dba319c1fb010103be31e863f0bce098425585e5045a126c2448419069a18cc27080ef02b63682077c2e109120b7c16d82cd009603540fd80ee8c6712ac5644205928e12ac253863d0c7e00a42f285e70c86190424d849709120b541668265083e027c20e834d078a28bc6c28909009608140838ac915a22b0c47584f10b0615fc4ff851513d100a60148a948ba313c432186410c6617242e889b909722662319c6430c8218fc48b402992aa00a425384ad0d4a04246c286328edf244470289cc8d4b00a425684a712aa361407881070c672b545648ac30c6613c6320863d0f6a200448d84b713b105fe2bf89131c0a273a078c2df05b603be713810c8053255427880ef005205fc47780f103fe242a1aec6430c821dba078c4a51b0a03c416f82cd0302190c320863d092e12242d0811d078e106c56a898d0d4a2b0c36c835d12d11b6625a84b712951a9631f863d11d2239c2e388e08b8b25a4471835d897225220bfc2df059a25540c084f10052125c24482db02fe082c51780c900860c241e289088613106c71f417f85be0b344aa818109e200a424b848902fe04741e5898d0d490c0620d838882ff126c24b8489146e289451d835502ce0bdc43f8310823b03242e240ef85aa0b3413384f112aa18f416d80ef095a2b5408e810b041205fc51b8a3b144e0c24309823d12890476014895509e20b54166826701de2b5425684a7092e1224564835d023a0c041e2815d067a1b6408388ff15a11b6624b8489078a1a9617b8ad0823b0b7c1668183023a28ea1aec02912aa13c416a82cd04ce03bc56a8ac9095a129c24b848906120c041e2815d067a0d74319c61315a10d7625686430c7e1ed429f8df312310cf64838ae68613126c2448355144e08f4319415d81920202077c2d5059a099c27889550c8618f424d848905be06045648ad501de08140bf8a2506aa289c0b3823d128a24fc28a893a81df00a44aa84f105aa0b3413382df03022b2456a80ef094a05743218641067a0c244a0893f096a03c446d43098c8618fc41d823d06ba17244b589650a2a14fc4ac8aa5061214221aec6410c7a126c24b87b512da12cc352433d8c7a190407785a10052255427882d5059a099c16f818115922b54252815d0c8618fc24b848902ce289453d823d0db2145c4dd85c71362106c0bf83c682bb190431f863d1546278411e8945128625042e3893d08362b7c6f48dec81df00a44aa84f105aa0b3413382df03022b5456482db095e081c25880ef023a2aa411e835d0679047624b84890c260bdc43f889681df0b3416d820705be25540c082d504ce13c401482fd14ae059c3098a2514f60474077823d03d2057452183090e57))) (q (ReplayFast.packedGroup 6 0x3f464342178a8206b61b2865681fb03f40a18d990cf2367c6e5812f035a03da07ec14301fa36520cac195042d1bd61b38aae8ddb037c41046eb8c6e23ca373c0df14051b961ec89b68dc338ac3f246df87b22ac236bc637149d1b2e31c89048c83190471b46c98446385a35ec6411c3116b631c85ac8b5718e42d540b181be02c2059c0df0165186e31a861a8c3b18d430e46198c6a1862027c0e3009d014607180508b5318e42d445f98c6e17e202bc0e300ad014e07180528a8b18ec2a2408981c20222042c0e10109021e07080868bf718dc2fd45ff8c6e17fa2fbc6370bed17f631b85fc8a8318ec2a046838e2a1a0a35bc6bd0d6d19ae35e866a8cef1c2433b46698e1219a2363c7430dcd1aa63a186a8801b1d7400646c58eba1bf235fc7750e0d1ace3ba86e48d431cd43a546758e6a19d2333c7350ccd1a7e3a9872c8d331d9c39346958eca1d22343c7650e49128639084a089031c5c24046578e221202322c70f0901190e38684808c7f1c2c24042c38d8e0b0a31ec6c50585003632b800c80ab038c02a40c781ba031a170c4dd05c118c631e89368c5f18fc53a42f381c60bca316c63b1c150dc61f4837083af088c0eb405d81d6017205bc0e7016d036607280d881ab039406a45558c8615522a9c6430aa5154632185508c57139c18246158c76361a046c0e90119022e074808a8c1f18fc30745c18c821702306c63d0c6116fe32085be8b7b19042de45bb8c8216ea06bc0e501ad182e31e862e8c1318f431644b78c7a18aa1a8c63f0c190cf631f860a846718fc304422f8eba1a620e0c1b5074604ba0afc5ef0bd503f62508dbb0e3e08bc119823b0e6a1acc0d881c1038e0714250871d0ea61cb439087090dea1b8438d87670ea208b40a1831d077203f419e83f307ea17b4308858716be057c1a843d38586120471286c886a318e41f98a7d058617ac36485ef0d9613fc38b831707a50cf625087210e121bd4370830700760cf207ec02d067a0fcc5ef872b182503b607e80ed19de315c2488cf081db079c1a880ed18bd0d4662f84b706a2358218ec58b070218441f985ec81fb03f4672831d19f23164248c4a10e321d943438308863b185418e81431b290c7662d84a10e3a1d4c34f8131045a04b4004800500160c741fd84908c2b31541a8c4a10e321d9434383508ba303ec079435182860d42122c2c3048a1aec35f45c58d7e0b0a07ec0fd18ca079c2e280ed89421c6c38e871f0ece1d4c39a86950d3e1acc081812d01da06c22e2c4b71a7513c616186cb0d9112de08984a11bb21c640938644891306d409883a38d421aca07ec3a3091203f4630449b8192011207ec3a31bb208b411d80fd0012001400584910639125e2c586110bd90c7625087210e121bd4370871b0ece1c9c1c0837f060a0c1c1db83b5062e0c7418d84f5067e1bb437587430f021c4436b82ef097629b450b40fd9bb208ec11681e70746128438e87530d3e04b40b2871b0ece1d4407e83f30bda18442c583b909230fcc1accb5d17ba1cac60640fd82ca128439087090dea1b8438d87670e4e0e041bf8305060e0edc1da8359063a0c6c19f86ed0dd61d0c3c087110dae001407e82ef098229bc50b448998c60e8e0a184a10e3a1c643a987650d3e1a1c1abc12d06a303f4079433d860a0e04183833d06b20edc19f85d70df10cf6182838106fe0c7418d83b507450c26089814301e50bde2508dbb0e421c7438487530dea1da436f838085c3138426a8cca85bf12846c9873085b70d5c243835085ab0c6c6e142cd89ba261a102c5df0eda1b82099c153027503be0ba8a58805300a416f82db0eb500a64a384a71586251c2568ad1128e122424d8029005a12ac1aa88ab09e204cc18480ef121a2b220bfc6ed0e861c0a099c64311ba04cc25c84b5138504ce321864113ee12dc4e240ef81de18fc31e84190bc9047639a875481e31cd43b540ef805200b424b848905be0b344a384a7095612b41e280ef03062b0c54a8ac902d22b4417b81091b0a1712077c4970912251c25683c5005200b425584a70c8618fc31e82e10922047407785e70bca098c11684231c6203c45618ac902fe04cc2858ac70a7e13543da8ad11542160c6dd417f928e12ac244863d0c7e03bc2f382630922179421182e1005200b47188ac909360d541868643027200840bf883f0f5e1ec4019889882ff1224014802d128e12ac31e863f01de179c13184910bca108c2568497078a0b8471880f102fe2b242538ac3040a042404042058912126c014802d09560d5425386430c8236143dd40f18912126c014802d09560d5418684a7040a041c5618d8501e1081601481390f5a008410288c700621efa077c489093600a4016894709560d5425380ef027a041c5618ad5159236142e884f10a2a224a077c4970912251c25683c5093600a401684ab06aa129c0778ac302fe361456482d50216393c03e42d5894e190c3208929021213c42e2883f0a2e239c41d88dc81df047416a82cd04d2125c2448947095a0f1424d8029005a12ac1aa84a70c8618fc077810b020e04cc285861506120c4404f80811b0a2b54078833c8c2b190431e89ed13d22624426857f15d903be08e82d5059a09a411684970912251c25683c5093600a401684ab06aa04e40778309061a0c44010809f0f5a081601a803d0f4d) (q (ReplayFast.packedGroup 6 0x25ae22e82a107a525a62e686990b4d259640b806d0f911f16405806f0f89223643388c301222672445c41d014503b626c80ec900b201444680951115258e131813a92c30ee4388495f848204c24adc14301e6372c26d867892b326d4048887c92af07ec03c49559b9603d24a9c3fb06fd25466dc81b0929b0c6c172897109b21282383c13f0e0d252e1dc8934929305a46d0494788360c3a4a0c5c7117d1c7e0f4871e927f192c098493b8af6186a49cc6950cf124de0e680f4828b139c0a2493184c604ca0a2c14506050b7e16f82cc91ef23dc2a0492989ba1282493c13f01e5150e2a18130924b0e54388491982a604e2323c647025d245e3b98642921b1b341734907920e162a485c23d1b75241e08e8dd2920b371c0d8490384c604f2480c25d027923fe11e84e51bb123ee0b38d9491ef0d943c348f386560c32477c2210b7d23ae21e842689fb0ac406b40fd8a7e03f427e4519867205a428c48e7883a0e1a28ccd991b3e380c470851891cb00140058b0c891308ec24448e39496292417148dd80f20f9c04648c78ee61b0228cc5190259103e18d840e91570e2c1f98386912700145a0484d883a0e2241fc00516850666144819905c5158e2f78562907712ac64148218ade17aa3f2c005164d1efe0f381028f770e542b345638b4a158a3dac395173d1ec60d285528ebb001459d470580f20f9c1e244018e0a10023adc00516551ce62fa842d07a51c36710861c8d3f0bb438644bd80022c5a0f1c00317bd051625e86e281db12844b88d991c0603b40a281e30c560fcc62e871707160e1a0f1c14503c5146618184f50a4503b60a280ec8613192c39c4145828a366470181430d3e367c0968519063619e46e58309094e2cb43b38d028613366470181430d3e367c09685190636059c63a414586120514633474b87e60e22184c1450286170c1848d068e6317ac2f382af0c611c660f487308c2b08842de4145895605122e8c4ab1a6513fe09783a3874606ca0a2c4ff1b32380c0a2831b060a0fde1f984a112e20fda0a2c14518b915861f983130c5513fe0a280ed81da3182207c30507e60fde1c3838b05d10fd60f48dba86b307a46f041458b86050c0a283098636366425086791c061a7c4b88dcb060a13fc27e82e505d203dc079842904f2158430a4145828a128c683414598ea19e46e5814307ee0c245974119880e103c24f40fd8ba619e2076c71901fa12846f383590ba23664701830506fa0e541c683f5023203b42538d990d3e1c2c19983350b8629bc5398c630c8614fc3b981448e33046462e435982320ee42e880fd18ba1d6c38583591b320cc419c815b1c062d741828a5907f63032322c00116b9174608c81e2876b0dcc2a9431d86da154a177ce1306fd046607680fd094e050c2508daf1b321a7c6cf86791b96173434c811901e6043c18e4119828604b428c831b11f60bbc1da8aab0232340a18ec4a11bce050c6cc8d9f025a04bc116815b0b9a247418e45a78a7e12fa2c2c0a301ce02d424f44fb87320df20c8c1e906f103f607684a70eb903b62c280fd032203b427d8c668b0b06440f1c31b18b9064607e81430b9a12846cc8679123a36bc6cf869f1b9604b4097822d03220c1427f83f30bde17a430885d101fa12846d78d990286367c096816712e203b43a54191828603f46cc8d9f025a059c33c8dcb07ee03b418d8b3281fb03b42e180fd18a229a45358c4b06361c2c2e684a11b320cd4199891d1b5e379c6cf869f03220c145ed83f507720df41c683950c8a1c4c711877b028a14fc28a858b0b0a078c2d6414589fa13e40a285fa81fb050c07e84a11b3236bc6cf869f025a146418d8c7481fb13a407e44fb82ce002c1acc4a11b3236bc6cf8303060a04c419c83f307f608b41ac44bd8c9604b21fbc11101e50c5e0b4812c85df0fdc19a830683230c0c182833106720fcc1fd8b5b0e32302a08cc53f025e04b427d84fd0526058421b8273062e0f4c32b85a7032212ec25e811905dd1466181851909f912260f384888f5f1a0c16147ad80122d723aac005162517462e8858a8e170c6c32746158c2a17ec3b9873c81db128c0764379838e06c2076c51309d203f428984e905fa0ddc07683790b9a128433c891d12e236bc6f38dcb06121d5437e870b061230321bcc51309d20bf41bb80ed06f21734250891d1bce1bf43858c348f4f050c07b45898b12161431a829b0e3618723a5c74b1a0d1e062d285648e231c442504775849606ea3b5c31b07f636b212dc24f04b50de6681876b094225c46d783788edb07240d8425b84b60b8a3b5c31b1a051da6116812e8ebb12ac3ae476782861d423aecd3d0eba319a3b2c1bf0ae91d7633c8dcb02861d445a0431d863a04323adc3b917b91d563a58c5c8ea70c6c1cb82e88ea3045c079474b86360de6174837906091d26097874381ee1c0e11687028e6b379c347428d851a183a398c1c50e5b373c0d84727845a1c960fd81bc8e4307ec72241c18476070238fc5cd123a162238ec29d12491c6e38987888e332964395815b045a04c238bc31b05d103f607e8c4c8e2b09840dd47119bce0df2387ce1306091c3618d82e481fb03f4643470b84c2391418ec1df063903f607e81431b32367c097822d18e606ec0df86d28e130fec1834707837e03da381c1bf03751bf61fd838081fb) (ReplayFast.packedGroup 6 0xea42ab8879032e0da42d5826f105e041c4148013096a16b43af865100ad041e16c82d305ba056408f8107027916ae07380eb0f3e065c1ef82190c72156406d84f10ec616b425988650932127417c43d78bda0d421d4c49305a60d442f6821389160b2c2528a8482bf03940738819052a1f641398a9b10f608641ef815f0c6e039c075879f01ca2064028848b01b6127416e82cb15de084c304868508ba0ea4258855710f2065c29f870c87530394073881908ba18dc075879f01b60ea443c819706d213c41e987630be616b21d4c0e501ce206422e863701d61e7c06d849d05ba154c289861d0f0a1e243c58e2309e216b40c685f310721c4c298835f10d5084e31b80e701d61e7c02880e501b612742bd8213096216ac3ab87630efe13c40c7818d032e20bc41c88790f6214bc28986190d09084e2bd805115de18dc07380eb0f3e126407280db093a124c16e855715d221e429f8197096a13cc2788829105e1e2c3b186190b520f5c10986850ab221c442181d7075206f42ce8388953709cc31b85ef01ca039c40c829501d61e7c3ec805109320b6406d849d05ba2a6c2f4868515de2a742ab85bf0b822ba443c857b0ab214fc0cb86190f061e2c3b984f10bf608442198843154315b44384a9d80a2039c075879f14420054009886509a220a254dc5ef09160b2c54d85eb0c112a6e2f780e501ce20643ec805101d216442c7884900fe01b42f58a5480a3122c16585c300a22a6630484a90c152a3607580e50f46065c45c485d81ca039c45d809310b9122607280e7091126be07580e50f460da41af88b90a5a22c23e3c0e501ce03a43e380930fa1250e43d809111a924be048843b11ad1f6607280e701d21f6404887ca80a3124c16985c306a203ac07280db01ce127416e80e90d0a18d45458945116e1edc4da88590fea117421d8a8d135e063c0cb8193031a24bc4d888f912861ec42ab84cd099e14c44d9899713460f7c00a83670066195c3288050935f039c42c849305a6170c1a889b5087609fc07288b708ba0a8407487f501d61edc31a80db093a0b744d784f10f161d8c30f857b153226c42ab84b1153626cc265899706ce0f741e94a9b89260b4c2e18351136a03a43fa83df0b5a17c45624a9981b613c43a380e90fea03ac3db849905b20da451283d309620f7c2df89b2935f039445b845d054203a43fa80eb0f6e18d424c82d901b608541068219042223e44be89b312e62a5c4d88369153216fc541857b0b2e26b430f89af079e1c6a54cc4b109a22a1c4cb874507ba1c4a54bc49d05ba13342ab4a8d81ca039c5468684952b0154328863c951b124c16985c306a22a2c4a286130a26127416e855313622b1429f8ac1094a2b3a3d7c06d041a1ebc0634a8b81ca039c2ea85c91349251607280e70b8e12264a288bc8567059c2444185856614d40c284ad0c192a2612481ba8ab705a4270852287af0f5c2ad85a8950b128c3064a83844e15b42e0435d89b60d7253dc179027929e671e81cd094213b6276856694ef0c3c1b5831094eb18042f54a7385da045c3a884bf14df1a6434445298a520db42aa4a6d84ba04ea535c3950f0129a627084a094cb05dc0b681da94c706ec10d81bc94c3071452fc0f7036604fc116813a93930dac0cc838913920e1a52ec39706fd295e26a867883f309540fc81bc8ccf199c3464a4f89c60fe447ac37f11ea1772525cc8709aa3222523c1c5072e3772521c22d036503f626a80fc947b373c0d94a3b838a36f251cc1c5036528de2d78572946b19bc4c94a3384fe17ea4c2c49909162612517c13f01ed289e030805f0e7d0046334897100ca0044173472985da16941738729098128960cb8369150d1bfe10c83df010e1bfc02a44bd80620a74063419b843a066c082812081af08642d440d3801212f203bc077037a034c15380d70782289203bc2ad00ee035c512c4650711288e1fe837e942f0a2c317472992e21ca2502c3490619280e15a847101ad27fe220835093f30d442bb49f788c6178c30449db8556276a27ec46b09f927d648b85fa93e704ec09c82a50336076a4cdc99b0f0127c617682e493df0f841e549ed89a2048a4f5c41907110a0e09e828302711cce19c8306823b0474399415182a20936126813a93d3054c099802b013b0a1404e80b693cf04f44f2813880ef0ab403b846b01b127960d0828303b5278608689db854604f24abc0e501d2255a4ecc1750085275e13380a093ab274c1b68555069a0b6c0d4846f0085274e1b68531033e15524e7c50f0a1627361b9855493930f8423382e29217139448549c786360c0a4e2c2a708ca027c06a49c38b2a18524dec3e50b7d26ee1e183848d7b08a435e40b188761dcc4df86a70bfa02c412081468427084c2ae85a89373136c09649b787e208ac04649ab87e2022a262c4c50aad1b2620c830e833310fc2218386805300a40cc45858052161208cc0290231096e014825a893f00a436442e38052127a0edc02905c507660ed82cf03b115462aa8551033e26a60a68138934f0e2c6f249a592b2235a4a2c09310bd23c611e88f09287250c4a285c7127926864b8874c933f159c1bf899b9bce1d324ccc73506fd263e3b785dc931b08f46de49898d6e06ca39fc73f05cd260e09f8138930324443a8497f873237924bdc45d054238ba4b6c2a10c39)))) (q (q (ReplayFast.packedGroup 6 0x224049879b023e216c1b4819701ca035c3428635020e11443e3805109320b6406d82d30926144c30e87870f120d9454384b10bda0d44244842d0e260f7c42e85c10ab21e0c3b9878901b6039c21685fb0e2609e41ec88410ada215208fc49d05ba1e1206bc0e70112024c24e82dd01ae1b7c42d40d781ce022404987c700a2126424582d901ca0b2c074818501ae047c42e85910b1e211403f806d14aa188430c411f81d6039c049879b106a00c4073849901d6039424e84a30a66012451884b305e2213a06bc0890126039c0c28835020e03ac3cd84510f8e122c169849305961834305811f0af621741ef85a9085a217c307855901ae16642cd875710ae2114340807509790616083808908a2024c3e3848b01ce0b4c24982dd059614d4306860b0af6047c42e83df0b5210b442f860f0ab2035c2cc81850b361d5c42b802d108a1a0403a80c68b5302243e383df043203ac07380930f360da431d845101b60b4c24987130ec216a42ac860f0bd5047e24582cb0c1a03ac07380930f360da40cb863b08a21f1c16c80e501b60b4c24982dd01d216442c7884500fe215c036820d149a0f54528853f11c616bc3078a530e721222083c0eb01ce0224049879b0f8e039415c82a1018202f414e82990d0a20d4422811f0b22216c42e8369001e1bfa044c089093a0b7408389b10f0b154c38dc4a30aad19c622e896c820f03a404487f5020e26cc1ef82190e36039c42c80eb0f6e039445b82d901b60b740cb83690ce2031405689910026389c47c467181d21fd407587b701ca22dc07382a1018202f414e82990d0a1bfc49e897d0426004c0cd88f8818b03141b4819707a60b0c05786610ce20bcc05d8084818b065c0624617832e086413f8617018b031406182c30cc20bca30bc27f08760da40cb83df04320f4c24080c10cc60bca083c71b011203a43fa80e710b203ac3db80e5116e014424c82d901b60b4c2498617020e0854106821111f225f44b98a970b2226c4342836908ba1e1430785bd0d7a25642bd899708760f744bd478581d21fd4073885901ca22dc06d85590ada15ac4d68959086a0f644fa471b81120394073849d05ba18ec31a89b10d0a1b7e2938552820f02243d88617020e03a43fa80e710b203ac3db80e5116e014424c82d901b60b0c36086610ce21d7c3b989970f0a23e400986df135a1c6c2e084cb1c9626c23c2c0890f62185c08380eb0f6e014454b878506d226c23d8c0e5116e039c15082990d0a16444be461781ce022442c80e5116e0b4c249827704fe25cc30b89588f0b03a43fa80e710b203ac3db80e5116e126406d82c30d8219c43b9875f132e1af438d89ad086a0f6403083d3017e02123afc66107511c6e2ac856912b210ec2fd410781d61edc0c9819711f22a5c4d8408980a203ac07280db01ce1f64083809104e21ea4044847508fa11e41ec83d507ba0f7c46688cf118223540af858f0d0a056435d84f10326065c44485ab11a51aee24c80e5042a0844444889d0ada1af20acc49905b203943c5877d0c3615ec2de85590ad205622c7c49909160b64165858f0c31057e07280e705220a5c45385910d0902260728107012203ac3d482710fb2014416c80db01ce0b4c04488890026064c10a815f0d0a1aec469863b06d21c3414888a70b22235425a899100ae017c32e889d1c4616b42ac81dc8e1b08540c980130586198402b46bb81d603943d480db093a0b742a9852d023e2324024889506be0d3c1498a0b1529057e3ec821501d6039404887a90326004c13880db093a0b7431a829709e20b0c3c5866100ae11dc1b4861d11a6144c2a9408981ca041c04880eb0f521f6402880db01ce0b4c249815f01120adc10682190422229c46a889d152e234c1b485910d0a18542bd8597119e115430d87890e2624bc30bc56b0c1d185607280e70122164434280eb0f520da4138849905b2036c53385bf0c2a24bc46b85e90962156457c85fb0ef21dec1b287130c2e28922c8c49909160b6416585910c332a142df4089820e024407280e701120a4c1488297112a229c2f986848487122c16582428be7122c165853509e7166c30642438bd6182a08fc49d05ba14bc2a94089820e02440af80eb01ca1ea402880db01ce0b4c24e849305ba02240c68197112a234c2a985ab0a2614c429788c111921a142f6836708b20d4430e892f0e350226083809102be03ac07287a904e21f64028849901b613c4161877d0cc20ea44608089113a047c46a86bd0ab215ac49781598bf6235a08fc10701220394044889d0fb203ac3d480db02be09c44c9866f058619841d488c10b56234c2e286bb09e21df4169849302b2183c2b781d71199022606d81070122057c13889930cde1f6402f811f0111075e030800f0111056608382710122014407280e705a60b7449788d70dae17ec2ae84f30ab2227440281d70356056409282428b57127416e84cf0aad0ea600a836700ad057e072863b0c72234c54b88d4823f041c07280910fb203ac00787a8820f1f6416c80eb01ca036c07382d309260b7440c879f052a057c43e860f020e15ac2b4884310e209b4108806307b2283408f8829152e21e40cb89930cde022400a89ed10c9047e0098193146a0222083c49305a6039c0af887d0c1e15640728819052a03ac3cf87d9093a0b7443d821907be) (q (ReplayFast.packedGroup 6 0x3a43fa82f312421bd44cb818f0ab202b407288b7014a126406d8a0907b619ec33f80130cde23e404286bd017a17d431c82c285e7156407587b709320b6416980b30bf609dc0c9819711f226c432085f50aba0bca13bc0b30bf610ec07587b701ca22dc02884e90916127413b89b10a0a26741b186170ca21b1c029831f005a00c401982fd127a268c29883528c2f02cc2fd80e90fea0b64169867d132a0bce0ee897284ef10ec31b80ad01d61edc07487f501ca22dc052805109d2126416c80db01ce185c1b485f50b821ec4258862d0e8a1d1c1b2866109e21c6c10688f90b9e1af42c889970d0a0f7422e8656816702b407487f500a2140c28389b1133a10e413b867d016601844d682bb892612641d8427781d61edc1b4819700a213a4245849d0ca21b1c1b282f3063e1504016833905fa144c1a989a2815b029402882bb057a09ec13b80ad04fe24844b989b50a0626c43ab80eb0f6e0da407487f500a213a424c8057132219841ec83df0e8a26b42fa854509622a0a3abc0eb0f6e03a400787f48e7317fc1b189168dbf065c1b488fc8d73039c075879f10b20294028818f032e20bc28186088d6714044a241ad86d206b4316465d86c6190c359831e8c330394052805114ea197403180930f8e15a445980610dbd018e052865d0f8e014453a855909d2039407386190d0a1ae42b4856b10aa210403186df94820ffc25e8a3e8d730394073880d05421144075879b0f8e126416c8489128a10b42fb87710ef21dfc1b2861b0c3a15ec28985bf096218b442d84cd0dbe208a32ec05114ea156405284e909320b6407580e501ce03a404a80970f321f0c30c86850baa113c14b865d103e09cc2fc87710ef21dfc1b2861b0c3a15ec28985bf096218b440d84cd0dbe200a32ec0e501d2039c3e185690ad6205440480631481073e07280e7014a014453a86190d0a206414a87d90ab2036c1188a8b047e15a42b588711086084403186c10d72073a304c0e501ce21e404888d28a8f039407380a509160b2c304868509320b642df87d900a203ac2a384cd09961ce432e801300321ee239cc0e501ce20a404888888dcf16bc373471b8026015a373c49905b216fc07587b701d21fd40288547099a23e436fc0130cbb288450f8613143516be24e82dd0b5e18be25485548c33122c165858d0c1117d605285f5136517ee05280e501ce26922fac0e501ce250a2e7c0a501ca039c4be889f012621122d5c6790d2a159a2d4c4ad09561832121c5390485154e27088fa8a6b056c16fc4dd05bd14ae1a483108303127416e82cb0a56155425381808a2f065c2a04217832e0da410b4515837a0e240fd8984898b184c2c544bd86560c3a1ebc1bb0c5e0e1a052c0e501ce029452d422f86260c3a0a2c48b05962a6208fc1bf0aed046e397852081af0fe46d6405181ca039c052805114b5022619c81690289017e02f85cf0b92236202fc941116d014624c82d901d6039406d80e705a6124c07480510112017c04b80950f861e6408f881b0c76065c1b480d70236144c11786850bda0a5c1a8861d103e1e0c3c3877f085a09cc3b983650c7e17ec54383df0ab212c42e0881c845f046c044805f012e025407380eb01ca1e6429a8533100e012440980351455046e07280e70112017c04b8095023e206c07487c309160b2c08d860d0b3212942cd807f102e202c0388a51149a14fc524411b80a217b456940d78112017c04b80e701ca025424582cb0896113c40b868503ae039c044805f012a025c072844d1026113c299868480bf03ac072849d05ba035c3d1805f06d20d9c45c84c51159017e04487c700be21741ef811b01ca039c06b880d085e03ac3d1805101b6127416e822f0d0a113c38984810f12198c1eb85530a26187415c83a904f222b400985ab11090f5e04487c700be21741ef80db01ca039c06b880d085e046c1178685089e12f2117c0890f8e017c42e83df0236039407380d7101a10bc07587a301b6127416e822f090214542a983d68a2b127416e871b01ca035c08d80890f8e017c42e83df01ce203421780db045e12f624080eb0f460f5e546800f04f3198c02b422f8112039406b844b089a22d445882138a66122c16581d78b321832083c4a50c19017e08d80e501ae022407383d700be041c225844f116a163c342411b81ca035c073849d05ba18ec31a88b90d0a084c2ab405f81ca035c073880d01121f1c24c82d907b20f541ee88b3116a22b42c7868503ae2a3408d85bf0b822a0c2cb85691136227c244827900be084414d86e68237075c54680e511720f5c07587a30916127416e82cb096213444428013042a015c32e8661045e1d1408d8a8701f2144c28b8515111e22c40c0834d122604ea0ebc49d05ba075a1ebc0e501d61e8c24e82dd06d20d9c45c88ad03af132c2ab41078112039407380d7101a10bc06d871309021dec339808901ca039c06b880d085e1f1c028849905b2041c2ac81858b8212942de410781ca03ac3d180e7101a0b4c2498a33117a183c2b4856b1166226c10881d681af0b4c24980d707ae061407580e70112024c3cd811f10b60da40cb80e501ae1a1431a810708a21f1c02880db091217a42168aef15ea14fc57484bd10ba08641ef83d30e2617d43b085ac897b03ac073879b14420054009884f09a2208a0c2c0eb01ce) (ReplayFast.packedGroup 6 0x1a12059c0e901ce013c3e5820d0422212442185910161021602f80e7009e216405280e510320a54075879f010a11cc04880b30d0a03040a380550cb203143bf893a828f03a407387cb01d6003c3cf40c58122039c02788590bf609cc31b80e510320a5407487cb00a213a424c82d901b6196c3308773058617e410c85590b7a17d2060c0e501ce013c40c80eb0f3e122c24e802d006621ac1aa804f01ce039440c80eb0f3e00cc43580311072029405986850122017c42c805109d2144c298867111ee1822059c0e701ca013c40c80eb0f3e030443580b30062090c41c40b3809e039c2fd8085086621c407280a5086e2234239885904e618dc02f8819052a03a43e580eb0f3e036c05940c181ce013c2fd8085086621c407280a5086e2234239885904e618dc02f8819052a03a43e580eb0f3e036c01980b38f5e21242c885f5043218f43288055002a0dc443240858bf60214048c5c309160b2c07280e7014a17ec02788590b922a64342408581ce013c42c82730c6e017c0728819052a03a43e580a500a213a424c82d901b617f43b8877b0efa1dfc278820d0432084442485f510861644342845d0c361c4c2bd83d9154216f202fc0e7009e21640728819052a03a43e580eb0f3e029402884e901b60b7423f847b06c60da41af888d0c1221ac28285010bf620c402f85fd0efa13c410a8219105217d4266852880bf029424580e501ce0b2c2e185c900a71a14296860a809f029402884e901d6039404287d901221ea405980c100be0adc11c815f0bea0f7c02985fb125e1b5c3bb87790cde19440628087000e013a062c0a5010a024407280eb0f521f6405980c100be0144274823900a624bc2fd86d70ef61d7c460877906ca0a4c44a8291114e004c444819b0962133c316860880a7029404287d9012202cc060805f02be17d41ef80e501ce0a5c3428293112a0a44453823501d61ea4138805109d2122c06d849d018a18241b48147100a141c461843902921d1433086e90e26014c18f8337005a0bf4464853906a5052607580e50f520da424582cb0a2e144c279414786d2051c35586a70cc21cf402b8545002612c40cd8888818b122c24e82dd059609da060c0eb01ca0294042809100a2039c31d86370c12235c2808503005502ce07580e5014a021404887a9032e1824028818d112a04cc0c0405f81ca0294042809104e21f6406d80e705a6124c02f847508f20f541ec83df07ba233c46685f51182163c35d868509e205642e18a8b0ad20cf202fc0e5014a021404887d900a213a4073805f041a086410888a70bea22742c88685016217ec49785e915161b5c3bd87710efe02cc22a88cf0b2e151c30a8608816703ac07280a5010a02443d480db0e260da430d86090af6151a058c2d3092615ac056c5ed0679017e07580e5014a021404887a904e21f6402884e90932036c073849d0c7a13c436082c30d521b1c1b2877d137e1d7c46080ad0e1a02c402f83d3125e10e444685010c120bec25886de80bf0294042809101ca222446080eb0f5209c402884e9093a0b7423980b30a8218242678555018217ec2fe805f0a5a14bc1a788c8818303940528085012209c43ec805109d2039c2818501100a230c0a48a09144e0c82059c02d01ca0294042809109161274289833b06aa2322058c0db010a09c436080ad01d60394052809101821ea2056c0eb01ca029404280910f5209c402884e901ce0d8c1b4888d0c12140428285fb01622012042c0a500a203ac07280db01ce0b7407488b70fea1edc056808505820bcc2fa863907be02cc53a81450d0a0a8406289b108fa12c414c852913450a6606d80a501ca22dc07587b701d21fd417985f50c720f7c16080ad01ce01440598a75028a1a1415080c51362117404284e906be00cc060818f1242140c2fd843b0e261dec2ff40c18c7a194402940b381d21fd417985f507be18e416080ad01d61edc07288b7014a036c05989b1032e0da406280c1017a0a7414c86ff127a173c009801511f2265c264819a8167039445b80a50916039c24e82dd059602cc150829d0d0a24f413bc52f020e1552059c0e90fea0bcc2fa83df0c720b0404280ad01d61edc02884e901b6039c24e82dd08fa12c42aa80b309e209dc3be802b0a0217ec2aec43b0bfd02ce07487f505e617d41ef8639010a02b407587b701ca22dc052805109d2036c073818f031a248449e80b30a0a14bc2fd899d0d0a10ec2ff836308ba245a23ec63909d21bac2d689b50ec6140c278818f12410bce1608085015a03ac3db80e90fea029402884e909320b6406d87b105e6283c2e084b10dbe26c432088f900262872179c0a50f620b0404280ad01d61edc07487f501ca22dc02884e901b6039c53a81450d0a18d417989b1032e0314278847907b21df44d685ff0ad226d2179c0e501ce02940288a75028a1b9c34242c1810a02b407487f500a213a41608219042217d44b982f30ad615b42fd89ad00c21bb2179c0e90fea08642fa820d0b9e12644e1408581d21fd424c8559010a083410c85cf138617d2042c4930ab203a43fa8499010a01841d889ac810b03ac3db82f31242063c05680e90fea029406d808508fa11e41ef8a090bea19fc3d882c2810b03ac3db82f31242063c07487f50932127437a8997010a11ec4c880131ca223e2042c0eb0f6e))) (q (q (ReplayFast.packedGroup 6 0x1e6c2ac804f0f8e08641ef863909d2036c029805510b6017c15e818f1056141428188510e72122202fc0e701b61f1c075879b01ca2034228805510b60a840618363015a1acc4284055832e0da4061405381ca039c40680a500a2004c53a81450d0a0a8401780eb0f361f1c027863901b610b42158429020a1224428885510b6141c2b781971056210413a806b00bd004e052802f0026018c04980e708520aec42a401381d6039c01780a500c6024c3cd801310b60da40cb8451009e1f1c10c83df0c72036c2408663001e02c402a401381ce00bc05280630126114402787c707be18e402880db020a004c411805309021c4c331877b017a021441540bd820a039c27482d905a6140c24486cb03ba2102042c0eb01ce1e6c24c849d031e015c00a884f099e0bea029c02f014a018c04980e70026208c075879b009e1f1c10c863900a203941b1835f06ce2144429884f0a0a133c4158085031e1a1415080c10159004e02880a5005e024c08280eb01ce1e6c228804f0f8e08641ef86390916039406d82cb018a0d8c1af885110a6140424480130b86171c02940138126039c075879b01b61f1c2288105018a0d8c4288501091214144188013032613a405685fd017a1ddc3378086820b039c216842b0912140442840c58026064c061c0b10902198c02a40ad81d6039c3cd84e901b611ec1b188510a0a1404418848909e21df42fe4063809e029401787c70432014424c80eb01ca039c24987a3101a018c4428013018602b41b18369115e22e4282880504f61b941d888b281870394031888501d61e8c027802f014a014424582cb01860d8c1b489af115e22e430585010bd5030e3e380e501d61e8c009819301ce203421783df0c7213a424580db059609e43a38481089a22c405d88b9010a14b408340bb896a18b2031c0e501d61e8c052805101ce127416e8063151a063c0c68805111e14144578363015a131c297855480c700bc07280e7101a10bc07587a3009e02943e3821907be18e402884e901b6018c342844f017e22b405d80c1015a0d8c1b4835f115e22e445885050a02274c4028489111e09ec2fe829f118d02b6052802f01ca039c34280c1089e2034217804f0f8e0f7c31c805109d2036c16984930e261dec36b80ad0911030616984930b860cf44a240bb81ca03ac3d180db0962133c05d40bf802a0d9c048c2790901018e01780e501ce203421780eb0f46013c05287c707be18e402884e901b6018c04884b1098e02ee0d688b88123039407587a30932036c24e82dd017622e42aa89af0902198c1d48090817713a424582d901b60b7416582170a2602ce30684ad0241018e07280a5005e1f1c02884e909160b2c23b844d089622c445a8063010a22e40eb80e501d61e8c24c849d0a26145c3a2875f01230be44564085893a0b74296855480c7039423b84e90962018c2a284c71171018e07280eb0f461f1c3a2875f099222b2027c02f014a0144274849905b203ac07280e9009e024c04a87a30fa222ec04280630d7a170432088ad096222e4546862d0ebe1d12031c085005e0294027809301ca025445d842f00a213a4073849d05ba156453a81450c321a14244844f128a09fc2ff87710efe018c15c8a8d0c3a1334289855480c7156402780a5005e025404980e511761864244827f085e014427485ff0ef20d943b8877f01ce29d40a28685128a113c04280eb0f46126416c8091056e186c2bd85bf096213340318545117102462ac804f014a00bc04a809301ca22ec30c848904fe10bc02884e90bfe1df43bd80e714ea05143428635010a036c27880910536173a048c0e501d21f4407587a309320b643af88ad09a216542df4085805e0294027809301ca025445d80e90fa203ac3d1805101ce2214009808514ea051430c8685128a2882042c0a5005e013c04a80e5012622ec24c82d90309018e1b483671172132c456404f805e02940428063009e0b6424c84a50b81021607280e710ba025c40e404f805e126416c80630b7900be052849905b203ac073804f10b21e7c0178193032e20a430480850bea190426685af0b7d0216027802f014a039c42c80eb0f3e065c3048085032620a40c68839057e039440c80e90f960b6416583df0122021c034806d00de212443981050b3e082a048c04f005e1ae42fd80e701d61e7c0c7882f00a2029442c81970c1214144338437057a13a43368773012217f2058c0bb0186197c043408581ce03ac3cf8193105203a43e582d905ba005443284cf0245017e1ef82190d8500be07380eb009e1e7c0728819005e021402f80e7009e216405280e510320a5407487cb01d61e7c06d82d3092602c42e18231067a0514342863508ba073c2fa82190b8a18f43408651018e000c02a40b181ce013c07487cb01d61e7c007808500be039c027885901ca206414a80eb0f3e014424c82d901b6015433080b1017e17d42de80b314ce29d44218a1104da0b0a05fc0e701d6013c3cf805f01ca206407487cb0932122c16c82cb0dfe01a4036806f109221cc104820b0a2a0f22058c0e701d6013c3cf805f00aa19643bf866110b2039440c829501d21f2c052857b016217d437f806d00de02fc42488730c36167434240b1810a039c027885901ca206414a80db01660304161826d1086163405840c181ce029407286350b1a) (ReplayFast.packedGroup 6 0x2714025449389b2124a25ac39906fd124e18d849288e711cc39144819b72120215cc4e7057112ce198804a89631354662442f89b610ba249c3fb0e1e12261ca89528903290c53d447f873e09ca23ec46f01a90bce26b876f05e511ee0e381c5174d11e604d86770d6911de0e4829c88eb136c09744739bfe113a22ac39f039a0632228c41f0621113e0e280f48887168c260424d9bfe093221cc4db028608ec6db4437996230bc11d8cdc885f24442164429885232ac2708d18829307140a4442d838a1e9a214c4d509b632b21efc23b025d0f761f98de482df0e540e3816e8327045c0c943d989aa2e6a1ebc00315f90f5611d84e11b910f4e333806487931cd449b43b196720ebe0018bec865f1d4419782e4875b37fc49b43a984be04ea1b8c483091e0d3206ec39f039a03720cec19d03b50da60018b4486cb2ef41b1c8db17810d761a98d4509c232e21a9c4d509b632ea1a7c53f028629ca1a0c395072e2efa158c2b101a90cee1898df0865f13d425f4329865e0b8a190c3130d210c0e1768302863f1b34027418183022e0c2728b648607045c39f40dd8286037217dc3e10761063e0c780f685f309cc33c419587f606520afc10f01e903762f8815e8163037405842f38be217720c7c13f027506160ff8e4482df06140b7818e85e30c4c3a042ef855600a216ec4e10e450b0e24a83ca85830a8c0ed4107864a041a15fc2950b090af62f0828706790aee0f48904857308ec6e442b7822e1ca214cc29916fe13845b2429d847606ca14cc4df09ce2d9a14bc483090a0ec214ac48f092a0ec2148c38505220e2202ec19d00b90a4621e83b084f303d413bc9510d1909d60ab815503b509ce6e58da30d2a03d417384b90ac909c66d1804e84df0fec11d8ddc84db0fec182424d8d6e2982121c4d90d9a1d4a11cc1fb037108d621e8443061d08c62738306845f001457e421986820c941864217877e0e12109c25f0375084620c86c903af272418841cf9b961ab46e241ad89b21daa0cdc25d0375065e1d7848d075906561778304832703d42af84c0831b06140c6818f85d21b543688dff0d4213b407b418d89de13ac0afc0f702be159a0c2cdd30e461a443508dff0ace13dc07b418189c6139c5b4416f89de13ac07b87bb02bf1a84346415987f2138c6d4414f87f2138c6f24149847a050c6fb835c828f08b40ad813c828b0fcc4b88dfb061d04860a7824c820f0ca41714105847e0ff46ee40db80162d52062c33111e5030e186831106260fcc6f840c19bca02fe34880bd87e608ba05dc11316e502ce0a5816f027102c631a896a815b03744bd40a589aa25a204bc4e50a85025626c870a812718e40ca409189b21462042c17313c101ae26c89c680c7139c181405f88761b5a009c2a9002501561f58a8280a708ac4d54051855227da027c2ed05cd00be1238a64802b07fc0dc40138bc6118c305400f81ca039c052800f0d0a00bc0098097012a013c00a844d1026112c1098816809f170c0a24015814a00bc0098095012e03940738015001e1a14148880b052617cc403401581ca039c052804f005e004c04a80e9012e1f0c10c83df01d61e6431c805109d2126406d849d00aa017c402826f00a610b4215881f1022140400a881a80a71df427480e501b6039c24085fd00a6207a02fc0e701d603943cc80db00be12041b183691022141440d405f81ca039c0314055809e02940178013012a039407480e7012e1f0c10c80eb0f3218e402880db00be201402a8063885a10ac40f85071021015605280e701ca00bc009809701b6013c31c809501d61e6407487c30432017c402800f0d0a0f7c02884e909160b6416e82cb00aa207c029865706ca140c40d8217035a02ec28984b10166200a02fc26f031e13c202ac04f014a00bc009809501ca03a407380970f8608641ef80eb0f3218e402884e901b609cc2fe84f10ef6065c0c78713103620141b185051021003e02780a5005e004c04a80e501d2039c04b87c304320f7c07587990c72014427480db0baa113c14b800f103e10b413985fd0ef61df438984f106c60da40c7881110361414402400f80260a5c017804f014a025407280e901ce025c3e1821901d61e6431c805109d2126406d849d001e10ac40885010a0e206c402826f002b1b7c25884b305e2203a007c051014a00bc0098095012e014c14b844f0baa184402780e501d2039c3e1821907be03ac3cc863905b2036c16982cb0c7e12043bf86730c3615ec2bf857d1016205c02a800f010e01a400a405581ca03a407387c301d61e6424c848b079201a4007808680a7039c07580e50f320d8c1b488110a02206a00ac2090bda0f5a009c04f0c7200bc052805109d203ac07280db01ce1f1c1ef80130ab229d40298093085e1e8c0a28685089e015400a8367017e017c38982bd031e1dec2ff88050a06122202ac02f01ca039c0528051002629d40298093028a1a1422780eb0f4610bc02787c707be18e427480db00aa19741ff8ad280ab00bc05280530126039445680e700a2004c53a81450d0a113c2178559009e1f1c10c83df0c7213a424c849d115e015402f85010912394c375405f81ca03ac3d180db11722a341b4809080ab0394075800f0f45014e052802f0f8e03ac073879b001e039407380a500a2004c53a81450d0a00bc406845101d6)) (q (ReplayFast.packedGroup 6 0x16a2147c4dd06721b74183411b8a7e046c2e640b7888e0a3c05b459f87c20f122c5c3f91b6506760048b62822b0454394400f801e067228dc00f0f51075e00781d685df003c17744ed801e1c72160c00f05810ca600783288423003c1084107801e041a13ac00f04e900be007802e8963003c532449f801e279a24ec00f13e5126600789e48053003c0144119801e046212dc00f04b5125e007849e85c7003c17141db801e076a245ce4504c2077c24b447983fe06f216cc53d0c150b4e064815d059701ec10fc21f011909e64b28846840712c4276400f801e28520e0c22d11b506d60e3827882fb097c0de400f8f62003c50a412b89b217d2075cdcb126d003e0078957000a29fa074c11101e9039e0ef822d037903961898da6801f2a7c245806901ca03a416c8079040601ec56781df001e000450a400f876606ac07580e501ce0b4c1658a2b13b22a4424e8a5b04ca08ec00781b507e61abc3588479123a367c0e0858b158a117415080c70d061e24095813f00560cac0be412b84761dac1ef812b0a3619c20e0c1c114e10b6624581ab05b2039416580e9093201ea13bc1c504ed126603c83c3040d122e24c848b01ca03a403c807b0b3e0f123dcc01900c91ede19c816905bd1ed619c8169130d1ec60018a44825b139c096449d81ca039c16982cb1116275a18bc4e1062d05f624580eb01ca1274021804502fa0d32084c10903710ab615382ac8f5f118c1c4460f87120e1c1f08467079508ce119860f080e11141c3429187960a42318c5bf137a0fac1c2460d8c1a18c4234838887cf0f9c1f683848f530f8422282e2867b0a2c19e40d580fa035232ec6bf1862197469046bf8c8634e41ff8c328c870fec1fc8c3e8807190c35f8402833b0aac0ce43a7874e0e1a160c21b05810ea611d83a307bd0bbe10d83a905de38423d1c60114ea179c231843d084517161cc85c48f3f09440b9813c8f3707d408641ef83de06e23c5c3c303fe02023c1c1eb0f0606e236ec6dd059b1cbc16647878f0e31dc63e839917291e1e3c387b517311e1e1cf8397192d1e0e0f6822500f10ab615681bc88fb010c23e80468ee70dd42aa476f83f604323b6c08d00f1075e0eb830e8e3b10f41f0845f05c5145e10d82210ae505960b28169192911be237835488b7116c38e40ad8c6a02b2276c4ed0a2d17a617e85e88ed713944ee45fb89b617ea276c4d909d91d96272895e881f1364207474d8e9a29e23b1c6010bc91d860bc89188ebf001459c43d7800e0f5a3abc003162d1d4626a8d24817b1bdc36a80bc8e8f139409847458662180a39ec001164d1ce630081530a1d1cd62558cba8e5b142429385e48e37139c2708d268e1f1804285470d87e62972385c4a7196d1bfe35a8a608d0b19e46dd8dcb03be1a1407946ed8bde1bb237ac6f70daa0e5405e46ed827e143a375c4e719011ba663384df18bd057e0df815e8dcf136c372c4e11a891b7e0b589a88daf23cc19586d18c02142428781a50a511b2e09f86c78c02143a361c397029d1b066f283f918bd1af60048b7c8d77136c6a546b989561982359cb8709be2e0a355c1530c39047e08f837e8d530ff470046a7895a2fe234ac00b17d1047e1c58db901e2047c0d94685821e043208fc11f0bb91a062518c628cff236c5fa467d80022c0a33dc4e509ae32e2339c00918dd19b63308dd28ccf12946a746638cc634b42738cc08cc713942718cb28cc319846a884e11981198627284dd1975197e5b184e516f919761fe8d2c8cb712ac6934659895630e232bcc8909ba323a32ac6010a11176630985d88bd317a42718c448c83137c5e642ff94ba0bfc174463d88d212da31dc60114ea179c4e782c90c61025e30980968c73378c52e462d89ce137c651461f89c61c8a2d7c6010b5d14be297876c8c3b0cac287461982a604cc25e832b0bc2143a30bc4e10a3111b6300855f08da17922d7c5770ae608d42d7461589ba225a308cdb909c2374a305c13f0a19157e300855f14e9180e1cb830d06220c4c1f986028c1318042bb42b389c20aca28bc5171985180e6f78a5c8bff0fe417b45fd838a163e2c787228bf713942708d808bf3331c26e8cc48beb17d427184df1b0117d66b484dd1ac917ce11f8cca80e706d4039809a8bd3137c26e8c40888706fc22185748b9f14742ef45c9847a28ea2e2c1c9020917062e084e309ba2ffa2e0cc0109be30222d7c3eb075516b630685e48b4f050c1ab43d387a603d22cec39712c1165e26a8d6e8b230e5c05e458f9bfe1adc52f427784ee113a2c2c3fd0aff090446d41c189b6050c0e0457d837e1cb22b6c9050b461d922b5cd9f027e0f7a138c27114ad15a630f80c70caa1e2a12bc5750ae6180c1d5413584ae04d22afc5e50a8f0aa430645458aee15c42a1c2271379047e2f7811e8a8300245a7453980122daa298c1c918d114be35686950f0114b61fd84d91b51146611d8dbb0e46040449f451789c2359228ac4d51c510ca619683288a0f137c391450394de169a258c4d90961140608b844e89ef05a46c544bf89b612fa27ac41f097911e623c81b489e7137c277c3391b6513b626f84e7199113ae26f84a089a3107c18744b189b612c2267c007169d132e0058c12817b0ba405e837e899305a409844c780163132260c23f198102961768117014912fe0a183de8973) (ReplayFast.packedGroup 6 0xa24113803303b6189430486010ae2089c2f38019002d00ce0aa8016806306942aa4019851209d412a81d4802f1804285857109861b1c00c8763087e182430085e7002e142c1b98571044e13a42ac85c300de16fc2ae82e30af618bc26685950b2611242328187033e06a4024809d00a60204058805f16aa00f401880e1071e0e4c03080af0c6e17dc3b887770ef61dfc337871300661e6415087a0806701341af8087042a2092018c06d00662314018894e806700cc01a889080db1ef403687aa807b1b843c9878d007a1e3a02fc05f071e0e4c038806100ea1ffc3fe87f90f2e18d406a40758f3a18d406f8075015a1e441af87ea81bf1e343ed87d501ab0d7c2de407184f21f1403a80710f8502c602484cf1711017e02f87950fae01d43f640af90da220440f883d10960a6c28e406f8c02121436380190ec610fc2f3801706ee01bc130832b084501be30085710032182405885e680331b1c300850b06e615c43048019087e118c17185b30b6218ea00cc6c70c02142c1b9822714ea0a0415481db0a9e152c00c858d0abd00662428622802f180428585710986005c2f585e70b1a18ea00bc609050208b430085710a16130c00b83b30d8e0dcc29e85a3044e13a42e1865307e610fc2f1809d01be0e140db826104be09540ed854b034e067c0d4805301aa01fc07d804901c600645c58c0518062f8c5ea8b5709c213240b4869d0d461a6439786770976156c290809b01320f441ad8583015e02b200cc3b30f5201bc03a80710b7e1f3c256801881c70ecc06a83850c0215c427485c301c61f1403782e308922edc0b2879d0fda1e443f587f10c6a0d7c1e785bc82cb01843ca406f879a0fbc03740fb887e118470f405387e2014c040846505c5038e1c280d5009201fc5ab8b8b180a2f8c0b487e31266018441940df8c1218042b880b18502022e11381d480df01bc03a80710faa1f4c3e1808b0fb501be3e280b108ae01bc3ce87e90fd61fc431a835b0b7902c645188a11152022e229835b0c6e16f200bc6c70c02142c1b985710c12089c2748653087e005c2ae811905c6105c231846508be179c140809d098616fc2bd84ad095218bc2668595030e067c0d482650092170c12f80810116017c5db80b100c221dc41b8869108e205c14f89650a3902c63f387ef0fc2006607d8164802f1b1c300850b06e615c430485b3002e0b4414085550a4e179a00bc6090c0215c428586530c0215c42d883e507de0fc42d983cd0d8e10fc28583730c12089c27485590b8618ec2f3809d002e076c29482c10dba15541538513003227ec4fe892b12ba272c3fd886f13c6262c465827f031210ec05840198866154400c887510ee218c3e4882d106e21a4423881704fa0624058c35b041a02c200cc0df00c21fdc3ff87fd0ff218d42fb84590ef5005e0c381a7033e06a402f8433002e274449687fd122a21d410a801904f601841ed40178c6e17dc3bb87790efa1b1432883a1002e1f244168827106e038413e821509e20a7c43b401780c21fdc3cb87e106ce005a02fc9fb01c627f4495890f12ba1fec437863704fa085414f88c700bd194e113876314ea0aa414081db0a9e152c2c685bf090a157a219c435086621d22a8c3a10df2194c3bf877b0bee23443388a0084cb1554164855104c918ee300850b00a2149c31d45a18dc6192c36d8dcb09b6050c3a4405583fe0f0c0dc8389070a168425280548fbb117c1e5848d084d1f060e881d303b51ece20e88e70e2a098441040d588ca0352166c4dd099205a4166869c8f4b201c37689991c7907be0e881ee8bab09640ed452584ba1f62010c1790272008402345158baa1492158c0450562011a184c169062e0c2428a479d8fe601d43ee479580de01c445240e381c6037c3ce4785849e179a311c6230c4e16fc16b855480db1f043d287950f660a7c036851c8f030fe4400461b8bc227fa150c2a10c350dd61ba81a90f090f1e2438495078d1d3e2348762875b07343c08113075a1d3a405c3eb00aa23bc0dc45a1837a16842548012901324e43c04807873207344cf480586860c322c5c4e30b1500fe1b7803e90070ffc16a473389ca263227fc23d09fd1c0626f873285830a0416043bb8c7e1c041dd455d88c20dac17140c7818e28642ae47f582e204323a6c39906fe1bbc6f38dcb0e991f7e12f87d983761f640de405d8836075a01fc03f00b91f6610d813d0276276c01447d1836e1cc206cc0a301b2029a3e6c41d12c6098c01180a68eb30bb408b87588f9731840e38d348f8f0bb459d4565927215923ddcd2b07862fb23c5cda31b5e103a223c44700ee1e2a177ce4505de066a3c4c28105462702266c1a7099a18ba2b4c35b0f11147622e803d0a3a15a2162c2550bda0abc0de4183858a0b440c147b1800a2d1a265c4cb17a5157613f855c88b311641ad87128b7b037c21d891700bd036615380d884570fc411585bc8f531ea43d887e100ea1f7a3d8c06d00de23b23d4c8870f9a01c4441478988a60cfa38eccb7197214fc65d416596c2059463846dd85020a940ed4503822e140c3b346b1819201e2357cce30d070bb466a4611847608f4624460b975e071c5e740578c2206ca00bc01700ad16a611685ea843f01ec04083ed043d11c6064807a888f1e2c1e18479013e0e22183c46508d60e2215ac471056a))))) (q (q (q (ReplayFast.packedGroup 6 0x71458144cf800a2cb2266c009045d132e108875c899300245b840db8012036a263c4a30981130e2238cbe898300245bb446380162f8222bc179027111362298c3109be144c230839b08ae01d4231857b187e1afc257844d11b613cc5e9822d16b2277c392832688c7118c61e446188c201d425d4499985212ac6084461887e30c46068499184a11846154459838e29aa21fc075097610fc0be825f037606fc60680751862141c6ff8c13021628bc09b443f80ea30c421f84df09ce116221fc075087e12ee32c8c1288b3303c2558c1e887f01d42318c3d18620e6c6068457186a144c2578c1b186603b461b845917a610fc61544598cf2372c11c81bf01c22c3a229cc3307370e6c2568452873730c41cd80750976116461e44bb89c617a42558c1688b312646068459185512d60ad876e88cb056c0afc23902be1dba22cc679161e0bb408b819308b10e6e618839b181a126403a8c2b08ca1f7c6128c3908c3137c230449d81060eea24cc4571869118e2568c12873730c422b8c0d073630ac61a8463183511962558c1288c7139c6128461961e19e46e5816505da045c22cc3eb18750e6e1cd84ad00aa132a1cdcc0d08ae30c46158c351836139c61e839b187619e40c98b0e8737306c273839b186a2c3c30080170716202c4b7830280530a4c01481ba88af129c229c075182503961e484a3094a005c300838b074a0a9c243854d010e14241f980e4889b190c4a5444987322022221c3130e710b9606f822d05c910fe1dc8961124a0e2c00b8c3a88770ce42c5443787f2252a0fec1fd02f910ce27187230c961734397816909ee13cc19c8514879b0e141e083cc840b138c1028230884b1c5c4d08566880324440b243f79bfe141a1cec1c7072a377208fc6f3023d06c60e281b0873730dc1328c1a85cb005c1c58d990d22367c18986cb025d01d60028b0e80d70c6c03a89711b5e1c5c172806b0c560e6c1ce835b089a100211bc1bf146d05061648e268127173448e872f1b1e184c0b385530b0e14846d08103028208dc049430587ee36b2132c1430636168413288ab06090fc626c83f10cf101d626c8074880f295c1f8c78b094107261cc81c90a5d0fbe03c84fd00f909fe70e827e87d71c8c33c890d1bfe1a1c1c5844301e90fa63e081ba805300a409e4293805e094414943e3837e08e21e6c545070e005c1e643db852e23aa1e9c23d0e8d0f3622084268793101c1d34095867202521e3c1691bf90ef63b7815b1bf90eee0e283d282ff0f440bf406f88be01ba1d0c67b19810e3e11e838e82ff114c2b4817f07790e4e61e8d5707fa34da1c7c4e50db10dce1b9838f0be630721c7c23d0476310a1b9cca119fa09046134367872a15921a1c23f036508361a1820c86bf0f04068821e86a30fa41f18384869737fc07042cb859602021a2ccf70be233c2113c3230b7e0b3c11389f8864715d41918570864f0c9c64e84c118350c9e1938309048233b2193cc25047a30fa191c28b06a10c2611f823b198108763ec821d048e094424c849c858b17ac02f85e4836f044c0db42c199ba184c66c42bd877207341cc899b09f508ae0ef822b0b750aa61cf85aa854f0b8c08c83c1071109f6371827c850306f414081b8830f10340c342a3864e0c8c17142a1886e0a84120823d18450a8664d8c18853f2fdc1ca8bee84cb0ba432486cf037e367c3b481ba845708ac1f2807c82ef28142958349087e296402580d1084902be05785f509ae165a0b6c16d0682099469a416d9a022ec4684874d1a0900a60b6817700521b7409d416b82d6091c0ed411b8c26046a14dc39f0759064e3438dcb05da045c0c987288527091c4d481da85130cc40ad8a5884ff1f0410a423384660a2c3ba427d8daa103a13dc1bf0ac61f42028c45307a20eea009c0130952014210ec21d044606e213cc5770a1e0e2c6fd427786562812132c39f176d096e59d800116e1073e0e78164806b00d40dc4245867205a470342158eea06e40f581da841f07b40dc420d868e0b8a103c4c717b9075612082cc839700245c2411b89aa046a0dbc1e704ed06d61fd84f28353000c5f541a5879212d20c5c143061106260f381130369061e20282e282cb071c070412b8ae615dc1f588ee81f704f409084b081c7152428440e1822e03d206fc7a3002d035e27180d681ab1a0c59340b189ba176201ac223006902be17e812a815b0a1c30d409d88820af2045c2dd0c960c5a043c2c50b5901d60a1868f0d4603cc07b812f1372083c0c581c703960a4c1224071878e13b2037c3e505c50066022834b003101b60248ce9140e3152030c1a90ee501360768d30809301240e281c7177d01262988b92806704641c44019868a0b8a00bc6010c12005c1448571044e00cc0d281db003218042f386250c52130c2aa84950b7d00ce3008571006614242d9804d00920ca202fc4690a8d014e3b184690abd013600b86010ae218241138018809317ac23185e6807b1f4439882a3040d00ce019803c806b068409140338c1218042b88227002e00643008509002e18242b880330a86089c01a85bf090a12342f5832b070a108c72282af04e900f63048017051218040458570806b18243008571044e142401985430b7e12342428763006a18042f38609002e15c4113815504b500d61958e2c806718243008571002e) (q (ReplayFast.packedGroup 6 0x98c07287df0a2603e45f08055095d098e11b8113041e137c00a82630eb604c60b3813103be040c34986971b96367c07a87031b19098e00a8ce103ff1f7c65a40e38c02038a07fc01500263482016ce0d0095005607f802d099a07fc00a826302262ec40e2824d089e141c34684811a0d098e07f80e51a0503fe00a81ff005a001407f8b02846f039427840ff872e03fc20989711bce0bfa016c01319fe004c00a802d176a07141cb8303167107fe00a820f03fe044c11b818909ce00142398b00846f07fc089820f002a0624273823712b603fc2508723000a06fc0e38971066604fc5848491160d07fe00a820f01ca098c27380ff000a2c120c2c1c5072e0c0a016c0e50026348a00ac00b002a1f7c3f24015880600b40c28ca719aa004c0728cff09ce13346818beb022611e40ff801505b208b412a897f0262191c6848167027e050c68384cb1a0906160168403030a001459241858026329c67f8005030a2c2c27382ef09990616002838b07322cdc59a80ed002e2cc2016c40306c21f940c4802d02ff0014586402d841e139c2bd839701ca13340168013030a07fc00a82d908c206fc0028b3d0226376c098873f0d1e059c6d78de70e1205fc1bd43618806004c1b08c9d19be139c1cb80e519c6150c67583ad0d221c8c67483130d960cca1b0c189099a083c2738005161a0e5c177c0131bca0b661f983fb08c209843954263800a2c7a074c52306260b62072c0e5099a03a41318a7b05de004c3af8931066a17f420142ef81ca03a417787e481d303a40c480130ebe139c1b040e981d2039411987e482af0c4c03140e98eba133c074818909ce055c1b0c0ff0805055e07284cd08061f941cb84e704c200140058157161903a6072808f0026170c0748b39176a2adc55a8111072e0d8422740e981ca004c2158715037e023c2e18b39176a2adc55a80e9072e0d82159c1c5046f139c1be415787ba1caa072c01308c2083c0ab80e509461f7c2528005164e2d045a284df1bb208b409984e881cb133c25180e50fca224c00284a505650396072889309be06241328005167e2d0c11b8b0281cb224c26f80e50312099427e40e589be0394472415782ae1d721abc13f1ba10cd626f84d91a890cce6ff864b06ad08de1cf81cd0d22154c154818f86261bb20abc20f02ae004c230818f094608ec1fd8237066636246834333873a36246a6423789ce10e411d8d891bb235146a7837d0c0208da0c7c20f02ae004c23084cd09460ccc19a84cf107e0fec0e38489073a1bbc1168dcb031d0cd665383fb066a137c700800516450cd60028b2086670fec2ac852f0a5a152c5558aad1a0e341426f89091b6637946d680ff0de60cd419984310df60f3c37e454b835a351426f80ff177514b61bb801701be14b41c5822d1bd514be2ac8ca707f632ec26f81ad1bca0e2c2a5452d8c02037c2b982590b6a0542225cdd11a51055e0ab84ce87a3004c2974157802611840ab83d1041d100e0028b0287a30fec273863907f60f445dd80ed094a2f021e8c4e706ee38041728bbe841f00140098b3882af055c0ce869482af004c23083d10806055c66a83fb072e14b464e83971be20c4c67287390f4a33a20abc01308c2055c3ef8ca682af1f7c1fd83970a5a37c4189837719721e9465e86c701be055c0aa82550f82083c0ed44038026100c66f442b800a2ca2090c1210baa03ea201c0130fbe32ca1e8cbab0fbe2e8a1bec72306fa241207fc1c508e603fc482437d9bfe03fc07a43618d1e0b9e4b88de705d20b9c1be837f089610ac1e883610805153e5f583c31a15152e65e801719711526363870f062614f439b454794ea1584363454399ca32740768cea80c7369403145398a7a156a119c41d0f661c5472282610bd6086c0ee8607046504c60dc81bd037e08b407a8df5026114c610f83848a5f002c5f64529934e005a290c4870061147600b8d288027004c26684d1083e239428ac0251c81004e00980748a17000458e44b196d60bbc5b1402186920084502401380261d520a8c15103b612c44d444ed872a2022265c7c10a961c3a263c255037913061cb824d01791246300827888271a3c37f43d59bfe02f21b6c60103b9004e26580130fbe0f54266836d194e341c25182771a061244682436d86da104c26084a91125130607c84af04ee001459f8b3d0923136c24843d58996133c009819d09c20d5425e832b07e638042a98005027e1b1c5a143558aa600140a18b3e833b1f7c0c4c0051639004e0098189033a0db41ea8355097a0cac47986d104ee0fcc6a68d07197608ec1ce441399760d243018ba287ab338c6738c9d19aa044c13b8a0519ca0c4c0a180d50c990db62518892833b004c0ce87e506aa0cac47986d106da329c1ea8d0886db185c65b8b1d197a071c1ca830286ab001459f84391639067600984a50a2a1f920c4c013033a131c29c84c1095213b436b800916e62dec0c48b78833b004c289850b097a0cac479841306aa0db4286813f0aa6067228ac0050565142e29c84ed89da13ee0048b7489db10e40ce42b3963a0acc5a240138c3213b426684fb1126086405983490a5629ec0bc8557002614ea27dc61909da13c43f284fb09fb001459f44fb822613540028473160513c60028b3c89db128c44984a50c321f9400284e9968a2cfc0f384d5120a) (ReplayFast.packedGroup 6 0x31741ac8c65077a048e1118123092e07740d3870e86b31a7c18d86cf1c0618aa166c1bf070e17941c5856f101231a2152c16116260b342898b13054a025c2968288854b154c289809716260a9414442718e8a0b7a0f2cc6b01da31920f0c28b06d9070e1168614817f318463684dd172631741cb86c118da318462e80bf172505863228b12820b137c203400d847613841ac8dd31b7637f46dc81e103ca058400681b30386264a04bcb130c8a081462e8b13012e09c462982cd162605d42538c6305da084462f894d020909c658982cd09c22c4c5c984a718c6084462f848101da0c7c632838b073e005c634423f872e29a40a28de481d305a404880e918c908165898645162608141668c6116262e4c0ba84a718c631741cb82710209081658982cd18a62e4c6308c5d072e1384589831f0ab5041648c8c64812f2c4c1668b130c8a025c0828c6d09ba31540ba8c5d04d2317c1028c0d07fe246416a8c64840b14bc5ee89df045a154204bc10518da31546298097181a12b4635842b07e60ffc0eb8c5e812f31546368b1318a619141028c5f00062f74256828518d60fcc04b420580ba04120acc5cf10fd041662a8b9318da31840ac8c0d162631742e28c6907fa137411f839714ba041447a86f10dde06fc2f7873b1b4618540278c6b146e318a05fc4dd017d05661ee8205172631546368c6116260fe462e839714ba056437886ef0dee319439d8da30d6e013c6318133045a293c30a855703650f7662f8b130c8a2e4c6308c5d072e081463684dd16261574626800b17ba0f7428a830e8abb068414442cd800a313204bc23d012d08161668c5518a6154c58982050513000c5ee420598da08f463083f9048a2d742568c6b012f08141448096859b157462a8c6d18a60b34626455d98be31746308c6d18aa314c11e8b930aba12f41f98a5d0de21cec256861518d5157662e8c6116262e4c1cb8c6504e2156e2538c628aaf31ac0df80490bde28da2a9c755189915461fa8481895a31aa163c2c704b911fe23f81d7081a101423c84810051152e3b7878302d5150e1f981d6864b0c944024535878626ec064821e8a5f032443089d906de006c1a684111c810b26208834c84d3277c0ba828300ba02162538269058e0b24091808489e314d4480425d85ae07b425b41a182ea0a0c09c89df0342276c0f8826903b603240d189d88343129c0ba82830272277c25684f1021a09a40d082c70245008e12e8a6d0192008c050452d8f3e05d40fd81390ede125c0dc411f8b8e047a278c0ef068e12d222fc45f084212341e2437d86c20df210bc3a5042d0a9624881fb0472129c0de828105de074413582c9054a048c3cd405387120e1c02982c5088a0bea274c38713de0e22142c0c90e563904142801b04ce0a94021408d83f6017403b80798c661e0c03c83bf0119131620d84c486af0d5c0eb44c58a2a251a25bc7c1037112d6064870502b912ce1e18388893b12d46d0407180e20f2c23580a2892307ec064815d0f062372102c23d0c260812177c2ef037912061d281d10b6e15d223fc47f026502fe6e986f3072e02fc52e447f865612f40a9809d0a1d11e610682a3061911d60e2844f872e00421fbc3f70a0110c622684ba85ef08f417b442b847a236a074c33909be3664045892311c203a201bc241006e1d92080c8f10202242a212c4e309be35f2204c4df09b235da1edcdd31b6619d401c809a87a320243818dfc879b36846d9815b09650eee6cc87231b3e37fc3a18474855307341544147828e324426e8c92874f31fc26e8c7a873b08f411d8bd88707139c2728cf686fb213420e88e705f6181416240fd863603f2016c15b066200b21bdc3ff11b500de01b809a86c3213420e805285e30bc42fc84e11add0d6e31e87af096d0d5e1f988da85ff137411e894885e313942fc42ef83720a040ee82c704d50b661c483db07090b3611e8d888567069c4e6429d89ce137c2718cd085370bf427186b280d70ae4035428f83d607d40f981db05161f4213dc11705da0faa132c1c71011098e27384e3194908de0f4856d0e3d047608e816907661d2c147405186b6014210ac4db0b4d049e0d58126841f139c1324173839a11fa0b5c17302d507ce70e821480e30e0c03841b787321e9201ec21b007906be1168357027106762f88424828f138c26f8c98823b0ce408e80e7059904c61ff857e823b139c262811d0f69049e0e2860a81b310241d340b5890602d420480d8820706ec13d81bc81ff005462f40e58f5a005607284f1000a005458140fb822637642e687231b1e0ccc09387be802b002c08981310026071422781b70d121a346c78db901f6005407f83d1000a1eec0ce81df163a06bc0a38102833b0e1403e838b093903fe07d80fe802b04c4089844f0d1a36e40db81c5002a004c69087bb109a067207dc131036e002c08984cd0026098c107800501f611843e6884d17c20f0c65f40fb961a2c74227868f0cee2d144dd83c30716087c1c483bb01720fcc041809b00fa08b40f980fa841f0acc098419d853a1182098c00b041e04c413187e502fe133c11b819d09ce08cc00980e504ca0014089805516062d045a28b3f05b20a6c5a142d980aa0f241e686010716202c1d28573054e06fc17880e284c700543ae4131841e137c11b811304c604c43f242638fca))) (q (ReplayFast.packedGroup 6 0x139c00782c1094e139c6e986791b720d0438882cd038e09cc1b383790b023502166cd3f063e2d0a160cd0b1a12071c6e48905045a077c0f48beb046b08d4395400f894e003c127c017071618046f2869107e60c4c2af86c70a421422007c0170716342c4b08de50e222fac1f983b3019211b453a815d0936012c12781f1001d099e6598d2709c22ad455b808f0b8633fc25082e703cb0e2c1ca851c81fb12ac07e416f859a2e8a07ec4ad0252009413382c103ca03f465c8cbd02de329a07ec0250252099c16081e50406129c6e982cf0d4203f40768d3b08b2351a160cc5f1a4a34a40b78cfe84cf04a41018025058207941698cb9094e329c121826685a7009409482c103ca080c25382cf01fa03b469d827b167d03f66a48d4f1a82050c07e42cf9a0a03b468542cd977603b45e041e583ca314a160cc5f057732cc692842f17690a963038784846b105c25a4129825233840948cb5046a009415d84ab1a66318425382a51a5d0aee0df85af0f950a9627087231bfe038459d42358252318465a8d31085e2eda05bc4a71a5d00ae28680b700c200aa094c4ab004a08fc25684a7025232746738cd519c629a42708de70cf208d46728bab0c0629740b9834707e6157c6744235854a2c9a094c4a7095a08fc255802505760b04166823509c204a45de4235846a0d0406042c185820b3665b8ba3030a2c72160c4ab04c6099c21784731a76045c59f42bb994e341c68184e1057634146858bb1046a07142248d08857710bc5d84129838a0e5c15d80bd0252262215dc1c5072e0f5407b4235802e0e2c11a83ab1bca12141f9855e854b338c357850284cf2444165426386a61b9211fc4ab0453025c633422182ea277c09c822d027e1a1210fc4ad1a6d069e11e81a684130b0466d42059962069c68e4201895a34aa0d4c4d50d09069e0a1896683472c744f88cb68343098c1c18c9e81df129c67140bf853a0bc2013c22904420432012c025004e00d60ba85250a5a129c4ef81390506094423e81a303b607ac01a810c804f009404284ab004e34cc0138bb7004a12ac05f80ef004e06a40d084dd02ea04e409f891b19c106862558cfb180e07142568d5f084a33ec15d8d7e804f12ac0d38bbd095a009425580bf01de069c01381a102ea04e409f820109c617f4673420199e635b438c8bfe834f12b401281a7178608041fc89df045a0d8a100c025034e009c5da41a1834e12ac6a840ef804a068407741a7804a0214012820102ea04e409f84ad09be137404b84ab034e009c67b85c10e3235c2100c025040202160ba813d05060212100c4ad040208141fc8025012e277c11685fd11b633aa102c025012e17f46764201804a06a404b85fd19bd03be0ba84ab01de0324021836f069a121423382d283530094013c175027204f400e802713b2027c18741a7804a06846964025895a0092065c1c5047a0e8c1e94025804a03e40658d39196a34dc0d384310cba090446d85d0834f032c5db8c611a7232d40d38ce1092205260a48bee834f071411e81b30d6e0b742e840cb819600946598ba319821b0c65340cb8956009407c81a7019610c432e824106ca09040d482410d86342c46d8d068353349c46d8d2a8197069c06580250cc612440d48bc1176a10dc5c441a98cc606a41fc820112961b0c68542018d862faa0d4cd2b17da25841cb8cfe834f032c01286631a5a355c0d3865d12962fec0fd81bd050208b413580cf0799069e2488bfb00062d1a065c0250cc6032c0d38bbd17822eac5da8613047a1e020d3c0cb004a198c0d385c919be1b0c66a40cb804a198c0d38bc31aae33b40e28723120a1adc0f481b317f6032c19341a7895602fa02bc1c500ad032e0648025034e08141424025895a00942558661017e032c69c8cb5186634dc699861304820b74400864b07e61dac0a184bd1a61032e2558661019635445de8c3907fa37940a2c3971a0d032e25586610196330460d8cbf0c260ff4400894b045a0c9c3928be0819712ac33080cb07262f046f283971a15032e25586610cf2374c6d186f3019616145c885911855032e5e185911a1900962558025095a124433080bf094e032c0a28bbd1a66353c2ce8d06828b05140a4c003167505162558661095a051465f8bc1047e342a0a2c4ab0cc2252c4b0867907e6372c25e82cb072e329c5968d030ece3412065c66117f62fd45c48bef17d62fe44948201072e051205fc0bf18cd029e0a183ba814717ec0518cc8804b12ac01284a718ce34f46738d5119762ef411e81c503661ab46e585011681028e2fd84d719a1009625680970292129c01283f3043e06a2012c311061e009405380a30196010413382d1059e082448f421f843e338469c8cb5085634da10fc5130cc2080465f8ceb1aae2f0411e8a468403374c379894b14ba2e220d4c1a91659052604b851301920a1420a84b503e208042538149065609d4085850d00c2010a0a4c28507e603240d382e1054a05241d98471043e26dc19142cb96062ee45d18767177505260a4816d1bc90a962898661126a05266708d39196a2edc0a48d30851324146dd8127047a11ea102c45f0842121416941a7890612341e282ca812f144c04b82a50fbe154c6298b13051208142898b13054a025c70e84ad0c1a31ac1088c5f09c21c9411c84a7045a092c63182cd07e6) (q (ReplayFast.packedGroup 6 0x13946c140af997a1c8c35b84ab03ae0fcc057823d11b63532057cc470476049c0d940a380ba12ac25381d707e610142068479092a0e941c283b30a8a01bc1df85ef0aea06fc3308d990e4608dc39d86b703660e745f380b117c9021e255800f18aa319c635821118da021c1348c52810f08f41ab40418956028c020808718be02bc6788cf314ae372c0908c9f021e07345d64121824233c2057c0af0e46080c4ef8175035d02be0e3800f0ab237fc35b810f0252359c661819117fa02bc1cd8477178904a60e3810f0f4e2e9422a8ca8815f2134473841d01920f041df82be814712ac020808718be02bc6cc873b014633dc67a8cf3068a184c2ed822d13be01040438c5f014602bc67887231bfe327c090c1431c7a2eb2051c0af0e461adc6ff81c7021e028c6b48cc3047a3712087c175130603da051ccb3085e069c5e54087801e08440438ce5001e021c1348c9d001e12ac0438c5504d2028c3918dff1b32367c0a18e3d021e2e3c3b58cec821f017400740878956003c13480870956028c08784ab014601741b98dc8821f071c3918dff0d6e03dc0a1805d021e2ea41a18b8c821f36fc22a82a0810f028c6338c6d18ca31ac6298613047a17c448480f10bb501060208d29001e31a41088269197a35546a381a719d1010608781210082021c66f41218956010404380d50082021c11082ba821f010462f80878422003a020c4ab0452010404380af19be043c1108cb2810f129c00782690146075c202808707160e9410683210619043e69681a71a49028e17080a2808308a402080af094e34446898d1719ae34546878613023614fc6cc815b11c2147c19881a7195223a409c4041801e09a402e82a1008232c46568357195d010602e82a1085201046cc82050e76150c2ef86150412346421c8c2c810f0c8c11385b70c61010668f8cdb034e346a012c6cd13e1003e007804118c200940ba8e11010e009c6708175027204fc4ef822d1ba234d2043c00f02ea0094708804118c204e44ef825912060074023847d19c205d409c813f13be08b42558dd10d0a043c0438d7909aa35ea087c4091aba13546ad408782ea04e409f89df04b212b425389130bc2102c1068087093e04340ef857d0255040e6e881030d090106007817512320102081cd2909be3532013c17513be09640a880270506129c30085170ae6048c08640d5866a1d446934041801e05d401289df04b204e400e89d9120611f40688047095601041a6849506e20ad421185e5051a05d40128139029604840f88027021a088c12b4041801e05d401281391c2212ac25389df027e08b4081891307e6043c0208025001e05d470884ab07e6043c4ef822d094e0bd4036819703b205b46ee80d512e9043e6328c6918ce317426a8e008207003c0ba802502720a0c00e80471206277c12c847d1226102c2f0820d010e052c0ed408783e216dc08682230ae501066718d3b035234f2007c4ab008232d40208c61001e34cc27080f502910106255800f095a08fc0128087021e129c0208cbb197e32f465b81291966137c27585071ba6379c6ff86a1032a040c5f0826107721bf460d4129894e32dc2568cbf02522f8415e8ba2825306546ff86f5194d0106012810f095a010438d80f502520da438d80f9077212842e68de7123a0e041f9848b08620fec0018b3882531c6c25384ad01f22fe45f68bf717e22fd42758dd31bce1a84081826117d612242184041894e12b4020812906d20ee40b284e11a7a353415e8bbc82cb12846f3838107e612f2094c4a7095a2fe45fb8bf117ea138433c8beb03262c32020c4a70082372c6ff867909c2353437a8d06810f003c256823f004a04a465d8cbf1972242452b86f31b96021c659819517c20ee425386fd196e10fc0b28714832b06543854087997612b465f8cb914ae174c6e584d5094e32dc38e819517c2252c1f9830f06220c4c1a384f90bde021a0cac23902cb06fc0708b1c82af2fb45fc80ed17e504a6007823f04c6129c25680f50cf2372c0538d491a0a2fcc2ce82ca808308e40df872502be03dc0b886dd027e1e0c4e780410bc20c42087c4a7095a387413f80170c020b4440585730fa2048c3fa40fd87e606da07ac7231bfe1c9411c822d037e03d4087849c816f136c053400f895612b4007404d802e1b1c1c58156801f003c670804d001e318409480251a66348426f8d010e4637fc07e8d351676059405b40fd9a66348426f80170716129c48687c71a5d01360078129004a32d4690804d1a6d003e255800f032a18b407e8ce919aa0e544868b27094e1aba07ec195001e327431680fd0252009466a84ad002e0e2c67589610d220b945f48313094e19544ea806109350656007812919bd03f600780250252337c64e8ce501da12b4675400f8956003a039c29f17d5003e0128129001e11840f483fb01fa08a40398cbb09be065465e8e01194d065665d84df07f614a2039c3fb09ce08ec25081950cee36bc6f3809904da1c2437e837f086a0f3c11d809b09ce0ae46e98da1159636e4039845a832b0fec00b838b032a0dfc18986f10ad61b1a0f4c0250252003c23080fd18be32cc693823b09c2372469482e519fd003e25584ad004a03f40948267045209cc65d8cbf09be003c65e81c71b92241411681df03d208d45f04273804a03f409482670452) (ReplayFast.packedGroup 6 0x2d3a044c00d010a2d3c5be84ab01122dda042c00d016a027c33e80cb09560212065c0cb0a1502d605a8001160612ac0448b40819705a406540bf89ca0bda05ac00d013f00045a34089838a13742c7406b822e0bb425087230cf225c46ff8687065d010626e84df1695003600680be80630ce40b48549027e0c5c044869d06261cbc29c8654801b12ac0068b5d0082043c62f80e918cd00360878041006201ac04f8b71001a1184473838b169e2db40e28102801b28a451680f9016a2dd42538017095612b45b9838b16ee2d3c5b68b7b038a0c0c00640b5897e1a6c6e5842d169d027e5b784a709ce027c5ba84ab002e0e2c5bb82dd1bca192c1f98a75045a37f40978dbb02b604fc0ef810d0d8e0acc387409f81da12b45bd406b821e01040188b6f09ce129c5bc8b7308022bf2031c3c71a4d00c625384ab013e00c4087804100d602d40008b3b16822cf419c818b00c62cfa05ac12708c101ae093846100d6000459d84ad06f901ae27381250b8601ac42688e700920bec1c580b500d212b40a4816f09420044070409f821e027a031c4ad06c100c6255810f008204a40a88377020a005c1c5808702b2013403183130caa00c424784950755056619c8084820b139c08241518956000407041298b8633fc0a881e509562adc55a871b1a4e05a453481291b41054669281430116196a0a4cd031a1209942a7406b957a2aec6808d3500d634c209ec4ab0e3504a611d82e6821f043c5ae84a716e608445b88b6d15fa06145a7410f808204a42558c6702d237f4116823b181a107c228810f015104a602084ab024e000458784f501c32d040708b3e824f08ec090c001078e2d02087ca7708dd04160008b2d16862cf40e3839505f103860a1808a8083010405fc73d16d502be0008b6a808308fc2538041015e2d8c65980bf095a329c2558cbb09e604141f98053197102fe2568cb51746329c0e2800704862f8465c80bf095632ec26f824e815f01042538ba3194e32dc0578b1c817f32fc5d18ca7196a0e5c65b81d9197a065c2d281c9045625e2057c1c50eb2061418986c91969028e2558b7680830104058821101c2130412d40418162038402080af01c202fc051800116762d0c1cb824d0daa1d4c1748443167d028e07080bf0ab207640cb80a2817f2dc457e84750825028e1cf81c5000212ac16d80bf1681010605781c50146010457e8b79094e2dcc3ac831306361ce45ba404180022d0c2558b410082129c39c81530dbe273438740a3838a0e7c051810395fa0c0c077c4a716e5028e00084ab168212b405183f3012a014c59f40e18cfa2d3a05fc33912ed02e60da8bf48163021c5b640af967200045b740a389e62d0204fc0011671021e0008b2c810b00045a040718422118202bc2111965010604a8b3e804f12b400dc041003612ac2538175027204fc0138c5519ce338c59384df1301009e020808500360bf40ba8139027e04f411684ab04520884081802701a9006e00d8b270082006c64e84e7016203ba00dc4ab008208a400d8cbb094e021a00dc04105fa003c042801b073608a42738057168a129c6858d4105720bb408b83eb1aa5015e020808504520bf4007801b0736139c2508677047603b402b805307e602ba02bcd4500ae2eea00dc22905fa003c42688e7083a0df400d82030e5608b451d816e80370f841e5807108d6119c00d8044810b028c042800f02ea12ac02082fd0a5e277c09c809f003a276204fc0cd013e13a2051c04105fa028c0d084a719c62c9c058cc550e4637fc070806d04f63352051c0a3047e010405884e3044102c6051823f0082277c11684ab017e08840e28640815f026c05c83cc814712ac020823f094e028c65d8087996e021c5d140a380820a74253800f05fa08fc6e980f11b7212846d780af01460e6c1938da1036607145e183ff02b102be6a8823d14722ef2051c23f008202bc11e8a3917820fd405140af9a862d1c1fb8bc281472e2446d83f30509021e1fb8b1c808301040438cdf0082021c05180af016205d409e8027027208b409f844a817f0c0408740b18956003c02080870146129c05780bf073602c465984e10476358c0908d6b039e2d22090c017178e344c1c581c506062d2205fc00f0082028c255837c816332cc39186b70c9619e46d1823b07be37240d9813f037e07145e4860104f22eca057c041010e317a051c041010e337c2558041010e317c05182211a5a137469340a38082021c6598041010e02fc62f87230d6e34b411e8a391769028606480a0810f003c10884ab001e03e4057805d010e33ac0eb866119da0fcc39180b10c9617bc6128c9d0ed604fc30e4087801e02bc05180870242017425581d707e6049c6ab812909ba13946674129838e1c8c35b8343184218446e44127824e04a46dc866c8253071c0c8834317ae2f441ce88da824f198439186b703222f9c1ce8dc88243021c05180af001e12ac0eb8405081a11e41f383bf00fa077c33085590511028e00780af014633a4255805d01f2129c0eb83f3080a103423c83a5070a15142f7866119d602c664e8ced1b321cec05885dd04821262051c0af010e028c00740af84d2003a051c0a31aa6017425584a703ae0fcc202840d08f20e941c285450bde198465f8611131e355a051c05d0956028c057812119a61374666412189c2)))) (q (q (ReplayFast.packedGroup 6 0x2c425184cd002a100c3d88b41039a0e7c033802d089a3624055822d014102c62018173167902be14081bd01020574067826a814709d4363406f8a56281413b8219081a101408383a5070a01bc191402d87fe090443f802d0ec9006606c80c90a620f041df82e300b60062049cdd3023e2002046c53d02ce148a045c4e50d7502260fb84c6810f01e43ee82d880f30e1c14b84e880e7094c0de4063863a0ed4186404d80162fea013c0270019006e00d800c801f003c006403189ba024a006c16109560034018804d07ae2d545bb81fb018a06f2026c00d006201340318031001a0f5c03b8b5503f601e2026c52516c500e61f981c2806312ac031800d0062001c058800d00c601340188007011a12b45fc84a7047235040df8b4506960b72018c03100720034031804d053a001c0398bf501ea32ea039c339014607ec0de822d00e6057c0ad82df015d01ce3458dff1b3e187c27b8cc0809b00c401c800d000e01345fa8d5103f608e429284e3025d013600685250072137c003803105fa00340318077073601cc0fd8783037a05ac128849f0a9500c6043806300720034119807700620224003808d041e12b470e8d4f17f2352419c81fb04721e0c13a804d05020772044c1fd011100c670e857b0112001c0188bf519761c943198783041e0efc1e08d4504ea0ca428785e101160e1a018c57b011200c439286330f0608b405a824507e60e1c04582c4816b38740fd828103b615ec0448239037e137c19c80950da6141c3278cb9027e37fc189815f033e1432018c4df17c2083c0b48bf3094e00c45f88bf709e622ac1e840899c3a18340be825f011217b4147868f1bfe042c1f98daf04fa04dc380814d1a8902c65fa84471a9d02be1e38cc081472fec08e8be080e72fec1ff80e88073003403180af000e00e46938d2d17da13740fd823902421c8c0de8cb31bfe14940774039807212b4039808d1a9e04845fc408d89862f8201cc05d014602c404680388163028c0468be0815f003403180070422349c5f681fb0e4a05f411680af1965022e22282390ade0bea044c17d0426097c085808880e7022c353403997ea2fec2bd835b00ee2f4c12081d5007201ca051c1d70fb2022c1f9822d0cfe2fea039c1690c26226445f81831c29018e031807316e10226383813680e7018c10f806300e600340448d210ba234e427187b709de038465a408980c600340038bef03f61c940be84ab045a32d41e38d3280c7018c058807301122dbc5be86c3169d02260448063001a2d540fd872502fa12ac1168b63015e2dda044c4ad0956018c5bd80b100e6018c05180b5011204940c080ca816b02d45c040a3895612b4031807316de2dec044812500e6018c14c800d16ee29a46f3810e811312b4255806316f601cc03180a3011202e403180cb816216744a583f916a5028e0318b7b014602e40318073001a06ac07c84df12960fec25884308173018c0398b6e816b02242ce8b5080c712ac03180b5017212b4006807300c602d406584ab000e03e45fc8d4f0e4a1c84116843107f6091205ac06300e60802031c4ab016201cc00680b500c6001c08181211a4e35441fc86c3024d018e05a857b00e6003400381050e423914130871514c6018c0ab8bf50e6200c430381dc820b001c07c84310e36018c1fd80e90e4a08b41ed40e989de2fd2065c4ab016902e62568d4f0876355a05ac073001a03e405a8cb3197606d421d8007086202e466040b580e6003407c85250862001c06580b501d207ec0a4410397ea04145fd40e9820603a2039c4ab00e5031611680af89c2031416e4073815e01cc5b8408b8a4a022a057c00d00e6001c0578d3317de04860fd8120815f01cc0068d33015e14940a840af801a01cc00381ff015e04a40a8c073196904a63918dff17de1f6411c80ef8252057a057c4dd1a7101ce2558072811707ec0ac4073895a02c4006807316ee022c5be84dd15fa2d3c1cb831f01dd022e3ef8b6314d20f5c57e8b4f16aa0e5c1f1801080e702c400680af000e01cc5fc8d4f03f6022c090c1510379022e0fd8cbf0f3e149461e8121037a08e412e816c80e702bc006800700e60494330808b01ea2fd2062c16f1b41022e0b4808b078e050c116872517f603145f94073815e0034058800700e605945fa8cbb04721f640e8816c82cb05940fd8239037a07440b6866119822e8c391827102df37fc232416d8a4a07ec3cf8129093e04320b2cbfb17c214943ec8bd3045a237a039c0af001a02c4003807317ea32ec2928121187101ce058800d00e607ec09084a7037206fc0b285250cc232f42768cb682cb30fc61d8c3509ba13b2090c1fb011e04840acc79f0fb206e40948139092e0432090c66119821aa465e407397f601cc5f0892909ba1a446f3831314460c345e9833109e102be0068007024202ba0a8c22d078d04860a88725045a04820a8c0011619052611c812f837a04a4488815e825307ec0b5822507dd049e2798bbc821f173448e83b912961bf41f9848b16b1041621d8bec820713742718d2681d3354469684f301c3149432e40c5818a0b7a031cbed0e4e018a065c52504be118439280b481731c845f040b581722fb2057c00d0fbe142a044c29b0d6613745bf4085827e08b451e400d847e003459380af001b00340428b7d01122d8c11e84e51476) (q (ReplayFast.packedGroup 6 0x31a07ac0e900261f7c06280f3806a03a2077c377001d03a60098211001e001c07484e118dd03a60078c8881c3001c64440bd804e1244006408b811600d405e40d5804a010205ec07b1496022c05e80cf80f6031e010808c8117031c37380c709b602f40458013019d031e1ae80bd0742004c2558c6e817b02f403d80c7190102f605e80c78956035205ec0bd00f70014020c04100f502861cd800680f70284063807b01d22c62050c0350141031e050803500f601040638c8f09ae321a03fc3bf03da01fa020c4cd01420104070802116810386050803501c201ec2718b4681d3138c58d40e18ebe2c62020c04109aa137403d8b4d018f00fc0504085827200bc09d4041808201ee05080e100f6004c0424097812e3142042c0a100f62c443ef80310042031a03dc0a100f6021406180e101cf1f7c0188c4e8187137c0708c510fbe030a070c4ad0fbe006a042c07b002a1ba203dc0a100f60054092808518bd036606c8295070d03661c38389052e146a067c4ab190d01ee05084ab00f6097c53d80c781b22bea03dc4ab16222c5405080c709562bfc0e2807a818f003458b40c3802a00c205ec4d9190d02ee08c83868143019c0508013002a317c03380a1002a139c62940a1963a13943d880678142019c00782110d72019a050c0670142137c27387348143019c09e8cb280cf31bc37580a1017631bc2728067191d02ee1bb8006814331bc2708c88806b009c01a800c810b138c04280cf002a137c26c8c65002a319c00a876102c1021627187b080f729ec0428456809f12ac626402580022d7a003c007000a2c4c0038025002600240278b6d1a1a032c0638ca6809f013c00484a30142032c0c480c7017601ea050c0130d7a0d2430180a080f7013c0638541072e180c05e85371bfe249c09c404f8026132469c80c7019632d2012c0070946013c69784c918c2348400a81131a72032c30f80251969013e02780070952128c061807b024a038427380ff0cc503860058dd3005a1bcc08085191bb208b406b80fb00ea2f740b0872b0e1a028206bc0d718c501ee254800700f6030a06bc0151a85030e0028b4480f7013c003875f000e13340038005001201ec06780c308ad033e62980151981030e05081530486352c00a8c6481432e4c00a87b080f7144c1fc814f01ae162c27182d507220e3418a8dd3167e1bcc1c083b7067e175c3b08a93151e18fa027c0070012128c62e8d0316da33fc00a81131a1a032c30f8ca7004b37fc4938456800f033c41d80c30956144c63a800709760094647804f07e6107c37580e6809f12ac6478b97095631d41cb807b009e320203dc3970956139c1218691190e0c4c3b185270ca9013e2558c7509a20c4c0708690804b12ac2518c8509ca039c1f983f919020c3c1898024800f20ec2558c75019e001c27283fd01cd001e067808f107612ac2548c750186156464780a11902013c1f9852b16be03a4643809b0ec6280c29986270616167c151800707da01ea074c0a718e610e462640a789b6029c626404f8956013c64384db01cf37941cb8b96809f12ac2ac84a3190a026c1c5837f0dde368c0278b168143139c1fd81ad1bca028464340cf907612a4255851318ea323463780d916be115c0bc8a7b018e08b464080cf035a054c64340cf98de12ec0678903191e138c2ff4025804a2c5a06cc4ab01a5033e25d8c730a4a31ba063c17914f6031c1a4852b02ee12e2065c10101b1030e25484a30956039c06580c3177e2ee45db83951782045458140c38946033c69f8d35072e030c6348d29002a053c6aa40c3872e004c06180bd069214dc6ff81611bb6044c0e280f31aaa036409f81391979033e251839f019e1a0400a81cd031a03a46ba8d7301de356430f84e31bfe0aa4348818f1c7903be13b81ca81d30e7c0e6818d002a128c6a18d3b0d86348c19580fd0979033e2548755073e005406781cd02260eb43a081a51aae0c4c1f983f9061e34aa065cd01094612ac25480e701963172073c78718ea32146468c8b189a0adc58b40e189b6139c64384bd1901032e6818bb10196342206cc4e50059033e1cf83ad1a6d032e0e680150732044c1d68937034a347c3468dcb0d4219e42e58566818f28141a4852b02f2115c2f1853b008e14141ba40c58062313205cc00716bd00c601884ad016b31cc04cc0b5190200fc5258098816b322426f809881571d5c5ef4031803631cc018801b1902006c05584df191102c6391866b038a0e5c23987b9121902ae00d809881430e2c04dcc8b002e323a018c01b18e6006c01880998bfa2e5a046c0d316bd00c600d803118e500fe48c86ab065612f44798441007e27a2018c0310132006c0334007800e2f7a033c211190500c600d8031011a130403340318c3200c204cc01b0cad00c61d384c1006102361ec8b9c80cf31ec26a8c7880632e7426e8ba0805b1f940168755000a366447087230c9637fc1998215027e2cfc26688f3065609dc198850d011a2d02016c75f099e1d5401680150f621b0c201402d899e1d543ae802d0ab200541078005060a0024005831511ca0154018839b0f62366439d87230c96128433b824107fe1d9404c8801013617740b1845d018d00c64728015099a1ec45098b4500322d046c480e7006100b641f88e5000a1d7c391864b094236bc33b86690cf2) (ReplayFast.packedGroup 6 0xfc6398bdf191a08ec092403f804631bc0118462806b008c25580290106118a014c0111899008e01a807501e6008c0428063000205fc01f81bf037201cc0f68001000a030c0468009011600a459f4073899e000201fc001000a033c6e580750002376c59e4023894a02141bb8001007e0bf4011845300ea00540028b47007e0ffc59680c3011a2d1459f84a3026607045a04023800201d407c819b0d4a06fc10d8023041601cc03d81348047000401184cc811b36bc4b8840f007d01d63aa80008073079c01c403f8042010459c4021807e008404d40638016000201fc03f011a00d403a80a10146018c69940a38002004c6a883fd028a0412050c0350142028c00089090186001437989711676164459640a3811a018e051809b00c60232051c05511ca0002050c4fd000101d6050807500010286292808c81370004004822f0001023601a822901e602160208b2680c70c9400080f9043a075c3ec8187010a0d4416b8063095e16e42694085848e09440544041800a000201ac403000100c624384950521000601a8000804b11340508c14800331d45cb80010082320c0188c81048600946434001991601046418031190231d40008c13172e051c18d8c87000e017c1fc8c8e800332041fd84930002321a020c08d18ea010463a808501361f7c062409b98ea04cc647822d013631cc07486b7172e28e4626409b845a02146448031190214941498c1307fe236c64681ef016102163b08457190e00c46408c4d027e09f46ff80f7002204e2020cc8700620fc46404031806a026c1088c8f007e010405a80b916be0c9401881d70fb20fcc0c3822d015a09440518c8b074a0e141f285790f82074404240b9806a034a020c035008102d601a80c681470bcc643409b813600d4641409b81de033c6d18c750186379c2c88b968133039c5af409781b602e2047c38f0059022607d802c810706ac016406581d6033a01ec955019d00e60e28106805f079c083400798ea0bf40008b97182600f43618c8e800331d4041808f18ea2e5c1cb833b18ea304c6408377000e00940008c6f191a00bc647813101c100be30080df0d8e092c12a8155012d0096003891902662c5c0128003005e0b1c5ef400786ee31cc6268039000e026201ccc7518e631bc01c832b097a00041f98065002e0e2c0824065991a12f41f980bf191d00e663a8c4d06ee32040038064800331341bb8007007231cc05a8c6f00ca320447984bd094a0fcc36880ff191e1cec11e800101f9019663980b518de15645cb8139072e01941378c12807300e46478b97072e1b0c0608c8080ef304c01e8c8e807307e40f780a280232c5c0f180110422323c2628c130072321c23f84bd04ee31bc1f98c8900aa090446d8c8c80732e5c0088211191e31d401c807700de31bc06e8c8a8073322402a8c8d020202dc0788c6f03ae00e43ec401198ea32040088c8b0eae2f7c163808918de1f7c0148023191e321c4018c12811300446458c75041e321c58b82c70112026c64484a3024e321204dc055191a144c09880c91825022664582c70136323c1d2835f0112180419482750a1d03266448c8d0466032464785310c260ecc1df83c10252077c09e4011962e2e5c0e68c75073e004406140b19916313404680b1039a2e5a058cc750fbe323c5cb8b17073e000c181819d17be321464380550046128c0998c8d18263224116837a80bf02c401e80150ea900f601e805f18e502c601e802681070454645405f989a31d401e80b11906239c20e884d07160f8409c8b970106017c64580d90b52371202fc60114ea1d8c234859900be0ca439640b198ea2e5c0588b16807b39141308715043607842f382af0466003c0a480070079052638a8e45043609d40a4862109960a940ee414984c21c54722821b0466003c0a581db051605220a5c21b05a207743008149807a166c2f34147872e042a09ec76d079504ee640802d196504e65cb81c518e504de0168c72825b0c4c08540838d6a004458b4065838a01940d986b5162e113c63a40658eae2f7c0e28c8b045a08f4647809b14ea0e2c1f9837f0de21bbc37b8d9f1c06199435b8547046201940d8813f0106077c09686b100762d7a066cb97190e10bc62640a983b602160a580848127104406680a880030004049402d800200b2058c001016104be00084fe80d7000403541298002241a093c00104f5049600083f481f7000407d41218002243208fc001075104560008e00821f00046d3410b80021a42083c001120904160008de4820700046d941018002374a07fc0011b3103f600085dc81eb000428f40b3800236ea03fc0011bb101de3ec824704a2075c02e8219016600840c381db00ee0f9c03f40f3800217f2074c0010e45039e6408339191101ee09f807a80e70aac03940d580021732067c0010cf1030e00084a081830004060409783b6145c25b408b801a13345af407b80021b4a033c0e5001a2d7a020c1610042025a000c041000a000403d80d48003019c00087610115019e020800500cd01ee25580018186033c061807b000200d407381468187137c2718d5109be139c65d807b0185033e000871b1965000607480cf01e603d4502800081eb0cac04540018082000432f40f3819e03a433040cf819e03a401a807b0cad033e25580ce81d303a407a801301e6))) (q (q (ReplayFast.packedGroup 6 0xa006c4ab0007000c2538023007e000c0068c89005a319c00a8d51047a01fc333400d801600341aa8228801b0044006800b190e32046468017162e31340768032802f003464680111902005c647800b01da321a00bc0551919004600682110022323c0058c87002e029c03a40178016321c0d38c4c802308440168005168e23fc5a2400d894a000e005800d0022000c6728cd519ce338c62a834f164d000e00b800b003a34ec0058b3f0452045c01e800303f62fca00ec011016e08a200bc00d002200b403a800b014e321a008c023196e329c0058cb9163a01ac629400d8356009c0068c85191231d4626802318de002c643842f014a2bfa006c00d002a08a2006c00d0022005c034805e802f008c65f803918a5004605081ab00460f0c25989bb015210f419380b303be01f404083e701a2109c19282e2801b0044072801700ce002c011800d1972329c04a8056801b019c072800b001a321c0488052802f002c0118cbb1a8a32242568d4f01da084469340118046004465d8d5116ee00340478c888023002c01180ff11c20044660871d196e2d8c339802316c6002c65c84ad197e184c08d803b01e90046008800b05fe2db45b98b7515fa01ac0b04011813e2df2005c00b0046009404181888017004400b800b00ba2ce405e83ae8017005c0088025003a002c02281eb03ea09d41d884ab06561874253802a8017007401284ad0016008c03282ef00f207ac0fa840504ea1874012800b067a02740dd401d801a0094005802303f600c4177401785fa00442558025095a003400e8061006e124400b8249009a010c0b880a303d612da021c0430096016c164860e802f00942488037095612b40dd8a6301260fa413a8059094e05c4023834d13aa005a030c01d002200340128031008a07d403083e900b205c423e4061804a004400e804503ea12b400580230f1209ac1438070808b0034012800b004606e414081bd03a2028c1358141021900c601284ad0016008c11c81fb013602bc10b82c703a606f409e82ad04d5007600882fd004a12b40058023003a01940fd82ee803b004400682fd09560094256849100f200c4208834d00f6298c0268045094e0074030407b804a0044256800d092200c403c841105fa12ac1a683f3006e09d403d817101462a2414584a7002212ac011855501fe030c2888e0312e20c4c31581a3194d01ee02384a700c3007c030850c807b06e40df803c80e3129c09540658016021a026c307138a13a200bc00b002e0dac1c28a170a2100de1298e1a8023313401b80250022111c04b4037804a00dc2518c89191a008c637800b191e06ac626804d0276015608e802916bd01360128037094632240058c8f004631bc02e8c1304820f1c0088b5e806f002c647802318de0094642810101d219d43258c4d0022022c02684bd00ba0fcc01b8c12809b008c63780250016323c008808b011a033c0d5813b08663224027804d191500960138075004600946378c5300aa00e42528cbe8073008c01c8ba280ab008c65b8113007a07145d14025804e002c0128d0d019631d2012c055004e01d4005806500be0094034c0cb1aae022406b406580aa009c0058065189a032c6364065804e01d405089bb071601946428b1702720c0a032c00b004e01d405089bb0716032c06b8bc3168e0714181405f989a31b447f8c6a80ab009c00584a3045200cc58b805181962d1a019c075000a00960428c8e8037008c58e8ba3197a04440324017890e0b0a005c017002a006c0058c74802f3174005c00b0eaa002c00d8c4c8017006c02f801500e2009400b8c8b00660e244f5838507e60e2c0058069002a32040878319062a170c011837714fa2a046378c8d057204dc00880d502060484033891d06720cdc04c8051094632142d282eb0b1100ce005801b002a00cc029c211190100ce02f801b002a01c41df8033004a005c00a801b1916014c055801118e5014e00a801b1916019c14a838707e6033c2798c8909463214026c173172d00ce0128119006602ec02682e30a36066439682c4809b0f04005c0150015005e00b83c9074a013417181190e9e00ca026c48700a601346404053802e0e94300841905461cb4029404d802e0e2c026812d01c5013600b838b0c0212bc029854d07e61424189810e804b017c0388025002a006c00b83a50792002c02a82a7065a1b1c09f802318de31cc09c811e8017006c005804d18e50096012801b002a015402640258036017c00a8211190200940568c8a803712b400d8e1d001a129c03d82d100b202c409181088163017c00d8e1d001a01ec0b8876f08f901ee255801b094e09fc0f9828f037e06f41148053013a01ec4e740ad98e602ae01182b918dd01260d58023064e03a435b8049036502a629a80a0814705c40bd81da81430284005c00b162e000c051400b8016028e4728bdf014306ac013409b860e0f04298404f8956013c046c023194e020c63a404f8956013c0418c4d094632140938b16809f008c01fc18918dd00d601f80350956020c026c029012d00d601a803f009a2f74005804e809b013400a805f09560334639404d895602ac065804c810b04e4399403f895600fa01ac035001a025a03ac023026e327201ac4ab09520ddc2298207007e00d40168015047601fc031c0cb1aad00d61bb8453006a) (ReplayFast.packedGroup 3 0x32005c003001a002c27d400d8032005c005800d004631bc643842f016e04da00cc00d172d005e00181608023069c0164003803a00340018c8100360044005802318de321c6398c8d189a03b40a18c8f027204ba001c01b0022008c0018559002e01b40178c6b197e00540314003899e007400d801f00220034001800b06ee01d441f801908a6009462f83f118c900960118015061201fc0318cbe803f00d4001401b8006013c00d800d0051006e04180230036314a00ec0030a5608640c38a050626106c2068349003e0ac41df801d070a0e2c006810b01190076001852b083608440378049002f003403a40118952)) (q (ReplayFast.packedGroup 2 0x1463a8003000a003c6408b970006003c0044005800a1d7a005c243172d001e00383f907f601da002c001000a004c028400180020622004cc83072e000c0608c828003000c000804116750006000807300421d5400a804116722d1c3618b028007002c001800d01ca005c011800916c600445be40098012) (ReplayFast.packedGroup 1 0x61d540008003002a032c3d840018002000e0018005001e320c0038c87001631d2002c003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24964 : (runProg 6 (evenMask 217) (s24964,get4 s24964 0) p24964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h70 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u74 := (R u70 (R u66 (R u65 Z66 65) 66) 70)
  have u82 := (R u70 (R u66 (R u65 Z67 65) 66) 70)
  have u98 := (R u70 (R u66 (R u65 Z68 65) 66) 70)
  have u6 := (R u70 Z247 70)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s24964 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5053,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1403,Z5862,Z1403,Z1403⟩,⟨Z2318,Z7376,Z2318,Z2318⟩,Z3189⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5192,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z6415 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2471 48),(R (R Z7597 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩,⟨⟨(R u3 Z953 3),Z5374,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z6754 u68 68) u74 74) u98 98),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2774,(R (R (R Z7734 u35 35) u98 98) u99 99),Z2774,Z2774⟩,Z3716⟩,⟨⟨Z1196,Z5668,Z1196,Z1196⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7150,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z7845,Z3009,Z3009⟩,Z3881⟩⟩,⟨⟨⟨(R u70 Z289 70),Z5072,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u96 Z1446 96),(R Z6026 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2342,Z7432,Z2342,Z2342⟩,Z3248⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5248,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),(R (R Z6500 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7638,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3522⟩,⟨⟨(R Z1040 u68 68),Z5459,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R Z1950 u6 6),(R Z6825 u68 68),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R Z2809 u51 51),(R (R Z7769 u35 35) u99 99),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3773⟩,⟨⟨(R u96 Z1238 96),Z5726,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2159,(R Z7226 u74 74),Z2159,Z2159⟩,(R Z3048 u121 121),Z4767⟩⟩,⟨⟨⟨Z346,Z5116,Z346,Z346⟩,⟨Z1486,(R Z6230 u74 74),Z1486,Z1486⟩,⟨(R u112 Z2377 112),Z7467,(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z738,Z5272,Z738,Z738⟩,⟨(R u32 Z1638 32),(R (R Z6578 u35 35) u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7659 u35 35) u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3615⟩,⟨⟨Z1100,Z5539,Z1100,Z1100⟩,⟨Z2006,(R (R (R Z6852 u35 35) u68 68) u99 99),Z2006,Z2006⟩,⟨Z2864,(R (R Z7785 u35 35) u99 99),Z2864,Z2864⟩,Z3829⟩,⟨⟨Z1309,Z5760,Z1309,Z1309⟩,⟨Z2228,(R (R (R Z7263 u35 35) u74 74) u99 99),Z2228,Z2228⟩,Z3104,Z4888⟩⟩,⟨⟨⟨Z472,Z5147,Z472,Z472⟩,⟨Z1511,Z6324,Z1511,Z1511⟩,⟨(R u112 Z2429 112),(R (R (R Z7532 u35 35) u82 82) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5335,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z6640,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2694 49),(R (R Z7698 u35 35) u99 99),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3668⟩,⟨⟨Z1152,Z5574,Z1152,Z1152⟩,⟨(R u48 Z2041 48),Z7100,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2965,Z7803,Z2965,Z2965⟩,Z3863⟩,⟨⟨Z1364,Z5816,Z1364,Z1364⟩,⟨(R u112 Z2269 112),(R (R Z7334 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3141,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5060,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1409,Z5872,Z1409,Z1409⟩,⟨Z2328,Z7394,Z2328,Z2328⟩,Z3206⟩,⟨⟨Z591,Z5203,Z591,Z591⟩,⟨(R u96 Z1556 96),Z6432,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2475 112),(R (R Z7601 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3489⟩,⟨⟨(R u115 Z971 115),Z5393,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1899,(R (R Z6761 u68 68) u74 74),Z1899,Z1899⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z7738 u35 35) u98 98) u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3756⟩,⟨⟨(R u32 Z1203 32),Z5681,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z7179 u35 35) u74 74) u99 99),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R Z3023 u51 51) u57 57),Z3885⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5083,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1457 96),(R (R Z6133 u35 35) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),Z7440,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3252⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5256,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6528,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z7644 u98 98),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3531⟩,⟨⟨Z1051,Z5483,Z1051,Z1051⟩,⟨(R u70 Z1959 70),(R Z6831 u68 68),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u115 Z2819 115),(R (R Z7773 u35 35) u99 99),(R u115 Z2819 115),(R u115 Z2819 115)⟩,Z3799⟩,⟨⟨(R u96 Z1247 96),Z5730,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2183 u98 98),(R Z7237 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3075,Z4779⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5133,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1498,Z6270,Z1498,Z1498⟩,⟨Z2401,Z7488,Z2401,Z2401⟩,Z3326⟩,⟨⟨Z761,Z5287,Z761,Z761⟩,⟨(R u96 Z1645 96),(R (R Z6588 u35 35) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u115 Z2664 115),Z7678,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3619⟩,⟨⟨(R Z1121 u6 6),Z5547,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2019,(R Z6859 u68 68),Z2019,Z2019⟩,⟨Z2869,(R (R Z7789 u35 35) u99 99),Z2869,Z2869⟩,Z3842⟩,⟨⟨Z1317,Z5767,Z1317,Z1317⟩,⟨Z2238,(R Z7269 u74 74),Z2238,Z2238⟩,Z3109,Z4915⟩⟩,⟨⟨⟨Z512,Z5166,Z512,Z512⟩,⟨Z1515,(R Z6349 u82 82),Z1515,Z1515⟩,⟨(R u112 Z2433 112),(R (R (R Z7536 u35 35) u82 82) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5339,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6670,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2734,(R (R Z7702 u35 35) u99 99),Z2734,Z2734⟩,Z3677⟩,⟨⟨Z1164,Z5581,Z1164,Z1164⟩,⟨(R u48 Z2050 48),Z7117,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z7811,Z2984,Z2984⟩,Z3869⟩,⟨⟨Z1376,Z5825,Z1376,Z1376⟩,⟨(R u112 Z2279 112),(R (R Z7344 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3155 u117 117),Z4992⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5064,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨(R u32 Z1425 32),Z5951,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2334,Z7412,Z2334,Z2334⟩,Z3211⟩,⟨⟨Z621,Z5228,Z621,Z621⟩,⟨(R u32 Z1573 32),(R (R Z6458 u35 35) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2479 112),Z7608,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3496⟩,⟨⟨Z992,Z5404,Z992,Z992⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6793 u68 68) u82 82),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2786 u114 114),(R Z7743 u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3761⟩,⟨⟨(R u32 Z1216 32),Z5704,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2141,(R (R (R Z7193 u35 35) u74 74) u99 99),Z2141,Z2141⟩,Z3032,Z4739⟩⟩,⟨⟨⟨Z308,Z5100,Z308,Z308⟩,⟨Z1476,Z6146,Z1476,Z1476⟩,⟨(R u48 Z2359 48),(R (R Z7453 u35 35) u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3262⟩,⟨⟨(R Z695 u6 6),Z5260,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u96 Z1606 96),(R Z6548 u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2628,(R Z7651 u98 98),Z2628,Z2628⟩,Z3557⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5521,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1977,(R (R Z6843 u68 68) u98 98),Z1977,Z1977⟩,⟨Z2823,(R (R Z7777 u35 35) u99 99),Z2823,Z2823⟩,Z3821⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5743,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R (R (R Z7248 u35 35) u74 74) u98 98) u99 99),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3081,Z4825⟩⟩,⟨⟨⟨(R Z375 u6 6),Z5139,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1503,Z6278,Z1503,Z1503⟩,⟨(R u48 Z2405 48),(R Z7497 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3335⟩,⟨⟨Z768,Z5301,Z768,Z768⟩,⟨(R u96 Z1649 96),(R (R Z6596 u35 35) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2674,Z7684,Z2674,Z2674⟩,Z3637⟩,⟨⟨Z1130,Z5560,Z1130,Z1130⟩,⟨(R Z2026 u99 99),(R Z7045 u74 74),(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2887,(R (R Z7793 u35 35) u99 99),Z2887,Z2887⟩,Z3852⟩,⟨⟨Z1337,Z5777,Z1337,Z1337⟩,⟨(R u48 Z2247 48),Z7295,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3119,Z4926⟩⟩,⟨⟨⟨Z522,Z5173,Z522,Z522⟩,⟨(R u32 Z1522 32),(R (R (R Z6366 u35 35) u82 82) u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2437 112),Z7571,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5360,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1865 u98 98) u99 99),Z6688,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2748,Z7707,Z2748,Z2748⟩,Z3701⟩,⟨⟨Z1180,Z5597,Z1180,Z1180⟩,⟨(R u112 Z2067 112),(R (R Z7138 u35 35) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7817,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z3873⟩,⟨⟨Z1394,Z5829,Z1394,Z1394⟩,⟨(R u112 Z2287 112),(R (R Z7364 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3163,Z5000⟩⟩⟩,⟨⟨⟨⟨Z161,Z5068,Z161,Z161⟩,⟨(R u32 Z1432 32),(R Z6008 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2338,(R Z7424 u98 98),Z2338,Z2338⟩,Z3233⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5234,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1578 32),Z6476,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2483 112),Z7629,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3510⟩,⟨⟨Z1009,Z5414,Z1009,Z1009⟩,⟨Z1929,(R Z6810 u68 68),Z1929,Z1929⟩,⟨Z2797,(R Z7759 u98 98),Z2797,Z2797⟩,Z3765⟩,⟨⟨(R u96 Z1229 96),Z5713,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2146,(R Z7220 u74 74),Z2146,Z2146⟩,(R u115 Z3042 115),Z4751⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5110,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1482,Z6160,Z1482,Z1482⟩,⟨(R u48 Z2363 48),(R (R Z7457 u35 35) u99 99),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨(R u32 Z1629 32),(R (R Z6572 u35 35) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2648,(R (R Z7655 u35 35) u99 99),Z2648,Z2648⟩,Z3564⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5533,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨Z1993,(R (R (R Z6848 u35 35) u68 68) u99 99),Z1993,Z1993⟩,⟨Z2833,(R (R Z7781 u35 35) u99 99),Z2833,Z2833⟩,Z3825⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5747,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2205,(R (R (R Z7259 u35 35) u74 74) u99 99),Z2205,Z2205⟩,Z3098,Z4863⟩⟩,⟨⟨⟨(R u70 Z382 70),Z5143,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1507,(R Z6312 u98 98),Z1507,Z1507⟩,⟨(R u48 Z2409 48),(R Z7515 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3392⟩,⟨⟨Z775,Z5306,Z775,Z775⟩,⟨(R u96 Z1653 96),Z6608,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u49 Z2687 49),(R Z7693 u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3656⟩,⟨⟨(R Z1143 u82 82),Z5564,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u48 Z2032 48),(R (R Z7073 u35 35) u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,Z7797,Z2946,Z2946⟩,Z3859⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5787,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u48 Z2255 48),Z7306,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3126 u57 57),Z4932⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5183,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1532 32),(R Z6380 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2461 48),(R Z7592 u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3452⟩,⟨⟨Z936,Z5368,Z936,Z936⟩,⟨(R (R Z1869 u68 68) u99 99),Z6710,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R Z2755 u50 50),Z7712,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3707⟩,⟨⟨Z1190,Z5635,Z1190,Z1190⟩,⟨Z2084,(R (R Z7142 u35 35) u99 99),Z2084,Z2084⟩,⟨(R Z2998 u114 114),Z7824,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3877⟩,⟨⟨Z1399,Z5836,Z1399,Z1399⟩,⟨Z2312,(R (R Z7368 u35 35) u99 99),Z2312,Z2312⟩,Z3180,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5057,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1406,Z5868,Z1406,Z1406⟩,⟨Z2319,Z7377,Z2319,Z2319⟩,Z3190⟩,⟨⟨Z565,Z5196,Z565,Z565⟩,⟨(R u96 Z1547 96),(R (R Z6416 u35 35) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2472 112),(R (R Z7598 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5376,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R (R Z6755 u35 35) u68 68) u74 74) u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2775,(R (R (R Z7735 u35 35) u98 98) u99 99),Z2775,Z2775⟩,Z3721⟩,⟨⟨Z1198,Z5669,Z1198,Z1198⟩,⟨Z2110,Z7151,Z2110,Z2110⟩,⟨Z3018,Z7850,Z3018,Z3018⟩,Z3882⟩⟩,⟨⟨⟨(R u70 (R u66 Z290 66) 70),Z5077,(R u70 (R u66 Z290 66) 70),(R u70 (R u66 Z290 66) 70)⟩,⟨(R u96 Z1450 96),(R Z6116 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2343,(R Z7434 u98 98),Z2343,Z2343⟩,Z3249⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5250,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z6512,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z7639,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3524⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5476,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1953,(R Z6826 u68 68),Z1953,Z1953⟩,⟨(R Z2810 u51 51),(R (R Z7770 u35 35) u99 99),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3774⟩,⟨⟨(R u96 Z1241 96),Z5727,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2162,(R (R (R Z7229 u35 35) u74 74) u99 99),Z2162,Z2162⟩,Z3052,Z4773⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5122,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1488,Z6244,Z1488,Z1488⟩,⟨(R u112 Z2385 112),Z7482,(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z739,Z5280,Z739,Z739⟩,⟨(R u32 Z1642 32),(R (R Z6580 u35 35) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u115 Z2659 115),Z7662,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3616⟩,⟨⟨Z1102,Z5540,Z1102,Z1102⟩,⟨Z2007,(R (R (R Z6853 u35 35) u68 68) u99 99),Z2007,Z2007⟩,⟨Z2865,(R (R Z7786 u35 35) u99 99),Z2865,Z2865⟩,Z3830⟩,⟨⟨Z1313,Z5764,Z1313,Z1313⟩,⟨Z2231,(R (R (R Z7264 u35 35) u74 74) u99 99),Z2231,Z2231⟩,Z3105,Z4904⟩⟩,⟨⟨⟨Z475,Z5151,Z475,Z475⟩,⟨Z1512,Z6332,Z1512,Z1512⟩,⟨(R u112 Z2430 112),(R (R (R Z7533 u35 35) u82 82) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5336,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z6656,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2698 49),(R (R Z7699 u35 35) u99 99),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3670⟩,⟨⟨Z1159,Z5576,Z1159,Z1159⟩,⟨(R u48 Z2045 48),(R (R Z7109 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7804,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3864⟩,⟨⟨Z1370,Z5817,Z1370,Z1370⟩,⟨(R u112 Z2273 112),Z7336,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3147,Z4967⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5061,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1411,Z5883,Z1411,Z1411⟩,⟨Z2329,(R Z7398 u82 82),Z2329,Z2329⟩,Z3207⟩,⟨⟨(R Z614 u74 74),Z5211,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1558 96),Z6436,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2476 112),(R (R Z7602 u35 35) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3491⟩,⟨⟨(R u115 Z980 115),Z5394,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6769 u68 68) u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z7739 u35 35) u98 98) u99 99),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3758⟩,⟨⟨(R u32 Z1206 32),Z5687,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2136,(R Z7181 u74 74),Z2136,Z2136⟩,(R (R Z3025 u51 51) u57 57),Z3886⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z5091,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u96 Z1458 96),(R (R Z6134 u35 35) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7444 u35 35) u98 98) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3258⟩,⟨⟨Z671,Z5257,Z671,Z671⟩,⟨(R u96 Z1603 96),(R (R (R Z6533 u35 35) u98 98) u99 99),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7647 u98 98),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3533⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5488,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u70 Z1960 70),(R Z6832 u68 68),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u115 Z2820 115),(R (R Z7774 u35 35) u99 99),(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z3810⟩,⟨⟨Z1254,Z5731,Z1254,Z1254⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R (R Z7239 u35 35) u74 74) u99 99),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3077,Z4819⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5136,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1499,Z6272,Z1499,Z1499⟩,⟨(R u48 Z2402 48),(R (R Z7491 u82 82) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3328⟩,⟨⟨Z764,Z5292,Z764,Z764⟩,⟨(R u96 Z1646 96),(R (R Z6591 u35 35) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2671,Z7681,Z2671,Z2671⟩,Z3620⟩,⟨⟨(R u70 Z1124 70),Z5548,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2023,(R Z6862 u68 68),Z2023,Z2023⟩,⟨Z2870,(R (R Z7790 u35 35) u99 99),Z2870,Z2870⟩,Z3847⟩,⟨⟨Z1325,Z5768,Z1325,Z1325⟩,⟨(R Z2240 u99 99),(R Z7271 u74 74),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3113,Z4916⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5167,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1516,(R Z6351 u82 82),Z1516,Z1516⟩,⟨(R u112 Z2434 112),(R (R (R Z7537 u35 35) u82 82) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5353,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1832,Z6676,Z1832,Z1832⟩,⟨Z2742,(R (R Z7703 u35 35) u99 99),Z2742,Z2742⟩,Z3680⟩,⟨⟨Z1175,Z5582,Z1175,Z1175⟩,⟨(R u112 Z2058 112),(R (R Z7119 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z7812,Z2985,Z2985⟩,Z3870⟩,⟨⟨Z1388,Z5826,Z1388,Z1388⟩,⟨(R u112 Z2280 112),(R (R (R Z7353 u35 35) u98 98) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R (R Z3156 u117 117) u121 121),Z4994⟩⟩⟩,⟨⟨⟨⟨Z158,Z5065,Z158,Z158⟩,⟨(R u32 Z1426 32),(R (R (R Z5993 u35 35) u68 68) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2335,(R (R Z7414 u35 35) u99 99),Z2335,Z2335⟩,Z3222⟩,⟨⟨Z622,Z5229,Z622,Z622⟩,⟨(R u32 Z1574 32),(R (R Z6459 u35 35) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2480 112),Z7611,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3498⟩,⟨⟨Z993,Z5405,Z993,Z993⟩,⟨Z1924,(R (R (R (R Z6797 u35 35) u68 68) u82 82) u99 99),Z1924,Z1924⟩,⟨Z2787,(R Z7744 u98 98),Z2787,Z2787⟩,Z3762⟩,⟨⟨(R u32 Z1218 32),Z5706,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2143,(R (R (R (R Z7206 u35 35) u74 74) u82 82) u99 99),Z2143,Z2143⟩,(R u115 Z3033 115),Z4743⟩⟩,⟨⟨⟨Z309,Z5103,Z309,Z309⟩,⟨Z1477,Z6148,Z1477,Z1477⟩,⟨(R u48 Z2360 48),(R (R Z7454 u35 35) u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3264⟩,⟨⟨(R Z697 u6 6),Z5261,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u96 Z1607 96),(R Z6568 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2645,(R (R Z7652 u35 35) u99 99),Z2645,Z2645⟩,Z3559⟩,⟨⟨Z1070,Z5525,Z1070,Z1070⟩,⟨Z1980,(R (R Z6844 u68 68) u98 98),Z1980,Z1980⟩,⟨(R u115 Z2830 115),(R (R Z7778 u35 35) u99 99),(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z3822⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5744,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z7249 u74 74) u98 98),Z2189,Z2189⟩,Z3092,Z4842⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5140,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1504,Z6282,Z1504,Z1504⟩,⟨(R u48 Z2406 48),(R (R (R Z7503 u35 35) u82 82) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3337⟩,⟨⟨Z771,Z5303,Z771,Z771⟩,⟨(R u96 Z1650 96),(R (R Z6598 u35 35) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2680 u114 114),Z7686,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3639⟩,⟨⟨(R u70 Z1131 70),Z5561,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2027,(R Z7052 u74 74),Z2027,Z2027⟩,⟨Z2890,(R (R Z7794 u35 35) u99 99),Z2890,Z2890⟩,Z3854⟩,⟨⟨Z1340,Z5783,Z1340,Z1340⟩,⟨(R u48 Z2248 48),(R (R Z7298 u35 35) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3120,Z4927⟩⟩,⟨⟨⟨(R u3 Z529 3),Z5178,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1523 32),(R (R (R Z6367 u35 35) u82 82) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2456 48),(R (R Z7579 u35 35) u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3439⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5362,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),Z6696,(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,⟨Z2749,Z7708,Z2749,Z2749⟩,Z3703⟩,⟨⟨Z1185,Z5603,Z1185,Z1185⟩,⟨(R u112 Z2070 112),(R (R Z7139 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7818,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z3874⟩,⟨⟨Z1396,Z5830,Z1396,Z1396⟩,⟨Z2295,(R (R Z7365 u35 35) u99 99),Z2295,Z2295⟩,Z3175,Z5001⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u66 Z284 66) 70),Z5069,(R u70 (R u66 Z284 66) 70),(R u70 (R u66 Z284 66) 70)⟩,⟨(R u96 Z1440 96),(R Z6014 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2339,(R (R Z7425 u35 35) u99 99),Z2339,Z2339⟩,Z3234⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5236,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1579 32),Z6480,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2484 112),(R Z7633 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3517⟩,⟨⟨Z1014,Z5416,Z1014,Z1014⟩,⟨Z1930,(R Z6817 u68 68),Z1930,Z1930⟩,⟨Z2802,(R Z7761 u98 98),Z2802,Z2802⟩,Z3767⟩,⟨⟨(R u96 Z1232 96),Z5716,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2150,(R Z7222 u74 74),Z2150,Z2150⟩,(R u115 Z3043 115),Z4757⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5111,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨Z1483,Z6164,Z1483,Z1483⟩,⟨(R u48 Z2364 48),(R (R Z7458 u35 35) u99 99),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z735,Z5265,Z735,Z735⟩,⟨(R u32 Z1632 32),(R (R Z6573 u35 35) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7656 u35 35) u99 99),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3589⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5534,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z1997,(R (R (R Z6849 u35 35) u68 68) u99 99),Z1997,Z1997⟩,⟨(R Z2837 u117 117),(R (R Z7782 u35 35) u99 99),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z3826⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5748,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R Z2211 u35 35),(R (R (R Z7260 u35 35) u74 74) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3099,Z4875⟩⟩,⟨⟨⟨(R u70 Z383 70),Z5144,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1508,(R (R Z6314 u35 35) u99 99),Z1508,Z1508⟩,⟨(R u48 Z2410 48),(R Z7516 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3393⟩,⟨⟨Z777,Z5329,Z777,Z777⟩,⟨(R u96 Z1654 96),Z6616,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u49 Z2688 49),(R Z7695 u98 98),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3661⟩,⟨⟨Z1148,Z5565,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R Z7082 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,Z7798,Z2958,Z2958⟩,Z3860⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z5788,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u48 Z2259 48),(R Z7307 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3127 u57 57),Z4935⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5184,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),Z6408,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2462 48),(R Z7593 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3454⟩,⟨⟨Z941,Z5369,Z941,Z941⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z6735 u68 68),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R Z2756 u50 50),Z7717,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3708⟩,⟨⟨Z1191,Z5655,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z7143 u35 35) u99 99),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,Z7827,Z2999,Z2999⟩,Z3878⟩,⟨⟨Z1400,Z5841,Z1400,Z1400⟩,⟨Z2313,(R (R Z7369 u35 35) u99 99),Z2313,Z2313⟩,Z3181,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5058,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1407,Z5869,Z1407,Z1407⟩,⟨Z2326,Z7379,Z2326,Z2326⟩,Z3192⟩,⟨⟨Z588,Z5197,Z588,Z588⟩,⟨(R u96 Z1548 96),Z6420,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2473 112),(R (R Z7599 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3467⟩,⟨⟨Z967,Z5381,Z967,Z967⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6758 u68 68) u74 74),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2776,(R (R (R Z7736 u35 35) u98 98) u99 99),Z2776,Z2776⟩,Z3733⟩,⟨⟨Z1199,Z5671,Z1199,Z1199⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7152,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R (R Z3020 u51 51) u57 57),Z3883⟩⟩,⟨⟨⟨(R u70 (R u66 Z291 66) 70),Z5080,(R u70 (R u66 Z291 66) 70),(R u70 (R u66 Z291 66) 70)⟩,⟨(R u96 Z1451 96),Z6120,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2344,(R (R Z7435 u35 35) u99 99),Z2344,Z2344⟩,Z3250⟩,⟨⟨(R Z668 u69 69),Z5251,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z6516,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z7642,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3525⟩,⟨⟨Z1042,Z5480,Z1042,Z1042⟩,⟨(R u70 Z1954 70),(R (R Z6829 u68 68) u98 98),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R Z2813 u51 51),(R (R Z7771 u35 35) u99 99),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3793⟩,⟨⟨(R u96 Z1242 96),Z5728,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,(R Z7230 u74 74),Z2165,Z2165⟩,Z3054,Z4777⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5127,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1489,(R (R Z6258 u35 35) u99 99),Z1489,Z1489⟩,⟨(R u112 Z2386 112),Z7485,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3318⟩,⟨⟨Z740,Z5285,Z740,Z740⟩,⟨(R u96 Z1643 96),(R (R Z6582 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u115 Z2660 115),Z7663,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3617⟩,⟨⟨Z1104,Z5541,Z1104,Z1104⟩,⟨Z2013,(R (R (R Z6854 u35 35) u68 68) u99 99),Z2013,Z2013⟩,⟨Z2866,(R (R Z7787 u35 35) u99 99),Z2866,Z2866⟩,Z3831⟩,⟨⟨Z1315,Z5765,Z1315,Z1315⟩,⟨(R Z2236 u99 99),(R Z7267 u74 74),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3107,Z4909⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5152,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1513,Z6336,Z1513,Z1513⟩,⟨(R u112 Z2431 112),(R (R (R Z7534 u35 35) u82 82) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3412⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5337,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6660,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2699 49),(R (R Z7700 u35 35) u99 99),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3672⟩,⟨⟨Z1160,Z5579,Z1160,Z1160⟩,⟨(R u48 Z2047 48),Z7110,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7808,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3866⟩,⟨⟨Z1373,Z5823,Z1373,Z1373⟩,⟨(R u112 Z2274 112),Z7339,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3152 u117 117) u121 121),Z4971⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5062,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨(R u32 Z1419 32),(R Z5887 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2332,(R (R (R Z7402 u35 35) u82 82) u99 99),Z2332,Z2332⟩,Z3208⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5217,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1560 96),Z6444,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2477 112),(R (R Z7603 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3493⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5395,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z6770 u35 35) u68 68) u99 99),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z7740 u35 35) u98 98) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3759⟩,⟨⟨(R u32 Z1209 32),Z5692,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2138,(R Z7190 u74 74),Z2138,Z2138⟩,(R u115 Z3030 115),Z4734⟩⟩,⟨⟨⟨Z300,Z5096,Z300,Z300⟩,⟨Z1466,(R (R Z6135 u35 35) u99 99),Z1466,Z1466⟩,⟨(R u48 Z2351 48),(R Z7449 u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3260⟩,⟨⟨Z677,Z5258,Z677,Z677⟩,⟨(R u96 Z1604 96),(R (R (R Z6535 u35 35) u98 98) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7648 u98 98),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3553⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5497,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u70 Z1966 70),(R (R (R (R Z6839 u35 35) u68 68) u98 98) u99 99),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2821,(R (R Z7775 u35 35) u99 99),Z2821,Z2821⟩,Z3813⟩,⟨⟨Z1255,Z5733,Z1255,Z1255⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z7240 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3078,Z4820⟩⟩,⟨⟨⟨Z360,Z5137,Z360,Z360⟩,⟨Z1501,Z6274,Z1501,Z1501⟩,⟨(R u48 Z2403 48),(R (R (R Z7492 u35 35) u82 82) u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3331⟩,⟨⟨Z765,Z5293,Z765,Z765⟩,⟨(R u96 Z1647 96),(R (R Z6592 u35 35) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2672,Z7682,Z2672,Z2672⟩,Z3632⟩,⟨⟨Z1125,Z5550,Z1125,Z1125⟩,⟨(R Z2024 u99 99),(R Z6877 u68 68),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2878,(R (R Z7791 u35 35) u99 99),Z2878,Z2878⟩,Z3848⟩,⟨⟨Z1327,Z5775,Z1327,Z1327⟩,⟨Z2242,(R Z7289 u74 74),Z2242,Z2242⟩,Z3114,Z4921⟩⟩,⟨⟨⟨Z518,Z5170,Z518,Z518⟩,⟨(R u32 Z1520 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7538 u35 35) u82 82) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩,⟨⟨Z894,Z5357,Z894,Z894⟩,⟨Z1834,Z6684,Z1834,Z1834⟩,⟨Z2743,(R (R Z7704 u35 35) u99 99),Z2743,Z2743⟩,Z3684⟩,⟨⟨Z1177,Z5585,Z1177,Z1177⟩,⟨(R u112 Z2064 112),(R (R (R Z7128 u35 35) u98 98) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z7813,Z2988,Z2988⟩,Z3871⟩,⟨⟨Z1389,Z5827,Z1389,Z1389⟩,⟨(R u112 Z2281 112),(R (R Z7362 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R (R Z3157 u117 117) u121 121),Z4995⟩⟩⟩,⟨⟨⟨⟨Z159,Z5066,Z159,Z159⟩,⟨(R u32 Z1430 32),(R (R (R Z5994 u35 35) u68 68) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2336,Z7419,Z2336,Z2336⟩,Z3223⟩,⟨⟨Z628,Z5230,Z628,Z628⟩,⟨(R u32 Z1575 32),(R (R Z6460 u35 35) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2481 112),Z7614,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3500⟩,⟨⟨Z999,Z5406,Z999,Z999⟩,⟨Z1925,(R Z6807 u68 68),Z1925,Z1925⟩,⟨Z2795,(R Z7746 u98 98),Z2795,Z2795⟩,Z3763⟩,⟨⟨(R u32 Z1219 32),Z5707,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R (R Z7217 u74 74) u98 98),Z2144,Z2144⟩,(R u115 Z3034 115),Z4744⟩⟩,⟨⟨⟨Z310,Z5104,Z310,Z310⟩,⟨Z1480,Z6152,Z1480,Z1480⟩,⟨(R u48 Z2361 48),(R (R Z7455 u35 35) u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u70 Z706 70),Z5262,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u96 Z1608 96),(R (R Z6569 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2646,(R (R Z7653 u35 35) u99 99),Z2646,Z2646⟩,Z3560⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5526,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1991,(R (R Z6845 u68 68) u98 98),Z1991,Z1991⟩,⟨(R u115 Z2831 115),(R (R Z7779 u35 35) u99 99),(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z3823⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5745,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2192,(R (R (R Z7257 u35 35) u74 74) u99 99),Z2192,Z2192⟩,Z3093,Z4848⟩⟩,⟨⟨⟨Z378,Z5141,Z378,Z378⟩,⟨Z1505,Z6290,Z1505,Z1505⟩,⟨(R u48 Z2407 48),(R (R (R Z7513 u35 35) u82 82) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3339⟩,⟨⟨Z773,Z5304,Z773,Z773⟩,⟨(R u96 Z1651 96),(R (R Z6600 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2682 49),(R (R (R Z7688 u35 35) u98 98) u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3641⟩,⟨⟨(R u70 Z1137 70),Z5562,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2028 u99 99),(R (R Z7059 u35 35) u99 99),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2891,(R (R Z7795 u35 35) u99 99),Z2891,Z2891⟩,Z3855⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5784,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u48 Z2249 48),Z7300,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3121,Z4929⟩⟩,⟨⟨⟨Z531,Z5181,Z531,Z531⟩,⟨(R u32 Z1530 32),(R (R (R Z6368 u35 35) u82 82) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2457 48),(R (R (R Z7588 u35 35) u98 98) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3446⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5363,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),Z6698,(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,⟨Z2750,Z7710,Z2750,Z2750⟩,Z3704⟩,⟨⟨Z1186,Z5610,Z1186,Z1186⟩,⟨(R u112 Z2076 112),(R (R Z7140 u35 35) u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7822,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z3875⟩,⟨⟨Z1397,Z5831,Z1397,Z1397⟩,⟨Z2300,(R (R Z7366 u35 35) u99 99),Z2300,Z2300⟩,Z3176,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u66 Z285 66) 70),Z5070,(R u70 (R u66 Z285 66) 70),(R u70 (R u66 Z285 66) 70)⟩,⟨(R u96 Z1444 96),(R Z6018 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2340,Z7429,Z2340,Z2340⟩,Z3235⟩,⟨⟨Z654,Z5242,Z654,Z654⟩,⟨(R u32 Z1580 32),Z6492,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2485 112),(R (R Z7634 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3519⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5453,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1932,(R (R (R Z6820 u35 35) u68 68) u99 99),Z1932,Z1932⟩,⟨Z2807,(R Z7762 u98 98),Z2807,Z2807⟩,Z3769⟩,⟨⟨(R u96 Z1235 96),Z5720,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2153,(R Z7223 u74 74),Z2153,Z2153⟩,Z3044,Z4761⟩⟩,⟨⟨⟨Z320,Z5113,Z320,Z320⟩,⟨Z1484,Z6168,Z1484,Z1484⟩,⟨(R u112 Z2375 112),(R (R Z7459 u35 35) u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z736,Z5266,Z736,Z736⟩,⟨(R u32 Z1633 32),(R (R Z6575 u35 35) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7657 u35 35) u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3613⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5537,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z2001,(R (R (R Z6850 u35 35) u68 68) u99 99),Z2001,Z2001⟩,⟨Z2840,(R (R Z7783 u35 35) u99 99),Z2840,Z2840⟩,Z3827⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5751,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R Z2214 u35 35),(R (R (R Z7261 u35 35) u74 74) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3101,Z4876⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5145,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1509,(R (R Z6316 u35 35) u99 99),Z1509,Z1509⟩,⟨(R u48 Z2411 48),(R (R (R (R Z7522 u35 35) u82 82) u98 98) u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5330,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z6628,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u49 Z2692 49),(R Z7696 u98 98),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3663⟩,⟨⟨Z1149,Z5566,Z1149,Z1149⟩,⟨(R u48 Z2038 48),(R (R (R Z7086 u35 35) u82 82) u99 99),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,Z7799,Z2959,Z2959⟩,Z3861⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5813,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2260 48),(R (R (R Z7311 u35 35) u82 82) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3130 u57 57),Z4936⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5185,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z6413 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2466 48),(R Z7594 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3455⟩,⟨⟨(R u3 Z942 3),Z5370,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1871,(R (R (R Z6739 u35 35) u68 68) u99 99),Z1871,Z1871⟩,⟨(R Z2757 u50 50),Z7726,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3710⟩,⟨⟨Z1193,Z5658,Z1193,Z1193⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7144 u35 35) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z7829,Z3005,Z3005⟩,Z3879⟩,⟨⟨Z1401,Z5842,Z1401,Z1401⟩,⟨Z2314,Z7372,Z2314,Z2314⟩,Z3182,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5059,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1408,Z5870,Z1408,Z1408⟩,⟨Z2327,Z7382,Z2327,Z2327⟩,Z3193⟩,⟨⟨Z590,Z5202,Z590,Z590⟩,⟨(R u96 Z1549 96),Z6428,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2474 112),(R (R Z7600 u35 35) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3488⟩,⟨⟨(R u115 Z969 115),Z5389,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6759 u68 68) u74 74),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2780,(R (R (R Z7737 u35 35) u98 98) u99 99),Z2780,Z2780⟩,Z3735⟩,⟨⟨Z1201,Z5679,Z1201,Z1201⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7169,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R (R Z3021 u51 51) u57 57),Z3884⟩⟩,⟨⟨⟨(R u70 (R u66 Z292 66) 70),Z5082,(R u70 (R u66 Z292 66) 70),(R u70 (R u66 Z292 66) 70)⟩,⟨(R u96 Z1452 96),Z6128,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2345,Z7439,Z2345,Z2345⟩,Z3251⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5253,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z6520,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R (R Z7643 u35 35) u98 98) u99 99),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3528⟩,⟨⟨Z1044,Z5482,Z1044,Z1044⟩,⟨Z1958,(R (R (R Z6830 u35 35) u68 68) u99 99),Z1958,Z1958⟩,⟨(R u115 Z2818 115),(R (R Z7772 u35 35) u99 99),(R u115 Z2818 115),(R u115 Z2818 115)⟩,Z3794⟩,⟨⟨(R u96 Z1245 96),Z5729,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2168,(R Z7235 u74 74),Z2168,Z2168⟩,Z3061,Z4778⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5132,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1497,(R (R Z6260 u35 35) u99 99),Z1497,Z1497⟩,⟨(R u112 Z2390 112),Z7487,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3322⟩,⟨⟨Z749,Z5286,Z749,Z749⟩,⟨(R u96 Z1644 96),(R (R Z6584 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u115 Z2661 115),Z7666,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3618⟩,⟨⟨(R Z1119 u6 6),Z5543,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z2018,(R (R (R Z6855 u35 35) u68 68) u99 99),Z2018,Z2018⟩,⟨Z2867,(R (R Z7788 u35 35) u99 99),Z2867,Z2867⟩,Z3832⟩,⟨⟨Z1316,Z5766,Z1316,Z1316⟩,⟨(R Z2237 u99 99),(R Z7268 u74 74),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3108,Z4910⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5160,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1514,Z6348,Z1514,Z1514⟩,⟨(R u112 Z2432 112),(R (R (R Z7535 u35 35) u82 82) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5338,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6668,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2700 49),(R (R Z7701 u35 35) u99 99),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3675⟩,⟨⟨Z1161,Z5580,Z1161,Z1161⟩,⟨(R u48 Z2048 48),Z7114,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7810,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3868⟩,⟨⟨Z1375,Z5824,Z1375,Z1375⟩,⟨(R u112 Z2275 112),Z7342,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3153 u117 117) u121 121),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5063,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1424 32),Z5943,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2333,Z7411,Z2333,Z2333⟩,Z3210⟩,⟨⟨Z618,Z5224,Z618,Z618⟩,⟨(R u96 Z1561 96),(R (R Z6457 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2478 112),(R (R Z7604 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3495⟩,⟨⟨Z989,Z5397,Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z6784 u35 35) u68 68) u99 99),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7742 u98 98),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3760⟩,⟨⟨(R u32 Z1215 32),Z5702,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2140,(R Z7191 u74 74),Z2140,Z2140⟩,Z3031,Z4737⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5097,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1471,(R (R Z6136 u35 35) u99 99),Z1471,Z1471⟩,⟨(R u48 Z2352 48),(R Z7452 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3261⟩,⟨⟨Z678,Z5259,Z678,Z678⟩,⟨(R u96 Z1605 96),(R (R (R Z6536 u35 35) u98 98) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R Z7650 u98 98),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩,Z3555⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5501,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u70 Z1970 70),(R (R Z6842 u68 68) u98 98),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2822,(R (R Z7776 u35 35) u99 99),Z2822,Z2822⟩,Z3820⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5738,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7247 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3080,Z4822⟩⟩,⟨⟨⟨(R Z374 u6 6),Z5138,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1502,Z6276,Z1502,Z1502⟩,⟨(R u48 Z2404 48),(R Z7493 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3333⟩,⟨⟨Z767,Z5298,Z767,Z767⟩,⟨(R u96 Z1648 96),(R (R Z6594 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2673,Z7683,Z2673,Z2673⟩,Z3635⟩,⟨⟨(R u70 Z1129 70),Z5559,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z2025 u99 99),(R (R (R Z7044 u35 35) u74 74) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2879,(R (R Z7792 u35 35) u99 99),Z2879,Z2879⟩,Z3849⟩,⟨⟨Z1330,Z5776,Z1330,Z1330⟩,⟨(R u48 Z2243 48),(R Z7291 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3115,Z4923⟩⟩,⟨⟨⟨Z519,Z5172,Z519,Z519⟩,⟨(R u32 Z1521 32),(R (R (R Z6365 u35 35) u82 82) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2436 112),(R (R Z7569 u35 35) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5359,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z1840 u35 35),Z6686,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2744,Z7706,Z2744,Z2744⟩,Z3697⟩,⟨⟨Z1178,Z5586,Z1178,Z1178⟩,⟨(R u112 Z2065 112),(R (R Z7137 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,Z7814,Z2991,Z2991⟩,Z3872⟩,⟨⟨Z1390,Z5828,Z1390,Z1390⟩,⟨(R u112 Z2285 112),(R (R Z7363 u35 35) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3158,Z4996⟩⟩⟩,⟨⟨⟨⟨Z160,Z5067,Z160,Z160⟩,⟨(R u32 Z1431 32),(R (R (R Z5996 u35 35) u68 68) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2337,Z7422,Z2337,Z2337⟩,Z3228⟩,⟨⟨Z634,Z5231,Z634,Z634⟩,⟨(R u32 Z1576 32),Z6464,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2482 112),Z7615,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3501⟩,⟨⟨Z1005,Z5413,Z1005,Z1005⟩,⟨Z1927,(R (R (R Z6809 u35 35) u68 68) u99 99),Z1927,Z1927⟩,⟨Z2796,(R Z7747 u98 98),Z2796,Z2796⟩,Z3764⟩,⟨⟨(R u32 Z1221 32),Z5712,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,(R (R (R Z7218 u35 35) u74 74) u99 99),Z2145,Z2145⟩,Z3035,Z4745⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5109,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1481,Z6156,Z1481,Z1481⟩,⟨(R u48 Z2362 48),(R (R Z7456 u35 35) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z720 u74 74),Z5263,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1628 32),(R (R Z6571 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2647,(R (R Z7654 u35 35) u99 99),Z2647,Z2647⟩,Z3561⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5529,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1992,(R (R Z6846 u68 68) u98 98),Z1992,Z1992⟩,⟨(R u115 Z2832 115),(R (R Z7780 u35 35) u99 99),(R u115 Z2832 115),(R u115 Z2832 115)⟩,Z3824⟩,⟨⟨Z1281,Z5746,Z1281,Z1281⟩,⟨Z2201,(R (R (R Z7258 u35 35) u74 74) u99 99),Z2201,Z2201⟩,Z3094,Z4854⟩⟩,⟨⟨⟨(R Z379 u6 6),Z5142,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1506,Z6304,Z1506,Z1506⟩,⟨(R u48 Z2408 48),(R Z7514 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3343⟩,⟨⟨Z774,Z5305,Z774,Z774⟩,⟨(R u96 Z1652 96),Z6604,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u49 Z2686 49),(R Z7689 u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3652⟩,⟨⟨(R u70 Z1141 70),Z5563,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z2029 u99 99),Z7061,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2892,(R (R Z7796 u35 35) u99 99),Z2892,Z2892⟩,Z3858⟩,⟨⟨(R Z1355 u82 82),Z5785,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u48 Z2254 48),Z7303,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3125,Z4930⟩⟩,⟨⟨⟨Z557,Z5182,Z557,Z557⟩,⟨(R u32 Z1531 32),(R Z6372 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2458 48),(R Z7590 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3447⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5365,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),Z6700,(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,⟨Z2754,Z7711,Z2754,Z2754⟩,Z3706⟩,⟨⟨Z1188,Z5625,Z1188,Z1188⟩,⟨Z2083,(R (R Z7141 u35 35) u99 99),Z2083,Z2083⟩,⟨(R (R Z2997 u114 114) u121 121),Z7823,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z3876⟩,⟨⟨Z1398,Z5832,Z1398,Z1398⟩,⟨Z2306,(R (R Z7367 u35 35) u99 99),Z2306,Z2306⟩,Z3179,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u66 Z286 66) 70),Z5071,(R u70 (R u66 Z286 66) 70),(R u70 (R u66 Z286 66) 70)⟩,⟨(R u96 Z1445 96),(R Z6022 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2341,Z7430,Z2341,Z2341⟩,Z3236⟩,⟨⟨Z660,Z5247,Z660,Z660⟩,⟨(R u32 Z1581 32),(R (R Z6498 u35 35) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2487 112),Z7635,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3521⟩,⟨⟨(R Z1037 u82 82),Z5455,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1948 u6 6),(R Z6823 u68 68),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R Z2808 u51 51),(R Z7768 u98 98),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3771⟩,⟨⟨(R u96 Z1236 96),Z5723,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2156,(R Z7224 u74 74),Z2156,Z2156⟩,(R u115 Z3045 115),Z4763⟩⟩,⟨⟨⟨Z336,Z5114,Z336,Z336⟩,⟨Z1485,(R Z6202 u74 74),Z1485,Z1485⟩,⟨(R u112 Z2376 112),(R (R Z7460 u35 35) u99 99),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z737,Z5267,Z737,Z737⟩,⟨(R u32 Z1636 32),(R (R Z6576 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7658 u35 35) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3614⟩,⟨⟨Z1095,Z5538,Z1095,Z1095⟩,⟨(R Z2002 u35 35),(R (R (R Z6851 u35 35) u68 68) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2841,(R (R Z7784 u35 35) u99 99),Z2841,Z2841⟩,Z3828⟩,⟨⟨Z1307,Z5752,Z1307,Z1307⟩,⟨Z2219,(R (R (R Z7262 u35 35) u74 74) u99 99),Z2219,Z2219⟩,Z3103,Z4877⟩⟩,⟨⟨⟨Z471,Z5146,Z471,Z471⟩,⟨Z1510,Z6320,Z1510,Z1510⟩,⟨(R u112 Z2428 112),(R (R (R Z7531 u35 35) u82 82) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5334,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z6632,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u49 Z2693 49),(R (R Z7697 u35 35) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3665⟩,⟨⟨Z1151,Z5573,Z1151,Z1151⟩,⟨(R u48 Z2039 48),(R (R Z7098 u35 35) u99 99),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,Z7802,Z2962,Z2962⟩,Z3862⟩,⟨⟨Z1360,Z5815,Z1360,Z1360⟩,⟨(R u48 Z2261 48),(R (R Z7323 u35 35) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3131 u57 57),Z4940⟩⟩,⟨⟨⟨(R Z563 u67 67),Z5186,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),(R (R Z6414 u35 35) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2468 48),(R Z7596 u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3456⟩,⟨⟨(R u3 Z944 3),Z5372,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1879,(R (R Z6751 u68 68) u74 74),Z1879,Z1879⟩,⟨(R Z2759 u50 50),(R (R (R Z7733 u35 35) u98 98) u99 99),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3713⟩,⟨⟨Z1195,Z5659,Z1195,Z1195⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7148,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z7832,Z3006,Z3006⟩,Z3880⟩,⟨⟨Z1402,Z5857,Z1402,Z1402⟩,⟨Z2315,Z7373,Z2315,Z2315⟩,Z3184,Z5046⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24964 ok24964)
