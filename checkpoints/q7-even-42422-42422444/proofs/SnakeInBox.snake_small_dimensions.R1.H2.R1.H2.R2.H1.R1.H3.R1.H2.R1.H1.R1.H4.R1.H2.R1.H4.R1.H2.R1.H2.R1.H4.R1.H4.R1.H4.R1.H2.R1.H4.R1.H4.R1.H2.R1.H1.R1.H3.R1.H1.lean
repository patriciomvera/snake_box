import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s43341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 32438747488267) (lf 1135017068199903304) (lf 32438747488267) (lf 32438747488267)) (node (lf 1468220762355195910) (lf 1157562552718147598) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1990891) (lf 1071950177184858134) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 3288670225) (lf 7527172381168909221904) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 1157560355305472038) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974449) (lf 16510779510) (lf 1974449) (lf 1974449))) (node (node (lf 82209907429036952849072136) (lf 878297595049787416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9371765740242601426990) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 8781289765007005958152) (lf 65426915254295) (lf 65426915254295)) (lf 1702429936633724986)) (node (node (lf 14631256222) (lf 1116985077504344104) (lf 14631256222) (lf 14631256222)) (node (lf 12684992669) (lf 9372081009808703979598) (lf 12684992669) (lf 12684992669)) (node (lf 14698569931) (lf 801718802353143822) (lf 14698569931) (lf 14698569931)) (lf 3350935))) (node (node (node (lf 106501) (lf 3260743) (lf 106501) (lf 106501)) (node (lf 11879686315) (lf 963886879429279828) (lf 11879686315) (lf 11879686315)) (node (lf 13490512009) (lf 17248976918) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 134156391399446) (lf 2056427) (lf 2056427))) (node (node (lf 81000833945388945089052676) (lf 3195259) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 7527091320773662916632) (lf 32439284424723) (lf 32439284424723)) (node (lf 8781650092016033906830) (lf 891810593559330866) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641074869) (lf 9224263840848648126502) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3422740499) (lf 774708756574732316) (lf 3422740499) (lf 3422740499)) (node (lf 16711622837) (lf 9298239972726016966702) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176198) (lf 111059801817096) (lf 999917878962176198) (lf 999917878962176198)) (lf 1711438235534573628)) (node (node (lf 1302559) (lf 918829992434565166) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 765700456466169864) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 137448483930126) (lf 14832853197) (lf 14832853197)) (lf 3408145))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1144034163059310682) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053955576194228418) (lf 17248600134) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131957100478636) (lf 108863060230186) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 12416622771) (lf 9371765730346996776988) (lf 12416622771) (lf 12416622771)) (node (lf 14027432137) (lf 1157555959406379078) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 9076689890457726533674) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30238247673875) (lf 756694358199435294) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685107371) (lf 9371909859828724056118) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 8781415865796572561416) (lf 14564384981) (lf 14564384981)) (lf 115457138711701987074490430)) (node (node (lf 1319065) (lf 1080962877555081268) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 891801246301208588) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 8781541969884674048014) (lf 8523604055) (lf 8523604055)) (lf 3440925))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 6420169578360718196752) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 16778535034) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773255855) (lf 130855172161606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96217938927759) (lf 927848735286345744) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638307581975) (lf 7600977379558972555294) (lf 34638307581975) (lf 34638307581975)) (node (lf 1089988771796639938) (lf 1157560358258262098) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16712130805) (lf 9076743949046417866822) (lf 16712130805) (lf 16712130805))) (node (node (lf 1253401) (lf 1116982328389730334) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 9371909869724328706120) (lf 4094124077) (lf 4094124077)) (node (lf 67626341195859) (lf 108861046964236) (lf 67626341195859) (lf 67626341195859)) (lf 1056893)) (node (node (lf 819750800901554310) (lf 1144021519950659638) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 1157518572252381198) (lf 1728707) (lf 1728707)) (node (lf 106390194915959185433296928) (lf 1998870) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522857)))) (node (node (node (node (lf 155655) (lf 3408193) (lf 155655) (lf 155655)) (node (lf 1342104577880973322) (lf 981896879892283468) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 118210990497927) (lf 91270269943830) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 909824986230177814) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3252619) (lf 5033287691) (lf 5033287691)) (node (lf 11879702697) (lf 9372026932528314974224) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491851) (lf 1157522972178006058) (lf 131406606491851) (lf 131406606491851)) (node (lf 16443662547) (lf 7305676356389798494246) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 878304192119652376) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639465) (lf 8855337970971087274030) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907527) (lf 765686706262425608) (lf 65427317907527) (lf 65427317907527)) (lf 139105067032763)) (node (node (lf 1279072875734892573) (lf 810742501865848876) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228341815) (lf 9372026971011221946454) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1071934784021905422) (lf 1810525) (lf 1810525)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3457353) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 1135023665269669972) (lf 11879686285) (lf 11879686285)) (node (lf 1663051) (lf 11141390374) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 137455329034262) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 3309947) (lf 95117487743109) (lf 95117487743109)) (node (lf 1378133375436873746) (lf 9372026936926361485336) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 7583965263) (lf 945853789087875122) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 1099009162103078950) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14295474329) (lf 837759151358033948) (lf 14295474329) (lf 14295474329)) (node (lf 9150418326558640242840) (lf 9371765743541136310324) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1108007568553951430) (lf 135249057988616) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139105067245789)) (node (node (lf 10551960982613844549646) (lf 963877534318641198) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 1071945231127920648) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 7748380186566983991310) (lf 16980353237) (lf 16980353237)) (lf 3211543))) (node (node (node (lf 13356032135) (lf 3277139) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 1144046257687216240) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996941) (lf 17248632906) (lf 5167996941) (lf 5167996941)) (node (lf 69826572574799) (lf 16375955498) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 734170311808974864) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443154611) (lf 9298077833243826683932) (lf 16443154611) (lf 16443154611)) (node (lf 14027399313) (lf 1157562556476244038) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 1108019660161204266) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836387863) (lf 819744752982736926) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325107) (lf 9372062982216054931510) (lf 12819325107) (lf 12819325107)) (node (lf 14564368585) (lf 9224173752363426136072) (lf 14564368585) (lf 14564368585)) (lf 140204578824415)) (node (node (lf 1466531) (lf 900819991971561526) (lf 1466531) (lf 1466531)) (node (lf 1548465) (lf 1071945231396356108) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 9076743918260092289038) (lf 8523603999) (lf 8523603999)) (lf 3408159))) (node (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781442908838841073806) (lf 7526983229984559317008) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556295) (lf 801732003941990438) (lf 61028197556295) (lf 61028197556295)) (node (lf 1144046262788145326) (lf 115462277578826) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 113810124955783) (lf 981874338628845584) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669479) (lf 9372080983420424912926) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385299) (lf 1157562559160598638) (lf 5973385299) (lf 5973385299)) (node (lf 16712114393) (lf 1099009164518998090) (lf 16712114393) (lf 16712114393))) (node (node (lf 12416393353) (lf 783718705078321192) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 9298113888429124780108) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185290) (lf 16375709708) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 2105597)) (node (node (lf 10920724719606218145800) (lf 954865386523361338) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 696393) (lf 1157533965415399438) (lf 696393) (lf 696393)) (node (lf 2105567) (lf 801731996492808214) (lf 2105567) (lf 2105567)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810658) (lf 1144026466477916236) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 963880284776317062) (lf 108862456250390) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16174882985) (lf 1107983372787269654) (lf 16174882985) (lf 16174882985))) (node (node (lf 24740152582155) (lf 3375481) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879686289) (lf 7895909108658213191704) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 945849391041364010) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880243) (lf 9076563787469136674854) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316510998665) (lf 954852741401444376) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 8043708253324154880046) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748167) (lf 1071931485487022088) (lf 119311441748167) (lf 119311441748167)) (lf 138004481663163)) (node (node (lf 1548445) (lf 963864889196724268) (lf 1548445) (lf 1548445)) (node (lf 4228309039) (lf 9372081032898448162936) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 93468018163726) (lf 6241869853) (lf 6241869853)) (lf 3293449))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 1080981571400237142) (lf 26941189349415) (lf 26941189349415)) (node (lf 1486237360290627659) (lf 11409563690) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772246187) (lf 108862791794726) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 133603213631667) (lf 7526983236581629083676) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 141303620190258) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 9224480013630762303526) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295670941) (lf 954852741669879836) (lf 14295670941) (lf 14295670941)) (node (lf 67624193450027) (lf 8043708257722201391158) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901719) (lf 7305658325498614562824) (lf 8120901719) (lf 8120901719)) (lf 9445872513900345000124)) (node (node (lf 14966841503) (lf 1135002774548742190) (lf 14966841503) (lf 14966841503)) (node (lf 516157) (lf 76974471168012) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 7453250295785603809294) (lf 16980353181) (lf 16980353181)) (lf 3375385))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105904807) (lf 1144052854756982908) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724082829) (lf 15972966510) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740367253582) (lf 111062620389426) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 43433863667727) (lf 774708755769425936) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 6715371534432717832222) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 1107996569813041226) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371822262) (lf 9076689894855773044786) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 47830836371475) (lf 918823944785068062) (lf 47830836371475) (lf 47830836371475)) (node (lf 16845889723) (lf 8855364999165921312826) (lf 16845889723) (lf 16845889723)) (node (lf 14564270233) (lf 9224479997138087886856) (lf 14564270233) (lf 14564270233)) (lf 140204310388927)) (node (node (lf 1324087979945549830) (lf 954863187500105782) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1515681) (lf 88520215674894) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 9224480000436622770190) (lf 14967070879) (lf 14967070879)) (lf 3522847))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 7379472327789397770256) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 909818394999078950) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657395039200722992) (lf 137452510462026) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 927837190414786694) (lf 1135014318145765392) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802505322663) (lf 9372080988917983051816) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 6124949611188743929864) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 9224480033421971603530) (lf 2056315) (lf 2056315))) (node (node (lf 12550660253) (lf 900812295390167080) (lf 12550660253) (lf 12550660253)) (node (lf 8389107741) (lf 9298122896727891165262) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 9076563773175485513740) (lf 14832853195) (lf 14832853195)) (lf 3195139)) (node (node (lf 101716168335497) (lf 1144016570873266234) (lf 101716168335497) (lf 101716168335497)) (node (lf 5704884229) (lf 1071934784021995534) (lf 5704884229) (lf 5704884229)) (node (lf 2105565) (lf 1071947978161569814) (lf 2105565) (lf 2105565)) (lf 3195187)))) (node (node (node (node (lf 106663500628100) (lf 3342661) (lf 106663500628100) (lf 106663500628100)) (node (lf 1417261) (lf 1080977171206242382) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039095304) (lf 141300800765974) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16107765928) (lf 1126008766681628694) (lf 16107765928) (lf 16107765928))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 7527046284777389129752) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 141303620124714) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 9076599816266155704358) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674566190327676371080) (lf 1116982327987077144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 91268592222216) (lf 135804653068499) (lf 135804653068499)) (lf 9298289549712696230074)) (node (node (lf 14832607389) (lf 810743601377476654) (lf 14832607389) (lf 14832607389)) (node (lf 8523341855) (lf 141296371154952) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 115458251046926) (lf 8389369933) (lf 8389369933)) (lf 3211535))) (node (node (node (lf 2617434119) (lf 3391821) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 1144031966183538774) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410416455883) (lf 11946434610) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174915757) (lf 16375922726) (lf 16174915757) (lf 16174915757))) (node (node (lf 918820095555379332) (lf 3539325) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1089973376620322978) (lf 7527055294175667142684) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027448525) (lf 1157536168196784198) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923154006) (lf 1098976177022189610) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 116560313417880) (lf 1080971123422527516) (lf 116560313417880) (lf 116560313417880)) (node (lf 11585104751533025091626) (lf 9371873831031705026614) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973385241) (lf 1098969577670623240) (lf 5973385241) (lf 5973385241)) (lf 69826975227999)) (node (node (lf 270361) (lf 918833290969448500) (lf 270361) (lf 270361)) (node (lf 401441) (lf 1157516373094875148) (lf 401441) (lf 401441)) (node (lf 6376087631) (lf 7453286324582622838798) (lf 6376087631) (lf 6376087631)) (lf 3490073))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131404458746027) (lf 7526956208386795044880) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432077) (lf 1998977) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735787) (lf 135251876560946) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723245044522893318) (lf 837759150552727568) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34638307680295) (lf 9371729702649489375262) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846519826) (lf 1157555960211685458) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 2039929) (lf 9076870038840868192306) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 963859941058854942) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16845856939) (lf 9298122885732774887482) (lf 16845856939) (lf 16845856939)) (node (lf 51133398278219) (lf 1107962482066112524) (lf 51133398278219) (lf 51133398278219)) (lf 9445881521099197104318)) (node (node (lf 100617059360903) (lf 1080963977066709046) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105505) (lf 17248141326) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 13288128534) (lf 17114587343) (lf 17114587343)) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 3408241) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703087) (lf 9371729694952907980816) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967755) (lf 1071947978161569825) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 137453047332946) (lf 16175194321) (lf 16175194321))) (node (node (lf 9346855575561) (lf 756694357796782104) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107986675685277862) (lf 7600977387255553949740) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16443482325) (lf 78074452492296) (lf 16443482325) (lf 16443482325)) (node (lf 69827243499579) (lf 1126034063234121838) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12483543196) (lf 954855490918711336) (lf 12483543196) (lf 12483543196)) (node (lf 16980091067) (lf 9371927887421373104206) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 1108019658147938316) (lf 14967070931) (lf 14967070931)) (lf 3260675)) (node (node (lf 12416524425) (lf 954873083104755784) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 141303619895310) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 801734195516096534) (lf 1777825) (lf 1777825)) (lf 3326259))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 90117) (lf 90117)) (node (lf 1342104577880981547) (lf 1144024267454660680) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1468220762757849094) (lf 270358) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925315) (lf 134151827439638) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 7600977371862391160848) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 1157562554328760358) (lf 122609439695047) (lf 122609439695047)) (node (lf 16174948529) (lf 16779214970) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907429036952849055752) (lf 810737553325326360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655849) (lf 8855274920576303972398) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 1098956383530893320) (lf 65426781003847) (lf 65426781003847)) (lf 140204713140443)) (node (node (lf 1286173) (lf 1134999476013858856) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9298140915524447191126) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 891790796242731022) (lf 16846119123) (lf 16846119123)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 3293511) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059277) (lf 981901277938794580) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399305) (lf 135250735710230) (lf 14027399305) (lf 14027399305)) (node (lf 1925323) (lf 1108016358136594454) (lf 1925323) (lf 1925323))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1378133375436881971) (lf 7896026202248525037592) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1712209) (lf 1157533967831318578) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 1098989370893484070) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570224147) (lf 783715955829489692) (lf 5570224147) (lf 5570224147)) (node (lf 12416524441) (lf 9372026949020989390894) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101266) (lf 115457848393736) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 14020102025499227422780)) (node (node (lf 10551816850933027094542) (lf 927837191689322542) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12819292335) (lf 801715509120090120) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 6567788565847425204238) (lf 16980353243) (lf 16980353243)) (lf 3440913))) (node (node (node (lf 13355786375) (lf 3162451) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 1117024659922944112) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1053962173263995074) (lf 13556596769) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 138554170245292) (lf 111062083518506) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 25839664226315) (lf 3473791) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025331) (lf 7527172387765978988572) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 141303620354118) (lf 16174948557) (lf 16174948557)) (node (lf 136905775538359) (lf 7748542331546732412970) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830433718291) (lf 774708756708950046) (lf 47830433718291) (lf 47830433718291)) (node (lf 138001394393259) (lf 9150666024534118629430) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384969) (lf 9076563770976462258184) (lf 14564384969) (lf 14564384969)) (lf 140204578889967)) (node (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 909815644810723340) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 9076689875064563744782) (lf 6376054815) (lf 6376054815)) (lf 3473693))) (node (node (node (lf 110510650499207) (lf 3473761) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458745999) (lf 7379400270195359711248) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806795) (lf 17249026170) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144046262788374734) (lf 16376184902) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124972175) (lf 954852740864573456) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633159703) (lf 7896125284738862252062) (lf 65424633159703) (lf 65424633159703)) (node (lf 1089990970819895490) (lf 1157562557281550418) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775554745) (lf 9224317901636362715206) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330573028833030774806) (lf 1134996726899245086) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094124061) (lf 9371927884122838220872) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694859) (lf 111060070252556) (lf 67626072694859) (lf 67626072694859)) (lf 1056889)) (node (node (lf 1384489) (lf 900822190994817082) (lf 1384489) (lf 1384489)) (node (lf 5704884297) (lf 801729253887852558) (lf 5704884297) (lf 5704884297)) (node (lf 1827037) (lf 16509747222) (lf 1827037) (lf 1827037)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3440961) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 1080976071694614604) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211393151111) (lf 141298384551958) (lf 118211393151111) (lf 118211393151111)) (node (lf 133056612024482) (lf 945853783786012694) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 5033517067) (lf 3277175) (lf 5033517067) (lf 5033517067)) (node (lf 11879702673) (lf 9372080975723843518480) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 891806195512819754) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662515) (lf 7453250308979743342630) (lf 16443662515) (lf 16443662515))) (node (node (lf 97316511015049) (lf 900809545872900120) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 9371846805035894243374) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 801715503818260488) (lf 52232641372183) (lf 52232641372183)) (lf 140204578857179)) (node (node (lf 10478164998020239958028) (lf 819749701120606252) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 9372081014206750490710) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 1107963581577740302) (lf 6241869909) (lf 6241869909)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3539273) (lf 1006706695) (lf 1006706695)) (node (lf 12684992653) (lf 1144030864524427348) (lf 12684992653) (lf 12684992653)) (node (lf 50033081294923) (lf 17248337958) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1126035154961088534) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 3342715) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816619602099) (lf 9372080980121890029592) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 1157540564901183538) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 9076870032243798425638) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14295670937) (lf 900809546141335580) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 137448081276936) (lf 1777753) (lf 1777753)) (lf 139105067245757)) (node (node (lf 86441664369572614550765582) (lf 981880387217866798) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 141303619846152) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 8781397854696597929998) (lf 14832803997) (lf 14832803997)) (lf 3277079))) (node (node (node (lf 891803995215036551) (lf 3293523) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 97318524477583) (lf 1144046259834699888) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688525) (lf 14094180434) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574767) (lf 135251339690026) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 734172510832263184) (lf 25840603750411) (lf 25840603750411)) (node (lf 16443187381) (lf 9298113862040845713436) (lf 16443187381) (lf 16443187381)) (node (lf 16174948497) (lf 945866983227408458) (lf 16174948497) (lf 16174948497)) (node (lf 140204310421719) (lf 7453376416366379712562) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238247673863) (lf 837759151492251678) (lf 30238247673863) (lf 30238247673863)) (node (lf 138001528610995) (lf 9372080996614564446262) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885013) (lf 7748524298456525225992) (lf 16711885013) (lf 16711885013)) (lf 140204578824383)) (node (node (lf 1368103) (lf 918834390481076278) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 134151224262668) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 9224317870850037137422) (lf 14967070935) (lf 14967070935)) (lf 3440927))) (node (node (node (lf 92918464454789) (lf 3211631) (lf 92918464454789) (lf 92918464454789)) (node (lf 8781505959783715651726) (lf 7600770206279531741200) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 1157522971909570598) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696787118) (lf 130855440597066) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 113811198828687) (lf 1080953530431176720) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642841255) (lf 7896026211044618059816) (lf 105015642841255) (lf 105015642841255)) (node (lf 1531274456747122770) (lf 141304023384186) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16712114361) (lf 9076870052035007725642) (lf 16712114361) (lf 16712114361))) (node (node (lf 14563877001) (lf 810740302842593320) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 8043744299713359953998) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 135249326424076) (lf 121510733439179) (lf 121510733439179)) (lf 2105593)) (node (node (lf 1333096279248805896) (lf 963872585778118714) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5704851461) (lf 1157536164438687758) (lf 5704851461) (lf 5704851461)) (node (lf 1826977) (lf 891803990382395414) (lf 1826977) (lf 1826977)) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1053937981860438178) (lf 963883580894396494) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 963883583311200390) (lf 108860308766742) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16711753897) (lf 909835981346619414) (lf 16711753897) (lf 16711753897))) (node (node (lf 42333143932939) (lf 3408249) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686381) (lf 6420178589958019465240) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 1157540564364312618) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 7305712385186817523750) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697043081) (lf 963859940656201752) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639513) (lf 9150512897748741242926) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415315) (lf 134149545574408) (lf 135804250415315) (lf 135804250415315)) (lf 9372081034555501134042)) (node (node (lf 1810589) (lf 1080958479508570156) (lf 1810589) (lf 1810589)) (node (lf 4228309023) (lf 725157614459142152) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 97866064740366) (lf 6241820749) (lf 6241820749)) (lf 3178765))) (node (node (node (lf 1543626759) (lf 3260747) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349391) (lf 1117010366271782998) (lf 26941189349391) (lf 26941189349391)) (node (lf 1486230763086635018) (lf 17248370730) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15772262573) (lf 111061815083046) (lf 15772262573) (lf 15772262573))) (node (node (lf 112711552835717) (lf 3441021) (lf 112711552835717) (lf 112711552835717)) (node (lf 837769598330101922) (lf 7600770212876601507868) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 7583965257) (lf 1157560356110778418) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 7453286339975785627690) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670917) (lf 963859940924637212) (lf 14295670917) (lf 14295670917)) (node (lf 67623924949035) (lf 8855364996966898057270) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 7453232278088559411208) (lf 5973401625) (lf 5973401625)) (lf 2089087)) (node (node (lf 999903581619609742) (lf 1144009973803499566) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516145) (lf 10805673996) (lf 516145) (lf 516145)) (node (lf 9298154428528259072156) (lf 7748398200965493506062) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3473751) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 1144052856904466556) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738507) (lf 17248927854) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740367253550) (lf 115460666966066) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 81604190059559036492267526) (lf 783715955024183312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772796967) (lf 7527046288075924013086) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522266157846528083) (lf 1157560357721391178) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1117028513516011702) (lf 8781560004074392862770) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 47832446984211) (lf 927831144039825438) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824107) (lf 9298086856935755857978) (lf 12550824107) (lf 12550824107)) (node (lf 16711884953) (lf 78074720927756) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106334)) (node (node (lf 1324087980348203014) (lf 963870386754863158) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 2105529) (lf 141296773808142) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 11140382742) (lf 14967038159) (lf 14967038159)) (lf 3211559))) (node (node (node (lf 110511187435657) (lf 3309935) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719405) (lf 7600833256674315042832) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 1157536166049300518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 130855977467986) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837191354318991) (lf 1144003925214478352) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 855785096552530086) (lf 7527055302971760164908) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832804051) (lf 6567671468958578475016) (lf 14832804051) (lf 14832804051)) (node (lf 69827377979483) (lf 9076870056433054236754) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14698143901) (lf 918826693899681832) (lf 14698143901) (lf 14698143901)) (node (lf 12685107381) (lf 9371909873022863589454) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 9076599801972504543244) (lf 16846135515) (lf 16846135515)) (lf 3219847)) (node (node (lf 12416524455) (lf 918844286085726280) (lf 12416524455) (lf 12416524455)) (node (lf 630789) (lf 1071945231530573838) (lf 630789) (lf 630789)) (node (lf 1810593) (lf 134151558971414) (lf 1810593) (lf 1810593)) (lf 3227955)))) (node (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 1117005968225271886) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399367) (lf 115459526115350) (lf 14027399367) (lf 14027399367)) (node (lf 16644636840) (lf 134153975185430) (lf 16644636840) (lf 16644636840))) (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 8855234388183685070992) (lf 7527055291976643887128) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781587041621250719886) (lf 1107978977626996778) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028083) (lf 7453376409769309945894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674638256168252850316) (lf 1134996726496591896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 93467615510536) (lf 135804116164807) (lf 135804116164807)) (lf 9372076526007534436538)) (node (node (lf 12684861581) (lf 819750800632234030) (lf 12684861581) (lf 12684861581)) (node (lf 12819325111) (lf 10805641224) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 130851414065166) (lf 6241755165) (lf 6241755165)) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3457357) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810471) (lf 1080983768276009050) (lf 61026049810471) (lf 61026049810471)) (node (lf 129206509478091) (lf 13288128545) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980222125) (lf 135251071254566) (lf 16980222125) (lf 16980222125))) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 7600842270470639566876) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 945864784204152902) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923153974) (lf 9076599818465178959914) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 116560313385092) (lf 1116982328255512604) (lf 116560313385092) (lf 116560313385092)) (node (lf 103916399648939) (lf 9371900852629469298742) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 9076545756577952743432) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186634747966)) (node (node (lf 270353) (lf 927840490224205876) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 765700456734605324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 8781451897892126474254) (lf 8523604059) (lf 8523604059)) (lf 3522841))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971407) (lf 7600743184681767469072) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738445) (lf 2105588) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735759) (lf 137450899849266) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87420906365063) (lf 900809545336029200) (lf 87420906365063) (lf 87420906365063)) (node (lf 30239992635415) (lf 7527091324072197799966) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 134154512769106) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259286072) (lf 1108019660698075186) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84023517438318590189256710) (lf 963877533244899358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150620029098) (lf 9371909862027747311674) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978131) (lf 91268860657676) (lf 67626206978131) (lf 67626206978131)) (lf 9445881518900173848766)) (node (node (lf 819750800968704162) (lf 1116992774085738550) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 9445588753034933305504) (lf 747686058359308302) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 13556596758) (lf 14966972575) (lf 14966972575)) (lf 3326247))) (node (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703017) (lf 7527091316375616405520) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 1157555957258895398) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194289) (lf 16376512622) (lf 16175194289) (lf 16175194289))) (node (node (lf 82208726765350394861289480) (lf 774708756306296856) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1107989974287311014) (lf 7600878309163263246382) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269854716114) (lf 6124958618387998687240) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936701104218) (lf 1126035163148402806) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 14631026844) (lf 963862690173468712) (lf 14631026844) (lf 14631026844)) (node (lf 12685058221) (lf 9298239990318203011150) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 9529638926) (lf 14967070923) (lf 14967070923)) (lf 3293443)) (node (node (lf 828759099802173576) (lf 963880282359513160) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 47834058006599) (lf 1107974028549603342) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 891806189405683734) (lf 2105553) (lf 2105553)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 1342097980676988938) (lf 954875282128011340) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 118211393167559) (lf 1318934) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925283) (lf 1107978974740693014) (lf 1925283) (lf 1925283))) (node (node (lf 5033271307) (lf 3211639) (lf 5033271307) (lf 5033271307)) (node (lf 7583703057) (lf 9371873810140984098832) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717255) (lf 801734202965245994) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 137455463252086) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 819744752580083736) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 9371783754641110941742) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 9126985736) (lf 47834326425623) (lf 47834326425623)) (lf 140204713140411)) (node (node (lf 1279055281669775372) (lf 1144006675268616232) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 16980091037) (lf 9371927891819419615318) (lf 16980091037) (lf 16980091037)) (node (lf 16846119115) (lf 909805195020648462) (lf 16846119115) (lf 16846119115)) (lf 3449251))) (node (node (node (lf 1122437) (lf 3342663) (lf 1122437) (lf 1122437)) (node (lf 12684992683) (lf 1080980469741125716) (lf 12684992683) (lf 12684992683)) (node (lf 14564270217) (lf 141303753916438) (lf 14564270217) (lf 14564270217)) (node (lf 1925291) (lf 1126030756914511894) (lf 1925291) (lf 1925291))) (node (node (lf 81000834017453136196747268) (lf 3244411) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1378131176279400466) (lf 9371765728147973521432) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436465229) (lf 909824992068845618) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863572) (lf 8781596026274342125606) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570453523) (lf 810737553593761820) (lf 5570453523) (lf 5570453523)) (node (lf 16711622825) (lf 9372062977818008420398) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 130851011411976) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1711438235534327868)) (node (node (lf 10551960966121102950414) (lf 954858789453594670) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819292319) (lf 909815644542287880) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 7305658328797149446158) (lf 14832853149) (lf 14832853149)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3195219) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 1135039058432458864) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053962173398212802) (lf 13557309514) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554572898476) (lf 115460130095146) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685058227) (lf 7600977378459460927516) (lf 12685058227) (lf 12685058227)) (node (lf 14027432081) (lf 1107994370789785670) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672215) (lf 9076707904856236048426) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17044108140551) (lf 783715955963707422) (lf 17044108140551) (lf 17044108140551)) (node (lf 16845873339) (lf 9372026953419035902006) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 7305712368694143107080) (lf 16711885015) (lf 16711885015)) (lf 140204578889951)) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 2105535) (lf 945844441829752844) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 9076707889463073259534) (lf 8523604047) (lf 8523604047)) (lf 3490077))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (node (lf 7010555477762724118670) (lf 7600761199080276983824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 765703206922960934) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788374702) (lf 135253218738246) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 113811198713999) (lf 963859940119330832) (lf 113811198713999) (lf 113811198713999)) (node (lf 101717107957927) (lf 9371873817837565493278) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089990970954113218) (lf 141303620681838) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130777) (lf 9076870049835984470086) (lf 16712130777) (lf 16712130777))) (node (node (lf 84628054252200188107210760) (lf 1144003926154002462) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 9372026963314640552008) (lf 8389107771) (lf 8389107771)) (node (lf 12765570287955625001034) (lf 115458116829196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1056881)) (node (node (lf 26940786663433) (lf 918836589504331834) (lf 26940786663433) (lf 26940786663433)) (node (lf 630857) (lf 1157522970298957838) (lf 630857) (lf 630857)) (node (lf 1827033) (lf 16778215446) (lf 1827033) (lf 1827033)) (lf 3244331)))) (node (node (node (node (lf 1161938600137375748) (lf 3473729) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 129205167038635) (lf 1117004868713644108) (lf 129205167038635) (lf 129205167038635)) (node (lf 963883583378350274) (lf 93469293232150) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16712081609) (lf 1071954575231434774) (lf 16712081609) (lf 16712081609))) (node (node (lf 1155085) (lf 3309943) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 6715317487938654404632) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 909820594022334506) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 7748398214159633039398) (lf 16846348531) (lf 16846348531))) (node (node (lf 114908697059465) (lf 918823944382414872) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 7822338317239982850094) (lf 8120639541) (lf 8120639541)) (node (lf 65426780905495) (lf 891787497707847688) (lf 65426780905495) (lf 65426780905495)) (lf 140204578791643)) (node (node (lf 10478164998020239958028) (lf 918828892922937388) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 9372063014101892137072) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1125977980355657742) (lf 6241869901) (lf 6241869901)) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 846773498580123788) (lf 981902377450422358) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 50032947060747) (lf 11408850977) (lf 50032947060747) (lf 50032947060747)) (node (lf 16846250187) (lf 93469628776486) (lf 16846250187) (lf 16846250187))) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 133602945179827) (lf 6346391615862070296604) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 1157555958064201778) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 1108019659892768806) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12147990661) (lf 918823944650850332) (lf 12147990661) (lf 12147990661)) (node (lf 67624059232299) (lf 9371864823832450269238) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401685) (lf 6272640657369000624136) (lf 5973401685) (lf 5973401685)) (lf 16980598973)) (node (node (lf 12819095695) (lf 1080959579020197934) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 725157614727577612) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9076545759876487626766) (lf 16980353229) (lf 16980353229)) (lf 3293463))) (node (node (node (lf 1122313) (lf 3342675) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 1135043456478969976) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458444) (lf 15972810785) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129856700463) (lf 137450362978346) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789794827) (lf 734173610343907344) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443220149) (lf 9372026939125384740892) (lf 16443220149) (lf 16443220149)) (node (lf 8855378520966094717072) (lf 1157540566511796298) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310192311) (lf 7748524321546269409330) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447000599) (lf 878304192522305566) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325099) (lf 7896134307331279798330) (lf 12819325099) (lf 12819325099)) (node (lf 14564368537) (lf 9224263824355973709832) (lf 14564368537) (lf 14564368537)) (lf 140204578693311)) (node (node (lf 30239724216359) (lf 927841589735833654) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 141303619878924) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 9076870019049658892302) (lf 14967070927) (lf 14967070927)) (lf 3473695))) (node (node (node (lf 110510650499205) (lf 3244399) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959783715618958) (lf 7895918111459421437968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 891803996489564198) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 16376217674) (lf 1974385) (lf 1974385))) (node (node (lf 783713206245908614) (lf 1116982327450206224) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802505322675) (lf 9371765736944066543656) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771155) (lf 1157562559697469558) (lf 134704738771155) (lf 134704738771155)) (node (lf 16711884985) (lf 1108019662308687946) (lf 16711884985) (lf 16711884985))) (node (node (lf 14564139161) (lf 819747502097350696) (lf 14564139161) (lf 14564139161)) (node (lf 4094009373) (lf 8855401038958056620110) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 137448349712396) (lf 138003542139091) (lf 138003542139091)) (lf 2105585)) (node (node (lf 97318121824393) (lf 1080966176089964602) (lf 97318121824393) (lf 97318121824393)) (node (lf 598021) (lf 945844441963970574) (lf 598021) (lf 598021)) (node (lf 1810649) (lf 909818389160312854) (lf 1810649) (lf 1810649)) (lf 3391789)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 1053944578930204834) (lf 963883583041880142) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1646665) (lf 141300532297750) (lf 1646665) (lf 1646665)) (node (lf 16644964552) (lf 945864778902454294) (lf 16644964552) (lf 16644964552))) (node (node (lf 24740152582149) (lf 3424633) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879653521) (lf 7526983234382605828120) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491791) (lf 1157555957527330858) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846315699) (lf 8781451911086266007590) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844559497) (lf 981874339165716504) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416639157) (lf 9298086850338686091310) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 1107960283042856968) (lf 135804250415303) (lf 135804250415303)) (lf 9372081034555501134010)) (node (node (lf 12684861581) (lf 1116987276527599660) (lf 12684861581) (lf 12684861581)) (node (lf 8523341879) (lf 1157503178686709768) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 108861181181966) (lf 8389369941) (lf 8389369941)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060967) (lf 1135024764781297750) (lf 61026184060967) (lf 61026184060967)) (node (lf 1486237360156401674) (lf 11945787425) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16980517069) (lf 115459861659686) (lf 16980517069) (lf 16980517069))) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (node (lf 1089971177462849698) (lf 7895918118056491204636) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 5436416017) (lf 1157562555134066738) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 7748434245155675324458) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966516727940) (lf 981874339434151964) (lf 98966516727940) (lf 98966516727940)) (node (lf 94905178124558541550665770) (lf 9150512902146787754038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 7748380183268449107976) (lf 5973385289) (lf 5973385289)) (lf 69827243729007)) (node (node (lf 270367) (lf 819754099167117364) (lf 270367) (lf 270367)) (node (lf 499761) (lf 17248124940) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 8781415869095107444750) (lf 1826911) (lf 1826911)) (lf 3424537))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 5829855753602429288464) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 1998881) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648379043718479918) (lf 130853829984306) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 81605370651179753903570950) (lf 810737552788455440) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772796951) (lf 7527055295275178770462) (lf 31339772796951) (lf 31339772796951)) (node (lf 1522263958689046546) (lf 1126010968322555978) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1144050661371592886) (lf 9076707909254282559538) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 30238650327047) (lf 954852741804097566) (lf 30238650327047) (lf 30238650327047)) (node (lf 138001260109995) (lf 9371873833230728282170) (lf 138001260109995) (lf 138001260109995)) (node (lf 9150562459341049888920) (lf 9076437672385918910476) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 9445881521099734106302)) (node (node (lf 100617059377319) (lf 963877534855512118) (lf 100617059377319) (lf 100617059377319)) (node (lf 1450145) (lf 10805690382) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 11408850966) (lf 17114587351) (lf 17114587351)) (lf 3227943))) (node (node (node (lf 110512261177481) (lf 3342703) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 7527055287578597376016) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 945847192018108454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200477232) (lf 16376283218) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 927837191354310790) (lf 734172511369134104) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416787) (lf 1098955284019249160) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979451) (lf 9224480037820018114642) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14698373277) (lf 927833893154439208) (lf 14698373277) (lf 14698373277)) (node (lf 12685107373) (lf 8855419053356566134862) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 9076689873965052117004) (lf 122610245066955) (lf 122610245066955)) (lf 3227907)) (node (node (lf 11342766217) (lf 918844288233209928) (lf 11342766217) (lf 11342766217)) (node (lf 696325) (lf 1157555955648282638) (lf 696325) (lf 696325)) (node (lf 1777873) (lf 1107976775717404694) (lf 1777873) (lf 1777873)) (lf 3277107)))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 1351112876781576204) (lf 1135020366734786638) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 114912455614601) (lf 141301337702422) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355549610152) (lf 1107996566926999574) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 7600842268271616311320) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1157560355573907498) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028053) (lf 7748524314949199642662) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 734173611149213724) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622761) (lf 8855419035764380090414) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 97865662087176) (lf 135804653068487) (lf 135804653068487)) (lf 2072701)) (node (node (lf 14832345229) (lf 837765199141748782) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 17248092168) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 16375726094) (lf 8389369885) (lf 8389369885)) (lf 3293455))) (node (node (node (lf 4765048839) (lf 3359055) (lf 4765048839) (lf 4765048839)) (node (lf 34637770743823) (lf 1117012565295038554) (lf 34637770743823) (lf 34637770743823)) (node (lf 129207314800843) (lf 13288874054) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573144268) (lf 137450094542886) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1387141674337476658) (lf 9371729701549977747484) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 16174948559) (lf 1157540566243360838) (lf 16174948559) (lf 16174948559)) (node (lf 1684412239320891446) (lf 7453376411968333201450) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 116560313417860) (lf 1134996726765027356) (lf 116560313417860) (lf 116560313417860)) (node (lf 12685107379) (lf 8855401025763917086774) (lf 12685107379) (lf 12685107379)) (node (lf 5973286937) (lf 9224119709167897591816) (lf 5973286937) (lf 5973286937)) (lf 115457138711704186634616894)) (node (node (lf 1319071) (lf 954862087988478004) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 801729253753634828) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 9076599803072016171022) (lf 6376087583) (lf 6376087583)) (lf 3375389))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015105872015) (lf 7895891089861657165840) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 16510099574) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203907735727) (lf 111063962566726) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96216999387271) (lf 918823943845543952) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633258023) (lf 7896026205547059920926) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 141303620452434) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259286072) (lf 9224480020227832070194) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 84023517546404981246148614) (lf 981874339568369694) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 8855365006862502707272) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 93467883945996) (lf 67626206978123) (lf 67626206978123)) (lf 2105473)) (node (node (lf 783718705347707014) (lf 1135007172595253302) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1630403) (lf 1157516373229092878) (lf 1630403) (lf 1630403)) (node (lf 17114587295) (lf 14093533206) (lf 17114587295) (lf 17114587295)) (lf 3424553))) (node (node (node (lf 7379454313395251101828) (lf 3457393) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288702993) (lf 7896026197850478526480) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 141303620091942) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194321) (lf 135255903092846) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907356971112272592904) (lf 878296495538143256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974220161190) (lf 7896026214343152943150) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1761367) (lf 6272532570977943535624) (lf 1761367) (lf 1761367)) (lf 1702429936701104186)) (node (node (lf 119859250970780) (lf 981877088682983464) (lf 119859250970780) (lf 119859250970780)) (node (lf 12685058205) (lf 9372026966613175435342) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 747675606019391502) (lf 16846151899) (lf 16846151899)) (lf 3318163)) (node (node (lf 1400875) (lf 1080973872671359048) (lf 1400875) (lf 1400875)) (node (lf 12027664488512367419398) (lf 1157560353694859278) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1712289) (lf 909820588183601174) (lf 1712289) (lf 1712289)) (lf 3424565))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 1342104577746755594) (lf 963882481382768716) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 113812943986823) (lf 1056790) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990851) (lf 891810587452260374) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3228023) (lf 2885804043) (lf 2885804043)) (node (lf 11879702701) (lf 9371909838938003128336) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 801734200817762346) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 6567806593440074252326) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316511015053) (lf 837759151089598488) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639543) (lf 7600959373956556062766) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003799) (lf 747672307484508168) (lf 65426781003799) (lf 65426781003799)) (lf 139105067229371)) (node (node (lf 1279072873855819788) (lf 783720904101576748) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 1564735) (lf 9150666042126304673878) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 945833992576483342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3482023))) (node (node (node (lf 1155205) (lf 3424585) (lf 1155205) (lf 1155205)) (node (lf 11611234445) (lf 1117009266760155220) (lf 11611234445) (lf 11611234445)) (node (lf 972891882211819656) (lf 11140382753) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846282987) (lf 135256305745942) (lf 16846282987) (lf 16846282987))) (node (node (lf 86321394720901) (lf 3277179) (lf 86321394720901) (lf 86321394720901)) (node (lf 1378133375302656018) (lf 7527172385566955733016) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5436465225) (lf 1157536166854606898) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863540) (lf 9076743931454231822374) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12147990681) (lf 819744752848519196) (lf 12147990681) (lf 12147990681)) (node (lf 16711622809) (lf 9372080992216517935150) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101254) (lf 16375676936) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16980599029)) (node (node (lf 10551960982613844549654) (lf 963865988708352046) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325175) (lf 945844441561317384) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 7453232281387094294542) (lf 14832804045) (lf 14832804045)) (lf 3490065))) (node (node (node (lf 13355835527) (lf 3227987) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510351) (lf 1135039060579942512) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 13557047370) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 130853293113386) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460787) (lf 7822338307344378200092) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948553) (lf 1157560357452955718) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 9076743933653255077930) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650343447) (lf 810737553727979550) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015911276715) (lf 9298276005921082507318) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384921) (lf 9076599799773481287688) (lf 14564384921) (lf 14564384921)) (lf 140204578889919)) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 1548473) (lf 1157540562351046668) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 8781596013080202592270) (lf 6375989279) (lf 6375989279)) (lf 3359007))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715651750) (lf 6346391609265000529936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104534087) (lf 1157518573862993958) (lf 52232104534087) (lf 52232104534087)) (node (lf 1080995317913600174) (lf 137452242026566) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 96217938911367) (lf 963877532305375248) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669491) (lf 9372026940224896368670) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1157560360137310318) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 9076743951245441122378) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330573028833030774792) (lf 774711505823563816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 9372081006510169096264) (lf 4094074925) (lf 4094074925)) (node (lf 12765696389844770185298) (lf 130851279847436) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 2105599)) (node (node (lf 31338833174537) (lf 927843788759089210) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167980549) (lf 891801246435426318) (lf 5167980549) (lf 5167980549)) (node (lf 1827025) (lf 765703198936973334) (lf 1827025) (lf 1827025)) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 837765199746654370) (lf 1135019267223158860) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 927851487757353094) (lf 141299189956630) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712081577) (lf 134152364376086) (lf 16712081577) (lf 16712081577))) (node (node (lf 15944059559947) (lf 3342711) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686313) (lf 7526974227183351070744) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 1157536166317735978) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577880275) (lf 1098971778707177510) (lf 16577880275) (lf 16577880275))) (node (node (lf 114910844559503) (lf 927831143637172248) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825541145) (lf 7896134300734210031662) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 909801896485765128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204578660539)) (node (node (lf 1286285) (lf 954857689941966892) (lf 1286285) (lf 1286285)) (node (lf 8523341883) (lf 9372081028500401651824) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 91268994875406) (lf 8389369947) (lf 8389369947)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 50033081278475) (lf 11409825834) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 97867675353126) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 133603213615283) (lf 6715326497336932417564) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965261) (lf 134152365285426) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 1126034058402283558) (lf 2023543) (lf 2023543))) (node (node (lf 14295474309) (lf 927831143905607708) (lf 14295474309) (lf 14295474309)) (node (lf 34638576115755) (lf 7896134305132256542774) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401673) (lf 6567788562548890320904) (lf 5973401673) (lf 5973401673)) (lf 16980549853)) (node (node (lf 14966579343) (lf 1116988376039227438) (lf 14966579343) (lf 14966579343)) (node (lf 9371806279240076607646) (lf 88520081457164) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 6567806580245934718990) (lf 14832738461) (lf 14832738461)) (lf 3326231))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221903) (lf 1144050655733727352) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432139) (lf 15973228654) (lf 14027432139) (lf 14027432139)) (node (lf 69826438094895) (lf 108863597101106) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863536651) (lf 756694357259911184) (lf 43433863536651) (lf 43433863536651)) (node (lf 1098981675520925874) (lf 9372080982320913285148) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1728595) (lf 1157555959674814538) (lf 1728595) (lf 1728595)) (node (lf 1144050661371822294) (lf 8781541989675883348018) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 30238650327059) (lf 900809546275553310) (lf 30238650327059) (lf 30238650327059)) (node (lf 138001528610987) (lf 8043708259921224646714) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 9224443968341068857352) (lf 16711885001) (lf 16711885001)) (lf 140204310388959)) (node (node (lf 1324083581899038726) (lf 927848737836482614) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1515697) (lf 1107974028415385612) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 9224443971639603740686) (lf 17114587355) (lf 17114587355)) (lf 3490079))) (node (node (node (lf 110512261111941) (lf 3260783) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959233624260750) (lf 6420241635954756255760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104501263) (lf 1157533967026012198) (lf 52232104501263) (lf 52232104501263)) (node (lf 1657395039200723024) (lf 135253487173706) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 927828394321764486) (lf 1134996725959720976) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135801968418983) (lf 9372062974519473537064) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368595) (lf 76974940848136) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812229816) (lf 1126034060818202698) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878685320454280) (lf 837761900606865448) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 9150548944137946316878) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 9076545758776975998988) (lf 14832853203) (lf 14832853203)) (lf 3162371)) (node (node (lf 11879653543) (lf 1116994973108994106) (lf 11879653543) (lf 11879653543)) (node (lf 696397) (lf 1157540562485264398) (lf 696397) (lf 696397)) (node (lf 1810641) (lf 945847186716147734) (lf 1810641) (lf 1810641)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 981897981551394894) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 4899528713) (lf 111061479538710) (lf 4899528713) (lf 4899528713)) (node (lf 16644964520) (lf 1107994367903711254) (lf 16644964520) (lf 16644964520))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 7600770210677578252312) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 134151828414506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 1098976176753754150) (lf 16309182643) (lf 16309182643))) (node (node (lf 6493974569610265067656) (lf 1080953530968047640) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639145) (lf 9371873826633658515502) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 1125974681820774408) (lf 122609976631495) (lf 122609976631495)) (lf 9372081034554964132026)) (node (node (lf 14832345229) (lf 1144008874291871788) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 88519813021704) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 111060204470286) (lf 6241820701) (lf 6241820701)) (lf 3326221))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 34637770743847) (lf 1144031964036055126) (lf 34637770743847) (lf 34637770743847)) (node (lf 1486237360290619402) (lf 11946696754) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16980517037) (lf 130853024677926) (lf 16980517037) (lf 16980517037))) (node (node (lf 774704907479523460) (lf 3506557) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1089973376486105250) (lf 7379472334386467536924) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 7583965201) (lf 909835987185123398) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 8781451913285289263146) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116558702772356) (lf 1080953531236483100) (lf 116558702772356) (lf 116558702772356)) (node (lf 11585104751533025091634) (lf 9298086854736732602422) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901717) (lf 8781397851398063046664) (lf 8120901717) (lf 8120901717)) (lf 69827243728959)) (node (node (lf 270365) (lf 900818892459933748) (lf 270365) (lf 270365)) (node (lf 466993) (lf 747686058225090572) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 7305712371992677990414) (lf 6376087639) (lf 6376087639)) (lf 3473689))) (node (node (node (lf 79790579942186610048679940) (lf 3391835) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015105904783) (lf 6420151563962208682000) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980237) (lf 1999009) (lf 13758980237) (lf 13758980237)) (node (lf 1648386740299874350) (lf 16376021042) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 81605370723237347941498886) (lf 819744752043212816) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 8855220868584682405918) (lf 31339772698647) (lf 31339772698647)) (node (lf 1522266157712302098) (lf 1157562556744679498) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1144050111280234678) (lf 9076743938051301589042) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47832447049751) (lf 954870333990141982) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845856947) (lf 8043744288718243676218) (lf 16845856947) (lf 16845856947)) (node (lf 1794139) (lf 9395421196) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 96218610196615) (lf 981884785264377910) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105521) (lf 9530515470) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 11945787414) (lf 14967038111) (lf 14967038111)) (lf 3260711))) (node (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 8855220860888101011472) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 1157540564095877158) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974511) (lf 135254024044626) (lf 1974511) (lf 1974511))) (node (node (lf 1187857) (lf 734173610880778264) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311026) (lf 7527172396562072010796) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16443449557) (lf 639585915353808904) (lf 16443449557) (lf 16443449557)) (node (lf 68727731871803) (lf 1108019664724607086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14698373279) (lf 927848736896958504) (lf 14698373279) (lf 14698373279)) (node (lf 12685107357) (lf 9298140911126400680014) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 9076707888363561631756) (lf 138003676356819) (lf 138003676356819)) (lf 3252619)) (node (node (lf 11879653513) (lf 927851485340483656) (lf 11879653513) (lf 11879653513)) (node (lf 1459212463857270788) (lf 134151224279054) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 2105561) (lf 1125991174495322134) (lf 2105561) (lf 2105561)) (lf 3309875)))) (node (node (node (node (lf 73733) (lf 3227975) (lf 73733) (lf 73733)) (node (lf 97318390292621) (lf 1144027565989544014) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 141303216979990) (lf 14564270279) (lf 14564270279)) (node (lf 1958123) (lf 1108000964973576214) (lf 1958123) (lf 1958123))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 9371729699350954491928) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 1157562554597195818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028021) (lf 9076689888258703278118) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252833928) (lf 756694358065217564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622745) (lf 9371927869829187059758) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 108860778528776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1711438235534573660)) (node (node (lf 14832607389) (lf 900815593925050414) (lf 14832607389) (lf 14832607389)) (node (lf 12819325087) (lf 747686057956655112) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 135249460641806) (lf 14832853205) (lf 14832853205)) (lf 3375377))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 1135026963804553306) (lf 61026049810447) (lf 61026049810447)) (node (lf 981897982156300482) (lf 13288611910) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 138554573144236) (lf 97867943788586) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 169328817668149) (lf 7896026204447548293148) (lf 169328817668149) (lf 169328817668149)) (node (lf 14027448465) (lf 1071965573770756166) (lf 14027448465) (lf 14027448465)) (node (lf 1684415537855774774) (lf 7748524317148222898218) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 17044108140563) (lf 1144003926019784732) (lf 17044108140563) (lf 17044108140563)) (node (lf 138001394393267) (lf 9298122883533751631926) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 6567806576947399835656) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186097745982)) (node (node (lf 1319069) (lf 963869287243235380) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 801717708143345676) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 7748524301755060109326) (lf 6376054863) (lf 6376054863)) (lf 3391773))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 131404458746023) (lf 5829873768000938803216) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 17248993398) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 115462009143366) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113809185431687) (lf 927831143100301328) (lf 113809185431687) (lf 113809185431687)) (node (lf 65424633258007) (lf 9371765731446508404766) (lf 65424633258007) (lf 65424633258007)) (node (lf 981902380739748034) (lf 1108000967859552338) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1693423836756377656) (lf 9076707920249398837318) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 84023517546408279781031942) (lf 1080953531370700830) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124085) (lf 9371873840927309676616) (lf 4094124085) (lf 4094124085)) (node (lf 52232909905995) (lf 97865930522636) (lf 52232909905995) (lf 52232909905995)) (lf 1056895)) (node (node (lf 819747502366670982) (lf 1144014371850010678) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663171) (lf 765700456868823054) (lf 1663171) (lf 1663171)) (node (lf 9371950412022486253726) (lf 15972810774) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457321))) (node (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703085) (lf 9371765723749927010320) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1107976778603741222) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974481) (lf 137454926381166) (lf 1974481) (lf 1974481))) (node (node (lf 82209907429036952849072140) (lf 783715955561054232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 7305550239107557474312) (lf 65426915254343) (lf 65426915254343)) (lf 1702428837122097210)) (node (node (lf 14631256220) (lf 1080956280485314600) (lf 14631256220) (lf 14631256220)) (node (lf 16980091061) (lf 9372062995410194464846) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 765690004797308942) (lf 138003407855819) (lf 138003407855819)) (lf 3326211)) (node (node (lf 32438747504683) (lf 1117002669690388552) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468216364308684806) (lf 1125988427059118094) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 9445732885817342951584) (lf 945849385739436054) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p43341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12cc25b808d165629fc03b811e912b1db43b48adf0c7a18fc3b3876b16922d143ae903b0dbe224c44a889b0f061e143c488af10f61ee45948aa50372059c0268ce514fe40f614284b70ce92ca63b4876716961d74094812716762ca42ca836b0e4940ee189830d154a049c594503986e2167436f8725112640de45888ae99cb17ec1ec83d719c93c6e3b6876b0c2d3396058811e909f14dc2ca86df09d6213c449481790b6205a59cc6970c152cb63b5876d0c29278656f876713be278462d8b018d12182a3fec7fd112e22ca037c06f00312b7e3b5876916022b7c30086a718b52c06311862515eb1db43b485fb0be20f5c1e6822d08ba191256fc6230c3e1894300876b0ed217dc1e9802715be1a946728b011e36063c7df813695bf009c3b3812b02622a943b3876b169214fc18981b90ed22d2c560859d06e206243df87830f66059c026885f0eda2d144ef89e10eba17ec1ec83d700322bd43198b2d017212bc08e85e101be036c59c85c715bd2bd63128af499d733ac64c833319612bd681a808d0ece1dac5a4876916961db43ae8af50c7e0dbc3008c5b0d4a1a9c0958131154a2b040dc83130a7e167436f818d1f42224a81ac7690eda17ec2f883d7079a08b431f86450c461172580c7670eda2d142fd85e907ae0f14323826b093a2c043268b38a06716741b881890f8a1e2445b8724a063072434a8357057140be0448432a05b33242348ce8a0570ccc7adc1251eb540a61ad8180a04f1364424c00d109221c43bc502586ae05e244fc00d00ba1dbc3c6c89f0f193df6097817a8fb71f6c7be8400a0470f5c1e28049008e0992810c2db1ea1407e2b184d6a03b1db43b486250c79406e3b385d90bfd40661c8830107753ffe7fe8ffea02f0a3c0fd50158a621d8c18383910d6a3faa209c3dd0825404e26084269fcf3f9c0c647fb8ebe162c37c85e10ff61cf2808c5e11f461fee45d885c857f1e0c3fd82be9fd70eec7f5880aa01f152409d500d837e0ddc1cd83da9dfb0f3c1df8efc952703240638a92a0171a1c30550038976400a804c81d0801401e2f485eb07b540162d3845ca0073fdc2134a9d8872126254bca97018a2a72800c80907753ffe0f081fa9fbb3f741dd4ffd838a07ea7fdc6d50da2181c3478019081214827fcc6850da13fde1ee840700313fd60f782fa9fe71a343674ff186660aa27f7c78b10d13fb60ea82f295df1d7c3b18aee9fd71b747f4c78511293f9e2f087bf1162217a7f2c8b10fd9213e458884e90cb1e2443285e09fc739942828e769fc3179424c4fdf86021adc1dd8fa31fbb201c45dc8bd11751ea645187a89fb70afc1dd87fb116220227ecc6210c850d2e1a582eb0d2a0ae25dacbb517660f6a7ebc28f06f608b2630cc6118c60f6a7eac1c11f7e17dc1ed4fd38d1a182a7e8c62f0c153f3e1bd82ce9f9b0c7409a4fcb86f60a3c1ed4c898c42182a642cc89190a0f6a7e4c74b0cc931966328c6707b53db626c8f6d0f513f1e1918fc29f8b21c43f34fc38a9a3efa797c4331e5e081a7e0c1c10aa205ba7dfc1c102dd1e063c081ce9f7b3db43e94fbb9062211a7dcc85b11513ede06c8fad103d3ed67b784d89f6718c43054fb18c56182a7d7c0d90faa3eb6444879a9f570f7c31884448ee720743b9882f08653ea60e4862f1f511ffe45e87fe9f530d5410b4fa78c4e182a7d2c7430dad1dde3cd87770faa073a206c3dd08191d063af85c50e813e8e3af87409f4322c43df4f9f8eca19cc1dd887d10fe20327cec8b110f13e6e42388a5911222927ccc2c91ad13e5e348860a9f2b21dc41ec8bd10793e4e3eb87ab90e21eaa7c8c23b04822f827aac68f1ea93de67bc83fe9047216c4114f8f886e3e3679782088f031f6c26c878110993e2e043823904113e2601f80ee9f0f20941048f858f021faa7c1c7e90efb00343bdc77d0ef53c8e79183fe9f031e043ed4f7f8fb6100c7bec78110491e6645187989ea33d440e94f7b807a1db43b586150c2e10540f183ff039e3de6411885b0fb13dde0f181d09eeb13647b9cf6f08053dc63b687670cc53dbe40e8f6d91462112418c88910613dae16e82a89ed307247b3c6950c1504ce09980189667193c3258b329ecb0b742818f5a9ec70a9c7ac84d69ec3216c4254f5f90e221225a1c76d0ed61d9c5a48b430c922cd27aec1c70c153d6e26c82a91eb3212c42d87f69eaf00d412081d29eab1dac3b383d3078a0bcc3684f5383a23d463e987730fe20aa25f4c035007a2fa27a7c2db18493d36223863c9e931db43b48f490c793d2e15d82a69e931db43b485fb0be23d223c9c89f0f253d2631f8f47844e11727a2c76b0ed213d43524f4390e21fd27a0c4351e7f00344188f3d91121dd279dc06302393ce6082803f01e13cde78581ce9e6b086431f4b258d6e2c92799c08b08692dfe35a8b7e9e633cb421b4f2f8fd23cb642d88349e57011c00c4f2988d23c9e21b8f2588063c8e78a882e902b227c40a4f218ed61d9c28d86ce9e3f1db43b38b1d163e192421b4f1d85921a9a78dc0230c0a180c78cc03f00313c5e3f482089e2b228c40e47e591121f92789c03d1e1d2dd65bc864b16e93c4629086ce9e1f074c786c7e31e17228c3e94f0988d2100a783c76d0ece09543324f05807a074a781ccd9047631da780c1250242307277fc3d7078a3bf60e281c704c9) (q (ReplayFast.packedGroup 6 0x17dc2f483d3078a05bc0d98aab15d2031c5ca8bf5009e19a40eb8af0971f2a243c184a90ece1da45c48a8b050a06ec3ae83d90bd20f1402681b315d2031c3398101171b22043d3c8670f4d2e261ec85fb07ae3cea544c00f0ed21d9c52887830ed617dc2f483d7078a191c3268b2704da40e40ec804915562d2c7fd8a8896cb17ec2f48407093d2cee14284b701fd2b060a4852717152a963b587670d9d2a262938a4a830b1da43b38a53151206145608b3b15492a261eb83d3151201240218b4583f63c6a544c76716ca1dac2fb85e9168a3d147888a8896cb1a243458685151317a42fb8b650a3e1da43b383d3078a2a225b2c7690ece0f642f483c5171d06163b587690ece0f642f483c5168a06145c686a50d121a145c78b8895132d9417b8ae91696414c5444b8d95821da43b38a5114a618cc30584f5030a2d143b4876707b217a41e28685171a2e3e0238b65171d2e3634284f5030a2d145c4c7690ece2e245b28ae897130f642f483c520a23c720c2c185115e1da43b38a5114a600640128f1c830b2b0422b8184959f04cc35241858f061d9c3b48ac101622a2c25b8285016a2b3c0468a5114a60f642f483c520862e245c68b81030a2e3e0d98ae8971b1db43b585fb0bd212642038614971300fc3d2c0471e3906160dd80c70b8e03fc3cf87a5117a21fc3e387c303520ec40c24b7d915e0f7459d4b658ed21d9c3b58b910bee17a41e983c50a460bdc5c583b70d6a055c6124b3b8ed21d9c3ae818f2086294449f8b23836e40ca457c8af15822a962fd85f108ba188c82b4a4b8ed21d9c81f8a4b171522be1eb83cd045a0f742fd85f1038e2b0400c88af08ba18cc5524ae7916e1f1643387c4959b32cc7ad8ce0954b071c1ee85f70bd22a947d585810826148c554c6850c152a962f483d9078a121c21c81b302f52a2681f8b8b1556292e0a68c24901340dc404478b87ba182a3c2c78b0fa11e0e3b68767149629243c280250f061e2602180188f071d9c3b68785004a292452580190ece1dac3b68b8d0f122b343c19041155206e43c2804d0eba14fc83086af0bee17a41e983c500820bec2938b888f071e143c183d90ece1db42fd85e907ae0f14552803f0082010c08d8bf9167630840d98a8915ce031c0628b7d1646099424c83530b020602552c7670eda1e14012904c8f7f188438b47858f061efc3c28bcc8f7f1d9c3b68789159a29245259041115e3c7400c87670eda2aa42fd83d707b21e0c08f87bf151122be3b58769025a04bc35647858f0a1d9c3b685fb07ae0f643c1811f151217c43c48acd149617dc5d580f917f222bc554805116ca2a94007845d084e188c243844502e603ba552c7670eda1e145248a4b19620062457c5f707a63efa3c2c3d70f0641bc1e688ae831306dc0c444eb8f0a13aa0c4c167154a0622428c22d0c7d1e263b487670eda2e3c1b8859d036e06243e28789116e1da43b3876d20d513ae42884eaa0df1db43b48644a0db06dc0c4506b971e0dc42ce875d0e4941a61b8859d20cf06dc0c64b8997121ad41db50658ed61d9c17786910da11f7e43f87de9ff31dac3b38ff8a0c7225c3da480b90160eea7fbc61f0cc5337630f866483af1db43b383d7078a075c132826d0c56198a3dfc00f0eda1d9c524876b0bd20f641e2804703662b9c3df861517123fdc0a48b7d018e2f4a3c1c7670eda1da45c787830b3a418a658c5f7008e00fc8098b2c8f071d9c3b5876d171a337455483130a7e1d7436f87670eda337455481b9011a1da45c7878311251efe3b687670bf60f641eb840b008610245be811d16ca2a2402880c717291e0e3c187bf1962418e0c78acca09b292452580189fab08fc63d4cdd87ae0f4c1e683c51faa008c3b687671492292c3b5904d003130866618c210eda1d9c2fb85e919ba14842828b88a0c30c4c36d816720bf226c3dcc8670f71417613c8674a0b7011400c4cb186e2063259dccb118fa0f4c1e28c2105e62cea82cc76d0ed61da435286010c7d415e3b687690c7d415608284988f0f1e1c3d250538bee17a41ec83d3078a3efc828c03f0365413e3c58858a09b019c032861ca09721dc824c8bd0f8d3e7635f87f1110b228c4424ac19f3a1da43b5876d15821a927cec76d0ed23e74301863c8ffb13547ac82a4857b1ff415e50478ed61d9c3684f9d9f3a1db43b48adf0c7a1814099504587a60f141794b458ed61da45a25043804e0062820c76b0ed204a409386aca07f1dac3b4876717221ad45c5503b82621a9281cc3d707a60f341e280411fa93e767ce903900923c7281cc76d0ed60f5c1e981fb0c2d3e763b6876b1f3a18527a7ccb31e9e32027cec76d0ed601a430b4f1d8eda1dac2fd85f71e0f109c30a4ce58eda1dac5a4c1f50c2d2d163458f1c96770b6c1db47ed84fe0dbc10e86751f3a1fb2595c62b1e0d2ca617a8aed85ba0eda56fc76d0ed61da43538ac18c0218f2552c7bf11621eca53fc1b70b3a0dc439288b70f121f140c549e18f0e21f2457d01d045920a644c887f10512256413889710f51f863c587e0876f1d9c3b58b490ed217dc2f885e913c20edc29885370a7e2d0459d8aa509f604ac35386850a450ede3b3876b16921db45a2876916961d742fd83d907ae225456081b70b3a0dc481c8725076e0c4418988af116e2bb455287830f1221e43e28675031a) (ReplayFast.packedGroup 6 0xed480e47d38bf61d9c3b6862b0cc617a4332825b093208bc22f8b2b07a60f145f4904f05ea41447bd8cc71992328c16e81d30fb21f4c42d88a310961fc45a385810f4a330a5a3c2dd076e1dac3b48cbd024a3dac5aa86f509b21ac45a350518ed21d9c1ac85850e2d413e3b3876d0c56199412d85fb0cc617a424c83df045e117c0e3860b1ef61a2c661504d85a213f45c04faf9f5e074a3cec85b0f3941062868402a0331a447884b7f8ed21d9c34a901895bb2b740638a7c95cb32041208ce6950b2b940628a84966b1dac3b38b3516fe0eda59ac6b10d6e2cd25c1ccd319da2e0c64e503f87b217ec1eb811d0046046a3bac775001940268048b8090a7210443f8852962716042224afb95f61dac3b38b170d662c4a804c6b11669222e20186bd104221c6438888a914f21c44534fd594f2031c56c4b6f96de2dca7a7cf4f19cd2d3657e8b4d19d13d1606083c507ae09b42f485fb093e17dc28f8f2f184a11c457e4cb9999240246764c95a07e32025b8ccb91e8a33025a6c7690ece2dcc5b886f506a62d32633cc670472090464a4c679faa319a81fcc6f0a0631da81cc40320673c543f14cb988da11c465c501986aa1c5260acc6f05c63052804c50319c53fee1a982169ef317a42fd80c1093e33a46608ccf1e9e11ac5ad4f4f9982140c66c4f4588d6333a5d5cbab18013cf61ac871496d7192c3248b80960f1db43b38b0696b71da43b38b7116e61bcc5b54b59807a3de47824b578ed21d9c5ab8b5516b61bcc5ac4f219e42100a610cc21103d21b6444886c96eb1db43b38ce719a63384234856316e93cee79f843696f31cd43804b7596ea2c425abc7690ece2de45ab4cb383a61dee006877b0fb12e0601e8b80984b0f141e982f50ed233a463d8ce7195a336416e8503076e2cfc37a86f31eb5307e1e283d305ea2e2c1db876919d231ec6568c1f183a00f40908b3f0dea3d42587c3c507a60bd45c583b70ed233b46738c8119663094669803d024211a458786f5166d3cbe1e283d305ea33046648cc718de2bb46514f21903e3c1e39a8c21911221b432b4c1d99ce143460f4be597ca30846634be5983a2f92587c76d1e0d2bf63b6876715fa2c3a783cf5116660eda658c22f1ea12dbe59786b316dd2e1e3b6876b170e1acc59e4c21997a141c60a4c1d8a06143460e4c198a0a00ec5cc4b8b9716302c7a782df18d52f96670850518492f664118402979b1c047cd84d897570f141e982f517ea2f745fe8be515db1cd457647eb8fd61c0440288aa9733100c5c8c00d103a228c3b84b8f914640225c5cf4f05ba0b8c6074b8585ba3d42594cc9d07ae0f141e983cd18ca2ca46424b1b99a632e43b385f70bd23064293850d16352c0e58186f516412e0e04587690ece2c5c58a86f50de63e3a5b6c7350cad1f1e3b587670f8d2bf65b9864b16d91f1e3e38b830d661ac457e4b838ece1dac3e383b70d6a2c6a435c8a310d52e067bf81d296f32e0c37a8b8496ef0bec15c4b5f8d6e1c025aac6f90dee06125a9cb4f16f21bd45bb4b4f8ed21d9c5a78b550de62d4a582c08b1e5d2b5e3b38185163e1bdc5824a778c9229dc0638ad696bb0b440e94b258c9e19343c14a7594ea2a0c0688a68960f2c1c5af864b16b920ae06c800d1e7a1e6a3ddc82b0f752c6632a84331e5a21ca57fc5cf0eb52a762ea851e8f8f2bfc5928b1882df0f840c084e50bae06ca032c06502dd1ef6265829902390ed625c8a9c831706a43e388bd0f3e1ef407f83b503152d9e26085a10bfd2d963b28672969707040d94b278992046a578c6a30b521cc2574c3710e452aae82487b09517150c2e984bb0bfd202630f866a8fa31834307807c8f6b0dac3b08273203220243da4567834e159c82787d094a714cc0a48162831b06ec04c859b031929460db836d012e06323dac7610b2a1c923d2c68907c213d427146dd80e203b20c2c1850f4a00fc3b487670db91e963b387690bf60f5c1ec87a5023e2a2c0dd876b172217dc1e9816f15560c4c29f8a51112e1ed45298b6700a2059a529c76b0eda185c2fd87a50bee109c0c28ae9008e17ec1eb83d9023e17c41e981fb04a603c4243845d203929463b387690bf60f5c1ec87a5023e2a2c3c1875d10f640f23d2c7690ece294452990430f4a0612574c1850eda1dac2fd85f715d200fc0238f0695d340d43b4876714a2294c8214aa58d1a1c52525c7db03a1075e1298216830b2f640eb83d90bee0f4c596842102de1d9c3b485fb07ae0f640eb8b2d0842047454581850bee17c42f483d3079a0f145558aa516ca13ec0278b8f15e20b3c0fd90650366148c5748a4b018a2d2c0ea8b26954b1da43b38aab0ece1da42fd83d707b2075c5968421023a2a2c2f483d3078a06cc57480c5018e2c9c5c0840517162a940a48a4b17322d2c02782fb03aa2bc25c7c7670ed2075c59684210bf60f5c1ec811d151606145d580f9179a2e26013813a954b1a3c5524b65830a2eaa560c68f1e41075e0eb8f1c9057204c41541d78ed21d9c0eb86dd94a2294c188c0250031075e59681d7080e2a240eb8b650c8e101c3c187670ed22e2454584b7050a06ec3b58b910eba0f642fb85e9078a0134034806703662bc45558ae9062214fc339887d10fe22643db86dd02ca1abc5604a898bf617dc21341d78ed21d9c5c08b8f15122e24545876d07b2))) (q (ReplayFast.packedGroup 6 0x77a0f0c1c503c1076e0e281da8eb71d9c3ad46ef8ed61bba15ac1c905690ace0e482b2856f072415b4215838e085210bc1c7042d084e0e382128eb31d9c3ac47578ece1d5a3aac7670ea91d4e3b387528e631da439847bd83861ef23eec8970fb91cde1548737040d1f4e1dd85e11fde20423e3c80707751e6e1dd881310211d7615482090e6f3f143fa471789261ab602384128ce7139c2ab84d688c3140c2b18461000e0024250c43709373eec26c44618a06158c230800b1ee9118628185631e4d09be0928f6484d3090411f8e88848712842f3849a83b309a41e0826e80df18940ec806f0d1e0f847ae416f838e3c62037c1d907c2071c7dc8b3f03b20f840b781c700de3cbc34b84610c1501be0ec83e102de17ec2f482430c6201bc24f8b1280df090c0ec8581048607641f086310886071c3b6876b0bee185430b806f2025137659a8b250f8d090e312824288c318040e383d3078a0d4c5bb42438bf605bc2f4849703b20f840e383d7078a090c13686ad17562dc4230867309ba05bc2fd85e9092e0f141e982430d5a0bd45d58b710e6d19ce01b83c507a60bd43b487670ce61c5c39b84fd08062074451882f0eba334c5728089162e3c7c3798b148ebb0f8457d8241160231f239bcb3519022b947bd4717909631ea339c769076e2cdc3798b3088c30f141e982f51665090e2fd816f0bd2125c0fe85f70d5a149c38b8ccf19ce33a41e283d305ea31ec42583b70e6e03043ae8b35183e30742308b8704f219cc1218877117a1fba38bc3c507a60bd45878b8b166a0edc234873519ad1ab659c81d983b218bc356835915491ab659f85f70bd2147c0ec862f16fe05bc2fd83d3078a0bd43568cc11946331c63782dd076e414424b8b35168619243588b868d5b1ab40ec85850c5e1da43b387168d5b07643178b7f0de21db43b58f55007a185430b841503c62f945c58a4a83b32cfc3cd8b3f02de07646648cc1198e1cd466383d3078a0bec60a83b683b31dac3b385f70bd21f4c3008f1103b10f6601e8a4a83b31ab43e9863115fa0f640ec4afd82de1ab43e98631167a31dc2fb85e90a3e17c42c385fb092e0f5c1e2826d15fa325465c8f7b16ea09042818bee8d5b17a43e9876b0c021d9c2fb8f110ed61db430b8b1b0bee17a428f85f10fa618c42c385fb02de125c35647d3967e1f4a58dc1f51e392b3609284d48fa72b343cdc7d30f3507662f485fb02de127c2fb851f038e2cf463b8b1b19c632d46768cb919ae30040928b3515fa285401b808903b22d445cc4b1b82de2cf42f885e90b0e17dc28f8be5163521f625b85e110c621fc43e903c959b2b3459fc76d0ed617ec2fb861519ca109a1ecc5e907b217c41e2858706a606cc0c04b3d8be217a42c385f70a3e339c7bc8bf4959b17a40b78acd0bee147c59e8c2517563d142388c9504823dea59ecacd02de0f141eb826d15db071c7fd4acd969a17dc2f4851f02de1db41e983c515da309417a8acd190632d46768cb905ba0edc5b58b3c959b2bb40b785f70bd2147c61283c507a60bd42fb85e90a3e1da45c58be5076e2cfc39a86f50de62b32576caed07be071c3b6876b07a60d4c10a86150c2e405c037c03f00dd2bb65768b4d83ae0d4c5f44aed8be217a42c385fb02de125c2fb851f0d5b0f4c1e286ad184a0bd45768b33990632d467682dd16652bb61e283d305ea2dec5a6846919a62bb46534b4d8bee17a428f8be516b51ab62f885e90b0e17ec0b784970bee147c0e38b5316aa32e466b902d06a62d3450a86ac96ab17c42f485870bf605bc24b85f70a3e2d54666846906a62d3a666ccd30a0633325a9c5f10bd2161c2fb851f02de33a47a78b52a033094c02280f483af071c0eb500987be11140bb80f49f7318bc5b74f558bf605bc2f48497038e17dc1e983c518f632046398c8308d218bc5bf82f5166a147c1f08b6f8d26182a59acb350ed61d9c5b74b3987c2071c59c4cc3806e3c9a41ac7011f7220d265ec1c70c4a089c10a4c7796e211a45f544dd89ba182a635c03708e23dd25f4c3d3078a0bdc5ab4b1b8bf605bc2f4849716b62dc4592846917d6334c129873516352dee2f885e90de2161c2fb851f192a31cc2348b5a8ef31de40064b57838e094c02281e096ab17c42f486f10b0e2d4e1a98b5696670edc674876d0ed617ec2f4849719ae2ccc816900896a3006c00c4aa58ed21d9c5524b4f969e2d545a84b2b8f061db43b48b2a96a31da43b38b5296572d4437a8b7a909732b416e8ce68d5b0f4c1e2818102fe039c00c82fb025a0aca0b7c76d0ece17ec2f48b2b0c56198c332825b09321ab40b7884b0f352ee607c80d682df0f641e28f550d1e16041a9816e968f3c543f8484b8d5a1f4e3b587670bee17a480c479b8ed61d9c2fb85e907a60f1417985210da91ab62fd87670eda18ac33185e90cca096c24c83df08be2cac3b587d317ba31bc01b86ad0b02110c30a841507fe207c444879b20ae08bc105818102fe068405a8bb901020362356cb2b0fa631bc3b3876d0c56199412d8bdd006e17ec33185e909320f7c22f81c70ed231dc64a8403103a228c3f88845109631ac09284d909aa155c27386ad0e2f0d6438b46ad98ee31ac092876b0ed2320c5aa82a705761ab434c860a90971d9c3b6862b0cc6199412d8b2b0fa632542fb85e90a3e2dfc1a98c8316ae) (q (ReplayFast.packedGroup 6 0x10dc5928f1e9f23022c2194f1b810a10ca660c359042d327e21c858698cf319c62d40a38102028a3cac0810f2932661eb83d3079a0f147c890b918c92fe664c823f17f1327664f8735193931ee059801898cf1db43b486010c7e18f42fd85f10bd20f341e286870d161a24633845d0b0e089c1ad8a9697172e2c1db4c678ed21db4300863d08ae22243b6876b07ae0f4c78d8615084222bc02481fa97eb33746294b718eda1dac2028614911342c444490b69513158c5934889911233748588cc1167e31ec5b88bf50ed61db430a85fb0bd2125c79c8a8896e301bc5b88c66911342c444490b698cf319c7bd50b9847e08ec5ee50b780de2bd2444c76b0eda185485885fb19ba17a424b806f15123ce485b8f911112310285bcb3f185522263b5876d0c2e0f5c1e981cb1ef607ec79c8888a16b278446148518eda1da41eb83cd0c0a2142585c62308ae1102584c04103b92c1e3b68767160e2c945848649161542ce0418204a163188c037876d0ed20f5c1e6863f0c7a115c1164cdd8eda1d9c66e50af8c461102856c6610eb542ae2a28614a15301240f050a78a92150420650a58d26160c27150a397220ffa850c4150c31427e18c82f4a13b03d4077828b023d426e36c86bc9a9700bc6a54b37845e2cda84cc46908653fee7fd881e9e1f002478750978bb2125a84ac1ad04ba03d23cbc0a50f2e20da849c3650e4640dc80050919f06081a847c5830f49423627e908b8b063f12844c2df02420aa2843c3e1003142162c1871a978f0dec14383da978b2f1c5e283da9f93189c12f8fc8a1073e0c102508190e21f5a83fcfe90dbd41f60d0815ea0f700e40e84ccf8246141c1718ccea0f3140c6125077897a103a7eecfdd0e7d41d6418843496a308645a850738cce41c614c80f0a0df105427e84109993332441b506b85a20aa2830c01f1a314176234887ea0a7007c01687749eab00c47aa5051845e0822827cf430ef141061d1826aa07b1c6438a83a7149540b6011807ea03b0c6c377501788fa401620d840e9ff71f9410342fd93a60be617e83bf05f13fbe2ab84471e65159e2de85669fdb13cc2714fdf85ba342a7e5c55709fa3f122bbc6190c2a0c94377456d8ada15dc2ff4fc58d2613927dcc107016d3de60f981dc95fb063c0138a9702f604dc09e834506a206f457e4b27964e13627b2c04907ba3d3a7aac02b1b293d3e0e290428ee711a43b98f089e8b0d5c54b4f2f886e3c9e7dd84d69e4b1ccc35f4f1d80621002788c24d19db07bc0ee4ce986562a5a673c17b037e065c2ff4ce59f7610da671c79d0fd1335e42484d4999f00e40af4ccd85c600e40e94cc99f0a0812663c3130fa532e611f8204996b011c6bd4ca781b606ca651c2e303a532563d4815e9907063c0bc4c819fd2230263ec7cf100531de11c803503a531be7878204984b00f42004c1f9082217a60ec6190c2a0c9460ac5450ddd3006400900097df0cac0bc4be986560b4415c4be58d2a0724313878a975708e41024b6b96aa2daa5c7c03708d63c942194b8782ba1eac3bc4b7f8efa1fdc1524b7b906e10ca5bbc1e103ba06b45bac31705ed2d561a28b5496d71a1c313871b0e321d2c39583da96b7131408e4b5586a20f6a5a9c55302752d4619582069127224c81b8722969b0e940d940a381f2028a5a5c03b08012d0e2ab8a96967b007c6824b3b85922bc259cc5030a0e376259bc2d103c12cd61689030966710dc598c4fd08be104a593cfbb1e652c6e016877c961f09840ee4aff8d0e1ca438c4795805603e400e87750f2a028a57ec31f07b52bee195820895e31a541ab82b695d32d1c2004ae5971e1dc253bc03714ed2a5e0c7817e95271ccc35c4a7788d6100a529c6bf09b21ccc2ab871a831706dc0c548bd872a3f7a2b3c1b50acd22c60db8fe68ff70e3c3fd48a38c9e29da44bc76320c122263238c7690ff00ec82047ed8ec21fb2427c761109d21a65498a9680cb0c8c03248678372294a431c76115d121863b2905c90b70c747e54805862e3fb236fc7630dbd061e0db81868e7b1d7c39e473f8ebe1cfa39dc75f0e7503ee0dd80fa81fb06ec07e46db8ec61b6a390c7610e41040e0dd810281ff06ec07f46718eca19c2337c7650cdd19d63b2867482cf06e40b341638372058a0b2c1b902c91c963b087248e3f1d8438f47238ec21c8a3e7c8670f9d1dfe402877e8ff320143fc47af900a1eba3cbc8050f2d1eb642d87ac8f23216c3c8484190fe210241dc87f1075209e44b882690af22c442b4839916220e2400c8b11001215645e88548f2b22243ca478f91461e3a2f0c8690bc1217e43185e090bb21842f0480f90be1782406c85d0bc10eee40783ba8edf20341dd400d8ede00323bfc77f00191dc63b8800c834b06d40d241a7836a069a0d4c1b50351068e0da81a2820306ec08041ab836a06aa552c5d716950ed62e683b494971d9c57f484b8ed22bc240ec1c3164d204e0dd8b3a90231d9481e48078a92404a3fac31d202d1fbe2609004869707141a5411f8386047a08cc1c30231045e0e18116823b070c08e411b8386046a220c3df088106ce0de81b28423071c108420f838e083a270c3e109c1137e1f084de88230f74208440f87ba103a271c3e109c513961f084e4888b0f7c22241dd838a077221fc3df087d110e1ef84428573072415c41df838a) (ReplayFast.packedGroup 6 0x26404e8a7094c72adc04d8a62981f0a6408f419b8336302e013813497fb09542f44bf984260e7410a4bf58cee2f845f5c3ab0cc52f8633b866697bb16842d384e297a702fc05c829102392f1e09e8137063e3efa5cec61f08b62e5633b8640971707cc17481de80df01bc5e34afd80de2bf25b5c06f16d52e0e0378ce68adb01bc2b64b5580de2d525b3c06f16cd2a2e0378a8a90b701bc42d4b7d80de40322ffc06f0bfd0f6e03783da96e308841094b6380de084c0ee81e104420c5c1ed4b4f806e0ffa5a2c55708be111259fc3990e7d2ad62e483990fa52a4655a814715212abe557814915192cb63498462965722ec39f4b298b0605ea592c0c7018a228a590c6050c122c7e38981770e292c76082807a962f18bc1ac8214962b22dc588c7c520d92c1e833881316071e1c3e14af5845e1d7244cc3130a7e1b6c5b289e111312b7e16d80391ea12b66011908695af18bc6604acf86661d72444c04903bd221e0c780be902f021c06b47ed804e063c09e47eb8e6a2f323c1c03f210d1db602080188ed71604221476999c603623b3c0ab023d1ae623580371e4640ba2f0c0490821118e0e38fd087af06dc1b6809d1fcd0f4e3c285e0879b1cd435c43c585ba2e020c2c08b1f1a3e4203ac7870f9901be0378415165901be56b8075045e0f5c1e2806f167e099c3b3845f18563dec620406f95ae221c567876b0eda185c03a81d50c2a108481a808d00de08bc3b483d707a60f341e28c3318922e7462d808b003e3fe462f88170fd221cc10282190c7e187c3108c5318c21fac39a84630f061fb40c24817888e01d4444902307ba205c1fb84e718f64162567cc5b15ae01d43b4876d0c7a18043b5888920460f745678ade95af18940378f489583022c7c74a9f824a3d8a451c08b11451d9e3b687671fed2a161ac8cbc915f187c30548a3999210ca443c0750eda1d9c1eb83c504ce099430f888691131db43b383d7078a18140e28eff04ce221e24986628fd7314c62f8b6d18c501be0378c5a84d71fac104406f8c461db43b483d7079a415c31e845704d601bc116485185ee077a135c62304d63dc43b4876d0c7a115c03a88af07ae0f14023804904d909ae31187690eda18f422b807507ae0f14135806f090a121c1368049115d09ae03a83d7078a42c4242848704d51e2631184870bf7161422240758bf601d43118c6711120f743b687690c1618f422b88508bf701d43118c6711120f747ae431180860c4203acc6711120f7403a85f1838e189430545e98c4a089c109407587ae0f4c2f88b450ece1da463380750c421c5438985e902ee2bd42f88bf511120f7466e876d0bf6010c01180190c7a18fc05880ed093a32644d185f7936619244d645f180ea1884633888909bb0f740e2860a80eb01d463143b788be3ce203accdd18a61bc44448cdd0eda1da42fd85f10bd20f1459481c900ea1cd41db8047009212742fb81b31932137432488a316422ff43798ac10b0e2c7226ec6f10ed217c42f48b83162a2b04379858716210ede59484dd0f12326483283b68f13222403a85fb19ba17a426e849d0f122ca40e485f70e6a1bc43b687690be2221c3248b210de62c742c381771582228c5fe4887911217ec66e85e909ba127459480750e6a07243788c6717062bd482382ef163d1e2639a86f10be217a43c488870c922d3c5c18ac10b0d221e3b6876916051e26592864b1655137659481c918ce22241ee876b0ece00643c480f1076e2dc436743b780ea1cd462f407596520724633888919ba2b5c26e8075008e421c1db878995ea1db43b48b8a876f2b5c4448cdd18ce2ca426e8075008e03b4078817716e2139203acac1078a0cac0e485fb0bd212740d98075055642a41db85f7110e2f745fe82e317a517de1ee85fb07ae047481f878880eb17a41e281b30bf60f5c1e982b505a20bec02481dd081e104c27e85f7110e01d408e48878ece221c7ea8b16910f1d9c5928a848bef1dac3b48be117fa2fac04586bf110e1f9410486a717f113761e28b2918ce222466e876b0ece17ec2fb85e907ae0f4c26e8b63008e010c024849d03663efc08e82fb19321b3c58b8ad9153e29e420480c7160e01445ca4b6383922d8c44444dd8bd2319c3b587670bee1b442918c6716521dac3b386d1111242a40e48cdd09ba011c57a8b1f87ba0f5c1e9801900462d1226ec5f10de217a42c387670bf6127464c84dd163e334c2b18ce095af2ca463382b916522b5c0e48b7c971702a4055864496fb22240248b6387ba410c57a4b2790222e344094ad795ae0f4c1e282fa95af30cc5948cdd0de2319c444876b0ece17c42f48ac10d9e0bbc2c384fd15ae2c9411d8f03169e31cc6058563080a048c59383e516c52ca6378888916fa303c64e8b2921522e2c57a4c0f878a0f341e983d716fa321464786f118ce22243b587690ece2b0482386cf19260b4427e8563024a3d6c26c884d0ff20a9415d8caa96fb1bc444485f10bd22df46078c5e99b33cc43f44c0f9582161c6078c4897170f741e983c505ea01247a74b7d8d5e1cd462d8b7d208a2e2a5bec88900922df2655c6a719d5303e6338889208e1d9c3b586cf09fa0b445608cdd0eda1da40458c0f19b232ac1998f010eba1cdc1548b2504321fdc3228f2d195b111c7c84c0f8116158c8158cad181e048c26c88471062)))) (q (q (ReplayFast.packedGroup 6 0x6fc27d83cb07a207041678138993706fc0de83cb07863322536c08301022f7a535c1c3037a06fc0e08a6c819f141416d8f5a8187070c0de80cb019e030c5354c91977a02045f14ba1882a2a460f1861a94db2a440478a6c965f070c0de8f8895472cbc5518ba10c62071c1ef911d19b62cbc5518ba118cb18c40e383df1551306e2c08cba965f31945d08aa3038606f45e28081165e32346718581197633ac6548cdf07a20f0c63a82f505ba306a646c1c3037a011c24380ee9837337c2fc85eb038606fc1fc851f1836143455fca7d011e2afa597c58117d92b7656e8b2e98cb2a8c8878ba195462e840418c65178b0f441e583d5078616045e24c65838606fc22b910501712e86551858119212a8e6228aa301122f52575c02701712a8e1e881c3037a06fc1e583d50786002c2ab8aa3181a2bac315825b042e03b4079832b001e0114023845f01722e840428bc1175e2edc5e28ceb186e0b6c15487f1223e3c5443f8bce9743070c0de80ed042e0cac6658cc119d63352575cc0d0bd6070c0de81bf0bfa002c0038ba1092e03cc0779019045e003c57581bd037e02140bc8ceb22352e865518c0d038606f40df800b000e011c0768ce7045e2e840428c65176e2ebc0bc8ceb06564462632c1c3037a06fc66e80bc981b30bc0458c44954706f40df83cb07862a8c6068c17011a32340458c651921323604681bd037e0f2c1e18ccb18cb2ca40bc835b039244148434c17a22e4452606c1c3037a2a8c0768ce71742070c0de8ce701de117c2238557086220bc7858c29038606f4076822f000e074c60282db19d630da5d0c22f037a06fc005800715d731c460b817919d60cac8108ca49547111c0de81bf02f244845518b291996022c6484aa38656011c01f8045001e17ac0e181bd037e0f2c2f983c30aae161c1ad869715d603cc1178c8d0116445405b912317420f0c1ea83d1079631946458c0d0bf217ac0e181c119360bec293850d05c62a8a646c00f038606fc0038c8d18e2445c05b82190406448c3f18cd11e1643e40e94aeb8d2e003c2fc85eb07a2070c0df83c3038244946468ba5196e305c88b80b72246334417d852721f21434551c2b5154629f43fa804f15d5449e37086a6a24b117c0078447038606fc0458431222a3034645882f016e3c5443f8c9b224718cc88f5121837e06f40bc832b008e011400785eb038617f42f9800b0aae33ac1ac858719aa021488d80f308be125c218862b1066447c7a18c3722420aa489182db18d9446e19581c3037e08bc10580b72235448e2f585fd0016117c24b84310c5620bc4198f151e860aa488f912105b621fc63f512198123dac611511f802e005488ec68f0c1533561e183d1008a0bcc02381c3037a002c0038c71196e305c66a8ca505b63d44154822f0fe21fcc0798f15114a117c201887f0e0213f466887330d1e1b5a88dc00b000e2ebc5db9119a0422ef288bc08b01062f0a88acbbb010a3232882c0272209444e831880aa22317241cc81a8a21f070c22b8fd0a21b419c58180fea2171b8430d51098d160ad2827d04f0551441e22f80eea20b0f441e583d507862ed2881c4e7057604e2880c31903bd43fe18e831503bd43f61ed833d05ed43ee2108043081d29b6536814714b943e663882e3182d43de01b846b173143d603f80790a8613242ff50f3802e0a5414480f0a1e30a241468616a1df0a1425b8b64a1db181c35286a906fe0c741ed45298752177432e875a8a4b14a42f28524a1d703141cb81aaa1d30f741ef84bb0931439e18986daa1cb17740d950e38c0243860f081df056a0ae41ce8289063a0b1c1ed50df8a92150420846cd874e1754366875a90970dfc42550dd890e1102334c4130cce19a43138ab6961f011458750db8e4e1c5286cc629091a110286bc50509a93b4e26486189d9f173424f4ecb81ae3eb440f83fe9b73150c2914db79b6e36e423684711d9536e6769846b1d9d36de6dd8db708d236e286ac5cf0e1e1d5a869c63107560e8410b50d18c620e8c1cd8216a19f0eac85650cd8bb2432e1d38756a19317641d08756a18f18c42208fab218b103c20990358b9640d2797c5631e5d430e3158212a183012420750bf808a09840f050bd8092104a85dc56309b142e625c849ca16f17643ac50ad8bb242b2858c563094141962e685d309c93dc612980450c563dc40eb50598b9e1d5a82bc57f1f89411e10b8375042541160fa8b08a07f132c14c85e9023540d62a18b66a04711b421b500d90e221ba7fcc62f04aa33027f3c45d0c813f561128343868608527e8c227004e02ea7c7c6311ef7012410b8f7183ba084c1cd83171dfd3d8e10b8eff04253d761d28f4f8bae06ca7a4c62b04aa3c0c6498f1f873e06ca649c62b19253c0e2ed85dd0cd53c0631882149dff0a3c1ba83da99c701146714ceb837a06fc1a9817899cf070c0de8ce384a603b2670c0870efd3376105817899a706f40df817899930d6c0bc4cab8d2e138264ec63f0c820dfc64cc5ad0e61324e12a8216991f057c20187af104931ee2a08c738ba617fa633c57f0885318e34a82b698c31a5415a4c5f85b604843bd81d098b7198c072866498a71b2480e4c498a82136c2914c418c4e402a619c59d013a30ae8338ae70e450c3618686da830f02640c34ab78baa0e9c366875694e3071c8214a6394c6) (q (ReplayFast.packedGroup 6 0x212426b4b638c4a2d8a663c1b9198d2ad63af8ab495bb049456e48bd8ebe22f243ec76510f93e260dc8f88a1fb0e6c87e50f7811243da3b4c0870ed1317e01c8c5e991f00ec64743d78b360f5a3fdc5bb0ff5450e1c49142a27f06ec89f4f7b9ef642a25c7c089171d225e0dc8896a2430a14890514184f24502106c3750419028e00e80a2a2df189c7e941878b36061a619c36f18653e3e7c790a8963b008c58e4b238ec22c8a7d9c1c71f65322e0228c8aa2db1a5c2724a6d8c4e29b2873c53f21cd45ae0138886a2d3187c5f04f719ee242fa624c5cb18912fd630f8bf49fab18bc7ea4c678c5a319a7d2c68d1f49459e01e81ce96270f84589406583820192431c59d10c520161d18804a2cb18c42214abd875a2af2872c3ad21c9314e2a28c52981f132c60750d5874243528b1c631042d458634b82b8a2bf1a5c15b4fb387be3eca8aec4bf0235456e33b8616868718bc1a1515988e209045c0515787820f3c179515586762a8a8a9c5930899448625b80ff171a44828a8c50d0801453e43687d4a29b1a2c354514b8b461cc28a4c28704c91c1e1bc87070e61451e0dc830b2001451613c8b64a2870d7c180876ea28319345b241d585120e8c0ea82648e23173c3ac420d8e2208341ad51398e0a0f2c2f991390e6144fe1b0827d0f3544f68318164a277167439251398bd60f0c3ac8757226f1a1445751358b1e1c7a856c7190f7e1a3485651338eae44c630f912e9f2f187c7cb512f8cee1992896c68f0a361392895c48d14d544a634881c9115d44962468444a24707247cb5121850a2d9288dc9e10ce92b9e5739066998f14fc66351198e6a1afa88bc62308ae110a88ac68b05920ada882c1210ef92c0e5818102a1f31b8430a502d8dc2185a24dc49b0869408628183c49fd708e44514f9b88da08fc4514f898626337629f8fea96232c441dd4cd5901e3e848364b3f8b922cfa449c8930dbd332e1dd87b902c533263158aa8998b1e1c3b74cc18e6a20d265dcbdb007a20941ff4ca3a1be17fa57fc5a115fd325e19e82b69757021c5d54c918b961482645c25303b931f611f865498f7046c816811c984718c42204c178522047a608c54d09f53036315825b042d3026092902697bf213426c4bdb807a1dfa5e8c089003e2e125e4c4110976104a5e0c383050e08b25ddc6210e351da63b48208975f110c25c8444972f188434387270e312e16015846d1e752b763f98847054e135c15d84e702792afe1a98f00957b17743ab4aaf87be2c4c2c0860109c92a8e12b824707b52a3615b8315057129e625c869317ba1a4c7e28c7b09c529ae314844494bb008c78c484389ae3e6c37f443d8b9a110a061c38d067231f40d440938be606fc0de85eb1546133c04985870186305c1ac817881872a1460640938aae2a8c061809308be002c0038f750a0a3012049caa3012629e45358a5d19d632440e280c3087a0f7c26785f9037a06fc2f981c10016155c0bc832b151a04e427384fb09ae21343fc8aa910862f3c8448bae951b06fc0de8179065629746758c9107a20f2c00582bb059e0a9c3fb8f6109b22aa44218bcf0a0e2eba535c1c3037a32346718a6a94f7141c3f54a79818610e453e4093818610e421e81c3037e29ec86e809317b602045758bb68127030c21c843d21ba0f541e1848504da2a8c1e881c3037a06fc0e0855714fa2974675821719220cac1798a79175a2f4416d8f5b151a2abc0a48093011e29a2546c1bf03822a840498a8c94f3020453c8bc894f7030c21c8a7b14fb070c0df8aea94f731b4061843915460f440e181bd037e0f0c0e0855714d62f046758ca102f20cac1798c1105b63d6c5578093011e29ea53cc00b000e02041208f5105b62eba536c7430cc529ae64580831781030e31180c294bb29b45dd80871759210e0408a7881872a8c26785f90bd60f440e181bd07aa0f0c00580030aae11042238a5d038e07240e280150c1203bc1328b0b01862f8464b86e105e61b44369875909fa148439384d9081e1a94421841509ce20541fb4a5d99762c2c06147818a0e3d6a061caa3038606f42ab80c3191a2cbc07980ef045e01143c040c39546133c2fc85eb07a2070c0de83c3018602040438bcf177633ac5de852305ee2ebc28382df15b9030e0618aa30bd606f40df83c30aae2eb45fd808317be1614675875717fe2f8c0bc832b14d6297253cc08317be33ac5f18bfb099e17e42f583d1038606fc1e1852317a20bdc28382df157d29ae005800714d609545c28bda94d70f541e1826d17e61cd45e684fd0a0642f45f34a5d838606fc3358bf30e6a2af40478a7881872a8c2f583c30016155c11780c3175a2fec0418bdf0b0a085c3ab8bff065619ac5f98735179a141c5e84781981233041e183d105f6133c2fc85eb0a3e002c003878109b2211478a8f0b14ba31fc5e78c2314d6074a52ec1c30382001c2008a7d172e014c02a8a5c94fb070c0038ca3176e2e7c535805314f930261e183d105f6133c2fc85eb0a3e070c0df8bc1198a3044636850705c62afa3c0c4cf0bf217ac28f800b000e30246628c1118da141c3c04c0987860f4417d81c30016001c66084d9108a3c543d48f0b039e2edc6048b9f14d6100453e805102b933062818505184532ee1ef8aa91976182a64bcc97010e2fda65dcaa30d22133c65bc5f90be6) (ReplayFast.packedGroup 6 0x78c30c52ef891a45a2976c557222d4bae1fa83ed24494ba61f48f2287d7208c7b08b4b07d6435a973c62915511fae28187eaa24f1a1489352e58c462aa2966d2cd197a445c2d18706a5c739b46b492cd8c62089c96652e18d0a1b84352526f9e86229c153926f0dfd2ff65fe91168f030b7c3c052df9616357296ec6911f654b6e8698754a5b31c9c31e46fb8e6a1bea928c50724a14b1631292c4a5af1894112834104294b568409118a5a717543a952ad8c464ab2920c6850dc24902928c2e324a14b46345860a84d71cd413552cfa4a60852850c1e321414b3622b8642a59736842318d9ca5930eb43ad52c7803e34a2231c68708c54b1611384570c814b0e33686548cd319dc33452c18c42402a95fc2190c813d5e3bd8f56a4ef1c9c93b8b96a57b1c9c35552bb85ba3d5a100c1d304020aa2928c5632232494426c4f779e163dda95cc32b172d4ade3ee81e8973b089c5ce4cb380720b6c11d8cb2a56b168c31e4b1b803e2c6a959c03905b6413a958c3231f7d4abe11f8208a55b11dc24185ff08a615c4221524980720b6c92452ab81164aa6199904ea54f193c380524986664922952c56325470ccc56052a1811610da7c1c0350666021c7c1529f8ac62e160448b84a53b17543ac4b6f8c4e2dba065cccd0196333a94dc2db05be3a9a94ad2950ef14a6620f86e90c29437620790dd0825483e043920ea2ff0aec8bf52978e3a1bfa921d2430d9d032e065877ea52b1eac0af529390e24462948c71d0d554a3e71d86851c714a3612a862b1ef54a2e342917ea5133e8c0d587858f0a231a365c4850c5249c4209860b07860f542f585f9191a099429186cb0cd54a1e3168fd2a2ff1b8435450dd991a121c8bf90dca50b0aa4941c22f0656458a940c6871d0149fe37086cea4fb18bc10b527b8682088c1074f678c5a3d9a93cd0ff00dd490636986cf2482104a93bc71324eb0e843ad46698926098433490bea4e7094c7bd52718c524312937c71d05761aaa936c03905b632ca907c035241d19861d58661216d3e0e7c18f8aa4d71d6436b526985b62dfa658c5e9196232f2933c0211ac944fe181913ea4cb0b4485448298db620a420c445b88b2116a931c49108fe17fa930c51d24bf1244209525d8b0a445a92dc585088546be1228251235d49660168cf8a41f1df49075257820a02e292ac7590da1494e1098cb1865632c2928cf611119479e22291e70885493e1d18264a473323491c524d890e3234863524b85b63d5a91fc445247e1102908c7d90fee48440e9524984763d42923d18303a549160198ce0a4871b4c920c3a7216d48fe21c90c1206a42f291ec2df223148ee20f8515082148e686e8487218245fc85e523785320a5c03e4cc388d6330a217c42f09b148d60fa8b0ea4670ccc104523184b617a2917cfe921cd3c8e01d8b91169510ce7918432a45b20dc84c522b8042358a914c8231695489e3a1871a90ab2154391522596963dbc86b52239bbe12346bd52218042357290fc3810429457614a915ca43b01e440e807ea013303412d848d2011486e3f0888290ab22b442a8568a43302043be40d58f3203527dbc0371f6e0ffa90bc50d05be323a90ac03b1ba5484e27d8138a40300c49005211a3060aa2907c7e91755325664a87f0a41b100c0af80d11e09482e08280b69ee73dcc26a4af585a22bd2904c16102b9481e17481e09f6b14147da8b4aa40b140c200520384a617a2900c03b1a1547fe018841707fd3e7616f8f9ca3f300ec8fc51fd86aa08528fdc5e30bde125a841c0392105100e282803b0805420e11d9082a3f314147b990d6969714145a551f785ca07828fac25503c147ce2818402a3e3178c2f6852088b7116c2ff51ef89fa42f2793cf271e6547b60c78136a3d711442ff8477088147a62f785a717a5479e241845096b702dc5ad80bea3cb0b3c1be813697fb115c5fe8b0aa3c70c7c8f0c5471f7d477e0df81c3016d47761b99160a37b0df41bd91bd07920df41bd811d016d476e09191d98a0a00ec7ba5105807644128ebc1f303b547561b982cea3a707bc1ed51d185de076a8e7c31f026d2ad60da8ab4a39b067409b4f599eb213528e5c3a300dd472622c81130175471e0ce80bea38b292c38a485187820f3c0f78850a387108c03e51c187561b428dfc25103c146f605f84c5016d11561cd83da88a3114422a4f1d882e3c728ddc1e123732dd40ee51b78e120de43984c73888a2ebc63951b5873a07828d7c3db05d246ba8d9c04103bd46c602091af83e2077a56cc04115b146b633d8662a35702e41c080baa3530ea40d951a7838206fc09a51a5851604728d1c511083e178244ec7851139468612a90469fa31d5c3314229845608a41ed4bfd8b9a2ff47e884bf093d467e20b8b92a1af048c86b519d85de0ad2862c485088a43142204db3847636ca8cdc4fb0a9a04d28ccc59f0b4e110a8cbc16900fd46562e7866298cf172c2934b4588f211442204a7988062d1426c457f8afe319c53c8444a327155c8b6519180861084208518f906e10d28c6c42d09ad462e1a982b6a313010c53851878116081a8c2c1e322cd460e195822f042d460637286ce8687088c1a1445588aa17fa8bfd035088945f67df8fc122f7151c2065179890a2c2a8bbc28d04c945d622f8b0a9f8704d47e1813ca2e7087c1248212a2e3))) (q (ReplayFast.packedGroup 6 0xa94154830f03420e5c117827506560d7c8b18c310ede06043ef855703d6105c7da517b904a213453c48bd8b8222f2661c089198521f60dd887ca2f307147e95141838a2aa27d8c1c71f613d9e1ef8f66a01318a4804457f8c5a15fa853c023239129fe3b08a7e965b0f845964fdb808e498256cc1c515b13f4631591a09ee31a3c8ce4f2b8c5e47f2673c4a922812c7601f8b1c968b18a45a24cc99ee201146734bdf8046041401f807c970f0c740fd4791970e00b4092879117be3324302862919660f7c7954cc985b6049486e8cb3090a33247a8926d0666021c2fd8da0999308bc5f04cb39966021c0418d9b1aa6492422b925b1b4132ce659926d0472366a5efc791024a2f7c316862926b52f7e61d8c3f0f2207f45c3812526c24d7422b8d61010649a49598c5f15a30d7c19781e48f232e1c026842925f24bfc016812523d600540238791090a1114220855715a230bc6c8857b16ce103427e8c0901024b7a568c485088a155c22082db08520f7c092928324a62b4404080cb0c764b8c66491791ad52b4622283df1b3a17ec2bd8aa90cee2fd47e840cb824a141c0658bde8f5b429c8bd81368f2304948f580470f2230bc6c88e47268209043ea926d10da02046ae91e725be392422f92c325311e4609291eb008e005416d802d2506079c6cd80810ca732c46b341e7824a00b416d9253009a0f7c667824124963d443ec87d50fae0cac3c887ad1ec221b47a1916302b20a94143826d06be0e1c1df90d1075207ec0c0855709b2135c1f4865303ca2b440a4805c83cb079c0f28fda8ca71d943af8652999f0b6c0928d9d15524b2c6cf85072232223444787ad1ec21fe466784d926ce0aa29b5c181075209b28f5c2db07be0a749ab8c2f24e2006472390dd1b220764120899b24da0be4040923b1aba479e8f5857b23cd4be62148e4125f24d5c025936b25b64dd6246937384b645a296dce67038e0b6c1ef829d099e39847318aa90a4a0be473285070e6a4b6c5a0536b8b0a17ec1ac935f81d206028bdc55122f52e1e5c3935f1c62010c68c535f970e04949b5935f0086011c67c8d1b010e4acc65983331a4a34ac24285faa6bf347c720803f26be36529b5c2db170e00a4092863126e6010c0238b9b19f24dd469284851f56308c2ab857b16ce103427e84d918123d6c422808106561ea4677821502be02d49b54b67883e2d9a9bac2db04824a0c7a88081065632f46775373970e00a41ef81251a3e05bc9b8cd9505b64a0c040936f996235829b6c2db1cc209049418f5101020cac65e8d60a6d706840bc517f863e0b3a5c3d357024a45fc5c38e311852363c68c8e2d24e200cc043924521f6464471b87710eea213422f84fd047e1e643f284d904124da606c93678aae4cfe19590c5834206025c3d17f07be00649ab8125053a0b6c9b09365218a32cc5c384fd267e10442108d24a18b1814041808719f2354c5ea90fb218a120c0ec8d9b23d608ec91d82f913352e1e01c8125170d4d9616d8039024a346c6178d91232249c427e81d92682391c3ec82411ec23d444cd84d906563d749b1c55703014d866ca8e4126bf08e4043926ca3d7479c2b891eaa66b057499a82a4a2ff0f7c00c860526ae049486e917f1c623584720845726bb110492d848d26b7399c9248e60a2ff181486e917f01063902987c57b088945fe30290dd26b6141c9ae81250efe181486e8e41261e139c3048e311cca398c8bf9268a61f213409284d71c62155c659930f08894d7601c8e30a6b704949ad8039170f0b6c934877f170e0aec4268161159a139c09d535b8c0a4374718535986663a829abc3df26ab071c00c5353808a00649a8c60316e94d3e1ee8f2aa69b0b6c658534b84aa07725bacb571916075c903839b16e94a1e1ef9286a69308e43ae4adf84722b7a9a3c24907b54d16343862109b949ce0248ce724e54d0e3938712a653009468f5207808a094c673920726514d066c8924b1c8d494e31892531e014cfe2428412a67b108430d533b87ba4ce634285f0a50700e43bd82db25664a0c0e95337a662398a8e9cc8b008a339c97d81f323a54cd615d816102754cce87d9191084207d42e9861b0a8a148a91cc62324713dee024825319ce18947bd533187be0714316900aa36707d48d953098c5e4c22997c22f265b117c8b4532b87ba35ac8c48d2886230f741885269807249a2994cc8b04a64bec7b1532796162eca992c5d30dad4c8e0e38cc8a643007c693531f803e34aa86ec487008e437282dc1c507be416a356c4870d594936023924ca63b4b0c8504fd98e4e3f6295cc58525714c6e16e8c76a63319dc30a531787ea0fb498653158a06378a989c7270c7d4c462818e4aa61f123473052039b36480c6b3530d807a1354985cf6f0801428601e8f151e160ffc85091668e1711143858662a613339c12981d71916084c1a781f31dfd4af634392bca4b718b492d45fb8c5a17ea974d2eb007614149748cd6a60f1c9c353530585c631da3ffced5161635ca19cc7ff067144962ab91248d7b1af420a86d90c354c0e34d863e9eb3140c7ac8f6aa603150436952ff8c4a188c72152fd8c4a38b297dc2f104ba078297cc6250c463af297bce65226e39820acc1b50372056297ac75f0ec21bf28ecc56308d24762979c8231ec22d2c1f490d681971ebc7c080caa5e3) (q (ReplayFast.packedGroup 6 0x6f40df8abb018a2aca9ebc58702f5336666c82049e8f07ec30c4c29965e0f541e58a7d04592e6e2f581bd037e17cc0bd817906b2161a597c1bd037e05ec5978b9b18523d1c21c8c050c622c4c6758c4b019630da5cdcb9b1e8e4f561ef93aa97372cbc7a38447242610e4059863104320f440e181bd037e0f2c1ea83c317362ed4589817919d6312c1058c37024a03cc3ca8bd49e8f2cbc2fe85f31e8d484e0de81bf02f53c662fc81bf0be6070434582af0d2e484a597c3cb07aa02cc11648a387be3c62319c23922cd02ce0598457188902ce10c84470bd617f42f9842908ba089c319863901662cbc7f58c2f187a4f5c9ea8bd5093211ac451822f0ccd4f5e2f581c3037a17f402280ed01de098424b4feb838a0f740248018965f17cc2fe842908ba18e431982270432111c1e193d7165e4524333845f185230bc7f58bd4965f17cc2fe842908ba089c10c81c3037a4f6459780f301de08bc0148047185230bc5cd8c3d180a022c102801f082e1f8c3f48f151e161df461281531e094f6622385fd0be610a422e822727ae086422f93d9045e228c61753d98926117c22381c3037a03b4014803f185e2e6c61e808b082e10ca9ebc4290bd6070c0de85fd07aa0f0c13393d701da03cc0238496a7af08649eacc2f189e3e6c5ea4b33966613629e9c69105692d4e2a58b52a3bb0bbc8ee8f70a7a3153c80e53cf8b9e45b29e6c2ef27914f2e2a584e0a793077c14481e0a78f188481e53c583da092c58453c38a8e1534270519d8d2246729e0c295023d36966d38dab08d236929dfc5410b5217fa9dec37f0e614eee369875698c71c1455e45ad88ba16b431f433f867e318a9dcc3df00314ede215858d276b203c42b856888330fec20c53b387f611d29d8c7dd10f619d29d7c6770c314eb6011801892030a2403c48fd921223f44808018a75700943b653a983920714179490191f607fc47f48fd91fa07fc4804909920e242400c53a7870208b29d2c28f0459486e90d81eaa747131422e53a1852208b24abc95712aa00624a6c94b129a00629b7c3a307364dba9cfc4c50c814d862659360a73b0e041075219806a48629cdc38107b60a3c1488078a3c30aac9c3813102fd13c6278935aa3970c648f051c7a3be17fc22891c688ab0c5422a50e18d16005c8704fa98476073a795c3151e56472c7d4538396da1cd49c1539985ce0b0415a53978b8e0eec3e781a6a72b13d49ad868909c24a2c2e592cb0a4d4e4e34582b6a723167c2e785fea71f09340f781daa71b18bc38d534784b24d1a9c5cb390a0a3992651cca3093d4e26318834704a2085a9c3c69709c54be68cc92f8a70b18c410953838e02229c437538180461db29bfcddf1cfa1434730537d905e4dee4358b6c9edb3db40af521fa43e05e29bcc5250a46150c207537782f20e9415c536b86be4daa9b8c69705694dbe3128216a6db1ad46f1536b86121f1a9b2c353041d3ec63488fb0a6c30a6408d535d868e0d543ab535b8d12138a9a0c2a50fe23c548a8532b87460a341ed5327817212fc06f8bd2a5f3150463952f78b3e15042e585fea5e73f5c30c52e389764b7e25e8614a5b7004409d52cb96a61aa2961c085089210d295cc39f06b516ce0ce85b2a533130c2608614a50b186c934c615052e3ff2930c3a505e9494e5d7901b088947f618a831b0d4d47ae1ad839f02f547263628522a34307147165125831e05ea83bc5d50e3540ae18b81faa0130c74752c3210c3532ce20d90770c2930c60bc85d102fd2ee611c823f1d491db60e2876c961b02047ab47ad850e4daa3b7c23904823ada39bcfad17710fae16487ec8197188c06541e786662a7a065c0cb25d60fac065801f0042006c00182db0246079c3b78e411ac2347c0c787ad0e6e1d7410c8239016e04146ca47ad86560ccc54b85851ccd1dbe242876f00864c9c938476f803633bc5cd818f0f5a479a0f3c3eb0246079c1f581cb0196006c86e81d90042007c1f683f507e61dbc68d8cef19f22e6c69391e70472115c27b8b0c8edf072c0ec83df008600649b2876f0842115c4f9476f9aa6108411c899e87d7032c16d812300721dbc1f581588edf032c00d9357003e008416d812300721dbc021936e8edf32c467746cb82464ba2100c18f16b505663ec87f7250a074a065c4290196080497f81590197188c06541e78d963902065c76f00220b6c09183df0196079c36586471cc64bdc62085071cce3e0c81591251b291b2e16d80391cc2492411d8e671ea24ae473141e783fa1dbc008800f0246133c0e583df21ba1b2c65940cb8ede003c09180390196079c720900926e1079e9388485185e111404992828197048c01c81cb019639049b692db1b2a17ec2c2835915ae03ac0c040cba1ba032c3b781231862079c7238241004e49b4667c0811ab9079e3b78011001e048c0e583df2506079c6674c318ede00440e58d9103ce366a065c76f0022003c16d812300720f7c86e8c312392494c94191a10102032c2ab84430166009467751c9804a346a8d0c29d0246133c1ef928301024cac554923b196e479c6b44ccf810229c46b34c318022364466780251a011e4655581a88edf072c214879104024bfc0e5879102b30564100c2db024600e497992e90fb21fdc10041598a0a0b6c091803922f61ebc7c087f902ba057c0ac81d303a2) (ReplayFast.packedGroup 6 0x5540a540b3803602cc53043c38382024c9f08c0519421b2c65440bd83824f841ef8069165e17e42f581bd037e05ec0bc8a730872084c52c83c30a4602f45548cae8787070464683df00d22cbc1ea83c3217a09b433b863f2272198a05ec1c1191a01a40de81bf02f610e487d80bd0126155c9f083df0bf217ac27e84090a460064554801b1812336a52cc1c127c20f7c2fc85eb081a148c5548cb68e0f072496845f38e0e18fa1e5c027238d07060348b2f0be617f40e0845c817b02f460241c1804e477a034c06924b607020e1cb5d0571070603481bd037e07045948b9a838301a40e090a509ea315a0e0cc2900d23f640de81bf204a32da05ec02d00662e4a034c0bd00d233ac61741458a0a409a0a0c507204d02f60a28069017a0f2c0e08c4503fa30a401080830892070c7c88a59106e05047c290508387020c0e181bd08be2f5490980f30aae08bc7c68a7c94b3070c0df8a8315f2025c56241418106070c0de845f1f2220dc5ea8cd301da00a4007877f157205020e0c3cb03fa30a405e802101060514602803314b208bc52f845f188a11240e08f3f1f212966602803303fa30a4010808307a231140e0c1bd037e11240e043cb817a00840418145180a298c1e5803314b10f2e0348145017a29a453190af010608243f1886b079618a454d43cb97fe117c1ef808d03fa07241e585f307aa2fcc5b68bfb0c462aa439893e494c708bc53480bd14c62f540468a9914bd298e1ef80bd004202340348c050bf217f422f8a950c52121454d823915322a845538123151e4f849d5842714c62e9a553c069017a00846028629090a2a6c1ef9245104a30f422f81c9180a21fc7cb8c5c9543301431483df18da2a84922882510fe448c63f4aa1980a048c9f08c74953729a41ef806903924b445fb4a63882e298a54cc1fd07960f541164a9594d2313c11f8bd494d302f404681fd028a17e40e181bd079617f41ea8c8d14d208bc07980ed08be12340148045007e109c54a823b175232fc20b822d14c52a560418c6d173e105c53183ff04323fea534cc8d14d230f2547cc1b242529a60418021180a00ec52cc3d102464f8462543d18efa3c5a05ec1fd07a2070c0df83cb07aa0f0c61480bd1769070652c93e714b230140df81c1027e2c9404b8a8e94b330140e181bd038229a409f8a5894fb112479941458656334a034c1bd037e2fbc64d8c0500d2484c049814527c232940908a7d18e24acc00d802101662f0a53ecc0502422b8404985eb037e0f0c0e093ab174a2c6c3fb908905520a9c66882d105761a3c8d38139001e136c8fa926a828b326c90980930aae051461b8b9b180a032c53e8155029629860108bb282ab071c60281c3037a00a40168033277200945cf8ce31725052e6028123037e07043bf877d109a1fdc26b9103054d051664d8b9b2426443c0a1cc05195204845708093038606f45e28021256631d46718bed00661df43fb908919be4ce465b4069837a06fc55d80690286006c0598bb28287326c0348143085230140e181bd028a052c5de92b305522edc3fb8ce30efa00cc5d6414b838606fc0a5414599364f5c0e181bf028a052e11380bc828b30145de82df179e4ce45e54143980a070c0df812115d62ef2034cc9b19a60f440e181bd037e0f0c0e080210892055403482d105ee050c5478a9514b2025c54c820b0296031454d4143838606f4010844902aa338c6028143027e05145304143838606f4010844902aa338c2148cd3180a17ac0df85fd14d22ac404b8ad304162b540a580331566126453081431736146c5714a61a09e2b6a0a5c1c3037a338c60281bf17c6048415487f71e5a298421a40698386326c0de8021089205546718cd3180a06fc0e0814115422b6c0a5877d0fee0a9c15d8069028e29a4558809715a6082c0f0800f026901a60e181bd19c606fc0e08a8f152a296404b8a99041642a454d81db03c20314034804117ce467c553414b980a06f40e0814a95b730149f88be3106e00cc3bf415587a20f0c179814102aa301463493f100723cfa550c141180a06f40e08adb154205143ba883127e34fcc21a4141980a06f40e0814115b604fc5504141980a06f40e0814f02822a520aacc05037a070409093f127e610d441b877f0297052c0aa8a94a7e706f40df8a60a7e3301409081bd03820aa456d8aa10fee05143be53ef8e6a2d0239bc7370ee94fb612a90c2a7d700dc3be53e987ba118a9f3cab1012e2b4a539c1bd037e29cc0bd53e5845a190a9f0c1bd037e4f829f1c45f16254f862c0817aa7b3072400c4aab9556068a57bc35f01852bce1aa916095c30f7c1f08b9a956b0d9c55a47db9e0a00f43ed4ac3807a1dec8b34ab98556469a53ac3df0c52448a52fc1c3037a06fc52f8a7515662bcc04b8ab8956703140648ae0955b0b44195916095034f647c54a738b0a326a059c1c3037e477c05980b894c7070c0df8a6315862a0404b8af68eef1ddc06b4a6f8c721862533c469086529963108aa894c3155c0bd40698bf217f4034842694bf070c0de8a6514e6297c04e8a6701a229ba52fc1c3037a06fc53080d114bd29ce0de81bf0136031c04c8aac94cb299404c8ab294cb070c0df8a73013a29929ebc5eb037a06fc2f983e127ad4f7e236823f16d94f7634788aea7b72eac9eccf0d18ed2aee049817a9567))))) (q (q (q (ReplayFast.packedGroup 6 0x174c23ec47d0bfd283e30484e10b96138a49ac051009e26dc309896a91eb12e405d4855802205ac09b47c58aa20c8c93447c3944e288448889d1029a4db2394c28f1ff916c650d83fb13fd129600a81c9038e06bc0bd80f502f215f41ce819f86f20d6a0cec605033a169c2d485b10c8618140ce91990b5616a42d3859f033e17bc2f185890c1200441ba89c30c7a23d43788713011a02e40bd872918361294497893d125a10ac2dc836b10a91296394819d0b52169c0cf858906d2419c3e187c5107622dc4318a0f143a10ac252844c8e5306742d585a90b3e067c2c48a3f126a0dac61545b1833a16ac2cf817e89d7196c85b419d89d60044302819c833f13ac00886050e52067609e819d033e16bc2d88bfb91ea190a394c4eb0c0a169c2d485ab0b3e24940bf864306ea1ca25f6c1c7051e2fb25f9c1c717db0dd41164aff8646004405f80b9051e01c47fe4a4d851e18fa394c729138707240e391ea931312942158472923707140e3828704cd245633b863c90bb0dd40bf472989d626e44e183710b121bc41a28c3310c6262445b88f50f8a023483346f7824a0a9a275c6f70c121ca448a86a506422174302891b15fe0dcc2d0871307420f6c27586810c7d28a600e9218923721742d0891b127605fa500c67b0ccd24ee0e481c706e647aa48dc72909d616bc5f649158e5213ac30289150b5e190a48ac1c90dee004409b831f059e0dcc42e85a102fd217630284eb0c861ca637b801103920dfc2d88729239e0b3a394c5a30b621ca40bd839f02fd1ca62d1872906fe16c449d45b380ee3ff228fc09701322632275c51f0e5e13aa28fc37b0dee00440e481c71f9e0f3c18f91cd045913ae1bd86f71236155c27585b311e913ae1bd85ed0bc6071c275845b045913ae37b885d123618e448a828f050e0a440db86090aae138c2c48a7f1452291447789b10eca12dc2758a350c3229142f685e3205a2c9c28f80c9080a287248ac6390b5e246c2ab837b0bda178c0e3845b274208b41e082871229246e48d8a010b5e168449a4a0186f6182437b86a50c0a23d40ce8931125a18f430683e31255246e30486f70d4a181448d8a3f14521684507863d0c1a0f8c50048f58c0a071c47a491b94fe21761bd86050392071c04693a1045a0f041e7828705260b3c397863d0b5e168448a885d164628fa42ec37b038e02349d0822d07820a1c14981c9079e0b3c39786050c7a16bc2d08915036e1bdc3048bdd0d4a17b42f18589164628a44778a45096e1d940bf835b0e2613ac8e48a3489d716dc268852d09d6217248ac935127a232c4918937180a12dc89a88b513c2218237bc605038e169c2d486f7011a2fcc1bd88f58c7a0a4c11646f789f20724095859f17f616ac2d485a70c0a466400a8011038e190c31e837b1f9e0a4c1df82ff06420c5411680b911ea29346048915123641a43e288b710c61bc437b835b121129360e481c7147a293483487c5116e218c37886f706b627ba604c1b70bde178c30486050ec614fc6048a0f147e24ec378871302f6305c60d8a1c927707240e3893a981307240e390690f8a22dc43186f112770d6c0bf48f58bde178c2c486090c0a07240e38935127a24b447a893b124e1d840dc853f180a3024459872306ca24a41ad817b0e26305c4978c1b81c6196c24e4c178b7212949db4c098a7e17b42f18fe920c6058c0a689330a461abc36d4c058392071c37886f706b624a25ffc1c5038e197c1334bfb8c123fb25fbc32b02fd2fce2d385a917db18143214be7850a04025f1c583206247845784bd5a17a2f245e7c5cd0bfd2f2e0bd837706b52f1601c81d31f26057a5e1d31921d245a25dec35305712ede1a0921e83e311b49be843683db07b40f883da976b1a34313922697670b447f84bad87c21a4c6444ba98842010c03e47fd824a04d409b82bb09ce1ff25d3c41724492e96092808908d642c25cfcf7f22cd27d625d84c714d927ce4f989f50c152e6e00880130c152e4e1b983da80d301a48704b9180d249e25b5c069268d2d9e03493be96c701a49954b5d80d24be25aac06924a52cbe0348c72964b01a47954af980d24e42575c06925ed1156034845495c701a46514ae180d24e6a56dc06916cd2b5603491e688b701a422d4ad380d24a32562c06925592aee034923e957301a48d74ab380d2498a2bfc0690afd11460348450956301a4938422980d208a2553c06922a92a8e03490fc954301a48764a9b80d243d254cc06915452a560349034951f01a48714a8b80d23d8a541c0691dfd29f603490c694e701a47c74a6980d22d8a037c06900dd298e0348b6a8adb01a42b64a6180d22d5252fc06915152966034901a90b701a442d45ff80d217fa1edc06907b517f62b1849a8bf3048c6668fbd09a917ae818869506ae0b44792871a887302c460b4409835e42721fec08908d60f5601b8b91169d0f2e2818b8e878718848bc41c18efe20dc2358436837f1dfc41283fc837b08ec1e841558efa1fdc844414b86660f420a1c46b205d02f62b184348167235c0e688d281273cb484c406980d207040e381c914e501a60e0806919a6024c1ef8f190c1501a603480938c460702034c0bd03824f840348b2f0bf217ac0de81bf0bfa05ec0bc8a7306560f0c04983cb0285024e05981c1180a032c0de81bf02f20cac0bd80930aae) (q (ReplayFast.packedGroup 6 0xc9c420855d1d523bf478c84c90982131c07786630dce3c940e48e5705ba3a02792c1c503923c9414f8e2e9e4b3c940278f2a9e4b181400a80111e4a2422795c60511b23c96631863c9e3315741928f178cfa1862754ccb70ab9383647f804f11a515760e38327064a112c1e783bf038a099c18d88410aba179c37580150c0a1b9c3ad8e0d082a1324260841b01e2110478b8cd111e6234c3278ea89e2f0714027890f1a7623fa706c015038a181430c840f0996130c65780f10882243c47f88c91a7703246d24841920a329402784c911ad157664681cd00aa013c4cf84c911a511ce2f3844b0dd607141df8d3908e61b9c3ad8d3b039a2102239c32708e60c84008813b0bea179c375819d077e1b9c2ae8757211613ea239ce0d08e621060e281c7079e0efc42089b30aba099a239c5f50bce00541df86c508e61d6a706c1c50dd634e42f3844b077e08bc0e68d3b0d8a32dc3ad4d3b863621044ef4cb78c0a19f433348418dd6112c0e281c706360f3c1df855d04ce349442089a3139a073469c48418c9e192433f89ac8abb181433e866288971bac0ce8015002207140e3832506360c9c1e783bf0aba1b9c78b8d3b12ea21042f3844b1c1a2a6c133875b12d226143278d2490830c9469d86e71e2e157419388f9063625b40ce82ff079e17fc2da8cb70c1a21044bd8ca30a66378c0b286b70f62261482485dd12820e4c0d3484192fe25d447c896d038a18140e485d50bae261433189410c92051c4204cb78b6a23e44b68015002201fc4b88cb70a7a17542eb8167130a25046e687b1072a051c63d9049018206aa69dcf17064a0c6c1938eff1a753c5e2ae8325002a004418d83270a8a153c03f8cb69dff12ec779c4bd0c3137364678015002201e44ba88f912da2504077814719d7031c67b4cb791f2328c682455d8dce0c9419388f90aba33ac4ba85e70dda0c6c4b686eb038a071c1e783bf1c1a099c3ad8969130a193c6e6861912e2132c65b4dcd92d225d400a81c50c0a072426484c10836233c0788441019236dc6d582dd1b99383622585e7002a11ce80b8526889725d42f384a311f206e44b68605077e25ec65185bf0a66378c35b89850eb6191c33e866712fe15dc77e87650992130406088cf12e60a148778877110220f43d3886508e6112c07f455d8dda0c9419388f9063625b40ce8609002a07140e485ff1a761b9c2ae841312f6328c6f186b7130a37462e784e5193636f616e8d3d9c0e140c705455d8dda1b9c1928327063634ec4ba819d0bfe16d447c896d038a18140e483cf077e175c2ea85cb128226144be8147072615744b8860d12fe198c32488419c463834406c2dd1be115763af894112ea01340dc8015038a071c20a853d00a2129c30c88cf0f7a030407a81ab04ce1f3482487cf0c8e210440688c5167e15742394d3b833a17fc3048a59264a23e44b6819d0bfe29642ed85d3130a32844bd86b71bc533ae25f84bb19c7233c66fc05112e1336e16f82db1a75334e26d86aa99a327dc26488de997f014c4854cb780a2233a657c04f00aa236a4fcc5d50e2514e629c853d13f132a60e281c723420ccc69e4ca592da01544e44ca392da05344bd4ca19942274c0a38958994305240a68948925724ac49983fb125d326e6f58df50a0637ba646c8f9039a23fa63ac98b015a249a197c32f0b920ccc3c2c1a70f0a1cf2639c5c30b9228da634cde318e6174c2ed85cd08be30bc0e281c9038e00e417c8c75191a326c6348dbd1da20604247832b03b21da44d381571335326e11c823b1b86123c6e64c8d98ea07140e482f90c1231cc2e985cd09ca176c6178c8d05b631a44e982390a0a3722646cc750c1231cc2e985cd09ca176c22f8c2f011607246de81811dae08e41958f87080531d63048c730ba6173427285db08be30bc04581c9092a31d464681811dae3b64195840304763e1a646cc7518e612540e281c905f218242e985cd09ca176c61782db18d2274c11d8c7f8a0a3bca63acc73092a17940ce8ab30bb6173461781c91da23b9411d8c6898e730cc0d78de3038a072400a8c3301ea0be41178c6d018216d4617808b02420b6c4a4875d071a0cac19981a90f9e231439e89df18e3173c0c04c6d83923962634cc2f0116048416d875d0656060262ec18118af07240e3839d179530ce0e28605038e30cc2e585d70baa317462b81d898bb30cc2ea8c2f038a18140e4866b18d236f46e6823b18b931a63028c330baa19ac61781c5039208e44d1846d1db231766f182f9189f0b6c4cd4c33986600542098e6498970e746414c338c1207140e38c4b03b2191c62e8d9f08d6313c50984e5186614146f14c5d838e07140ec86050b96175c2ea8c578cc60a34132839d030130ce0e48ed7038a0be46198e1e989f11ac117803d0b6a30bc04581c50392155c2e785d1158210dc50f8953071a20bc41b875f1f460be43cc8f0b1f0a231c4e680d722ce44fc5d54c4b985e182430281c9189608e411d8dbd1b9a19ac3a485d50b9e37442728d8b066637242b180ce9897182430289a308d611a46e6866b0e9217542e78dd109ca26ac2b18dc8988b1e147d14c058c12301261ec41b0bfd30de30484ef09c130ce16d89cc985f071c7254c2b93a60fec4e44c298512099260dc54526313026381863c980b15242a184e0947f067400a8411081e) (ReplayFast.packedGroup 6 0x21c957532588d62d3a868c355056e434415c4b4790fe2d1c8444aaf8bae176c5575033997211c48198b4ea5f303948d252f7851207ec1df8264a5a308ec85952ad88da112481750d1862a458c78090d100dd0ab618a82f5077a0b3a155c2ab055a40f2953c62d0d0e1372946c42300f547968f2813aa51301140c7926b09b649e60bd8f1f02fd49c6013818f152e4d3c78f817aa4d7009c0c787ed15b2486a931d08d1ce1497e097817ea43f0854109834d0682487a929c3c9079e0b3a91fc3591819489e22f85faa427003c909521f848a0f6a7f6c56f1fd9486e8f18136a427063c99351e7831e02da8efc10d01dd473e2098bc914b147362e684990bde161a8e4d16d16ba4e1a8e3c87f0a1a2084438923c9833048c60c51af856e2a340374b258d2a40c4592918aa0cf17048334fdf8b823f7a8d3c297062e0f6a581d14b277a0e1409e4a5194a2025c581519f8e86189c33250938ec20e34849519b8992018c08e5199896a413a8b3c0731f813e5e2538f969573010455c515581c643922e4c5c901a2193c9444f95864607ea420cce701a20e5c4204475895219346738f9508e9320639e8c810db517862fa85450bc2127a825c3ab0ead2f0631e8bc10c812dfe888904b21dd245616e8b7e8e5f187c3978914a27f0f743058015156144ee2a185fea2730e6c541510f86f20f6a886c3e10026466c09e510387c20f7c87ec5cf0b0d2e368778b8d034943d630c8615051243b619283daa1c73e440458f3ea1c31a2427a84e0a18f0dc489d44af8ebe192c25790109163026445850af8dca17fa856c6e90bfd427692f8426a0d30e340d450678d621cf2828c69d0ddd413e0628277020140d60a3830502c940a629b830c87670c9c2a98fbe80cf019c7e043b187660ec488650258b4e13042ff4439898a10e280dc553064e1bba7efc6b70e793e762578b649f2f16fc9d94c15837214fc4324be78d8a305237ac765071e192437a85c51fb9069625b8be6829316dc0a481a49f1b151c2ff4f8782920592746c68f0a321392392c58f0e4936a66d48bb91d193dfe1b9839d07b53d8e12a862b042e47d41cd8a689dff19dc7fb4ef38092405c8d185ff0a2e123c2094cbf8c6217ec56b858506b242b2657c46904762b02637c08b18dd31d6171850d02b931ae25f93c08fbf140c63547dd803e008467747b787920ef410a820f0c5609b2376cf9d2111157638082090e6608bc40441eb8ac604941998f2f09ae211c3f288a5254e0822029c1eb0bca1bac02986090ba61734272832706423dfa239c54f097617fa225cef30bfd07ae029819d064a1bb477f85fe816732bc65f88c880a7014c239844b002a0044192832106360c9c17f83cf0dce02cc2ae87dd0c1a01fc08f8ceb120a272429e813502ce060c3db8c750fbe09ec0f54ceb839233ac7ef8d148fbb11cc193831b06421bac22580530dda15740ce85ff0c12004430282ff079e0efc3ee86630baa3e1a3eec1c5038e099c6e887dd039a26b414184a9276207aa3eec9d913360a0c90d8ce68abb014c22586eb002a00440e281c7064a0c6c19382ff079e0efc2ae89cd1a7201fc30689d9050612a40f487dd10f62d94673864704ce266a2aec0b308e6067437685ff0dce014c375801500220c941908327079e3d8c03f860d1f1a3e5c2e5855d1ff7449408d4fbd934628643258a1e9f0f173c7c34f97833a17fc7cb85791efd23f600a801111f93dfe0ce80111efd3e5e0ce860900223e1a7c7c0d11b493e360ce86090022175c2e88f8789ca3dfe27d813a9ec707140e48cdb1a5d02ce02986eb002a00440e28325064e01e40598d3899b7336c68340b3802a11cc0ce86ed0bfe02cc795c1af01dd33ae0e281c919b60b8c6a340b388960c6c77e80b30636112c77e8dd1064e0c946468015002201e4239819d0dda17fc02986eb05fe33ac3068f2b133603246814f2b850207344cf853d02ce1edc3ef81ea99d73744302866719d626b40e689d89ba327340e689a299d733ac4cd864d1a4933ae0e68d250c9226cc2ea85dd194233ac4a24c8d991a2412029c47308960674192831b064e1bb42ff8dd11e56241448788c900a6242c30689171efe3bf46468f629eff00540e28605038e0f3c1df80f101de099c2ee86629ec707143028efd0cce383432680c91b553cae239819d0dda17fc6e8844b038a181418d8327009e32bc46b88df0dce18344758f2b0baa175c2ae866311e6233477e8649028e38340e68df09e57013c46b8609002a071420988e5029a378c35b88f30b9e177427280ef19363bf40e68e0c9e4b14742094dd1879e11cc026811d1ba206bc3368015038a18140e481c7078e0f3c1df80f504ce198c3a48f198b9e40a26e8c3cf08e6013408e8015038a071c19383bf1ba2245c0d78f1901e9374637383cf08e6013408e844b064a0c6c02a8dd10c1a3294792814d028e27ec2eb894e9e4b00542078609038a3c9407a899f0bae17440e689fb09ca326a792c1c5038e0f3c1df8f198cee099a754c65d04cd37463048015038a07244ec855d082628bc0a68de30d6e3744524493585ba375a420d04b0355157600a81c50c0a071c1e783bf0baa175c331826701e911ce2258321064e11cc2ae8903126a015446a84c9136d11ce193832508e600540088079099201fa2aec44b0dd6005430283250636))) (q (ReplayFast.packedGroup 6 0x12ac8094675824e29840b882710952245c517895f061e219a254c4a90ce91c7e89a871f218e288c0ba8930925f1ba439386210c7a0c84343885b08c6182c7eb808d0162116c05a874d0e2a4bcc6338a7f1246232c4978b27126d319e50e8a4511de26c4593c0c9164d24e6343819d115e24e254ec4b927622964a0243b98d0e1c9c35286e925c218841dc911b0f162a746339404953b429454e511b8e4e188431e819d0c32130454a940d0bfd0ee62c486870e4e1884378860b12ea25ec4c1897912fe12a42df90130e3e0ee488d88b488eb0fec23a49398c421a1c49c503d855640f4a1bc39b05e94bce1ce806ea02714b48095277834213f465081571209172649f89230b9224ba38fc5950e3d404e3b08595101e2b2e81b871e948f06ec2978aca9273178c2d0927691e30f74809458987ba0f7c95e8a5706f61a1c39386a50642188437890710c7a4bcca1b943b15ae50f4a1c92e10dd2186411483db084e11749d08271009a16242f185af0eb6191c8b490e9018223c438f8b23116a24e44f0867091e3291c5c688f0a87b0deca1c885aa8770eac037543987820e841d6822d016a05e2a1bc3df0c421c9c3438715280a0d442d0822908b94bce39386210d0e1a9495e832114ae0dec838863d08b21304a1b871506b24bcaa1bc6210c7a130422c943710b61862a1bc3ab15ae4bca838c6210e4e1a1c1498a6107b61c6438a874d0ae619fc8564b93851a41c252dc5a10b9617fa52bcfd90c421c9c31f84c30d0e1a9452b92e10cee1ba493b85a10bfd295e31087270c7e1a1c35292bd06421a042be9405172e1d345c94a558a0e0b8c4e9486990d2296c52a80d114ad3b9e0e28ea718663b9aa1ac57d02ea17fc2a98136a86715f42ff543184fe12cc33a505fa1ce14fc82f8162a85f146c206542d8af217faa00cf7105de50028d7c35315da46bc10a42f1882e3092174c2f105d20f6a90dd21b09c11e0e0128782a8570b0c16383daa7fb0b249c990e127fa1e920a0c1230281432e36390caa23b18c40e383df22394dee957823f26f61f8aa14c68f09c9509e018841708d2428a5dac3591769509633b81e32059508e023840ea8430d4c159541f80920772a0ec031003a1df23b5c5810ed610fc300848308ee138c27292790a8216ac2ff53dd85ba07428acc50d05c645627a7c3e127b9370e2818f74993f0ea47a74b698bca17b464f4acb896a203a564c3fb018e370a563cacb158e16542cb8ac8958f2b2c563859d16d12b2e2c985990b362b2aa0dc3450e2950661ee83df01c612628dac017073646d2a09c1bb10c916a634e85a909f537361bf94128b930e5c2e44ce382c2338c6e64fdd8ebe3f72a0bc3a507b5505611d82411afd2cae3af838f16564daa808c75f0b821adc808476780da1d9aa09c3210d3e0b3aa08c3990e79306e2a18c1aa81f179c2fa8520a81b1754a02540b898617faa04c00f0b9a174407a54078dc243e430d829703f5501634386212685476609191d8a8074dc4a00d0ff22c14f263118b12a2a300ec8a8529d8da61b441d0929ca1ff4f240f090ff1efd4ffe162833e9817063c60553fd89b605d409c4a5184fa2942669c6890e12334a2fcc5070bf14fee1df83c705820d6a9fcc4bb099203ba9fbc47b08814fd62ed80eb23514fce2c09116a7e3175c78f53e78252249a97dc5791d194be6909844088fb123c23e52e98b5e17fa935c4bf25f1493e28184d4a4130b2488446c38d86456a536c62714da19ac146924ea37b0b249c982b506560b4454051798592467228cc557198508363ee818f00361f7410681c5003e49ac1f08019008a46f468291791a3a0aec7f58d1f000a000497482cf06420c7428c8d2905be4d0420a861a8a33006c10687dd038a49ac1f08019008a46f48bc92e9059e0c7c09b832124121462974c4f524364382935c01f00363fac68f80050006348c9748d04a413083418a82d1003e45e468e82bb00361f747f58d1f038a34149048d2307c20064022926b237a0b3a935c01f00361f747f58d1f041a0aec8bc8d1d1a0a482469184f524d64382904c7dd003600140008505054a063c3f887fd0f5248228bcc20d003e0b24693420d803e006c7f58d1f000a000c682820d25d2348a106c01b0fba08340c7937105ca3f0a106c01f0fba1fb410684f51a4d1466347851909b61b4a106c7dd0fda006c00f818f026a15340b084e71a3a3fac68f80050002348c97d8017008a34147e180650a0a435c1df83cf078e0c644228b5b0f5205740ad82df034234a40bc817b03b60834105917906b54bee00f87dd0fda139c00d818f1fd6347c0e293b91a424bec00f801b1fd6347c8fc8d04a5f711ac2348cf91a4a09847bc8fc2a513011497d45198d1e139428c9288a7cb0e6c1d28178a7c33dfc1d48178a7af0ecc09d53cd8f7a4e7c08e4fa78d260f847d34fe18bea3f82811c08920450356040802b01f203543b850d18d2a43429e0c691273201048ce82ef279a0ae47bf81e0a77f003c9dec51b01ff13942708413179217342cf90df0bfd01d607f807520d14ede2fa85ed08b94ece182814d02c52dc63128b7088ab0dcc22a53b18b9a12e42ff539b8a9e1bba9c8c289079e0f043178a8aa6fb048c3b8533582421eac7a19334a68f1b84342928b0b521a9a980c54b26014cae1f68432a64f0ef41e48264a55f) (q (ReplayFast.packedGroup 6 0x182400a860501ea03b44d384bf0c9617fc51785cd0e2628b431a8a070b1a10b42b44095812a00540e281c906d203d422f8b99007a00ec6f4436982c628dc1cc875f08ea31cc0da818d0c12071430281c9038e1bc417c89d30d6628cc02986ef0e4e0ee4a028715146a16243508175137e24cc1808369218e22b445c88bb0f361cfc138864704cd025651b8163033a18240e286050392071c41c85ff13ee284c24a85cd0e3602544d38a571c5e08ec71f4b2b863a24da52bc1c91ca9025606081c5038e03941ce88e51236099c4c8828d2222025451787cd0f0e204a4fbc18d08ea28dc00a81c50392117c07a80ef05160be44e986b31466014c3778609038a18140e387271dfe16241334839802a4fe44fd89f708be03bc262883893ef00549fc89fb142612e441cc3e7140d1e16265866288eb06340e48e5902c6063423a8a5710720cac30484e118e607140e481c70de20be43c289df13a2274c0909277282223143e791111656141426889d713ee3b044608e9e93ef00544fb4b2b838a071c76388c11d4d2c9e6348e1c94af063430286090e2a1c9c74049f78822154439e495d804235aa23ac163031a20e44ae847513be274c4e381c713ee49dc511c12902f127de1978e0492f307140e482f892bb0cac41c816318e606340e281c90de20be44ef89d3282223143e7878502a2444445f88c1185d2556094817a9183021c9a448bf838a38ea3c2c1c9038a0be43c289de9073058c0c68839146e055c6f148398de21e140e288be82c706344b2816312aa20e44ac81c9038a0be44a486b71bc622fe16d8e3a907325640e481c505f2252435b8e11194223dc2a688bf1da214148458838917f07140e48e99033a00545e484130bfe31a42418ed48e7b067400a8bc9179e104a0b1c96512b2063430481c50392139c270873d02c6257426882f9107325640e281c912921adc76b8ea705b6387a39ec96512b2063430486050de21c5441c8053118625241ca86b71fbe22fc460903720c6230c4a489630a5a139c304873d0d56218c48e8127276623da461c1c5039250da41cc4e712b2182435289610d621cf60e48edb038a3ab417c8e2705b625220b1c9590a5a25940c68015002207140e486f10e1225341c7873d12c21ac483388c11fd2418c8148947107223dc17c8ca10626058a41cc37f03920c7c39382ce8e7b25944ac818d038a072439e86b705f2252239ec1c91b9a251c00a80110e12253430484e709c225640c6847512920a7c7088ed71942141447b8ed1096746441d94475839206340e282f8831b182400a80110de21abc36b8ff300a6288c23a883912b225942e0875f031a255429684b30e1225341c7873d118a1b942e6819d276217fc4a884a3097e164ca0988cc8967182430284b2831b20e44b289590b8211d45118ff300a6182436b86af0c0a12cc2a5875f039237344a3819d002a004437887090b9a4ec44a685ff12a20e3c1af84bd097e1cf44af88cd117e231c14281bb1f421e6c0c6830b123a04a447b48399fe6014c30486d710720e8c9d44861838a071c23c847b03b120e67f980530c121b5c41c83bd275120e67f980530c121b5c50e8a571fe6288c23a89f718e6014c357819d0c12005430281c70de21c6c2e6847308221b942ff93b1094612f425f80ed048610a482b85a912f21904147822d0e5202340268b27282222fc46188390f0e27844309153134a413c4714861941621844d04b27940628441f18a2a94ff14b449789fa8b2f165c2c9892c92f331cc0da896f130a25ec4b4897112f225fc4b9838d0a5e164c2574a5788ea3fcc02986090dae06740e2860503920bcc1cd871b0b9a295c25e90ae94af11d47f9819d0c0a182436b81c500a60724179839b0e36173423992f093ef19dc8cf44759fe6014c30486d70c0a11d4259ca1d0e3511d600a81c91fe6288c6e686090dae1abc00881c50c0a071c378870914fe0e1c1e083a30cd603d423a894d12b225944a98947128a170439e864f11862784259894104ea2cac6168bf1047231e2259c60f19ce257a23ac05318e6295c7fe804d0c26183c49c84752822230446188c5104e27843e78b27134627dc50c84b322892c9e59389a7133e14bc2538418964f319c67389ec88eb31cc51b8a1f1366280c52480d108e9295e63981b50c0a19ac0e48dcd14ae27c450f89c5130a26cc13a80d117ae4dac824906894af06d43af941111762c9c52b80d10c9e366a52bc99912d2295c141827b135a18dc4c34c6781a241a2593c9e7137625d44d1827526d529fe7f980530c124ea436b4a57933a4dac4b44a239fe6014c30486d70c0a1c5450ec39b27511e1663983990f0924f625f807c92733ef42fbc5f70c9e1934524493783924752497c5350a5e2882459c4810bfd20462cc859b12791c7e3b28763148510f6302849f087a090a2c4c3ab073a1c521dcc6870e4e1a9495e832114ae0dec83883b88953175493a43b98d0e18842c4860b0e4e188431e86870d4a1ba42c492e112722a7495e8a57125e0ee41bd8321038a005488d8619098217fc2da867525e645a438f80f1207a12a450e8a4511de27744d880c9039a19346d5471f838e02c49d046758e32173c38a44a98de21c7c45a89e10952237c4088a1889531bc438f88b513c222cc8318675126e0a0c2544937926e28bc4758a25036e) (ReplayFast.packedGroup 6 0xdf4167813107710af60e391a105ba38120d1c6f1031a0dac519809103021c0c15e89eb146a0d9404a81c912b2381c2ab838d0de20cdc2c288031c121f3c66181a2857b27ac51a83650392071417c89d312b218240a389132036140415e8a210d5616540938723162a24ca280c9590392071417c89d3028e244c4f58399853e26fc093817886d709d40c6809107320dac27fc70303010dae36c81c9038a0be44e989eb0c1213fc4df86a7053e0daa27fc6d909fd0e6636c8275031a02440c087030a0213fc36c860903920e62280c1c9038a0be44e989eb053e26fc27fc17906df18240e4837d20760b3a13ac959031a27ac1c681b501220efc1e782ff00a628cc1b7891309fe26fc18a831d194225ec13a850106c20d944c88a35050718dc30b4275838a071c13a8283134e3aa451745018a7e1d8c66544ff86de244c0298a330ec60f3c1df8959031a27ac1c68091038a07240e3835f09fe0be418b86af0e8625ec13389a704ea3e2227fc2bb06de244c029818d13d6024430481c913a6328414f81810e060e663538e0e86df014c0c689eb012218240e281c906320c7c4e986d3137e0a7c0c087030d4e383c1b5ce9705c63b6a0c6c36f031a256404883a10e1e28b42de8705146a163c37884ff1466014c9d489d319420e4c4898501137e0dac18083988a03049c0bd44ff86de06344ac809107421c3c51685bd0e0a28d42c786f109fe274c6508393060e244c280839906d60dc44df812712650e663b081b5038a071c39188ad117241243cd81a904e2030411983988a031d840da81c5038e0c7c19189bf12f60dac39188ad117241243cd81a904ea09ec06089a72292264227fc705146a1d841d081b5038a07240e382f922ae0bcc18b86af0e86115413382ff063225ec4df89a712260dac1cb827519b90dbe0c6809107421c3c5168705146a163c0e281c90de20dbc519847513a6455c179845505fe0c644df891306d614fc4494475838e468430481c905a20b6c17186d31d750dbe0e391a10c12072402993a913a6328416d89131d7205ec118c12702521aaa0c6c1c71baa02444ac823113a606340e48dd684631c3c5168705146a163c1d081b50c1207140e481c70de20be48ab82f30d8e1d0c22a826705fe26fc35389a706d60e5c23a8df2831b0e4c3878a2d0e0a28d42c783a1036a1bc40c687cd05a608c41b789bf1bc60dac3a184758ec207140e387231c4222e411d879b134e09c4133436f926e014c18f8a3320be244a118c5bd146a163c19582310ace069c37b87c90fe640dc42b87e50e4615a41b79186846328d43b081b50c1207140e382bb06d61a9c3918053115a22e4824879b035609c411880c107330f6c99389a6831b07141cc416389ce0ee2048c18d08ea02440b181c9038a0be44e982df07330b746e94163831a07140e482f902c50ce619c87c682c7024423a81c70732468416e8163031a182430286b106d2014c280854b0dde414438980950a5a438427f452d8a06141c6fd45018c12071c27089d109fe140c28384d11bf602544eb44ff838e37fc286927709663afa1ccc09108ea058c0c681c503920be435883690e7e200429682bb0e7a1c9c0e481c505f21ac41b488010d6e14b415d873d065631cc30486050de21c4c35589dd012a152c1b584ff21c20e6227fc7c9206e1c821ccc6b7073207240e282f90de2203c81b8b390f66140427f8e14901f07240e282f910c6249c094927719362a040d547b38d6e1d7c0da87b31072203c2ce89270252241418588669073067425194328a5b1adc3af86b106d2014c63981b5033a1824008860503921bc44da89371b9a1a8438989dd13a216542968839101e128ca1a48398b2a2b2a400c1c9038a0be44ef82dd05be1f360e28dd28e7f11d40c681c9038a0be435883690c0a182438a8dcd0e4e1cf6029801116a61bba17ec9ef03fe26ba048c475031a024417e85030a1a18240e281c905f2382c35884e106d2152c02990e10ddd0bf6048847502c606343048015038a18140e482f905fa1044358836900a602549a1939a8d631ac435a89de86d3293c35b89da85fb07240e282f90c12004470382fd0a0e49dc4ef8ecd0d6213844ed812b272a406a048c475031a024451b8609002a00440e2860503920be44e986b305fa28cc208809500a6153c3899051232237347df813a85fb07140e48e0705c63a4a04ac0150822153c39e409182c628dc23a818d0122025451b81c503920be44e986b31466014c17e86ee857b1a743508129146a26fc499830106d60af443142fd946e1acc51986090c0a0ee434e85850e25024651b847502c606340488095838a072417c89d30d6628cc2a98913028e375a048c369012228dc23a816318e6063437889a7012a0e640e281c9038e36bc6d1823b167e23143e781ab05c60bf204ac1630122269c1fc80d1142644c4121409188ea058c0c680c1012202540048a37073231cc0e281c90de20be44e986b3029e28cc70481ab00a61f3c37788c5280a1cfc216c5571e5102460608163146e0e6423a8c73031a18240e286050392071c37891110f921f343e788010f0e231439f8647085a0be44e986b314660244133839d0b1227ac6e6833706be26fa048c28b050e0a344728991145e0244409442d82c628dc1cc8c730de2030488887cf118a1cfc3e48857033a)))) (q (q (ReplayFast.packedGroup 6 0x339a3a2c4c90976235c4e680c50c9a2e3239ec1c50c0a25244a281cd0c32132425d84c1119a254c2208d3a8b6b005400884cb098e01f22cac149012218242da873d0e8a0cdc00a8149179217d404a81c503920be41c682d706463efc026807700e216540ab89c911ae185425e8ac9139916562ca894912c2253c1838615094612f44a983fb10511cf600a81490bce1cf4048474992da055c4a0473da7f21aec1d5873d0cba18523a2c3371bc6052404886090b6b1d1c2da473f838a071c7028df50472362a39ec609038a07240e3875b04ce455c36946bb802a03b425f80f48b6b1b4c9d4831705ad16462c8858d12591656298852f13fd14b625d8614866f422c19b43998c0a12e425e863c866f1abc0e481c505f200540a48bc9012a024430281c7072e15644a48399066e140c2968595139a16d407780f5098a132c0848bc08b6b07140e38d830472031c4cd88d7075616c614582648b2b07240e282f9002a433c25f899b01da08e46c14337838a0e5c0e482f9002a071c6ff8e15066e27241fd89cd219e12fc4cd80ed0472361a19bc949002a4fe426484bb066e361a1ccc01502922f2404a8a550a1a397a19bc8d7018e27320a4c14907320cdc280c55302d60cd21cbcc9b0a023a7c2828ea6866f00541cc8411012a02440ce8609038a18142ff8a590e8a173c3a6874909ca2d541e980f5066e326c1cb85018a0e143474e4397838a0e5c7734337833a024452c80150bfe1d343a483d301ea18142e78b550c1213943a283990822025419b8b2718d23b9c2828ede866f1824048819d0bfe173c2728a59002a0e642088337012a07242ac89490a0227322acc2dd05c634f2280c19d0122296400a85ff0e9a1d241e980f50c0a173c5aa860909ca0e642088337012a07246db82dd1392266c2ac83fb01a229546df43998292005419b8095012206740e286050aa20e648e785ff14b21d142e7874d0e922d541e980f50a0225244e6899b01a236942ac856d14aa14346df456d98d23712280c1c503920af40ab89531b6e0b6c16f929b072f141474f42bd838a07240d5cc9b1b7a378a0a4c091033a00540a48411083e473a0a4c14901220cdc2b38095071a165430d8397057a14c40d542bd872e05242ca861501220cdc2b38095071a07142b682bd193614046f5456d8292165430a8091066e159c04a838d039238447038d3d0a0316c482b865b212d0af616e82bd1c2e16c4867865b135e08ec71141ab83c607140e481c70d6a0c1c7088e051bea385c36d82d9007a2244824905f11ee242c2e183fb0356140404382390eed0e5e1cb8fc5186e15b21cbc337120a05244ed8313012a14cc4a485c30b2a272430d8615052e02442b3838d002a071464d85590bca16d44e690cf0cb6266c3ad849f072e0efc0608fff0356013489e87ca8b6b0fec6ec4559833a17fc52c85588b2b052404883370ace02541c6819d0de20e642da87030e1e173c2ff852b0a921aec48289db13a227744e3831306ca165444946bb8c121a940e28c9b0392383c16e8e268b6b025419b838d038a02442b38399193605240ce860503921aec5aa85490b6a1c843e184d126da28f22dac5b513ad1aee0e28c9b033a00540e48de31a7a0b744eb86bb14b2433c2ec90970cb612642a484250c2e03b496d831d052a3ffa390ce1f05ba382a35dc1c5193606742ac85ff0a9216d64e884d11bb915664e68949002a071c3a6874907a6266c07a80d1282a36221e9c015038a071c1e9414981220cdc2b38095071a0054399819d0c12071430281c9038e1b6436e91cf0bfe29642da85cf0e9a1d242728b5519362c9c69e82dd12921aec4e689d7111e24147c08149139218344ec884113360f4e13381d9051603ba0a4c1b505ba129c29783fb182638546fd8e1318ee15641e981488dbb014c2dec011039215a62a586e923c9159e0ce86090e8a42bc3694501835643ac06388ff219e243a1cccfc5180a15b21c6d277194223da19bc091033a07140e4833700a60c5c18a831905f21d142ff801106d7403c30d433781220e9c9d443358f8a186a16bc61b098e185a169c2d7038a07241698da285af07140e48239047e3a52150c1c9038e0cd48d04275802a0cda11ac1c5038e0a8413341a3838a071c060823f031b07644d3409592b202440ce86090de206344f5827503461d143a387432752274c3698095028e244c2a983b30bfe0e6400a81c50392071c11a91a11d2a0b5c13389a7047e368c19bc10d01d90b5e0e481c51d2a071c8d08015022a0a8407689a7047e368a11ac959028e244c1c681b5002a07240e382d7066e08d408a82a101da269c19ac76f1b5d08d60e481c71d6e321c0e28c8504ce0d744d38335046a300219bc015038a07240e3833704ce269c0e68239047625ec36e8dba866f00540e481150542269c076823905a708ec6dd42a1822a005400881c5038e076414493f900f902560e48dd7039218240d1827501221d1c9d486d3031a27ac4e9829f137e373451a8959038e1bc404a82d3234102560c689eb039218240d1827501221d1c9d486d313a60a7c4df8dcd146a181438c809505421d0c4ac81c50de20cdc169c2d302f206d41be83db026209c4510859521250cde2ab8deb1be2422c2c28def1bda1364045846919c9068e13a818d13d607140e482f913a6068c14f89bf02f2) (q (ReplayFast.packedGroup 6 0xea43a64801802a14b407845379302233c47c897312fa14fc4004091812214dc363867f0c0a4a6416b861508460c5c407c7290c811f26381870502fd027628f809d124116a626486148a6f14dc38187c90c1213940e480910da6373400885a90279147e40780970a3d203e465809b1259200e46b829f11b120060dd8c168f9f090c0e48a1913b227b44e0829f1b6d1f364bf896d12de25ac3b291428f93182404886d30a6e1c0c27285a90392373400887c9027516a62fa85a88f93182404886d300a6013c1d68537070a0f6c33f85f51f7e108c0fb8618889b182430281730899147e46e809d8a3e027446847bb851e186229bc3990a6d1dde28f8b068e57494c7e1471991a2014447d45378cfe181429b84c50c7919360e2829500e207ea29bc04f002a0eb404887430cfe14dc11a44198a5e106229bc605123618fa298c1c5038e0a34133423581e24392048c04f0bce4b2433e804f075a179c964809100a60f3c0e28605038e08d4060872a846b02440298235148619341e383cf0bce013c9648647038e14c44ca822d011a4482298c09100a608d4521864d009e179c96486470a624a6450645318136448211ac0910c9a08d444087a70e321eec06085370bce013c96483370902111c0dd80530e3e0f1c1e78647094614c43e4808d102628643bb85bf0b291f2622386050f87071c5e04537878e0f3c0e38a2f1026023404d822d132114c60e385310a7e14dc51789131442204c0468099013604a411689208f77013c1d685e72592024402983cf038a18140e3872b84ca14b433347198122013c1e383cf0c0a071c38c872b131a08b431e8c630e062a5a395c05325311c66048805325321caa226c1710e3108d6326804f0bce4b24323823521de28ba11ac64d009e179c96480910a6208d432390ef00a64a6450542358c9a0244029871f009e179c9648235078e0f3c323844d088e43bc3bbc605181228ea395c605257d113622381bb0946182430285570b6e1634272885f10764afc2c685f5094606740e390ef132608b4046844d085613ec50c8a2509760f8c4fe464d8122013c1d685e7259219341e383cf0c8e17d42518605038e2394475872b11a208b422d863d11ba1c0c47485b70b1a1ddc440866e8eef014c476871f09463054464876f86460b5a395c8eb0c8e128c302821904fe19045b284b9098221dc33388df11b620f477e80c11f2d19362658776846b1c9c11a4577829a0af211ac09100a61824353831d05ad02462f3804f259205241d6867d0eee07140e482f50c8e00545e48605038e1bc4845857709721304333861905120f6c5308a6304ca0d743958173018208d41cb80910ab21dba2bbc5e7009e4b240a483ad0cfa18142bb87bb0c9a0f6a3ddc287051e32dc25d8f168aef179c02787bb2591052633e85f50c0a1bbc2bb8617029212ec14486668f7719f43d9c6050c811dde30284bf0e7a0384333476f924e02544ee473d838a18140e384bf0b62199a2cec2d9198916564c4858d183d0cde24080150c0a03c4265866684eb120400a824f021e03c2134ced10a0a3b5a11aca2f11ca28d4877893310f240dc43141498cfa071430b8615084607ea048c35d038a18640fd804d059a024404a8a45171a23ba04ac8630b3a2c52048c1c912522494493892b053e3b42027c015038a07240488095029217d45e483370b2a014c02782f90dde378c1c683b3009a09d4211861900e207dc13483ab219e08d2134c6050d7609a43a58cb707b612e4326c72b0c79142e4cd8157128908d600a81c5038e0a240fd91df04c9013e2ca8053002a05245e48095012207140e387470e861b1c11a850b009e193439e874d8512099a39ec4b90c0a1aec1218c09175d19360e281c707a61aec3268953134628643b282790e7a237c0628d7f1afa08ec6c4473d939a268c1c881b5002a03dc14a8cd11ffe0f6c297804d00e20d744879035060a444a326c3d30d76128c00a873d0e8a132414a8fff07b60134038835d0c9a03444cd899f11fe14bc20c87bb206919364a4894512be23dc1c882790c9a06e41828f9e8e8b1d144a280c911991cf60e28605038e360c6be8d8907f611a4a0a8d85133e1304220404f829200545e4859501221d1c3a186c7046a142c008804f0e7a470a3a2c0d1018e234a39ec595029200545e480910e861b1c11a87470a163b4a027c3b31da600540e28605038e18649fc84bb0982076422087451bbe1d3439e804f1c1a237c32688ea8e7b07146838d0d0e7a343a3a6c1c5191a21a46be4745838a071c0ec8941119e25fc4ba89690c9a031c6c4450b838a181425e84c30996131c1e9844104ea0ecc307850b0166341c6868d0f1a221cf62348dd08a17338c47c42758996005400887d0846b02442ca86c70e861d1c00a8149179202541c683b3009a08d413a873d00ee01c430782698e8a25144a788cd12be14bc13489530c9a0fec0648dc084d31d9413b81bb0946005400881c50c0a071c37884b9048625445d787030e1e258c4a6859906ca1c8c45a88b70f0e278443281011f3a142c1344745894618140da85c302ae266c4ec89c911ae1d9429780c523321e7c3c3883d10be1d144e684b90486272c5d785990e0627723a2c64d1f2d1cf613a804d0946005400887490b6a1cf40ab899b13b21d1403e89c9097e14bc4e68419112a) (ReplayFast.packedGroup 6 0x19022dbc01103921a846e6844d026d15de362875a8a6f013c2eb819d0a8617fc29b841b0a4d159e02785d70c1218148728f1f210914de02785d7033a150c2ff8a5f0c12005430289f5070203c48728f1f0e36160c20d940e870307140e383a904cd0cd602785d7033a00540e281c9038e3d741d2915705f20cd452f85430bfe27d4264826701e10cd602781c9038a0be41d282f3062e0ca6364861a857b25d457785368537005423f840e850730dc2ff41a38a9604da048c9cd1336193c4ef404f809e0af440983ad03460a6c1c083db051e113431b8091033a0ca42ff82830a9e1862141c04f057a204c1d681a305360e041ed828f0506113215ec091033a0ca42ff8011066a21e415e45298c0a254433242bd8392068c04880150822013c30481c5057a06b417985670536068c00a8335002214a40278411057a038c03d8729035a0ca430c89510cb61d6a19ac091033a0ca42ff855106690a6e048819d065217fc2bb85510535159e2b386d68aef15dc14d42bd8a520ca404884990b0a49e214dc29b0a5202440ce83290bfe068c30480110c0a072409a81370a9613dc15e82cf126e0ef41bf817f0e2a292c32d863e8aef0a6c048819d065217fc19ac5530a9a215419a43618aa60cd215ec1a30c1207140e48ff30e8e0bcc369429b8a5202440ce83290bfe068c0278609038a0724409895f075a0f6c15e855305e606cc369875b0cb60a6c19cc16b0f890af6027881321ca02440ce83290bfe25ac2a4854f009e204c1d681a312be0f6c138817102e614a48458609038a072437880e301d60bcc369875b0e2e196c47d871f0d460ce415e891286730c4c2db8577132227ac4d38361071207fc19c45b793a6262c4e3899b13b2275c46b89d106c20e2c2db858b096e331a15ec6090da6241447e8475057924ae49583968d4706ec351496b809e204c1d681a3089a14a4048819d065217fc0e281c905e625ac2aa896f9b9a4b6a4b5c3ad0c12152c980875b129f196c30a46a38372232214dc0e301d60a6a294c0910652068c02781c503921a8c0d682f3129e14a41ed88ef0ace1d6a294c091033a0ca42ff85290a9600442a9804f026e257e1c2844c929f0044048819d065217fc294854b0aa6013c4098136916b0054148828701e114a630481c5009e1a8c0d681c903460bcc36980150826422c048819d065217fc29586050de214a41b488b5129e2544331891b12723b9463f8e2292a3182430286370526298438a494f86d228cc4e98a3714260c1c1ca85c5190122d6294804f0d4606b40d180150c0a22d44a78b930c81253e3518011009e14a440981a3035a22d47dc85fb0122067419493b70bfd22d6304860514c20f6c3e4c72d0e2914a630481c5009e1a8c0d681c903460bcc36983290c0a1d6c3e488ef07b622d41bd85290c7d24ae2ac89219ab20b6c6b9426985b609a247dc6090da607140e481c71466276c4d789ef132a0e5c0ff855908ea381245ac529065202440ce85ff116a154430a48b58d46013c19481ad0c1207140e481a305e61b4c3ad87c9089a22d2294c04f03461a8c0d683290c1207140e482f30da61d6c294916891df0054302824f20e51f2630287c9070a0f6c1278a008d47013c87286a291d713dc1dc48e989ee155245bc1c7048208fc8d046a3809e204c048819d065217fc0d186090c0a07240d98f1f077a1c5442b8893116e1a8c16748b7809e204c45ac0110269215e2a885008e2707140e492608653068c02786090022071430281c90bca176c2e885dd116e1114389839f06f205c480381af05e61b5c194836910ae1bba194c1c50c0a071c194866303b224e445c432980220a6431b80b7065218d404e4329838a35bc6198d7683470244027819d0c12005400881c50c0a071c1df83cf00a60ca418c86d3211622d42a885ff0bb617740d784130bf62c84409836904ca378c7738f03117224e431b863502d22d6c9e6809d1aea35546b88505034522e60e28eab18663baa45ac329064621da296c0b3119e337c47c43298122013c0ce88b906521c9c1dc8b210a9217742ff43299172422c0ce83290a9213ea194c329062a182402986d30a5a0efc0278011026e204c2ee915b0eb50ca645c852d00a60244027819d00220ca445a900f0bfd234631a86169173014c30d852d809e004418e852d063a0244027819d002217742ff900f1171233624685fa9173013c2ee83bf0c12014c18b86d326321d6a45bc6090c0a17442ee871a916b18240e281c90bba225636782f89127004409b48798a9204da43bc0530c35219e0e281c9137e26d442fc559072d215e6e6869d0279024633f8090907707248bf452d902604d228fc3c904cd024602780910a5a014c2fa86090c0a147c41d863f0e4e1bbc36b83a5275120ee30486050c762c7a28fc0910a5a014c2fa860910761b5c41e86ee813b147c04e898c90831ca430c483d8c0a4b6241dc04f0a5a0e9402993a89073373409a48138c1218140b981710e3520061c281348d6307140e388388a5b024430286b10a5a198a358c091009e182436788010d620da473e852d102624e241cc0eb03b1204e3a686168d6307140e483a5213d0da63588369146520062d48091009e00540088617251a179c0e286050c2a12ec331874d100206cc1df83c103f51ac63588a370d66274a3a6c1c5038e))) (q (q (ReplayFast.packedGroup 6 0x7140e48d8f1b26045c6278d7a815b02fc00a80f5015a367208bc1c5038e22d46cd40ad8bf602fc00a80f500e2013c0ce87450c6e045c1508531128a268c2078393107a175429b84ff1e4a0de413f836d05fe24dc53080ad05320c042fb852885ff02fc00a80f50542013c0ce8745107a17544d984ff128a0e4c4d181c9079e0bfc029881d0a5226bc046846d0d661ffa08bc0bf0c6e1d1400a80f500220724186832b053e05e4056925306fa20ec167818f063a487408b430d817e18dc3a2801501ea01c41868945134626741c983450a7609fc1b6852905fe0c0449b80ac86db261c1b3836d165602b213fc071130e09c413d827f14c225a44d681f90f7914ee05f89a3133a1d142fd804f033a0054238846d0a7614dc41e840f1cb914ee05f8745002a03d43848705127244949b0436d930e1d1400a80f5002218140e4836d06ce248c056925310764f340c7921c8a5302fc4a285c7036a013c0ce86f11fba26cc2ea84a90e0a1c3c362883d136226ac4d7899f0ec2163c253853b0fa50c3605f863700e2071445b839110aa16a44a18273061a252c4a0430d80e202fc4a18745009e1bc414a8a6105fe014c191831d12c223dc0568763037214fc1b387c7101622ec7f4852912ca12a4357830c8b5322dc05f86370e8a005407a80d1121e254c53080530c2e07e42d4811c92a722dc3a281c5052a25d44a5c1cd1c6d243e0e287bd0532298402981f90c3625d403981cd121e051c6f8485590aa252a4a3c1f923c9215606889e6907b150c26485fe89ff013c30486050b9641da149c5450da24de2056c999137603444a34071817e013c0ce829309fe02b40388543099217fc2e5817a90730b7416f8df08c6f25244e680d1133514c60e4883c80e30a4c27f853102260044056804f033a072431b86190c2a01c42a285ff107214da31bc29309fe14c408980ad009e067431b85370bfe150442a483d9b6e0a844d14531907a254c3948967077e014c98c853092a70a4c27f883d24d6254c084804f033a186430d86370a8a14dc2ff4953838a071c4a981d8907b13fc41e829309fe02fc027819d002a1aec07a85d30bfe15042a3896a91f3151c47c496b815a224a41ec7bd1079259e4a8872889ff013c00a801109fe15042a285470a86233e03d88ce92bf07140e38cfd047633ea4a9c609038a18140e391490b121d2c31b8662916b364411d8d8e85a7398c4348e3885430b4c15048b381163362434c03d173d13fe27f8293002218ec420c18f01711cee0778495116514a659f873b12c21acc4a444ff833a14dc2ff867f0a6e0a4c302845b0c790a4e05f819d0c1200540e28605038e0a4c31c863b0a6e14a442084ff0bfe0e6407786670b124522420c4ff1081145628a85fe8a6f013c30486050b9627e2294c4ff052618ec2948a6f038e0a4c31d8639009e18243028bed051e19d438a822d077a14da420c2930c7606743048605052213145f986750bfd20f642086148a53013c0ce86090c0a130454a89f90bfd13fe14986390a52013a149c1c709fe0a4c5f993a7017e05e23a2c74512a6237c06289a2902700540768ddf1b361d144348953028e2732294c5450a86185227fc1c7107a181431e8383045a0a3c1e78bc1009e067427f85290c32297c49c8e7a89ff02fc38284fe820722d431e40bf820602fc00a804f0bae06744af85ff0992103c40985830a41257e409804f002215042a3891f82e604da087c6350c2902fe0088015033a013c2eb8103021e12fc47d88130c0a16140b9849d22aa2c8464f86650c6e18d405f48fb8bfe151c47d48139026043c87248138c0a013c2eb819d0c121c6c40985ff0206132c264891f14c225460298614923f132c26482950c3123ee08d8119052a2a6a2d8c1c5038e16c2409c8130022043c02786050c121c6c1cf8aa511f3150409b48cf889a04ea14dc1c7191a0a6a45ac1c707064e8243cc0110a8e218e2a0813a8aef2a6c2b3c31d0275043e2b380150022013c2eb810f0a8e067454d8541039207e41dc91e48acf040c027810f0a86151c2a285410c2a303c2268b88821f040c02785d7033a17fc26484cb021e043443145378aee185214dc8fd2341040e14d804f0bae067408185470bfe14dc00a861505ae12f433e840f0e9a148407885668537072402781030a6e151c14d8b211b9a005400883b300fa014c0ce86090c0a204c09e869d03ee298438d858309f50a6e2eb83ad053616de36285268207040c2db8537002a004403d844d02050a6e2eb819d0bfe0a6c0d9444da0124a12081d2db0206204c2268537009e175c5b38879116a014c5f348b58cfe185243cc727089b1134081c5370022040c05c80b70c721eec43c484180a6210243cc015002201ec431c1c50c2a014c7a347c5897a1d1e2ff85450c35167603d9284866b013c0ce86050e4e0ee47ec863f0a82502a081c011020616dc09a4103802a14dc008807b066a1bc43a387c502063f349344103802a004403d86a3130225b44b888f9119e247c3b1831300a212d4081886312cd040e0e281c906da09f404b810319e2167467948638c6e18e44c189730b320dc4431809915cd1f1629b8a908e8f14dc30a45958a7e16e42ca464f84f20a1446945b783923734029804f164216dc5f34537809e175c0ce85430bfe13042638a5f0c0a14dc1e081b3116a) (ReplayFast.packedGroup 6 0x305c0f64c67806630ca631c33b18c32dc41ed4c3381121df2617c46b0112428a57cd42b067d196634784e109ca0f8455489410e221b84276865915f2108c30a4c2d86ae2bc42c2812d02fd2fa67c58be918ed30a61778fb1002e47d260fc1232161305e1628c96982b00dc2389039255d304e2358460981f0b741998a8098130494600c50322f5146627e851882bf14140af4bff809e45ba5f8c02327710806013820097cf011487f4a3d947a0ad25ebc39d221d2f562628a5a979f14bc80841a98b8e06a23dbc2230f6d2e7e18f806e972b150c2904b93a2d22e2422f8cac9713187c5ca4b6988ae4362584c1ed16112d96909904296ab021c11c8f370ee12cfe236823f15812c8607880f3001e05c405c4b1f88e221fa19fc33f18c22c5617283da961b2af40bc81810b4a43f2583cbaf160e110a245c48b0bfd29be53781d708be0cac5a34b0788a617fa581c7071ce92bbe16d82df1c752b9e2a38b1c95970c8c8804ac98a0e0b7c0af4aa59e164df254dd2651fe12a464428f5f14a529fe1cf80ec94f7022c9194a6f8c623eac80c817703ad295e90d813c8ad715ac2ff47118dc2250436983a70e21292e02783dd188129160248a3fa33a0bbc51ed0ff057128ce2a48af88c9319243a04a25807205747c981d28deb218c40380470de925f62cf90df12f9131e370902d0c36131c21345a38b462c0a500c3c127c11bd62f3909c83d7022c0f5436586ca1bd24fcc03b268127de27b92ca93eb048493649c1806a2c32298c2430a6117862a785e081ab007406a41f1811207c24ddc03918e910262f384089327048c53d498d82463c8a1b8c1231f6902561b88094931318b489f4983810e40ca4bfcfd11ec525f60248bd48a6714cc7c3497587be4b9a4b9c34926ed19a6022866892e30484924496b824a0a924a9c4e714fd252e5b488868ecf13043b349478bb650624a1c02723cd2506342927e9223021c65c490f851a2ffa486c3951fbd242e045820491ef011498448d1862e44e245bc493284522d634793be910f16849d848638a92409242ac5a3236d20f63159172876333247a4418b8762062a385c6290e1520ee0928f589017048495947ff8dc21a14352837f25151f4e36985d50da11f160458f3a8f0b1524347851b083649fc57c84e48ec309145b8473d83e61bac30b469b8c161a6c31e470fa81e2baa2c4cf150062162461246798dae1b448f8940f0bae17de2a285fe8b133c2c3d4815d00aa41ea1bec1d905162fe41364335802a004403d87090cbe1852186c90b12220f8c4864305860a0c4c4ed42bd80f611320a4c1c5038e0e748bb40ad8ba617543354071916e07140e385f6809f02b402780710b965032038c071029106d6393858882930cd405640bf836a06e447b40ad82920af405680bf009e1814186837d0a6e19dc2da430d809e306c0564149857a02b405f804f033a00442ea874b0e8605241e78323063a19e20a4c04f015a1d0c2ea8011039205242a0830c829306740a485fe8cf319e4366c8630bfd14de0ce80150c0a17fc366853709ff07140e384fe8d9b12043c2873a89ff0e74614437d89fe06741be85fe8d8b138c9bc46798bea067400a81c50c0a071c33c8a3f0a4d19e652f8543107a17fc07784c704ca199a15ec0ad009e067415e8a5f0cf2175477f4679833a013c15e85430bfe181452f84c7002a02b44fa80bf27f2199c77e81488b6b174c2ea86628a77261c1b38998821b0054008807d0b6a043439e45378cca12f4335437d815a01c430286790cc612e432042bda75e02b6027819d015a314c1be83170a760af429b85ff0a53150c30d42bd8a760df41e781c7038a0efc13380ad06320c5c0278c5300e202fc0ce801500220af4294861b14be03d4443811a8a53071c0e28267017e013c00a852901ea046c63d80af152a05ea294c19d0a510af61be80ad062e013c62988d1017e00541be83cf038e07141df826701da02b418b8319002201e429d804f0d9a314c0ce86f10c36297c2a187450bfe172c15e8cf9022e383229dc37d015a0c5c0278c5305ad0df602780ad0d9a07140e49157015a01c4027819d0c120054008860503920df41ed839b09fe1c5438d853b0b06503c387840f09721b12387ca95098e190229dc5ff16ce0c321bec0bf06fa0de41c2817886fb1824302941a815b01c4027819d002a00440e480ad14be174c1be853b017612fc2ff85410a8e1c3c5c491e524a60c7463d470f8a76067402780ad14be174c008807106fa02ec25f85ff0a8e2c742a2844d015a0044038837d0a7602ec02785d3033a12fc2ff85470a822e22384c1c5038e03940ec45a98f8a067452f86188a770df40ce804f015a297c03880bf002a181429d85a918d61c14076870924d2183c3204709809e174c0ce8a5f00a6185492d84bd09391c160e281c7051207ec1df82668b5314ec1be80ad00e2013c0ce80110c0a07242d486c5897a19022fbce47047238da2d4c5d30bfe15042a389468a7f01f454d84bf1f1914ee02780ad0ba6067452f853b08971514225453b833a013c056852994be186a1bec04f015a174c0ce8a5f0022072425c85ff0a82151c8f2836da01204ea056c071017e013c0ce8609002a00440e286050392071c05681d907a603bc1df839d075613fc38d82ff0bfe2bac186c54723c90bfe265939e84ff)) (q (ReplayFast.packedGroup 6 0x117c189886903c62e04059899f0ba6067428a88ff02ca12fc3a3416580aa14f40dc83030182013c00a81c9038e03b446981ad096a0a0408087a30f4e418c0b282db05c2352469f8ba307760d74196835b133902ce18985d309fa117c027819d0c120054008866101ca1c245c0886905a2078c03e8515016633ac22586d08e1320a42ab80e5062613f422f804f038a07240e391a10e76145436d852d1a5e32a46838ac10076048469985811eea34d236dc1c505121c2402981fa8a2b472c46743138a2a1cec189851510522694246860521ba03940e286db119e34c4382852c934b155c0e391a10ba6117c027819d038a07242c3894f1d263a849518e9a929f1444559482981d62adc0c045158626067400a8011133e20a436d899b119e23fc4a78ab308fe437c8f68514929f07146f58d31028e01444a280e311a5233e2e9804f033a18242a383b31f7e17fc5598527077e120492a4829838e0c4c8d0804f033a07140e488290a8e1644559899d26b23a4a414c313002207143b58b1d0d7636c471885158a82067430290dd08ba2692189c515009a20a406085d3009e004439d899d133e164447f876b0a7a36c44a28545135e0c4c60d8cf1136644443e5906302cd1dde02781c9038e36f22c8c0c10ba6013c0ce8015002207240e385470bfe36c425e84b9097e06b40bb8171135a01f4469835b1356248c2c8832315060d743bb473b8ba6067400a8011038a18140e380eb01ca01ec03e8547051217fc39d8267097a12e41ce8c831781145641485d3009e18240e486db0a2a17d424084bd08fe12fc29388cf0cc21c1436883b31b6614b46a248cf809e18240e4899d133e266c469929d1a8a0ecc02888fe8a2b1b6c2e9804f033a18140e481c70bfe151c4a788cf21ba144428a8587156e267c47f899b19d60154028896911a60a547fe8dbd877e0f1c1ad4ab7809e03ac62b48cf833a174c2ff85410a8e15144148ab7133a03944674ab78c1206742e985ff0a82253c29284e3002205d447c494f833a174c2ff85450db620a402786090da219844ce894f25391b6e02781c50392071c17c86c925c61b6c1cd835b078e4ea2414c1c503920cac6de82f90d924b8c36dc539038a07248ab82f90d9236fc2e9819d0bfe14ac2a086db0e1207140e482f90d5e267c4d788ff11a60c4c25a805110511b6e07280e3023e05e405789a48a7307140e482f90d9236fc357804f156e030400a80110ed601fc03d8181100a12fc57589af11fe26cc4a285390626444444e86da9b7f174c0ce854725be17fa6dec32b0a2a174c0ce8dbf0a8e17fc29084b91b7a266c4e489cb01d6060426d83e313a136f66de81c91b8136fe19585151b7a174c0ce81c91b7e17fc24084bd097e36cc6e0c2db1c9d36ce00a801100f636cc4cd4dbf865614546de85450a8236fc384899a9b7f233c07280e311fe051c4a24dbd809e07240e38e071bf60ccc70c48cf802a00444674d459a8a0b6c68645158ba6013c0ce8011038a18140e490dd156611fc28885150b0e151c17c818101d6038c3b5899f11fe266c469805119d516ce19185b290a7132478b451d8c9a186a287c015097a14721fdc5bf07f63e5c429850e9b7717643a94db7838a071c71d8e7d0476392a6dac01501ea0e8c1e94db38e0a18626d8c19d002a03d435d85d30bfd36be762823b1dd536a618b86169b4f182437286d2994332841c6891299cb42ac2ff49099212278c02888d8815707140e38ce50155369630490649b4735fc6fd846b1bf9362602781c71c4a0ccc7004d85809e07140e38dc11b9e371c6c48db51b560ccc0674c2b98562732150c60508824fdc23c82a09aef4f2c2ff4d758d663a62384c0150022185430d865f0e0a1c2403d49a5934226941f1899e9ae307140e4839705f231a42ac89d69ab3181433585309aab1a3c2718b5d285133660e28cd89a7b08fc1e84d3b811211ac0df4d0f886a3eec80f4cfd806e47ca67dc08b041133ce22f8b6c813f03e404f4cf187421d62245c4bb14b111ee23d848a99cf339c120823f1d15339e6d3823b1b6133963238da9048236ca28ec4cb01e110fe2c0851d087d2f7634b897c9773013c7d340ab9772371a035c295098a02ac035811e907f13148d24827904e20fa597cdc71b961cd46e4476b81c603a403d456b883615ac2ff8bdd087d1476243876a8a2b147428a4a5b84762b6a229c04f2015113e2278623158a1102227c62308a6113c52d8b2e975b013c5d64ce38cfe307266fc58b276933763fc908899b31a244574cd18c3e45a433b825b1781128609284a09793439433c497d89c225f42724ab197922ac42084ccba25a146c4be84e0998f14146614cc59f023e145f44cb9831e227e09e889f026d32b62e78efe993f0ae41b982b48ad715d42b54c9b88a6113c2ff4c878666048456f4adb85c6333484086be94d7013c7b34989803e348a44fc31f22f91c2e015889e890b12148b48eff0cee321c535904b0e162622558c41f0bfd29ae55884851dfe321c31483df002a29ac22088af15b61b0498c4c87890a173c5354bc397862dac642c6e7190307e48ad4bc3a2621d3c3a890e917860f6c19293ae98ff2dac1ad4c7b851e43b23e0d06d245e1f0263cc2dd02b131de2818a76848f091c12b806f1efe085263ac5d90ead0cee122833b07b525f6024897c83db) (ReplayFast.packedGroup 6 0x7ec05981c905f20a5c19a86150aaa0ebc0d6936109ee07241678c0a852f07240ce8165097e0c4c2ff8051002215a2141c19d02ca12fc18985ff00a202cc0278011039208dc1d38da7077615a430a4237809e18240e281c905e64eec284875682cb01440d580e5002a02cc208804f0c1200440e281c9038e01ec36d8ffd24d20f041e4915706b60c4c0b286d70a121d6419b8479036647340c04165838e01440728015002201ec7fe83c10392013c1e4835b062607148ab829704e249a439486db035602cc302875702ca0a0c6e6863e82cb0054008807b046e06940b28909002a004403d81a50d4607240e3829f06be0ca438c81ff23423ad475d8a551bf10ca650189fb13fa192c45e42378d46266c4e48905138e277c46b89d9096a0c2c1c5835f0c963e7a028c0e50166013c3048015002207240e383bf00a60c5c3bb831d0da60c4c3ab836912a2243c11b807b050601440d28d471aa2271c1998d4280a3059419489c9120a014446b43298d460ca448988c91232241c13b851486531824369832900a209dc4fd89ff13c614561af9014865307244728803029a3842141c015002201ec4da89b71206235402881a4846f039418e81f9181631aa0d5c1ab25be02cc6d2819d050506ae07280150166004430280530c1e14cc25c84bf00f6203a072c1ab01ca0ca405982370c36014c29993a907461aea11bc0e5038a072411b83288357039417081c503920ca40d58181046f06b443b82f2835702cc19481c50392039417c82e10626013c0ce86090b0e11ec24686e52485039605983290a2a038c65080e5097e0304008801500fe10440e281c90c36142411b844b0a6606ac02ac97b122601544fd4533833a18246d28d76846f32840e28d0d1a0e08dc6464509833a182436b86e514b108de0e28d07038e34240d28d1512da266c4e989490a120c3c11b87910a6514561948011002a01fc059845f009e18240e481c70a5a186c30c851501da328411786611052197c6858d091a2e1b5c2ab8d1106664e0c68a4515897a014c0ce8011039206bc29c43298022005403f83290a5a02cc02781c50392071c30c84bd0a2a186c29e8ca11a16342468b8d0719ee303c68a86e11a2514f6029819d002207242ed85398ad217fa28ac619097a00540e280b30822067430481c905f20b8418985ff093e196c8c0447f8c121b5c8728ca088ef0b8436b4329802a02cc208804f033a071430281c9038e12fc935811d0f7a0f041e4915706b60c4c2ff849f0cca369c3ab43138b9a176c0c040b3833a174c2d480b30ba6067418985470bfe12f41948615072712e425e81c7072606440c793a50f650e4e00881c9027a37341cc4329833a174c2a385ff009e04a493c84db0a4211dc2c343138022174c0ce80150c0a0c4c2ff84bd097212fc03d89670c810c4e05985d3033a005400885f50a8a15048f6813b11f60c7403d9268831305e41d7839282cb267c47f805111a502ce0278011038a0724059822f02ca0be48ab86c905c21abc6df8189062e07ec026876b1b62060429585410a26252c186889713fe289c1f18a0c831307140e4816506520be20b2c5d3033a005400883130a7e0c4c02681890d5e02cc11780c10ba6013c0ce860900220594287860f0bfe1b4429585470a82144c32d876b253a06044a5830d112e258414089da85fb23f444b82fd132905962e9819d19ca0c4c0c48165016608bc027848108fe503c35d81ad216e182436884b90c0a07dc37083db0322145454186408a2b013c008817f09b6168c1cc431382ca174c0ce8605062615142ff84bd0972203c30c431382ca4a120c4c1650ba6067418985ff0a8a0624942444b994a24120d2c1c5039233ac0d28d2e872706541ed4189833a174c18985ff0a8e1514059822f009e00443b5861503120e4c1d783bb8cb61d4a1c9c19d0bfe15142a386150022005403f804d0a8214ac060860907420e4c59586a50c6a0c3418281670f621ee4824889b0dbe293c88889608727067443c85fe831306742e983130bfe151c008801500fe05940fb8b1d0ed601342a085450a5603041ed835d08960de41bb817b0726133c2c0845d158e0c3418283bb03120a04493444b833a174c18985ff0a8e004402787570ed602cc11781810726253c2c09131092d0eee00a801112c2255c42789628727013c0ce86050a4a43742c34165816608bc2e9819d002a00441df80530eee05941c983130bfe151c2a0856700fd0e4e2e9804f033a182400886d1216e0cdc24685ff0a8e144c3b585870301059602981650c350c4e2e985f508fe149a0d2c1c519d6336a0b2c51500a602cc11785d3033a004418e86150a1e1b32059c04f0c1207140e480b3133e05940d2851511fe0c4c4cd83bb07260efc029831d0eee26bc30a8999133a13ac14f89b30da235d21ddc5d3033a16a21c9c04f002a07140e481c71ffe0f041e4829506b6234c4ce8051195234ba189c1c503920be48ab86c92056186a170c77714390696059899f0182005400881c5039201340d2876b00fe23fc4a2853d0502266c29c839b062e0bca140c393028e2aac81a41a5809a02cc06085d3033a151c2c885ff133a14e425e84b9097e266c4d689a111a61d9414281a503761e843c38fa12286061c4cc81271245059618985d309fa117c0ce8015002221a40f1853f09fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c3bb8c5712b2459c4d388e501da07340628dac815f28b4027817f13860de451a86f31d090266047819d00a2297c39980990c260da404d855100ee4ac204dca2d0c121ccc36b89d3009e07140e4809b13d61be476e8eb105b638aa04dca2d0b76182439986d713a60e5402781c5038e05c46508c5712b238146fa81a7134e08ec62240998976013c0ce81c502fe270c0bd87770792176c0fd84250bfd023e0ce805114be1ccc25d80110b9a11cc2ff83690aa2152409b86090e661b5c0e481c702ea05cc4f58ca112b238141978e1080a307140e380b300a202bc0b283230c9a08dc047818717da02640db89fb11ca28dc503899109621d7c04d827d0b9a05dc0ba8959126631cc2cd83d7031614ac06080c50a6e063213ec3230c9a239450384b1145a16341f18a211f8e04a40268a51126506de5f686090dae0c8c3268015082207140e481b713be284450188f3132e12b4297809b04fa1394495427d82ee05d44b2893f0b86055c5d883d6836f2fb430486d70646193400a8411038a07240db86b704fa05d404e89211add09f630484e5050506de2e0875f1392272c4c5852f095a0f5c1f1838a81330594047818717da02bc30480b3046e1b5c02883230c9a0054208804f033a12e404c85ff110e176c6d2817b18ae049c09480ed226206dc13e828311ae275c4a4899b13a203142688b2e850707141cb81c90d6e09a46f1427d838a0e5c0e489df12ca26cc2ac81570e7d06de4fd88e513a628dc51089bf145a26444ac84b5125e0c042c5827d1569061e0ce8187097202642ff88870bb6449204cc051013205920c3c051036e0592047c05102ca061c04781b7831e2bfa0c3c31300a205940ce84b90bfe02662a98338811f02bc059823700a20594191864d0506023c04c81b7030e0f8c46d41b787c6280a0c3c18707c6278a0c3c1bb12a612c42c9875f0b82219446281c50c121b5c00a841109ce13841cb81c707c6272435b890d066e0ccc16d8e04813307140578609016608dc36b80150822139c270839712a60c4c028816506461934027819d0c0a27cc4e588dd13ca284425a86b703761fec2808a090bfe161c23d886113421cfc16d82a0811f0a0c18980af0c1202cc11b86d700a20594191864d033a071430281c9038e02644f989cb11ba27945028a11096a1adc1ca81bb0a9a04ac09485ff137224b425e829f06020d7c5058d731d32384475d82850042023c04b815321063e7a04cc28300a20594191864d015e026446d88f311b2238c29784ad0ebe1704095812911aa232c1af81b70b36335204cc313046e0144057819d039206ec0c389df145627c42a6812b02520e242ff89c5127e12f414f830106be02642cd8a49177e0cd20c3c283015e182405982370dae014402781870b360e2c1c98929102224c419b884b053e24921c9c127025227a44de829f066d0e2e9f389d0830f0a0c2e0875f046e01441c589c913a2291c0948fa1030e249a1c5c2830b8212c40dd8313015e182405982370dae01440b2819d0d6e0e5428085ff097a0e2c4f189ed13d214bc5e78129095e191c0bc86b113390e2e19b829f0716049c09489bc87170c8c7df804d0962071c1c5812b1fae263c5288930871717043af84b1136e2494297836311610cde35b8c6c85070c4c05780b3046e01440b283230c9a067447289d3146e281c4f581bb0ebe0e541418a210a9a04ac2ff89bf025212f4180835f126628bc2cd8335850a2c42141c28313f508de0288165064602bc059804f033a18240e281c905f20b8417986cf06260ef42a9860f21f217fc398839882cb01440ce80150022062411b82e106320c4c0b242378c3602bc30480b30dae01440c480150822013c0ce8011038a07241d9901b00fa186487084bf246e17fc2e685db0626315c892817b023604a423d8495274608dc19483970ab227244e883e313950ca64fd8a2105070f8c5034237838a0a5c71d80e58392071c6348ed51b5e313a057c051015e03940c4c5530c35039605980510bb202bc07283bf033a005400881658bfe24f47df40e5809e18243ac80e52776043618c93a881cb06742a983b3021a17fa057c5d900a202cc027819d0c1207140e48323015e29642a980e505e64eea072c5d9009e18241d386d307761852057c0af0c0a071c25e84b901ca0f041d6817919064e9c32040e580a20c8c057804f0cc217640598609038a072417993bb0eb20cdc0d98a23072502be0288323009e18140e481c707422a0c275835b06f218fa028c0b300a2059425f8189015e17641d08236815f062417081c501ca01440b2829503f602cc0ce86090c0a1b5c14185e50bb632840578b1d08f62fb414b83690c1e4e8c3204297838a0a5a057c18905c202cc14185db1942013c2e68c5702f6182436b8165097e039400a8411038a18148ae80af088610f4332860f06d20a5e5938df48507062405980e502ca12fc00a8411033a18142ff8283093e13fc897428383120b8430480b30dae071402880e502ca0a540fd80110ed632842de81ab86d2378a0c4c1c500a203940b2829503f612fc0d580b3009e067400a80110c0a072418985ff05060ca417c829707b606243b5818102f2252c57083850c8506261898295038a071c0d9915d04ca0622194c60923010a5e1de8283033a059425f83130bfe071402880e5052a) (q (ReplayFast.packedGroup 6 0xe6c07a8809046f046c0f4c74504fd059e30481c503921b3c17c8166836f173c1d08180835718240e281c903560e6c0c085cb112906ae0b385cb224906364d989af0d66266a0b3c6090fa60a0c6508369052d043e0ce804f077a1cc427b852b013202440ce804f077a1cc41e081010c12005400886a923da0634087811b0579043e0488011020247b404c83c1070e014400a80c101de03d408f83a3009a043c186830502ce1ec43dc904911361b7c50d81a912c106360288609002a30142a181ab01ea0e8c1d586d7031906ae00a805108260f040278609038a07240e3811b03560eac1d383a10e8a328436981811b1a360c6be8d8b1afe361c6c08557066609ba0d5c609038a072436782f9031b32840d54099812206741e08015002206c40d685ff031a06dc2a4809923da48720dbc101036e067402783bd036217fc04888e90e6106de0c6819d036217fc0d6809107820054008854316ce01ec8f6811a831b067402883ad075220240d885ff074a04041cf81ad01220f041df81c503f6047429481c503f614ac30486d10022071c1b4861b0a9204dc8f693a70536378c651818d1b6e38320c6c1c705fa350a048c19d077e040404881b10bfe15440b59269031102460ce8101031a05ac2ff81b70506067402783bd0e620f041df80510c12005400881c5025213d4252817902f60cac5eb839b012106de141819d009e0ef439883c1077e01443048015002207143548a0f024e2804252817902f60cac22a80918742155c2e586d306d220242098ee711720a5c2988add012211d407287e5255e36b20c6c3c1077e06740e281fb031a17fc2a88188831b0efc2f28fbe820300440e48dcd031a1a749eb8277046e07246e6818d0d3a06dc30680110276014c210804d0c2606742a785ff0506283c028804f038a07240e38073039a0a142eb85dd0e2606c47fb835b07b607643e782710a6224e433888b91102220c4f088670f4e1f8440181bb096e04043e6830903d20b746e880c913350a160e6828300a60144027819d038a18140e481c70fda11741428bc10782199c298874506b60bd43aa87cf12722e3440188d484ef0634370827684fb24e46cd4277833a09dc2a985ff0506063434e8a0f00220054028840f009e06dc0e48dcd00a6071413e82a100fa18649d782990c6a0f6c0d8829f0fda4d846da852506520e5c9bf83130ab230ac4ef87351ccd0c4e1418fe3052d0a7e027829e854306742a985ff0506183c0fb87ed05090a7e1d08b0c850b067430281c7045a3f9a141c0510c0a4c3a13ec3b304ef063434e81c912dd09a600a8051081e06946158d0c846f1b840c641cd80a2005479541b7831a06741c2837902f205fc2e890ac831b07246e6804f033a0044398838506f205e40bf85d116a617fa0c3c7bb0459038e18b9268818b2f2c0c040af87820f241ad40ab809e07240e3808f86e60d6a03bc04f0392071c76d8efb06663b22028c19d00ee07140e482f90c12014452f82e1062611cc36783a72752013c921865b1b5101de0ce805114be182403b86d70da61764239407780a2067452f804f00ee078c057808f0bca153c1b483bb0c2d023e057808f00a212ec0ce8a5f009e005430281c714b217fc1b485cd0bb6369418980530c1a315c33280c50a1a141c1c6850b1f8201cc25980ed01563afa062c19d00a212ec52c860514be02bc1b4860d0bfe0c4c2ed804f0b9a315c3328077011e03144ec89df1336192c6ef40c58626176c02785cd18ae36940e281c70d6e26cc52081cd072e37dc6f78df1090612442b18ce6815f023c028819d009e181405784730c1a17342ed85d90626315c3328de3009e315c6db850a815f023c0ce805114be005405780c50bca30140c38de2818b067402884bb0bfe0c4c02785db0b9a315c057808f018a142c6f140c580ee07140e68e3a815f023c02884bb009e067400a80af031a17fc2e685db1b4a0c4c07189d702f6315c4a480730306266c07688d7071603142688dc8831b109402840af93b6023c02884bb033a297c02780af120a038c2ff8549180a27446f1838d157a277c0b289c70316275c4a581730b2e249c1b187c083171be42688ef482cb00440b8813681c706740288a5f0bb632846f140af80a212ec0ce85511f8217fc3bb831280ef014425d819d14be02bc4b6861302ca0da46f180e30bfe176c1898ca10eee01dc7e040e3833a014452f80af12da184c0b283691bc6277c04789db0bca154404c8905071a06cc07180eb11ae266c13b861113b2192c25b889882cb12ec027819d0bb2296404c8756815f023c02884bb033a297c02780af0bb62af42ff81651bc630140ce8015030f2ac4059c1c5039209a41cb40af811e06740288a5f009e07240e380af0b9a1764189817b06ee0d6c1e080b31bc605961b486b70c262612059cca10b661d22057c08f00a212ec0ce8a5f009e11cc2ff8551071a378c1b486b50eae260404cc1c5077e0f04057408f80a212ec0ce8a5f009e18240e2808f146e176452c84730da64eec1dd83bf078202644bd80af884a07ea04cc1e30c2d023e0ce805114be274c02781c50c0a0724399808f013225ec057836908e618342ed8313145e315c4d38665039a192c6f882df1d2902be0ce805114be02644bd808f0c121ccc36b89d30976013c00a81c5015e026c2a885ff0626) (ReplayFast.packedGroup 6 0x315c0bd893901ea0ddc1ad83c1023a204a085c015002201e40ce80990a9e17fc0598051009e00540e28605038e43ec306810f035e03d4085839d18ae4654133410f813218340ce854f0bfe02cc028804f0c0a07240e3810f06b60f041d0839f07360e7440e8663127244940b3c2830a620264028819d0c1207142ab80bf0af2361436b8ca10c6e203445c410f812218141ba863e81670264029809100a2067400a80110c0a02cc2228181021e1b742ff81b1035e17742eb809b2752104c0b3807f0c1a062a0b3c0990166043c36e8053030206742ff81af036205fc00a80110c2607dc03d83db032a046a087c0b300a202640298015021e184c3078ffd0e520a2414a80f100a218143338445002a103c29883c10302013c30481c50392455c87281b31272175c04d88b909ca20e44ef89d7138e274c61581670df2141c771410f816606043028051088a02640298091009e067400a810f0bfe06c40d785dd0bae026c9d48413031618343de852d034a277c4eb89c718561be46a6418b80a2071430281c70cc607646ac8939117220e44e6890513ba277c4e3896d13b2266c0dc830f04f20d92087c6dd013102ce0598173002202640ce85d1034617fa059c19d0132014c0598283021d038e048819d0c0a038a0b3c051038e27344cd89c7131607fc6d1410f82f202440ce860519060644071c45d17f502fe2e585f6816716f42ff409ba5f6014400a8f250c1206c40d793a917910266048804f033a182400881c90132026c0b980b3017e1a9409d91e5062a0efc0718ca10da6378c82c836881c7172c89d40bf8166026404d8173033a15245758a3302ce17fa059c61b0132026c0b9818f012201443048015002207240598295023603d405f8aeb0d4a04ec18e91e4817f013c30481c9100a32843698de306d2173c82540b38132026c0b98051002a00440e281c701de01ec07192f724d21d1418e813b15d632846bd409b8166060404d85dd075a06cc027809b016606042ee83ad0eb206742ff8abd00a202640c88609002223bc1ed80bf0da64c042a1836c817f02640c88051009e026c05981810bba0eb43ac88ef07b606742ff8011062e0c541b5409b816606040ce8609017e026c36786d10bae4ea42ff83170a51026e059809900a2067400a81c503920be408085ff021e104c61b836901363f8c6f1410f80a2182400a85410d8904060e281c905f206043028051088a175c1b481ab052d02fe04c818f0122067400a8011077e0f040d881ad06de17fc08d813b0a921672059c099031e0644028804f002a18140e481c702e205d41ad8c5707820e841cd80f50cd608da04cc04f033a004409a80990bfe30c4055893b074206c42e581668133004409b84e7026a00542f288f921be152427b84ef013240240e481c5055a0aec027819d0c120b3c49b83bd02fe4eec2ab858706d206a405980bf1c5638440f38e1e817f072476d805105b6032c6158ee0816707240e38e051d76032c76340998a92179402786090d9e4c041d393190eb10246027819d0022040404880b3013217fc3ab80bf021e04d44258136821f18240e281c90a8e1b4c18c82f2817f04040ce8091016602642ff804f0eb202fc080819d012202cc04c85ff009e1d5c1c287310eb218243548c1b0c1207140e486d3062a0bca05fc549263102662ee85cf013102ce080819d017e06340cf80b30bae17fc2a3801500a2175c30486d100224de448f84e28167067c3048101031a1b4405f8091021e13841b481a901660a0c0d58b26816706340808369033e18242708051002a104c36880bf0122043c027819d0bfe215c44981731bc6026c05989c713be27440c589d68137026c51b419f831a040405f819f06d218243688de3031a040405f819f06d2013c42586090da20244087819d002206ac2ff81a70a9a200439841ab809e18240e481c7050617440d784e5035215b46348ed51d8a321c77841a980a20054209804f038a07240e391a1072e3a64758833313d5069e0ce8609002227dc2ff418d817e02440808609038a07249d4818d112a067e2eb8b66831b013c0ce8609078e0c543548730817f02440878101009e06743048179070a1cc40cf85ff034e2d9c35480bf062a4ea205fc19d009e043c0bc83850e62182435481a70a8e150c27e852b00a200543028293162602fc0d5827704de063450d86b3143d063602881c50c0a071c0d480c101a2063413291ad03b109be4b086b312c906a61c481a9113a09ba13bc9ef0d6627c2137c26f12320a04026844c84df0c1c36f41ab821e01444e6890513b6271c4ef89490b8a0c140d5906920fe1f2a0d5c94900a2273406080c70c6e16c446b40bf8c121b4408780bf00a202642ab88bf0356273448289db138e277c4e889c90b8a1d8c873838f094e224444d88651176164c32489cb0c6a27620d5c01500a2103c0e481c7035638447688ebb1daa00e40458f2926323b620d5c2db1bc5069e028804f0c12005400881c50392071c367897906d2215c6508e2b1c0a38446fa833313de241c4f589c7129a279c87385bf05b222740d3419f833a013c048810f02f20e143988099020218242e58167024e04a4354410f809e07240e3819e8133013c0e481c702f606041c2835a81230404028819d002a0efc1e080910132043c2ff81b70356059c2e5818117ae))) (q (ReplayFast.packedGroup 6 0x2cc02a870501221324072409180e226b402a85e700a2013c00a809111a603c40d98759128a1d1449c8b7f1365038e33f80548137014400a8235127101c60388055045e014400a80f10a1e026a038c22f00aa014465b807101c5039602a84cb052a18540298ffc81c701441178055196e045a05fc05500a2005480240b380aa17d47df83b30edd027602781c5038e340469b8d411a9e321c688409b8c0a015426481c50c32185414a805303f6026608982ff012b015426286050205024602a801500220efc1e0928d1ff901de30c84c10c8101ce02a8115002a00440fb91c280ab0264039805500a206740e28605038e05a40b585ff012a076499380770bba0ea4331828d07b501de0e28073038e025499381d9033a026402a816b0bfe0a0c04e8077012201443048605017e1b5c2ef86630af20524618812702521aac80d8369035231a47764095833a026402a816b0bfe0a0c04e8051002a01dc20980730c12071430280b3012a05ec2e785790dae19ac04d83971426269c7c78958813702743048077033a026402a816b0bfe02cc04a817b0b9e1b5c0288283002a104c0398d5901ca2c8c0288927123a0b7416d85c8812b067404c805502d617fc0598c31050605a404e8051002a01dc2098073009e18240e281770bba026c27289c31ab20d7407183970202039408586f30b1e02543918927115a22ec486410b838a014400a8077082618242728397050602744eb8d7105ba0b6c70e40e5813a01cc04889dd01ca26c2080c09d00e6277c4d980e585ba0b6c39f40e380ee024451a8933146e28b437980948167067404c805502d617fc0b480910c12049c0c881290d5602cc0b885dd0136174480d81008167014430280bf0cd602ca05fc04f0392071c0db8f188167024430486ab00ee1384141809d00aa014436b85df203605d41b481a901ca378a04ec07700aa067430481c503920c6404e82f905c24ea436783bd074a154c2ff8c830506038a04ec09d00a9026603b80550c1202641d986cf0da602761d3810c813301540ce80990a9a17fc2a681291f7e1ddc618409980aa02647df8fc106c10266304809100aa0ecc35281c503920be403b83bf0eee02741b48e8080ef01540ce85470bfe175c2e581810eee3efc00880b30132067402a85470bfe175c2e581810eee05ec02886050baa013c62b866b00fe2df41418609002a01dc94e87d1224a2fcc22e87b28167067402a85470bfe172c2eb895480ef00540288077081e067402a85470bfe172c30484e30a4902660ce80550a8e17fc03985cb0bae060403f8ffa80ef01dc02a819d0a8e17fc2eb85cb030201fc2d9877702f6182400881291f7e459c2718ba90a4901de0ce80550a8e17fc2eb85cb03021ddc0bd80510c0a17540278c570cd601fc5be80730c124a748b387450c1a09f2039c05500a2013c0ce801500e6151c2ff85d70b96317407a407380aa01440ce801500ee15442ff81af039a01cc2048fbf0eee320a03bc05501220674304809900ee014c2a985ff186206bc0c085cf016608c480d40b3802a014407a8609038a072436b83a305e501de02a8609038a072403b86d30d9e0c641d382f280ef014400a80b300ee06b407a407781660e8c1d580768167026404e897900ef0da403b409d809e2af4638875680ef024404c80550c1202744f580b302561a9403b40b38c121a9c03b409d8132014400a841300aa067428085ff050606bc14b81810af23f8a04cc0b301320272059c77700aa01440ce801501ea03c40d7864d031217fa04ec07f00a20e741c083d28133026403f877701220144027819d0c12004430281c9038e0b8436980b30cd60da41ce8f7f06b61a9c1bb8375017e05dc0d780e1088a17fc05b93b7013a35e205fc05101321ddc00a80550a3a03ba059c051009e005455e90d518ae03d204cc05500a2067400a85530bfe043c0d780f5073a0f4c32e8098815714bc1fd409980a23bfa02ac19d0022072404c80530166015430780ab021e14e2055c015038a02640298055016601fc0fd80110c2601ec0ce80ab0a8a02fc08d85ff0bae4492055c0550132184c0558051002a104c04c80550c1e181405984ff0cce06741d0839f0736059c49c8ca10bfe1ba471040ab816601fc00a8011038a0264029805503f601ec08d804f0392071c1ad80ab033501fe02781c9038e02ba02ac0b3013201440ce801500aa17fc2a58165021603d4372807e821705940278c5702ea224a03fc0150132067402a85ff0a8a02cc02988c30a960044085807f1e3e3284134852d23da046202ac011002a042c03f8051081e02cc04c80530c0a062c461861900aa05243de852d034a273446b899b0192257c67f8d01015a30aa02ac0b30132014c0c588c30506004400a810b00fe0144207804f033a07140e481af01ea315c05f8579194209a414b805510be112a0c5c0b30132014c028804f033a182400a809b031603d4087839d18ae0f4c32e80bf08ed062e04c80530136004400a810b00fe02cc028818b02921ef429687450dc2340a0c5c10b0c31043e028804f002a18140d780ef01ea0e7462b83d30b9e316a085c10f0132153c085842682cf02cc028860507420e7c1ce866b1272059c2ef410f8132042c306819d0a9e17fc0598051009e00540e286050392071c2098f250bae172c2ea85b505f2) (q (ReplayFast.packedGroup 6 0x84a07bc0f7102d129e11780f084270df410944a5804e0a62251c03516a911fe01f8025003111e63be8c7888ef010c02a447584b6430a22ec24103e1115679692a0889b09045b643fb8f4a0fec870444b88920214188443d811610b611d89f4884332ac1fd9386838302240e0441d811211b41d7441984aa45a489890c919251046377901d06420ad21fdc4fd08590f8e33b863e87af141c85d43d3805a05021ddc50517490ebe2b18f3a873f139c3ff43998c4a0e4e022825316ae411c9b78a68871f01141258cec871b105c85141199e760464813438b824649121c4c11921750e1e01981408707112410c879487030864117890a86df00ec1b543478d1a09d400b8fd50ec22e2c1ed82e9237d0cee17791dd1852458419a83470dce0f6c19d81ef23a10db6199836b81164aac59b83d086d308341b2d1b315ea41121b1cb991f963cea038c45f082a01c21b0c1f526790d7634480e2867320d495040918bfe106c04841458076051219bd0f116e10c263478308846b11a411a882f2541052e11d808b02950cd6348929d05710ca60458849203d070e19581c286270fd41fe431197b648b2187c3e10d1e17c2186c6910e2245b2184c51b0e2244b2183c32b15bd0c16013829685ff0b2c945401180222dba17ec01116010bd60088b6485c3004434d42d780223d3a15ec0110f050ab60089270854300444ba429f80224eb214dc01111450a6600893b8852f00449a7429380220c42142c01126a50a0e0088fd285030044943427f802244da13ec01114b909e600888ae84ef0044620427580223222137c011210d09a60088aa88267004409942598022410a00cc011003108de0088fd50c421a343c587430cee3bfc898825b04b209247f090f51786400a11ac23b08d208c6435931c845b00dc69d41e988d211820f3c8850ee1068e44281a2833b06749ee41d18e6a296a0e6c4e725221bfa0e4d169219a44c20e3c68b0be10716008868b115d06ee249937283733cfc96141b78d1217c20d5c22f035308645c941a784320cac64e82b2834b3c1c3ea419f8aae067a0d1d09b0131024602380910821046e223811a833f13f48b6419d83c64eba0c6c03518650626282803b082e2e9c5a584e70311062e16f8189a66a20820b8c4e72669059e0f1915a81cb0aec07290d682cb00449604149a5262082095c34b15f104a63488a3e824f07d421093ae823708645c4411988be47ba08bc5031e3904569d793d122b5043ea159392821b00743bf410b954e0d1c631410381322112080c3c71f850396273928a81c700443c540bf8022182a059c01107c21964554870d1281026e16f809a813b0bac58a409b824227e204cc03d1e2a3c2c6128ba103a1025e16480252729025601a8f568123253c207407f8d1e332a03bcf0908d2308203ac01107be4b92039c4fd248101c698c8eff0db22a4a02ac01117e1014e0088a6480a3022c007801b0f8a013e5989026802b3fd41ed40118c0a004400a805100aa128c2f385f500a6013403b84c109861314207807d009e030407880ef0e9a191c33180972631013e00a80530022015403b84c1098a01f4261807300e2179c028860500ea0f0414481b3135a199c469804f0e8a448203ac0550bce01dc2fa845b00ea005402984c10022131403d807d0646130c0388051038a18140e481c707b608b494c838717ea18fc0ec8dcd135a013c4cc853b012901d603b81c5038e0ef49938090809f01c44d6864f11a601444d1807300aa179c251804f1272026c67889450e8a26742e3807480ef038c028860500a601542118099099901ce02a80730cfe01fa039c05300aa108c03980bf009a17d42f384a300a2005430284c3098a4a6403b80c101e203bc1c086470cc6025e2db809d171a236c46f809711c90276029805508460134251805113fa286451780979f2e209c20c407780aa130c029807300a2071430281c700ee0054029805508460044262807b2532130c039808d00e2179c028804f0c0a071c4d688d30cce02441c383bd045a261c04b8923024e266429d80951272026c86581e8812b01c446981bb0c9e014c02680550bce128c0288b8d1f3e1d141808b4d1335024602880550986181433384c500e2234c4d68053009a179c02781b30eb21d1449c8b8c80ff01fc04680710c0a071c5e089a080ff0234029807100aa179c028804f002a071430281c9038e111c2208091012a133431e8bc1083a0e0c07886670a6208b41e0807f22ae06cc3ac899d13361d1449c8d8905b636aa048c4470f6501de0ec8beb04c9014e02a80910cfa024432380550bce128c028804f002a00440e28605038e199c331904b0d5e01dc97b8289016603047fe80532532185426493f90d46027404680b902e60394080866f224221ec464922f11d9040638f80550946014448b8a191486165451d40e59416448446e409d80aa181494c87c280ef024402a8853038a014430280910cc6199c1d581c7013a452403b8054813b015430c84c100aa024413a80510c0a199c33183ab0022185c02983db23563342048c05500a200540e28605038e038c04886190992130404e81d901de06b448d8640813b0144302805501c6024430c84c10882132416b80b3017e01c42fa85e7009e00544b480f11c1a14c404e893901361d4c2db90cb0e8a11fc67b409181c6) (ReplayFast.packedGroup 6 0x7f460b92130e62061c3224405829e106c34b8511080a3fb423e4405829e066420d84050a36145c214849d217212f420886150c321bac337867f22c24dc41a4942a8cff2a8c88a466f87820a3c17d86450d3e4dc2208c14f083610a428b849d0816146c28886970821106e20685170a2243ec33784f10bfe19fc20d861507664ff2206ccab22da10342a485790ade30f2337c5110a2e146c351866f19c617fa337c56f0cde4e1a351c5170a22106c339469ba23240349ef467d85d60b9433e4411882232ca19ec23f03e10666024940305d60b945ee8f5d0a2e144403f86970332103c20d85ff0ade13c49c384110b5605f419e801503ba2d8c30b41998092500c17582e517ba3d7428b851100fe1a5c2148405033212f4659901d0cfb186400a82c7858e325a0ccc49d0bfe3c442b78aa307b606640be4667845e3d0c54d414f829e19f403f804903fa1a6c32386670d4a048435186a980664962352cde51bc635ec199846d26f51a8e045877f0efa1dd41b688370fd23eb46d0869da0464abc236823f26d1036686280d88d371a6c34e8d7b1bbe00ac0938d048d3b00cc0168d9b024e33e234dd1a300921a7434d8dde8d3b468c024812106da39fc34dcef3202e178c339467d8116363c71e8dd306660484019924507a21df469e8837045e1fa471b81a98352081a339c6730bfd19d6377901d03e62222339c56f032649e2338c5ff0ade137c337c5ab24f113c62b784f0829f022c6c98dd71c5e396c019807f1cb219bc72a846d047e2db4439886f0f3a1df443880d9029e054488c466f9de615bc2788e568cdb117c2ae466790a246cc82090448ccb0ee473d4661845245aa2e2c2190656171232fc161144914be56b825706b214bc211c025007e07e40b4865f00f2109421180e102f206040c994328cbf00940fc91968cb72b5c12b865986b23034393852f036a0b2c893465588d24082327cad704ae0d64606852f036a07e4885464d8e4e47f2048c5170121192e0f184c68c9300940c792568c7711a411d8b808c6f15f40d7817a8c6b155ca0244af804a2bc434a8f45031e12bc08285730afa25cc05b80b90bfe216c2608bde8c2708644a141c38ef6070a308c7271e99183e34380e28c1b093c1ed45358fd2117c2238381a2d20e045c4446f8a0a43da232c46508de14d466f4609831e1822305c41507f918262c1908b16524fc454b4605804e2a5c64186050aae0ea426b8b9f09ce47b2302c7ed0ce62a5a2fbc1a126c5177e20a858a8bbb0d6456b8a97190615f48d445c98fda304460545c78c423f6498984470cda2c622e2cb971fde3f622e1caa51999170623580890cee08e485087e3105e081408d8f908b7f18843938941280a43e454a863c8b7b18841dc87270fde18f22ddc35915ae1eb458b41b58e4e1a1c310835915ae19d438a81b50eb512a65cb84a9280916de3368c7c836b188434381b483ab075408a45b5897212622d9c41521e916c6236902e86c711a41b145a9859a0f6a2d1c7a521c244541648cd28a331e9428c90e08b3b11f4a17459b9f021fe413a45978a1a0b8c64745958dc2250482686d08b271154258459185ba32c22c7c3dd17fd08de317868d04f22e6c11b458d882a4c922c5d3af26324e441928fd50b0b0f6c5b5874b226115a610f83da8acf11c412082308aab0f7413c453f87ba14f601184ff8086006213ac2dd248e3daa124d3af18f64c62110c3dd04e9084631083550442092410841bd8afe06f2268c0350a7906f60de853f1ce906f692e81bc893f140c9864283824a159a0dec1bd09a213fc0de8569119a15542fd845f093e049431683df0de216146b3823b20420a0c6b5458588be00f40418cbb17b61dc43be8b9910ea3c2c3f4850508be0304911823b25a2195c32a8f05121a42d4a184569837a155429c85379c7e14760658dd48503141416d917b02b21ebc7c08823241906f629b856909fe00f41408083004214dc0de8125093f14fc72b41bd837a191c27f803d0bf6117c5cc85030a3906f627f803d0502496c2fd84b908be14dc2c283f9093e178c2f285db153a06f42acc1251cad06f601e81810ab20cac0de8d9a850317ec22f85370a7236449108d5d1c7e02040928b9905024c4227fc4ff0bf615542438e4f0adb032c6ec44ff8a6e13fc2b4cd5f0196355a27fc4ff0bf6161429b8569024a020c22f853f004215646ce45698106117c6c980210ab2159e0918dd68ab308e401a83d1267e14ca27fc4ff0bf614e42438e4089ff14dc29c8d911c7e48846ae8509024a270416e8e4b0d1a13fa2aac5850bf60f7c616835726be4f6229fc62d07be114a29ec47117b212c229dc2db0a0a2e0229bc5850bf618b429b45398b0a496c1ac8ad7162e18ec65f83ab0f7d14de34a83570a6e176438d4537a0620d5c5a681808a67021c01a8239105514c60438d3c8a5f3f541ed8a9916e114b61ef8bfe8a5700846a9452989d631e228ec62d07be0a0c1ef8e7d04ee3a0228ac4851bbd143e6ca84851b35142e6b084851acd142672084851c8d14060218dd889ff18b41ef84cd81c61332275cf611046140c53c44d180360a6c3ee41c38476070c1e844cd85063992265c2831a5112ee20a82d10fb512de27383b91c9112d672c82691cad12ce01a8cf884eb1a5413a44b18fb21fa45f444af884a05ac58e44ad8162)))) (q (q (ReplayFast.packedGroup 6 0x2046588d6280ff1214569807f1c860554737443fa456007c21f44838c1248aa21fc53f1a41010e21f80430a3510fe02181271ca1010e02184e11b35010e2708043116a003c00d8e7d1bbe049c735857f1cfe0fe40aa85090b0210fc3188a7d175e120c26f44e1808613840938d971b3a1a243118b9a89c3010c27087230a15137631184dc8a1713840938dda89c313842bf85af0e32142a2d7c4e10afe00cc09088b500360f74285814f0b5e392c2f886891d0116be00d8121006615fc285814f0b5e38b43188e390d122e6a2d7c57f0a161cd400d814f001e16bc5398a7d1f6608bc22f86890cae4b34439877d010235a22d7c41b0875142e2858e8289c3048445a801b024e39bc16f84e11c6609044fa89c1010e358c7218b2d05ea39c2270c127116a39bc00d8e6d0d124d140718e7102aa4bfa26fd2790b5e2b8c2ff851109bd10ee21f858112fa137427185170876218c86040438086146c27046718c4602fa28dce570a17188c1ae40438a3613845d686711cfe38dc28a83f90a1e321c284863105b6048401a9357223a010c73e84c918f24b3c90c850b0b0210fc58980b5090649e2338c6711b1e36843828cb505311c164b887051b2119c638786710e251c8e311835d1bc119c638c8581225a378c60786711ba91c7e7c18e4a8e33090401a812707ba048464382db25fe3d4419585811626060405f848323521a2410b8e488e271be46e981210066053c7168fb30d1238e237cc02120c21be402a8d5a8e1f38f46f2812124960b6c3eb8f430b020a6489680431d0a34ac844801f065627040bf818f1ad91c3634780be8e0b3674318835c8ddf16043d246719f6615563448de082ab0484199808702a9146e2708049053113867f5812709c248ac7358e511ac6365c7198081048227d46ed44e19fd62eb40938e511b2e38cc738845d9bb60bd601a812105b6321c6588e4282ab00cc0aa42ad824200cc0a7c3330a61049e0a7853d024e0ab434b8554855b1c1417a814f024e1c1437781a520c22f8c156916d0aae007c2648d2908ba34aa264c01f1a49049e5d681270a364644093814f05ea146c870870c85eb1a3c28d84e109de44b40a7801b07ba063c2bc86710e1e0bd405c84c9285d1c3e347851b09c213bc22d470d803e008467a4709803e3472093c1270e0b010c2ce814e824f049c0a781a5803e33e2093c14f024e0f7459e802100860a7c6ab4127829e049c38287091caa396c72c846d0482069466647098e12007c0108d2b0a7e35b2384c59d008614f464382db000a000400f8cb11a351c160a7801b04de1be6024804320c114f614987dc824f049c0a783dd003e008437c8d1d0a7a357a37cc3dd0df2079c7248c871d051be616d8005000232c400d83dd0fba010c9aa46ef829e01242cec01b04dd049e0a7801f00421674093820c8b3b0f7468c853d1ab5102e3128410880b155c59f42fb812a391a0a7cbad029e101417d912d0a3632ac34b840b1b39053e20282fb225a155c28d8cab0d2e053c1ee840b04f217c473d8e4908da164a205c59f0a361c443c284ed0b390bee202840b029e072c17d8d9c8817102c0a7840503960bee88a920927fa0d2418c82fa891f0f742f8440b880a1a5c1ee85550be23a0473d8e83030e3922156c517004e09bc156818f0086102c624889e880b101424786f9061110162028d93029e101437c80891cb2396c72a8dd70e6a0b8c236824115b60254367c1510d9d101e0428d52880b10142478689029e0f7437c8d9b1b4235ec4b884068d4b13d43f64405891e1be40a780890d120f7420282db0ddd10166ef86a508091bbe09089f5012a08e437746f987ba079c247ce57091e0b5c0a7830f1b3a02246f089f5048208e4723448f9bc2395c247814f1b3a0b6c09080890df2025463387d9260a1bbe72386250de9123e6f08e571b3a04840a7808918ce1f6416d803918be074c0f1822f275e456c8989169083e1bbc24783bf0ead1be604480951ded1bd6405918313e90dfe2f685e50a222ac2155c2e505d60cfc1ed837f05550a3e14781dc8de70f6c1268b088dd318ac20846df805a0db20c3c187047e13f48c981f08dbb0ccc59f46db88921e520a7cbad029d1b3e01a8fae8d9b1a2c8de46c58e8629b22e1c0390b850c4e1f483128d77048c92840b3816650a200ac31700291ade1ee8f688d6b0e7463f46b382462b220a2c12302891ac61df8a008d5718945ba46a38c462c1a19fc34b067d1a7e2a486f48bc317942f0469b8d1e4ef233fc3e119b119f61f082fc8ce71884989466f89b61c3a322c4bf128d15be348939889e3048494144bd803e509a24ec14f008e38e423ec68909e203fc048c5110121079e3448278833304846e9414f829e06640f392fd06ba38e20f3c3e103ce17c403f91a300921a2433a8cb307c2006433985170af2104c2ed8f7d09bd079e0f38ef309e239220f3c07f1c7e391c7268d911c96079c20dc6891c91079e04483e112fa101427e80330242079c91e4411977a46bc1d18aec8333053c0cc869707c217c471644078be23642186c30d09e230f2202c5f11ba90c36860849d097a19f460e418788da1a6c556937a829f053c34b819908361014655916d01fe46442b78407030e13bc23e4187a2da15e4214849d217212f40c3830d0c2a1864375866f03f5061e8b6856f0d2e) (q (ReplayFast.packedGroup 6 0x4dc3f682d10d0a1b848f186d283cb105c0f280cb174e2d2c71e84e710420ccc3f68f431e9507966018c071ba6379411d83331ea20b648ba91ff103e208441287e51e863e0410182a71f520d9c0f247858ede1f7440984170f0a375c6af808313191e163c280cb131a020c6ad47859ba6355c3c28de4901b416c0228027041a1dbc4068e531a46359420b8083283a428c3f4845f0bf61e5473c480d841a1dbc4098417101a17ec22f90a301064cc46b4481399de3414408c0830d95203620b880d1022020c03a8d68902326343ba8dd71bca203e3f28794901b20140418d571ada35ac2828d5f10130ccc2844805931a4c5457240f7847e105c07b91fe9007159c3f148018656445207bc983103e08647d680f712851fee6918d651b32105c07c8471047e3b2a3f0ce5700ea39623c2c23b06661e123eac04504dd1f461178a7a8cdf11a4950882f1e1632bc55687828baf19bc29385d702f51f3e16894028d3b1f94418869c8f9b1434171863a8f97341468c91d90a0a18ec59a8d2a8f8b158c59f47c381f2205a3e0c94301b6320a3dfc037007635ea3dec037007a363a3ddc037006233e23dcce71181e39ba3d9c087029e498c5cc4737803a1cda3d8c0851ab91eb60418d628f4f020c00e8031283a1e723d0c04500311e763f48795866608243c8c779045e3d0c5d981e08f1711c40408c188f0f140c88c478581060f423c1c23b1e091dee28681d086ff356c6b28d570a060dfa3bbc471010e0f523b7c03100763412226c47108991dae01e92148ecb3dbc92742e785ce32f23b1cb6b18c1190e6b0827d1a3d0b9e22b9117044e215432142c385ce0b0a3afcf8b1e1a18ca3adc2d124111d4e00e8083038511ee311847b193611023a6cda11d0a45646f245ad9b421cd46cf4383a02e0e0c2d64749811200ac027c04f1e7517c642690ba8297010c39f814b0be2010c1ee93391ce917c62f8804302960a4c6918989005e39dc16e862519621c3c0428d648d9309a473a45f180860a7414989891a46052c0fe8e35009217c43648089005630cc236877f10e620dc9568d650c4a2a1411385e9243e39e41178b8b16da39da3a3c02b186516b633b85ad17111d1631792728297010c39f80431bba010c3a28e4501160a4c691814b1aca007401783dd05b610b49558e731cf209dc73a4745808638d402482931a46052c6b2801d1c8a39d49a28e7906da00b46ee414b8086052c39fc1211bb9052e02182931a463d9471a802f1c8a022c1ee89890efe1dd441b87e51cea059473c8333029629ec10381ab1ce51cee7e183cf04011a76045869c8d931aac6cc40ff8d9203fa394c0350ef64c6a0b8c12505be141c019877902e2335a391c02103711c862b192c28e33183c6ce471387ba0fe4266868d25011c3e3be87d90fee09d237aca9924f9137e3f487f709be29ea08cc563023107c62b181f08d9346448d986c906c11bb62ab8bf68d37010c20980ef035e4de22f8c0431c6a39145698e728b57183c73645a58b42169492b435da5361c846f740ff80864cca048c0211ab5010e02180470d36010c023835d0d2e03fc7f6809085870b0c15a449d82664fe40bb915e881f011c51e82e5002a0f6c125941e86ff35b40e88d6686bb0dfc207862506ba395a23ec0470ad50dfe207862506ba3784207837f0c4a11f473783dd081e1274312835d0086011c01c82db0242189465885170dea02146b4437f86fe103c1ee81b71bc115ae1298b571ef24dbc17b437f881e127401c82df02420dfc021804707ba18940db8cb10a2e1bd46b480851cd91276207837f00862cb47bd829320c21274719451780360062288c0850de911f602184871625103e2f88043081e1c5c28b8493175a10ee8b4904b1dfd103e21d840f08fa389a207c43b081e0dfc021804705b614445d6826f08fa006c2b5451188fa3b2221dc40f06fe0b7421d8511175a11f470d85ab047638822d5ce2901160ccc53d8f0f0eb9144621d847d1c0510ee20782dd06fe010c02380390a2209bc23e801b087615ae2b58eef12e23ba22b5c039024210f49558ef88a2311f4724443b8086011c13781212116429437684fd012216ac1958b292112068464a440f8876103c23e8eac881f10ec207847d1be5103e1bf843b0e1e2eb423e8ea30086011c137801b08fa0b7c20781211d5e144469c440f857a010a1bfc043008e0dfc24390dd0d5a103c30085170ad51c3e21d847d1d1d1c1616d8039024227d43bc822f0f5641f407a46ed8b06497c8524675993218fa21dc43b08fa378221dc43b0be311f472b45af81062c6a21dcbad234611f433a83610876010c023826f0036392429fc1211cda349c36f8e8288fb010c023847c8877010c86e86010875146e31190dc8a2300b4955450b845e41ac85445098e6a1bb2270cacb1f7d12a684585830951137e1178a9a80ff1b346ea4043808601fc34b830c881b00846b6430d8c46038a184d2d3279e1d4a093c581239101fe021869707ba09e4021812717c639ac6cb8ddb061a38cc03f8e6f061239b203fc24117c639c439a807f19990c360938697009250045ee8a3d0a22145c1868e6c80ff2b6c3ea84fd10da33cc2064043824e010c2428e51008612140938d97008612140938ddb008612140938bb91ce210fc03f8e33190e390c3158c871c860b6c01981210dea) (ReplayFast.packedGroup 6 0x49e3118126884711c49bd43e787c2395c1cfc6890ce10dfe3be879c846b1f3c88c415b80360a62049c0931c8e39cc6ef815b01161b2a0adc15b0126391c7398ddf1cd60f7c36580870106366c13e8d6683cb139c332409382b608d47228ddd03ca022c049837f1c6a08ec23482310fc633ec4008e7486ff00ec9e08e770a1a1dcc22384491aca46cc17282eb0cc1024e0f2808b08d23774729837f1c6a08ec16d843d0f062d643ec83e701250dfe729873f03ca022c2348ddd0076057400d9267236641141b283a306560ccc2118e7883cb377473481e527aa38d40de881d1cf107966ee873f1ca60dfc0f28e3486ff00ec020805524ce359404191050fd239d43ca93311cf108d60ad839f046a375401d81230a0a20146ea8e4306fe38b40de8e4d0f56048c01d82e30f0e223431184ea86ff0f7c02080551aba48843c5847f1b2108d61bf808b095e4f043658dd3046a155c2b18de11bca0d5c5cb44af8d96378c0f48de50d2a40c41ab93c70e4e37821bfc64d10062034043808306fe020c04381230a0a38cc7368d631b2e08ec2fc8e6f0dc212bc1018335082a0b4432f8b1c8bf308ec28282e30bf20fa43ed437f87be29ac1bf87591ad609f46cf437f86fe09f46c7877b1b41203636588038c9a376c6e98025053635ec3668de08c9b19343658083010e200c7368d970d1646cc82282e505d6092c60b83da900701041ef8055101a35a2326c8131bb50e7e0ad873f073e38fc6ea803b0a0a201472183df01964eac716439f8e7e056c1cf864d011611a43b5815d0d96374c11d823107e620bc84c464d8c9a39446eb8e2f0a0a06f472d81d10fc1193641a876b0c9a1b2c0108ddb1ba620ac11d81bd1bca0ccc4018208906b021c041882b0a0a20d47198d971ac608ec16d8bc5007e041429d81a1220d20d61ef80cb1b1e09f46ad482b9bb635ec6ab803f00a919360c486cb1bc2376c03a8de2873f1cfc0ad839f01161934414c6cb1bad19368d99045074608bc045846906ca4a94195864d003600843658de51aae108e0c78c830846209e6188b4c8847063c2118229241519360458469183237946f085c7172e08642ab88b2873f056c02088271bb6141473691b303ea41143268b8b221640b420a8b63073e4892326d1b3208a0e8c6ed8e511cde0bdc4048e710d0e1932413d3d502b520461998364900b11a47b98f751c92139c2b183b91c991fee31a8e388f9750ac88447c3810e020c6a947ab8862392a3bbc03708e22e62218c0751c9106263bf88250a0648140b1c3e919ad056e0ad8e471ce61324692841702c6022c4c68dde82c7056c6928e731c8e39ac6ef81631cf62e9c16484e71c8e1fb44088d6682c7377c1ef84c91caa032c71b8ddf1a4a105c3bb898d008a020c12c8d6682b7056c7228d1b1baa39240b1843123b238fc59d8e4c82c7346c7248e4307be058c71f868b25fe02fa0b1c41702c60dc422f85570f55058e0658e2d082e2d2c4108871103e21b47248163001e01d40c482df1c951eae31184448863105c00f846923fe206c40a8e4910423d7c40f8831024a12f42188e4d0772139c8c683f68863158c80f83ef0861058e99880751c9a392c5b68b370f0d056e0ad808b0f561dbc23481631a4634143e5820d1831058e0458469097a105c8ff8a67103e111c22487e510624a842ab8163097712ec6b241638aae048c2b181631bc91eae39f84bd1a461b2c68244bba2d62d4454b43eb88d205720b1caf11e8a3e620aec08b21460f94871415b82ba39a46908031003e105c6ed81230a0a2e9c5a5898d09ce208404187ab1ac6009c0c7813702c2056c0d0840115ca20840418f5f1ac613642ab912482bb1dbc0ae816307d6348c6cc8471010e03dc3fd43eb8ede0fe43c283eb024634146bd841708e208fc5a780f7103e355c7d687c287d70fac25d478580360834025829887d71e1420b8ba7131a139c04380831b3a0fac6a944bb967a12ea0b1c73f0ede058c6918d991312105c23880872145058e0b1820d09761ddc3c2ccf908e2021c60c4777882e2e9c4c684e7010e020c6ce8d53004e063c3f6813706e20b2c7df85570bca49e225dcd051af6105c3bb415d8f0a057440284ba903b1dec3ac8e76900b048c40947598d220f7c338415d8f0a057425d43a78d221b841618941066a501c1d387590bce179421342038d2230943ed881f05a21f949e983350572327c190832b0692080c1ed8027031e08647dc44bb87be203473a415d8f0a29ac40e88050a0a05746958d191a4e074411d868b1a521b8416183350976501a0aeca6b103a2014282876f003e105c5d38b4b131a139c41080830f56209c013818f0fda04dc1648161076638e44dd815d1d020b4419a48279ada356c6b48f9903a24a2c6b5480594d61dbc59e8d051ba6379420b823b100a355c013818f104e15bc7e182c91bc1209e6f1850322ea3c82402c0830ea61a44402481d87be416c10680450252204c40e880d1a4d2076282876f082e2b945a58083104221c40138d6d1ad635a490482d10f0d204e1ef8de1101b188c38347858f0a1cfe141873f1ca51e1640681631ca638d46ee81e5837a25c473c416383ca06f468c8dd3174e058c71c41e583ca0b6668e8d2b1a3225c468241e58f0a1dbc20b8027031e07946eb8e5b1c5e2e9c282877b0476395c27387db1cb2))) (q (ReplayFast.packedGroup 6 0x1c6cd808700b602cc71b81c306c902ce6438dde80b7132469284170386021c01b83331f064fac3b883d11c6e1fdc3c7822f1fe20b446ef81db03c61c2c02d814d019206fa003c0531c8e39fc72a83330166001c004803d006238dc1b28d248167014c7238e7f1caa0ccc04983e102a239ac04581270d5e070c0cf827d007e359c010844921c6117c73d8365016638dc27e87051bbd067e6268c510992067c69241c38242377a0cfc08b06664aac3bf877d07a20e4441288ab0fd21fdc8ff8207054e119c139830106ce1f1c80088bb206e3e8c38087250df9049e04982bd00a6391c0498e7f1caa0544735808b07f213246928417024d05460a883e108fe0ccc2648ddf0242202c8828e370fd201143ca415181064fcc6b341279bbe4dfc0908ae480a7024c5d680531c9a37540498151024e36440cf8e4b007639242188e4301120fea0cfcb1f0a1a1cd441088711c921d6c35f412780a6024c7268dd502a2049c72181c31c9600ec1f0819f04fa357404284490ee613f40598e48833f014c6ea81271c86024c0a88e4d0386392c272819f1c91070e82e850d0e6a208443886bf05a20b8c9b8916117ce38b2093c09300a6049c0a8419f8dc20cd41688e2d01260fe468d83a7082e13f4289864b07b105466ea803b1c9a38fc0cf8d910386390c0448150838711c48e387aa833f38fc6ea812107c2067c71681c31c8611a48e38e4b03de09f46ae9221089507be16d812107f2346c8ff8821104a39247a18f81054a41ec15d81e3251613b4263419f9c7e3754090803b07c201140e18e43033e09f46ae9221010a11243bf922c833f390c71f812107c2346c25e8085033d070e21883f91c921a24271419f84b235720a8c3fb1c9104be95d914f0899014e049815117c6024c029812f0f7e05440cf823f0d26160c7e284fd182a01dc19587331775067e3df808b1af6364c09083630c1214aa0a8c12f0f7e014c0458093038610840a881ef033e13d471c419f8d2e19bc0cf84d083df1efc045842109ea36720a8c7bf0116108423481ef047e080c9e08f7105de08348b0833507d60cac3508c150ed205446f042038116080c0c383fb1d01080e6f28e85163e207c7d6869c83df1efc2108d7b03de3dc417783350d4236720f7c42107f210a41218469061216b46cf850d16e6136c3d28d9c838704bc3df80530116024c0e1829b07d6174c02c823f08d207bc19983f3030907be2348de51c7a0c1c925855708aa1f620e1c12f0f7e014c04981c303de022c02c41ef88d208fc0f7833314f606141f287e31e2a4c920f7c3e11bca04841f5820d270210320e1c7bf011635ec6d08d9302420ccc1b483ea82a735ec6d08d93238e367a09fc3fb1b3904be0298093057a04ba099c3fb1ad104be09f8be30ede022c097801f07f6349a097c76f027e04bc34b808b08d204cc1fd8de11c72349c0e1823b082e299c5ac844902a6080c6b441c39c721f347404133811612f40e18d18825f1dbc045813f08421a5c1f083f9008a139427984ef0faa305c099865f025e4dc42bc897305ca17fc1ed849d03de1a0c30c413f811604fc16c8235167a1c2417a9060846b1dbc1b1908f04690bd616d908d0c750b663b7808b053612f416c429b81160fec11ace5702af04846f0413f87c20fe4022813f0d2609bc2c183c30cbd04fe3b7808b008a0f8428b83fb085203de6f0853f1cad01661fd8e5680a7024c1f081571bb6014c00f922b1a4209f46cb80591ca203dc73885a31cd903de11f847101ee39bc9e08e330d9a39b202ccd97003e3484915848315b239c417a8e3280a7014c6cb8471047e08d4728869700b2348409f8be31c6639c49e080f71cdd04fe11f808708e200ec26881c302a61b3a07bc03b0a1a3c8202cc23f010e11c401d841723fe0f547db881b027e1e3402c80f701f2358a11ac471007604843d94053846a0f847368053095108d615e829b1ca239c401d83f91a42105c11a8e3304761dec737840109fa0e7a200c3a71cd90e7e20082030fb6207c6b182d10fca020c57d9160846b01142728e6f0a1a3c74410887104690a6e73883e102420ccc4b88e330536348413e85f91ac50a6e73889711c6601141f089711c6604843d382591ac5055e049839f02ae0fe414d878508461a5c00d83e10b021db48b684fd09a23054674809088470fe404b8d9c82af0a6c00d800107c20fe42c087850afe1db42e98471047e193418384230f3a30543b484fd02ae50a45408e3a8f3b008419583330f0705fc0c78d5e860f00142068e5b1c7a0c1c54b466586562302326c7a51bc1174e6bd8da11b2625c46c7429b803e006c2bf829b20b62cf4695906112e21dec38487591a510e7e04981270ba6024c2c0857f073e1e7433284230c9a048472c4423884614344048d928ccb378c2118d7a8ba7024c093866489cb0114a0044e38b02138c27285410a4e174c9e44671a20a1fdc090803b21120b7c286832b218a4a52332c0930afe0e7c1f380930f0619943e7868f0ce11f3e6f189711c7519c633880928ccb19c430086890cc919c61f086708f07160482d87830f4a3a043cec6231aa91e0e2c083f90d5e1e9432f86010ccb2c4c22f8661a38e378232fc4e309ca04bc27785d6873f0f841cf8e828bf3020c1b244238bf2108a326ce591b3e00dc0a745f986660f9a257cb5d09c9) (q (ReplayFast.packedGroup 6 0x304c2b190bb108e213441886252586480c71b803d0b35030e1a991151cf501de02d80070c6201dc1b48e7a80ef016c73d805b00ee39f4632800680ef016c7398e5500ee117c11a8dde80ef016c0038e73016638dc281812507be3eac2ab84d9108a3c5408b93ab1a49016e003805b00ee18940614127844e3592061c4110d1639d203bc05b000e2c9403b805b000e030c348840b000d030e093803b03de11a431280c283df39b4064c68b081501de02d807701924b7400341e9a3fe349a064c00721a211c401b863101871044576868b045e3a042818f211d0501de02d8077000e18c41b48d9c80ef016c00392dd000e016c1ec90d10c6210443458de11d023a0c1f58e3880b7001c02d80771ca6366406481e90e7e39a46cc80c303de38d2061c007068e001c0618ddc83d3394c39f8e69011207a425e8d2303de38d4118904483df022401b8567105e1dc41f985b083d3080c6ee40c98a72394c31883df013236642388e79238e377203bc05b000e01dc29c80c9000e09cc6c98dd71ca202246638c190aae00841ac8782819307a401b8125000e03240f4800703de2a1412bc0211aad08c696b8ab883df376c01b812501120ff43bf83e5245907a609280071af600ec064c50525d6177406441c38036024e3b6820c80ef016c04980771b2611c40e18d5f1bae4bb48ed41c39b2600843c58dd68127016c0038125012609cc0f7803b0a0a08d497591db23f203240f4855709ce08c487b81c31cda1a1437087ff066e2a5c174929c8463365c8ec8da083df09cc6bd81ef07da0fcc35c8dda838700dc00381c31cda38cc34286e1196232f4168929c83df049401b8ddb038702240a8c3fd0efe0f945bd40e586263cba049c05b0126032c003863107be0fe4072842325d62ff4065863107be108c8a08d9d0f1635a2072c0cb000e18c409280e51c76070c71e40e5800e18c41fc80e517fa0542072c0210f1603940a94151824a35ac0e18d6c8127054404941d7a146067e20b8d2682a3001c31883df0895024e02d80070126001c318812507f214943df8d7b1bca378c27584710fbe140c39a8873111a155c2ad85611ee63c8432887871f5613a41f4822f05a236ec43e8b6103c21d848cd8a8681cb0494003845f08e2308c7d58da11b3e155c28184d90fd621141958f15110a3c0408b83cd0c7233e436c8b4880b7001c02d80e5033e0544734862f1ca6030c9038e3505b611a456b822f16b2105420b8d230c9e39d20cfc1bd11ee38d2072c05b1ca6001c0728e6902a200ec090862516ea38d416d8cb124ce14446b2415180b63772072ce791ca60f7c318873f0132377401d86310a1a29bc91e819f1c6902663648e7680b7001c12b805b00ee196c72b4077873e375a02dc257000e054401d850500b618bc1ac8ad703ae08bc04c846900ee476c29d87330ff5026656b822f0c5e0d640eb8e3305b61f6c20b852f1a41016e12b8151000e016c04c846923b21b2c1af8e83010a09a41848d6d0026089c08291e6813314140928e6d0dc207bc71982db01321fc442280e5054907be129828523a60c1c3ff94090b3e161a02dc50503de07a40228253046a117c23490191ce206b48dc805a82a3095c0038151072218bc9038ddb1ba611a456b822f150a08c46ab882f08923c6a1c8c151000e0e443b5800704ae05440928ddb1bca11a42b18f751bc213f434286e10e22490c50b933887231894903415184ae001c1c8842115ae08bc0a88de2889b166c412884d20f20fa4927442191ee001a1c8c12704af001c1ef86310842095c25a8123007618c42758391037a23dc7174391911a2dd41c842578842001c31883df0196095c903842284af108400383f90a4a14e409180070c622dd412b44219bae001c31883df0842024c225c2691bc1108e1348e388843001c3188b74880330243d786b287d7048c01d82e309d622343c343d98c62094c57643a78aae16ea0a4c50d05c6052443f439f9cb6476472843919cb638bc171878686d31a2c20841c38a0a00ec0e1436384d239b212bc29d05f22bbc01d80070c6214148bd8f810ff20aa41959163045e095c0e987551c764fbc71e435f8c4a001a19ac01d1ac50c2620188211e86476c2ab8505018204840fe8307061247642af8e3d05b6323c1548af712d50c266908e330a0a048416d85890fe221144b590d70576139c9458e6c860f094c8e98341273a05fa180c5ed0bca161a17ac631077a0f24136904685b3020439b429b87be09a2061c6f1024207f473b8e6905be1434234905d191e2d1c40f8821065620c47a18871054a1afc1af87330e7239d4343938d0aae408c0614235968e0cac11a427388d211c46cb42358242476c2fb9216840739e473b8e6908d2471a0f7c29d05f207a4282812100b639c471e846923b6165c9b38b4680b70b7c1fc85250e6a016c5a0832b161907a674291d91cdd070e91e84eb111906fe2869119033f166c44741519ba619546ed40c982a203242038d9682a31ddc5cc84691b2d02ce01e80b2812737743b58092824f37746f18de503d2376a064d0f70102358a059c1250c6214a204bcd8f0102356a049c1250c62378c2948dd280b714342844007800e2eb40494053904a47fa003c0530126016c00383f9012e39ea02dc0530126001c73d920921c2472c9fe400780a639fc7238e550666) (ReplayFast.packedGroup 6 0x1f74092805b0ede42fc168815f05520cac0bf81911e220ba20afc7f10fee1ea43be815f07f63752268c1eb22563984895813e898f0964013818f152e46d424144bd83d6119c1308285827e39820f5c1eb26a21e8423f80f103d60a14013825308cd12ce2418c310b0e17b42cf84e123d912a60d78586840747ec101449d8906320c61880e10b0e121e2d080b889070d6c1b98100874b07847bc91bb15460e9464144718b9a1022233c04503c246ec1d2842f808a03d40768c6b03b907ae323812500b6399c72083331bb210bc72e856303d6264c2738e651cc64a24022838f17161ffc1ed442f808a0f7c82d825900364ca46b0802d01060dfa078d2070c62322c1298cc9008a474c1c781f5060e49eca0480f10b0d01a60948467085e01a2234c105004601e2233c1290e0e10bc547445d85ca2a8a217c2eb05ca10ba22ac50d0d7a4542217caa3021d01ae246826100d6436208fc045212903c62f791fb023e03c2211c04516ee03d2210c03b0a0a3db2035c04501e201ac0ee440f83022df40bd440ba5aa074a203c1c71ce90ff60178d2287f7022c3d641418a0e4a542fb814087d70124539863127122afc53e824517224fd4a108bb716290b1e02381291cea1a2c51e82eb058e103a1f4c68b01c50f9e17384b287b3392434592ff01c5074628381d083e308fc0f843d58ac600b402743cd809242f42049378878b3924053c68b061901b6024812907ba4f64356848721821a6c2a1806d0a4615ec0d78409014e05ea02ac04100a904be129812f0c022bb21b0c36123224cc462991b2873f188438943998c421c621c8d3451b390df63078e5686bf00bc01c8d04868f4d1472b4337a68a349a189d3451c910c262c88e6485cf00ac0178d8e854b052c734427380560b62101c5cd0b0d07be117845f05b107061348e64837f39940dbc2691cc505be2b1874882a739747218e511b2e39c4149814f005634820a8c6670ef1052634b8353177a462c8f08c830af22d3209fc0070126016c099c697081504be1298bbd23164d94175885b1915030e22484328127024c003805b07c206dc73d409380b6024c59680068127001c02d83e1001604bc06184690036000c00080930266189411385e906fa02ec223932a8267008400180010265024e00d83e10125030e00d80050002030a097c13f0016016c1f0800702a204bc7178e5b1ca2364c2388dd702921f82097c00700b60f840058151027e054c097922b1c6611746cb412f800e016c005813f07c205440a993f30016016c003852b012204bc187895c82a739c471e911d0e99054600d820d00820a7c9ab922a827f001c005801b000a000402d83e1018700640b78045167a1c243ee934d20c101662258de28017016c00580c3027e364c01b808900b104fe061800b00b6001c09f86250bd2089c0a8837d1285054609f846907c24e0410180890f7606fa09fc10302a607043de813f08d2054418781211bc60fec0978e38827f1ef4081813e8383040c10181c103af0f849d541c188d200dc0dfc3e1036e378409081d682a7040c6d08d6d006e4ab441b81bf0efd030e0618e5107ce016a061c00b00b6001c06185e9197a0e740a9826d051a4b140e08e7082a7001c02d83e107f22ff413940c38016016c00381ef054a07040a980070186016a0a9c0070016016c173845f061e054a173c0070c4a2c4c02d41c19b2e38cc09781c0818718941f080c3036e38e40978e80854b36846b68e3d01020904118c9f51bc907be005805b07c2001c0f7823104e706dc736423180b6001c31293e30c4a0f8406181b70cc23a02101c3e1036e36720f7c3e11b4235b423881ef275634aa0f7c081082e0f540dfc1211bc9002e02d83e1000e07bc234800b1cb60e640df8d5f04fa17a468e822f23fe207c436830f16da39620dfce2f007a11a41f08449010a10cc20b847f1a39002e0f7800700b608c410181bf057a002a0dfc3e10bd2089c53880dd1285002e3b5827300160fec0df42738c4a09cc1878d291ad6021425e42738ed611a48e38dd31aae021438742038c4a11a41f08e3d007a11fc69591ff1bca2094090859b040508c61cc800683df016c0f783e71ca107be003805b07c211fc312876f046239c46ed8121073207bc719423187c211fc3b783990dde06fe3128de11d0638e41878121037e3a02101c30f1d0907be0df81c1861e39ba0dfc2db037d040e0448406818716046aa40778c4a0b9a02dc05b00ee030c003407780b6001c081807700422a146b3407780b6070471b803d1ce6395409280771cd607bc6cd808908d605420f7c10300b6001c32d8e7a8207016c0f78e7d1ce6395403b8e6b1cfe070471b8e7b0dc2377c092850505b6040c85d41c180b607bc73e8007068e016c0f78e7d1ce6395403b8e6b000e39fc0e084c9004201046b38a710c06481c6cd8ba50a0a377a0e0c05b1ce601dc7358e7f0ac607bc73e8e55024a001c1af92071b3600dc0e041ef80b639cc72a8125000e080c71b803d05ba07bc010865283df00f400381ef0c5e016c7398503024a01dc7358ad70b361c3c117884d085e0f12101c00700b639540f7862f00ee39ac101823108d62dd46cd4231800207bc02d8e730a0604940f28f72840707bc02d8e730a06049403b8e6b000e43dc47b8d9a83df016c7398503024a01dc73580071cfe))))) (q (q (q (ReplayFast.packedGroup 6 0x21c16c820501a6086c9cb41918fee1fa42858cfa81b3036472780d91c7e18bc1be40d981b20c4c72040d984ba03645d68e5e81b309747fc8d95266e03640128041099e39743178e61048611b456b8359003237640c8938b0a4a285206cc1251b2a347c10680d91ff2398206cce5d15ae0d6411780d884bb0e4402480430a7203dc149897f07ba012429c8a710fba049456b8b1706b208bc10c833704ba036436d8d6681b300ac04487751f5a2e14236855701b109761ee84631cd9094e3078d2684970cd4690419b859a066a0c8c25115722edc0c88c31036507ae16b813e813b04fc03582d70015024e04587b080d7002c5d6806b0016010c727809d012501ae355809d0016010c04981df1c82011400583e104b201ac04580431cce0ccc73282bd08ce08bc13585570f4a398a0efc0931cc101ae0058bad013a01ac0058043002901ae035800b0086077c377800a83bf024c731401581263972005c00b002a188435b800b002a1e2407b800b0c42005435b800b002a0f741e1800b002a1d149a28e49001600549a28e57008a002c00a8789268a0a4c1068e6d024a0c14233822f079a03ac0ef808b07a2013c195936283bf349c0168de082730b2c98340158272077c00a800a83bf002c31081df027100563138b0f217e0114094834b071e19dc00a833f0e5a0dec31f41df808a04a434a838f055628f2095c62702561c9c33d8a4c8353016c7204139801604e40d4804504c23de458790bf0c421a34944919f0e86092a0d4d0bf008a09840d441398272002c0ef81eb1cc5077e0ef8e62849719ec8d38a610f91083e1a28a6105d246c20d4cb0f03523de40768295081e18848988677208a1c0c31f84390c79077e39386870c4201141c7820f03c2077c12e81f314c247145cb420f8e4e1a1c8fe8a61278d07b6396941a83d71c9c9448045071e2e2c2d49126835309840228b768273016c02282611ef2002c313838f226219dc82287430e960f6c396863f0456119a097c50314a5047e5c583da81e3022c0d4409d84c2072485f406d8a0a375a005c00b01e20b1c022800b025202740b980f1079a117c036812f0cd205cc022809d0fba04a40f581ed0246047c7258d5d1c86141c0c9411f825e01140948173013a1f7433481ed0246047c7378d6b027234a208fc17307f604bc02281290cd207b42838c1f023e39b20f6cdd51bb6377c6f185630e6a0ce44008de083d737947268d6d1a5639c40918139805a1124871411f871e047a035c06b20b503c6078800b013a05cc09c80728327112404285fc813b011423f8607278a28f460b809c82bf158c1e9411fa22a117490440f1801605cc0228129025e03c40af811f08fe42fc587860705d607b20b9c04504b2009c0c7860712e628f460b82e507b6092c1478fb882bf03c4022800b025204bc08f813984c210bc0d790bf05d6098402291f7161e04a41c7801515460b140c8849d02fd047e02d8e411cce37646b08e5d07f6158c091938b0892126a078c00b008a04a409783df20b6096423f806b00b639847338dd91cca048c9c58423111a398c062c75b2231002e355800b018a03c407bc2a51ca503c691c80c58016394c07880c5001603dc08286491286111c10c8e791c8a39a40398333160a09841db40f7808a397c73c8e451cd21cfc6ee833324ce0dba078c00b1ca6002c06280451cbe39e47228e691a460ccc00f80310e7e0daa062c00b20b601ac039c05b1cbd002e005807308fa3f6c149830504a610bc9268045060e474c91d858702ee05cc270859f041e0dec09c4073808a002c14983dd0a2e0c1408f80731c7e396c1418dd71a3a39441fd83d480e7002c08f80c505260c1402283dd0a2e049433480f100e6346c6ae8dd51c86112404290530ac641d2039c12507f6057c1b6807319de00b46ab4073889203dc03985fc82bf376c6909053005a203a078c293008a0f7428b9289024a0a5c7388de51c9a34ac0168051071e2e2c2ab853f07b60b3427240c5823e002c1498305079a119c22f8491045e097407580c50aae161c078819317dd047e91c800a81e319a4078811f254a391c9c18e4a823f39ac9c18e6e81e339345608e708017047c005847f07be4d440788e4f0c92111c9a883df0506396c71f8dd71ca2141454440f19c9e0a0c72d8e3f1bae357c72883fb0a0a11242fe400b80164d443d080f102bd002e022815f2512002c12c8027031e0f7c25984c68017047c0058e4f0e12395413090bf085e0b4490081a1050638fc6eb8d5f0a0a020c94a415f823e01140af800b1caa09841c783a48017047c3848e4f0c8e002a0afc11f09a2395472784d10e12002a08fc11f26a21e84078811f008a15aa08fc11f03d648d4142411f83d601140af811f2512108412c8027031e0f7c25944218aae04940228471050a098485f842f05a206840b9849d057625ac3fb84210847390468f8dd90b5e3582210c7dd024a1084211449d808a09847bc8fc300d6161c2f6859f09c204e2211cdd51bca355c3b780832551047e0af8045097a0964013818f07be047c4a582030172098408383a4823f011412c83df031e009c08f849d08451346130846682bf049402284c70fba13440af84da89cb4a241c7912707b60de41c2817e89b7399c7208d1f1bb21b7c72e415f89a2011426384bd251203140d08045098e) (q (ReplayFast.packedGroup 6 0x70c155801b041a008409f904504be46cc09282ad048a0c4c006820d03de04fa122c13f041a01040fa934b048a4882156c2d11cde358c281818f0ffa05a417b42ab824a00340e1813f1ff2047c01b82ab01120aa43bf8e4b104a31da155c0371c8639bc0438188823f1d0c346867704f244c40f68fc9023d070e0e193311ce9070e99883df027e189c09285390a5a070c74080371802338472442a988d600dc0ae42a7810e390a14dcd2b1a420eec68241ff83fe091214ac0550a5509ce1dc84e71ee5091616382ea83ff01040c791b3171607fc4138c82845719fc6ce41ff86a20aaa0f7d1b303ea456c18d93af00823c4482282eb03de1b1c77f93f521d2173420741ef84f207d48d986c305d5077e04380891d85075e22b92f88317187c96b82550315068631582551fa220f40c5c217069a058209ac825111e04d20c1c34d18e9040633b861f171218fc64e8c99070a04020b7c12308dd058617491d707b501c64428070829b19dc2df414786b22e5a09dd141083104d601b850319fa01c490240d9811211ac1d740d5971218f4115914a81a70f7c050c629017d015e5d384e70a0a062c08b400d81b2034c7278e671b2a003402b8e41010e0ccc050800506c9028606c80d31b2a003402b8e671c8201047278dd9013f048401981a080af003402080d31b2a03647338e4f12fe077c01281d726ae4eac72f8e5d0486181c09280890ac611b48118a17216220bc27e888502de398c3888e64801b034c68f801f01a6393c0f78dd90242003c06c8e67013e39041998d95010e347c7aa82ad07a21de484881df045e3d0c10c8ff1054e0b4415d81db03c600340c7873a801b39041998121010e0f4411e8c3f0ef23d0c7f882d5187608cc84882a706ce1e6c42c88c705761dd43f2800d0f261dc43c78155248a22ac42682ad1ac203e402b8161029a051c09d813501aa139c0c1845f0e821354050855d0dfa166421585b90ac907be0698d1f003e03640698e671c9e027c7208d1f1eaa36540ff81a18666021c3c883d0813f034c68f801f01a6393c06c8d951a3e3d540d08e5d048a3764090800f01121d1c00687f70f2607bc0ef862b04aa4fb410b821906560d3415482a705a20aec0ed8a8b0646302c09a8d610306027a0f7c0d31c9e347c6ca8f55034239746ec812101121dd441885b1089207ba122c0891a3e399c727897f03be083414a8e5f07c229c46b092ad106e1dfc0ffc1211bb1068606981a11cbe18c40dfc67d1cc5068631880d31a3e3d5472780d91b2a06840078dd9041a06fc0f7c3611ac106fe1ef808102e206fa0d0ce4f024a18c41ef8e670672077c12c8d610fba02043bc88711cc605bc14d8e6482df09746ec40d38086034c72982830086034c72980d91cb605bc72885631b260a4c68e80490e121d220b7c0ff01a6010c7298d931a3a05bc71f8283090a395411f8049094a357c01581ff05b105be02484a51abe010c729828303dd034e7b280d282a3007c68d40d38526010c06981a1090a03dc0928ad304e609140a88003049600740be84df1ab905460158125009205bc6b181511c850686021873f034107fe22f862315750686069804301b201240d081ff01ee09cc12283831ace39ac00e816e848b36441228d9687070e0c125801d0ac61b746ae4383a53e054a139cd211a360916081817d09bd07fe0248299003607fc6cd8d251ace391c015815181020ccc0a883d083ff012414c801b03fe36443e18d7b19f21aa4407905283ff012414c801b008607fc015814f1c8a3574040877f111e10c4725825d1ba907fe02482990036346c1568d048343034c02481a10296040c2b187dd02321aa40ff87491af507fe08187dd02321aa468241a183fa034c02183dd0fba091407b8e6b1b2e358c690802b010239b43bf888f25fe4504737819184ba376a069c04301b201246d08e791ada34ac0928081003a00ac3be81911cfe12147388ad301a506460218e79024a0644726823f04e6117c23690c1217a39c42a1844e8323020400e802b0efe20dc0f792ad1ce105f62b18f2d1ec20e2421b40d39c9a06443a4832b01a607fc36d40d38aae00ac00687930ee21e6407c827301a610ac0d080a1030605f21b6c02706d90dbe33f811486db47b48bf87ec86d71a2427a8a5686c31d841138200868f1a24257935a867f458c54b8c830af646a205ac0b522c90ce612a93ed23ea4d2c4689162866f05ec5579278866b0f3c39540b5816a05ea183c087159d0b361e782f7271d07be015804903dd0a56092929e84bb141c91e4245809229f4539824504a2121456292d7083e17841ed81f30c3507be53981ef14f9036606c83471c9d036606c825d052a0b34183908f1cbd0c1e72e8125060e0c4e0b280170772139c31386771e221cf496c8a63088e155c79343079cba3654730824d8c4211b411f80870b8e08644888f9b0fc6111c43585b725b1047e1268017023d0bae0fa811523650b3612e8e62858f19dc7e4873d045219ca0f6c62103d90aae1a286f2852b097499b426b8fda1534605425d8722036412e826b051f010c07b426b81b24d1412e804907ba098412c8125009239b413586211ad20e0c73d426b824a08fc23682731ad109861498d2684bb097402192a71ce909761b08485266239ec02484a5024a08fc6938d69244e09ca10dc0f90056) (ReplayFast.packedGroup 6 0x48c28381e519ad0156096804907ba003412c8055018a39bc7258d291ad611b411f802b255a03e44178799102d0316006812d07ba012412c87dd00aa062c0a087dd018a376c6f281f11ba9031601981230a0e4df43bf8cd7110a20dc1f785b11ce20314736418b87ba012412c81410d2a40c41ab82d1222a378474080330c420512096c00d025a047c73a412d825a047c73d412d80920a6400d83eb025a392c6948de30056048c298832b222a3a02096c3eb07ba012412c8141053204b44094141810e333a096c1230066006c1c3877d0aae1fa41e2823f04120cac0a0817f05a204b415941618cfe37820afc5810261057634b815b87c209e2098d3871ee23a34098927882af1cc42f185ef093210ea0aac11112850516283812326fa2a443bc413b84aa458c15880d2823f1a2c26e4119813e0032066c041031e09643038a3d182e25cc06640d98082036208bc2550c562bb208ac62907be1c1c6f04001800a00043b2920481b31a541a593ff147a033617286f28187048c1eb40b58ba206ca04fc6910252005c13c40998112057a036c1d50391016604480330246046202bc6030c0e104202ac62500920d4c96b8aed042a1d841288b9107b60b94a1040538d222912006c05300aa003409f867f1cad015600680531b26394c02b8e3f010e0154728846b00b2396c04c800500da42c204cc05300aa39440068d9300ae38fc39f82a880b3014c02a8e511b26003409f8e53023e04fc3138e59079619dc3088e5680ab014c02b8d93001a4f5471f8e5300aa347439f813f0c520f7c01b8ce1104a045c25a4055841a008402a8d5e80af014c006813f0c56026400b8e5708c604ea029c05300ae0034115813e80af014c02b8d97001a366402c805d9b22022c3658d7a80b3014c04c80411af6083402b80531b2e003409f82550c563fe410b8da10656158c0a28781020606846cf405780a6015c14a81a480af003409f862900a60164014800f008235ec67c841700ba364402b8d990afe368419980b5223e367a02bc13f0c520f7c6ce826900ae367a02ec00d00a601640208cf9082e35ec014813f0c5209548b1832b016a367c02e911f1b31017602980591af60484014816100190166006813f0c52014c02c8da100ba030c04f8d988187014c006813f12fe3644199812500aa1f0c1b2405d80a6003409f862900ba027e2c083471b390176029800d027e25fc6c880591b421eec6cc812506fe12943e14059801a04fc31483df00a6114c6ce405380a60164020820c80b3014c2ce805880a70574066809f00b2003401b805d0082030c06c80870666045423581550242341420b80531f0a081c10c86b9088e11248b58d5682ab04fc3bf909107a220dc0d54115822a04fa06cc0371c86375468d808908d604841c640c39c9a39c46f28d2b08d60484922805280bb0574066809f00b2003409f80c300ba0b5c02c800d027e07d41b791b280bb036409f805d08d6045633f8e6c80bb0ccc0438037022a0f945a7881b103e20843c687e5114a3d0c104820725ea08bc11e823303ba07840f182d105460d9c0aa805d06160afc8a341559a421464693411b9a4211246774115810e00dc09f867f1cda067c21940d99c86146472440c387c200dc7268e71010e11ac9d583e11a56105c12c80c31ad9027e02c83e1001a04fc31485811626122404f801b0eda1f740c79278813f003409f862900b22c4c22f8581068e033404f80411c92055c01b8ce1104a07a204fc00d027e18a402c80cd01b216041a38e49013e378206cc00d027e18a402c8581068e057474140cd801a04fc315805907c21c34006813f0c5609541d880590cfa2edc10b834d059a0f6c0f9811503b501660ae80590006001410680cd01b239e44088e4481b3057406680d900b200841068005000600348d9904505a208bc08d846b02aa2e9418385051ba905566f28e4d1ada14141b2818f0dda128208dce71060e390a06cc059041a01040ad40cd80b208340208099801a25fc09f405982ba003402c80990e7e00dc09f80cd1cf239a40ef8e4508d6438c199811b2121033606680d903de390a06cc0890d95026639f800d027e016401b80991cd202242358f3b0aae37743388e770ec2062a04cc00d027e18ac02c815d013225fc00b80410536105c0668505045a0d8a066cddb01b2379204cc00d027e18ac12a805902ba00dc4bf8041042e0a6c1958417185e39bc05a8dda80b31cfc006813f0c520f7c0ae8059019a39e47228ddd02aa0262066c13f0c520f7c066844b019a04fc31480371baa33846048de2819b04fc31483df019a09a40f78e48819b04fc31480cd03de392a066c037038608d420082df065603340a04059801a04fc31483df006e25fc12a804122c60cac02c8ddd1a46105c04c80b58a1a2ba48444059827e25fc02093ed076218a41ef803702c2341402c8417006e140c08b8ae5104202047af8d5709b2155c05a4161827e09548b1832b1fa218a40e181ff069a05820ffc13f069a0b3474083db0cee1cf20f7c0870d9505863b081608387337460040d9806e03620aec00d027e2ee4006813f03de057410681ff24cd057600681c303de39a42358037027e3fe4722873f02b907be006813f0c4e0aac106804123664114788825f03de1a343a182e9041e1c6c38a857d070a06cc0bc41ef801a))) (q (ReplayFast.packedGroup 6 0x16c3428037024a04ec0ab883d0dc209a433b8cb1044e456c320863f05a22fe455084590da61f4c5b34157824a04fc3158685006e358c915808124321dfc412884d0dc209a490882d10da61b4427e875115ca2b34178841509ce348488581f7154105161689210827704fc150805a82530d043db41179ca21b34721405b802239d402d810f801a38e202dc10f00b606f40068128821f051408b813b021d051602d81bd027605145928e58828b08dc09f413b822e04ec02d846b15ae08bc8108e808277049408b846b00b600dc09f813b1eea13f47d282d1011211ac09f8627006e3cc4908413b8aae2ed208bc05b037a39b2087c05b18ee20947c08b2515ae08bc6668dd68133045c09f406d824a00dc16d92110a0a04944118f6108062d2c566846509b1016e0088e75001a38e404c800d025201b40928099053a04fc00883df0c523a0c13c805b0d3205040879221190e095a096c0870112390a04cc0111cea04fc098800d1c7201b4092812d07be04fc3158133013209e46b4808104ae043a099c125006e0a02096c06d002239b40968e74826318ac33b8cbd044e2e2431f8379193104b67418ba50a0a3782093c4470892049c5c4412b9ac6092c90c410f806e4fac3ec810f08be3bfc8b486c1045e46148ad410f8ee219dc851841521424c6411786c1226101b6006806d021e04a472b8a75027d04a671c813f1c92170473641198d221042087c06d027e395c34886e880db0464006810f027e18a41ef801100da016c13c86991d0204fc33b8e75026a3e1471c8e491ad208e485981a71f1504660878099827e0264117811908be047c0f18e8107f200440068e750a060b4a08fc4890cee18a48ad93af0a9e11cc64d92b50d4504667d58cad0875043e7408011021d045e2e08e4a821f043c73641159cb6304c72c410f9cea304c74140ff87c218a438640f9a2d2060c89840498f72390a008c0490086004472080d98c4a010c0df40cd8c4e0332024c04901ab0f843498052819b1c9c38a874b021d01260f58048813345a4898848921a61d5a02dc67708ae035488b404981320044024806900b60364344813f019a395c7368d69010200842788de081b302643448e8100d2026434480110092016c09f80431cae10a4315867701ae111c5c4863d044a055a06bc03702861ae441784151e160672066c6770c5632f41138b9d0be503162cd8824813304fc008805b0c560f8405f405b8836056c09f405384f204fa024c00d027e004471680418c560f8417e8e388023010c0068011027e38c409f80430082399c8478e628083010c2678e630d9a393c64380588023003416b83e10022187c0ae867d1cae38e47418c0f1d01003602080491b32010c6ca80690019010600680490132014c020805b1cbe027e1ee80d68133016c02180991c8204cc006409980b6014c021800d02ba39840218e650d2e2f8c733818709c6397202dc04900b637740b0813e80b7003402d806982ba04fa02dc13f0092003402d81171c89016e0438053009239dc286805b1cd229dc6618b8f103e155c22384490fca12ea02dc00d009204fc1ef86291605014e02480531b3200340218d95027e0f8489440599bba01560218dd880a7014c00682ef0092046402a804300b23904579833a80b30034177804900a601548b0832b008639840af8131080a397202ac691148a397a029c00d013e04fa024c00d00aa01248bc8d9c8093133c04f805b00a6048c01984cf00b60bbc348812927820ae4024820d0656398429883530351014e0298dd880ab01546cf84cf0082003408b8d9100b201a401d8123001a4bac0c48d9d01161a2c0698d9680d301546cf8059001a133c02081171b2236540348be51b4101a6323850f1b2e022c6ca85070246307c2fe817d0a6901666bd8055801a133c020805500b2045c72580870d96378a02cce65090a39bc1ee8de300d2016474286270d2a1332034c04907ba083414f895c80ab133c020800d01f2015408b8069013240c416880370a06376c6f0846b11161b64095915a8133045c0628069824600dc975818902de0a9a02ac4cf01f2010400680d901fe033410680551cba347c04c8e6680ab0f7410680550092016478880691d05033607f85070246045472e8e67032603346b04115899e4cca07fcdd907ba07146f040d98082003406c80ff17ca376207fcb25041a00cc81882d106ae189c34a80ff010e051207fcbe51c8103e6020800d022a4f5409180f90a0600dc0208629001a03fc8bd811f0716006c3ee81d70531047e1ef87071c9103fe020800d04aa04ec9c49163270a076c0f98a8281f3010400684850c520f7c3838e6281af071473a40c59bca304c6ed4055838a39b2020c00d027e01046ca8d991b3e0f7402480551b2e0964295810301fe33e41108da10ac60f4c6bd4055801a04fc6ca811f1b39010609f800d00aa010406b8e6127aa3974121846d014639046ec8e5f271603142928021142a0a7c6b040c58066031206bc0ff00ab04fc02a8e5f1a3e08347aa800d027e39840518e411bb2031609185311002398a051c353222a398a02ac00d07ba012409680551ce6348c7348259005602242368d65255a112407c882f105a1e643c980d7014608bc11f821926ca391202ac12d00aa349473e8e6b099200ac04480c51cfe01646ef40c59bbe) (q (ReplayFast.packedGroup 6 0x1fc061911506560a4c080d31f09921f140a840c3811206343f4911524120cac1688f8b05f501fe091807e80b7016c31580510c1e016c02880c3090a18ac1ee81011ca20a4c092811b264639ba08dc03505ba32c416e803502564842080c62b0e0d030e02d862b07ba014401a81010526046c0028709263e2cf40618269258d030e2cd884d0185046e097818d0fee1f640448035020218ac1ee8269052618ac08d412f82020a0a08dc11b0ac6396c13a8e8482371dfc4268f3b09ae013c08d845f09ce049e0078cb882031a2c247405b87ba014413b8051020212147218e710d9a3944149812500b63e0a080c05102020464149805b967a1c2402d931e820312140968051006a04641498101024e0a0c0c6877f0fb220dc097811b0ac6393498d8e8482371dfc41b8485086a4b0c08d8d5707a635aa097ce5b0e42357a080c48500a20464149812d006a009c141877f106e049c080821922d6080422383c1079210d41ad8b42824f0f7413f411987ba071206bc3191f8501de2368239011200d4298843d031a1ca42998873065e195a028c0371cc601440de8e6d00a201dc1108293011200d408c80d70ab21f743bf884d106e00342dd855709ae408c0f2411980a201dc06b822105261f7404483dd006a15643178bff1cae1c3c74040d780a2177403bc11900a2035c14980770fba15640c687d91cae0e7c95d8e7a823301dc06b82930506009c044818f066a2d6c10c81190e12132459e924b05b64f6c3ec8b1b1a3504660c6920f0fb2391c6ea924b1c7d035e110805080ef046406b82930fba01dc2ac818d0fb2392472b931b1d01046606b808900ee009c149818f066a2d6c10c932102030a0c9078dd51c9605c471f40d797ca014203bc58f00a1016e643815080a300dc731805b1d06158c044803500a201dc06b8d6901cb0a4c3ee81b881af189400685e9197a089c098839d04da0f2434086750c81014601a805b1c923a0c2b1807700a2035c6b48de1190e395c08080e50d2212c479692c282030a4c3ee81010432483a072ce7b067a3a0206bc05b00ee3a0c2b180d7052639ec5e88d2681af01dc0138293020208647249321241d01de0918de080b7016c03b8e6d006e398c72b8e49090a39ec74187591d0207446f040779cda01dc02d80371cc6121473d8d691cae0904040853d0eb23a042e18de0818b15b4065851480b739b40658de08093355c5148d04806f0044006805b009238d401b81bd1cd204fc31387270b8219dc31f8e45044e16f42c540379c6a00dc72980c50d9a391204cc3df0c521c1a01bc13f006e39a42e08e450132049c35c4099827e19dc20a90f91cee0f9406b4037853a39e401b813f0c520a8473b8c0f05ba3914036c73f02b24b3c1138d6524ce4862024c05b001a012404c806d017f2cec717406d80da11ac04c804900b600dc0068125017e38ec2818272817f016c04c806d027e1d0c092846b006e0ee427380bf1ee50266024805b001a38f4036846b0112304c2b18e3b086e20cc45380991c5e4454164832b252e449a04cc06d001a01245d285051ba501b6024805b027e003471983df0c5201b43838e2e80db0034024805b00da38ec7198037024a0264716808703124bac6e94099824a04fc3148c09012e04ec09f4097801a024404b877e80db04fc1508e328093016c024806d01ca026408c812f18ee20844388503027e189c66185570bd6170471f412f9cb21b347254119964a0d6472c850318ee20841dc8b971ebe139c2ab84d2822f0d5488a409988d600dc09281170772139c7b985030131045e092808908d600dc08a8f3b07e60fb435c41158aae051a072c05b009201b409f805b0e8618d43a18cc3017f13f44a0406d80da02fc08a868b01ca045c3668e4c822f11ac60985630b26392a072c115018b1a2c374813e817f01b406280e5011211ac05f813e81cb39343668e5a818b01b4044846b027e18ac08c8e5b017f158c21b882f0dc23c542c6931880db11ac09280bf00da304c81080c504723932036c06d1d09031609f862b024a00dc0628c76817f049409f80bf00da170472640bf827e1a1409280370c561b840729319017e182a072c125011211ac01b8ba50ac613f421b86d31e5a051205fc40d19620b6c6f2406d811211ac072404980b601240de806d1c8602fc3668e50817f01240de805b00da390c343813f0c4e049405f8e6f05ba4c6c46087d90fae0cac7b08871025d02fe02481bd001a016c0368e4304721a1c09f87430dc21654368845f0d8901b60de806d164a3942036c1bd1886311c09f81bd0c4e1bc40368dda8093016c09f81170266012405f8e6f1ca2390c3458cc5026902fe09f83df0c521c1c05f8e3f1cb219dc09a8f811f0a18cc5d581e304324c0c8ad40498092049401b813f07be18a433b8141168a115c88b8b0b0e5e0b842ab85cd08be17fc30a8dc3084a3a1472592c71f0505060928037027e05040ab877f026a1c7c7424157881a25746079220826704fc315813302ae0da47284157827e18ac1ef870702ae04ec6af41579cb200dc040802105060622099c13f0c5600dc0928133089a39ba09dc677258904ce059813f0c5604cc6f1411780b604fc09d81570542045a0abc13f02ae39c47218333284a1d7a0abc2a1027d04ee09f805b0d0a18ac09d82a10822394209dc13f0c56) (ReplayFast.packedGroup 6 0x1ae02182a480bb188496c405b807e11a2029c6850585014601185a48093009c8f64037801638d201ac0c1006d00ae04e800c802301ac006400b80160032002c5a10532161a001c005000600446cc83e10d12010c0298d948023000c008802b000a1a1c01a8d95027e01246c9821106aa0332024c003000a00ac1dc84e7006a365409f8011001a363c09280491b3e177c24f4049800600140158727006a365409f8687002218bc3a18f3c806b001401593e9002100ae0018011001a363c002802b027e18ac01a8d9707be0a843838d9f0166364a01ac02b027e000c6d080050cee0044315800d1b1e1ef42b183691b2600d46cf90f9082a0dc46bd4035824a140c2cd85f0806704942cd402b800a000c0068d8f1b2a00ac6cb830d0d1600ca015c011000a0f740018da1001a363c2b1933b038e367c6c9829305ba04941f38cb11aa6040c0724011800600140068d8f0022365409f802b1b2e0f7c31487070067364c0658d7a8057000c008805d1b2900460018399000636446d083f9001a363c00280111b2e143c11d80a71b26049419980cb196a12943e1875d061a0b743428d9e8023000c6c880051b4200346c7808b0ac600446c98293066606944058d7a8023000c6c8800d1b1e4454904832b05a204646cd823b158233ec22f87e321f63c2c1f381d2800b3674001c011006e000c72f800d1c6a00140de822101ed00160088003000a39a401b800d1c6a397c2428e731cea00ac722863107ba00d41b48e5304d239dc16e806c805739e43668e5312e20162002c003002200dc72f800d1c6a10a407b8005222a1b341a98e44800b000c0088e748007000c006802b000a012401b93e91c6100ae0028037001a000c7188049005638cc316860e805700cc7168e310526418468c874700561fa46708837149638dc2d88911088e08647ec4033824a02fa002c037001a000c7188e3d000a012401980511c6618c42428e370526346401583e91c5e016c04b888f01c64a3c12e8dd280b70a4c242800d05ea18c401384a515aa0cfc0c792f909ee0d3409b84ad02da15a44a14051801a000c0028049006638f401b8e310112158c02882931a3200ac3bf9027075e213441b84fd08be407c961841309ce049c6ad405187ba41848c48090806704940648e2e800b000c0068e3d006e38c4716804900a238cc2428e37000a00cc71786f9029e0b9c1498d188067000c0068e2d006e38c42428e37047e021c88a86f906560f440198dd2800b000c006800480a338f47168087184e158c02d80511c5e0a4c19990611a3200ac3a3877921220f4495587f711523d7c37b86ff0f6a407a028ce2d07ba014202dc3dd024a38bc028c68b222a0cac59f82791c6d0126001810e800b048c6e940038092014401b8003000a398402d8e4100ee00845428d6080ef00dc0248051001a000c0028e6100b6390408b8e4f024a06f472e846d011200d41d38f3a80b706f41268e5c800b00dc0248051000606f472e8089006a001472081171c9e016c010801f1ac2347c1a1883d0b0a05a41658c0a80b704943bf884d024a0ee4273811509ad001601b804900a2000c02d80211ac200143668e4f0c4e01dc73282dd27b61c9c33b8f3480ef1a1c3a186e112821b447ae82d10cca320a02dc1bd1cba08e40448035167601dc72740039cce016c730807f0192393c040801b0006046c72e40039cce01fc04080030192031472740818192393c0928035083a39741ef863101023584134830880ff399c01a8e410d9a393c092814f06663e2c3f48f2d1ec202542b68e5c80b7399c02d8e4f018601fc72e81010036046e00f80cb26ae140468f41018c5601fc72e812502763584040c3df006a020423c81c080ff022403f80c58042358400d856307e610d40c78cbd10620cac56e407f8ac60224092803500fd030e09286471cce39047c183331f161fa47968f61012a031472e4095824a158c79983f1203d016e34586cd0dd23902024c04900b601449f481bd04420a4c04a80c3087e09340a840c3837a04b40618e431ca20494394839e818709040de812d006a11b4061877d1e7621cc2ab86570e665012061c125049a38fa04ac1bd025a00d47238e551cd6132411c8077824a1dd41e8920f10621712024c05100ee032404a80c30526014403b805b0192025408d812b0506090401a8101026604c401a812f0196012463c8de2825f090401a812e8267014402d80770192025408d8c65025504c609780cb0b22378a097cdd71cb2141c171840a82573944092812b1ac6270416e933b1cdd04ae01a934d1bb5046e7358e550196377a04ac05100b601dc06480890526025400284c9263e11b41fa8f2e812b022401a8095048211b408d8283075d046e04482311cb5025604480351cfe39542b1812500ff1dd43bf8831109a10d41f7901e80ef014403b807f012a030e21f82930e12032c59e409580a2016c03b803700fe030c08d812b0a6e00d404382391f060f4490784a30efa1dd461c8c351caa0cb4198827b0fb21fa47d6809505260c0c68e8075200239647f28ccd04360872095c1531cd5046e73881019cb6032c6f240c380a201dc141807f8d9a0f6203bc05b00a201fc14980c3050601da061c709263e0544199810080ef022401a877f106e01dc2b190231c8e3e0c72a40779c9a39fc03b8e5a80ff)))) (q (q (ReplayFast.packedGroup 6 0x1cfc09c40b383060f84005801707ba0f7c0598105026e04ba059c3e10016055409480b3022d05561f0800b02a9045e1f0800b0c0604a45b5811682730f840058603027204dc0948b6b022e02ce1f0860707ba0a1c10583db07460ea41d580b2826f180c0118a99044604dc10a41398272000a0aad32703b21ad4098c3e100160764098826522920552098c3e10c0e0f741d18751075202ce05981308273060c1f0800b002e0f741ef8105031604be0978195027206b40778203030104e60828138832b0e7428f835a825f0f841ef8023049e098c09783db031b065442e920a8317060c1f0800b0c0e0f740c5813f0e86093c13183db14c20bcc0ca867902f1062e082822f03060f741ef8e4f1c8239746ec808b05b61d74195818b0fd2184c102418b87ba0f8472f8f610c0a250a0c4c319062e016a0c3c105002e0dcc0c28f7f14fe0f6a0c2c31f063a016a0c1c607028105f61ed91fd0f9505d6042872282e32b5c5768e5a82df2dac10b8167a2620e843b181f902cd021e1d0808682cf456c37380868217042c10b8247056d05861c9800c81ff06f406a8e4281ef03fc895857501ed04363ec810c829b1d0c0a6405180a22e0a0a5c00b1c59022609f814b1c96022416b8e448113052c72580d51c9a158c09f8e490cee43e420a808882bb4c2c85d414b827e392430f867d1c8a049416e80d51c9a158c28184d90346211206ac14b02be035409f81611c96391425b815c82c31d0c0a68e4881ab03540a5415f82c204fa0a5c15f01cb052c0b08e6300063f540b386f501ca06d20b3c003069e19620b0d23f0005052e149835f00060a5c00d8305029604940dd8161010a35a499d81b482c318bc387871282bf39041ee862108a639220aec12500e204fa043c0872265056e0018293008e0f74741801904fe09640074159853a013a0a1c14301160494000c18907da0fd4000413388863b3c22041238c4a089c08bc21312850396371807e81130dc46ea404f8142000c28d80890142010c7298003060a357c0108083008e0f7472882931a3a00bc72b81651cb6158c141804e81130284044809f8a36000a044c0030142027c072830507f60224904911505a20cac08b8e6b047608243f18f0b03a600e46ed411781124454195920905a20fec08b823b19f61f8c3f48f0b1e5a074c01780391aae112405e8b3b00060f7423f8d2a822f022434582c9022e445419583fb0006011c6b381330892158c05e882d106620547af88a70233073408c40899cda08841fd800307ba35a47418449017a20dc23f8d271bc2048c0444133844239fa08bc00307ba006c08b40e581422f9400180d789261c5c1ee91291dfe175421d409f800602840218e69013e39cc11d83051aca112473a9209222a0b441958cfb030a1f8c22f8f0b21f60ff40e9409f8142010c04f40a1828604cc72f80a102463762050c1431c9e04cc72f80e507be000c731868b01424824164847f050a347c017875301ae3582072ce5d1cc62cec6ec80390246398c0458e670ac61c8c6b080e50d16007c0a08d1e8267050c72780030266398a0abc003003e00843214151831e160419b41438286000c09f815102ae39441ef81bd0c52123413480cc82af022c0a88143027e054c4148e5282a70f840f341518286395a0a7c18f004e0af41b540d7804e063c06b8c0a827b482409e93fd21c200948e54143828606f409f80d30006123489586911dfe173c07b40db81b60424a16817a827b445416484f50f4a05d409e414585921a920a0c141058205a46054143800604fc30f81450d16050c383867700264824164911513ee0e6c0a7815107721c9c9ff867300ba47f411487ef0491054609f815d1cd239bc28182d10cee072411787db182e16ca0a7d115059215bc893814f049e2f5a038c03d0a06493c24f8f7300e221120a1c68b027e187c90482c9222a0b44195839b028608bc0a883b90e4e4ffc27c86a707c645a404384730491054609f920905a244541958143045e0724164868b027e09fc00989f7029f19dc8b49131268e122c87c4147807a1dfc412867721f240b420a81e307fe4cbc56141459cda022c0348e750d9637820a1cf1319f5050660b818f12e60f6c11481548277022c1d7877f0efa117c41b87e90702111c05e41358a4a239c5c68134825f01440978586827308a44a1413786ee482a09ac677146104ce1f084f505924ff423f83b3229904562b783e104b21a3c2c08115182e063c8b68a971d1a0f6c0bd8513020e039c0748451164104c61d191c0825f041401f84951e5502ae01e80850892335c5ed86cb0622140c41b881916f6050c05583f6825b09bc03080b682570d4c5de8a8d282d049e1a9817e823700f46a5411987ee41bc2694117808e4f6208ac69705da0d2415c410f807e09ba086c3df04f2123489592ef1dfe08bc2e7904b0d82059c0e741038efa1fa43bf88ab0666158c33683ae801f003c0218493116e1c5c2048db88203098c30640cd8c46033422240f7891a10ea072c3290ac61dfc1f7918e819b15ec21d409b882e026a062c01f082e32ea061c03905b63d4a05fc2db242102ce36b81810dca3242053d32d086502763cb92c2812f063c8f58a96812b1124042856300423d02044c02f0219021e8b485d9226102061a683da80ff1a1c09c4077808e1a6a036c29d06b9) (q (ReplayFast.packedGroup 6 0x5c031809b000a014414f80b302d21774094806701d9026e113809a816f005c54b8c830b3e12a205ac4c30c39026e1d98063128645ac2f48cbd25ae0e7441f828b07b603747ca816d14e223c430d40818bda169c5e34063802e002a025d117025e17a4641820b08ae45aa00bc027031e09bc00b84f309de012c06d80b900c606bc22d4063804e063c137801709e613bc02580db017202dc087806119062ca40bd888701e6082c1ce84828097005c27784f3004e09bc030818f0c12012c03180810172017c0898c0b0bfe0dec2bc8227012d020600b806309de026c113860900c202041ba92b88103020454b409b89de063c0bd80818af2116a031c04b002e13d427784f3004e09bc030818f128602cc032812d00c6302c2ff8579152e0dcc75282ce809700340254067843e0202032c943098a45aa00bc02704de018405a8017009243843d28689278601943f6831f00ce172c021910b0a4d01e67448e871bce3a4404d8d2c8097009c13780430095018614e80c701a2018403c80df00c2160405d938680c3063c0308353024e03ac64185d122c6129407391a880c30344063829d00c2037e719804f1c8501860c780270c462c2c22b84a501724be406f84bf08ee018408f813281a310a407780fb01a2302c0c7869726e2305c4b9831907b503ee068818f004e0f3c07d869702823f0a07dc42901df03bc07d80d1818e03441648e3881fb17b42f2858724f10346068829d009e10a407580fd05923922088c027036601445e34105831e009c05c829122d503f60c780ef1816305c4b982b506320f6c01382291f72000a07dc2b518160c643f6854d02823efa077c18f004e181c34a868b04b203b415783490fda302c2a684fb0bc617bc2cf85a71706329c05c40ed831e009c54b8c830ba2161c2f6859f0b42012405c805f178d03ae0c78b2506a6049c64185d10b0e167c2d080490fda45ac18f82c5043e04ac1ed86010d622bb2068c079053a013c0a28e4880f31a5c0c7897307c2096403c8148818f05cc00640bb89de063c021858102a245b408a85d6816b1fb4024831f07c209640a7836d1f9e0dcc3e040b39286023602f802280fb18ac861821506822daa00bc36d031e1fb41de8373002d01ee7968f61166501e660b918b06a60b042b487c080b7158c6874051800a09f2011c023000a006200bc17f016a05e2002c005002e01441f0800b026e01ec060860300b619ac331828d04ca0e74098401780b6180c0028be100b601443a7875100f6030409b83e10016005c011826505120a1c03c811100fa02dc05d855109824ba203dc11707c2002c6c7805b000a3ce41318105002e03bc028818307c2002c30383dd02720bcc33c874301650146002805b0c8e045c0c183e100160f74046804d00a203040828f391ba6149417c8397142a275447384ab01fa1e7c45d807b147219745c68a3080f70e543a082df1c5d01e61f0800b002e008c1d5826502222402028c051022e0f840058d8f000a04dc1ee8525072e439450a895b01a2031c4d488e707560444132405187c2002c002805b026e180c3358663051a09941ce8180800b001403c864500a101e600b800500f203b40d6894302ee08a203cc00500b60f7430183df0046063c02880b91e0616d2028c18f07ba0f7c01191250b9a0144089905480a3005c1ee80b901da0ed2002c05b026e0f840058017004601e403d84950902093c0c78649190644940288005030e221c475910c80f7008c1f0800b026e01e4625826502220f8400581372292250a03cc3dd07be0ea432280eb0bb6452447a849880a317b4028405b826e0f8400580170006041403c805b08be03bc1d48267050e250a02dc07b022e016c1f0800b026e000c03c8105018205a40c18017011a013407788e10752099c17982710512273c07d897706064adc3d1407b80b6000c0b5807b110e192203dc00300f24fd48924079820a005c1ee83df1e7203b42ed84970972192202dc1850046210400b802300f201ec0fb805b031201241f088630b4e13ec0cd83db1816063c0d886b101da000a0c4c01700460614212807a830b0414001405b80b6000a09bc3e10016005c0118137077e0f3c0c481691816061418e832104da01e481f8616831348c40014137826e06240c5c3db0222087c4a1413787c2002c09b81288313180c1a6821703030ea4641417782d2016e0fc805a82ab04fc71841378c060f1c09b9046825f05dc65e4117822e008c097815506320c5460541558dce0f8400b860707ba1b4c3e991f10a42151c2a0857682730f8430383dd0272062436987d30a422e545734139864a0c9c02d412f83060f8400583dd0a4a0be409c812f02720f84005818305f237741f083dd0a4a055209ccde307c2002c0c182f907ba149409c81811cc904e61f08e76822f060c1f0800b07ba045c29282f90272378c73b83dd1cca060c0c0c50513aa0b6c72c413983060f8408b800b05f20f74292812f027205566ec8503126a275209cc3e11bb904be1f083dd05c6275428685071cbd045e0c183e10016005c30383dd07be045c00181051e7203b40d682f30cf204bc3a190970452429a097c3e10016060c1798105004604bc0c690b7004604141f0800b03060bcc09783db107a025a097c12f032e121a097c3e10c0e0f7c2c391030b961b5a08bc18307c2) (ReplayFast.packedGroup 6 0x1249268e3280930a5c0dd80271ab638dc00d80470c4a01247178e39024a1894042844907ba4cec71d84531c7a158c05e807b105a22a43c986fb16460292024c0e3007f1a2c71c4029805201ca018ce43011238fa014d3750005008e00280908033010c71840118052004400c80310091006601481bd00060064147805f00460af403940238006017c01f81bd005200641478bb90cee48fc0258e691cbe394c73b80ff007a0b7473a83b90ce6017401182190b4e4e8c9db8c6f153a129a02fc1cb003206f402f8bb91cd200a47298003247e03fc0458d23051e397c20b811b0cee39d41dc868704f20174223880708664c649d7845f0dd643cc0fd405f837a00a400c828f027e00541428e4f1a3e007c03680d48033188401a801900be0f7414984ca80bf006401a805f1a3e34a409f814d1a4d017e02f8e6300be0064001813f00963a0202fc003007e008c02f8019004225746b0814d027d017e1dc84e7000600a402f813f00c648fc092806080bf00d4014805f00c9018e001803f004600640de813f009639bc0558d6a80bf00640de8e5d1cca03540a6806d0509006601a81bd0052188402f801900ca018c0338e5d1ac20a1406a802100db10f46ec4067806a1884307826080cb34741498e4e803319dc323805f0d5e00d42678003018206f4310806300ca347c01f80670032398c1dc805d0b4e4e8c59c813480cf004c2298e6280cb000c149800f801e0a5a031c00300a2094c68f405f800600a41fc813f247e0184002805e80c3028471f405f807a06f409280ff07f60002025c6770d1a1d0c8cf8c8503da040201ac029037a00d472881250c42011472e80151cda0ee40a684e700e239ba022c1bd0b5500d600180290c4200d406a8e3f247e04fc1be8e4e806b007c0178621009e022c092877d0fb21fdc01a860f0e26315462c89151ed62b449ee4035805e013c092801f01161df43f48621006a0ee439384e722e2155c5cb832b230e33ec10c823b07c60a1201ac01f1cc6105c4c68de0806300a409f80031c5e2334018400d808a0032018c0051ab606647198085009238e41dc813f0c8e00d41fc8bb904ee053433b80371c76017400085030b4e00c49d181348093012402583dd02ca38e2025c0430015012671880290023002c1f083c3002100a65f1800b16762c9414e8e39009e392200bc3dd2245001603080050052250c032804b00c6005c605805f0166320c057811d00920efc0364049802e00a460580b3031e017c03080050096320c0138482802f018c025802900ca45ac4a1800500c2019c2d085ff0ba2320c9fd808f0782005c059806d0239005e0258061000a019c014806500c645ac2d085ff0ba2320c04783c127f60dcc167894317aa005c00580490d42000c028869f03f6186a031c26b00c6019e025800500c22a5c1b9809680c7005c014804b22d6115c180404b802e002c014806522d6012c2d0857d0bfe09ac0018051004e063c7dc8b8700c6218c2a5861a80c7005c005802900ca45ac02585a10afa17fc013818f00063ee402880490aa2154c7ca861a80bf00a4032916b12861fb4605826b0b4e02cc2ff81af023a0f3c7df404b952e0d441a2818f005201948b580270006014431b8fb9010217fc1ed8afd04d615242a5831d0c3500a6002806100960ef40148a9706a2025a014c04b00c617442e68c83073a00a405880f3000500a602580630ba2320c1ce832b0b96173c2e685e50bce155c02f8005031e4f941df801700c2009c05c806700de00a4605806d011a2f4a036c0511f7d00a6273821900160aec7e786a10daa000c02880f5005201b4719807d009e2a7c734406d801601e40368e3f0112390203cc00b20c201e4045873f212101b60279187153e1f9c0368f43054501f67598ec31d7a20ec762406f804e063c0374063831e009c03185ed0b3e1684037c049017202340c78027178d019e14b829317a5018e02f804b077a018c1a8862119060eb4033868721b5019e1df83bd002e018416785c880bf012c1df8061031e009c252911708ae2c2c2b8857b0172484c25f805f0bfe012460584f71f9d012e025800280c7001400b80610b0e025a025c18f00c605ec013800500a2018464184830ae6005c025806700a2009c2fa8109178e02e427d84b9059601bc0794067831e018c0bd8027000a01440308c83090615cc31b80170016012c3fa837b00ce17fa031c0170016014402587f506f60c140c7802700c617b42f78081020a0f6c2138ea480c706bc00b800b00a2012c3fa8305031e009c03181110bfe042427d80b90d42201c05a406380c6005c005806100a2012c3fa837b00cf08a4475832106da152430d4063835e005c030804b06f6001404b8587094a03a4585404b80a20014030818f004e1fb4605826b009613e47e183b3078e01fc1ad8c83016e06bc23d404b80a2005c0c78027009602042e4404b804e063c05c8109181601441d987ed1f8e09ac18284270c3500165428063009200142d3822722d5001602580630092001405b834d0682302c00b818f004e089c4a18fb907b617a416580e109f60c040bd4005844e005c0318c0b004e063c002804923d2012c07e84fb00160b2c03e8122800b018c60580490096005c0c7800500a20a7c9c0812901da0d3403380fd09f60b2c0c540678bc6167c93c40638096))) (q (q (ReplayFast.packedGroup 6 0x189434580e30216014c01540178026002400b801f027e019200fc0090026005c001813f00720f7423f800d001201040098003002e04fc01c82971a4604940138cef003e34840368d2b0ac60d7c0ba401f801a010469180cb1a09005e00b800326ea007c0438d20803f0034020800308ea30341ba825b00da007c0b38d22803f01040368003181a0cac0dd8039003234ac2b180cf1a0900660408002802f000c68e8475181a0dd472b923f0085004e0048019002600e40018305004a01040178017024a01b40168625002600e400181bb07ba09a400f80291acd00b66b480951d0500a6020806d004a007c6b68d6b0d76355a00fc04100da0094092801f005e02140ba870f0ac63a1200bc0130072010400181bb002e00941ee8e551cae4cec2318e591cb61aec6eb40198012004c01c8003249a00240128017008239440098039000606ec7368e6b07ba00bc97f804504d239c47378033111e064200bc625002e0da400980390082000c0dd8019164a00947368e831d0239ec35d8de0802f004c00b8038804b0034009803900320a3c1ee84068033004c0258038802700340098003027e096c00c85e91ac900660068041000604fc12d801307f200a47348417005e021422480a68027003420b804100264894001813f26ea303412d8019004a00b41a9873e805b04fc99680c4804b02146ed4019827e000c12d85e91aad004e0068003027e30341a9873f008200bc20b80190026139c0128de1027e000c606834d08ea0dd417f8762804b010409f862b0006096c2828b4b02ba208c05f8170803301040178417027e18ac0018c0d26ea0d4c72882831bb648a405f40138032010409f800326ea39bc12d8c0d09ce004c03680f88033139c20b8041005e41e4412813f0c5600cc009c003002600b472b40138006096c60683b900f1002600480131c910026006814b001200e400c8e3f0a3a00c2009c00d001206a434580d300910026004829700050026006814b004e35740128d1b005e004c00481bd0006006421886231c96437401c81a909d60432004c00d02960064721800902ea38fc2b180ff1c99004e00680130032049471f8e490d1609e40d4830d009300247214039801a002c71880390022399a01cc039001a00146b080491c82015472f8563009e04940ba40559cba0154006804f0ada397a02ace410093001402480a31c9d01260068e5f00820124733806d037a3972024cd610092015472e83df0c6206da02ac1250082158c0ba803980723762024c125008207f402480d51ac239947338b390325012672e856d0081010e312816f0dd6320201dc6cb1ba500ae006804f00563914006802b1ca60034039802d981a096c8b49131092a4d72015c02b005a00ec68f80491a3900b6015802d00760154021813f181a096c1a9923f1cb64cb423040438086019202ace5d1ca2012609f83531819010e02b847e8077013c721804f1c820024018402d805634a423f804f005a3aec0048ec4805b181c30184111cb100ae015802d001a002c71c813f013238ba016c00d001638c2015c02b07be11fc68f402b80e200ac1ef847e8057013c68d401d82b639fa004ce491676393400e80191c92158c004911506921a2c195800500561bfc38e8c1702fa48845918563222a0cac01586ff0e3a1a040498d5d1c96112404e8b790432391c30f863e805722a479692c31ab9002688a834906564824168868b182e0b242b7912725160f6c38e84e70d021bfc421902d114200247bb401d9c5a003400540199c8a003600c80690019006600c804300b200340ac8e408033003400c805d0086398a006c01d00860034727401d801a00ac021805900c238ba006c29d007600ac00e803b00860f8400682591ac100765d6804300b23904041803b00aa0124021805f06660d940068d1f005a00741bf405f8086399a01dc055007601ec04481bd00b2010c72080031cce017c0468284811301ec044803a800f000c5b48006811306f402c800301ee001a03dc03b00320164047403b808600ec718803b00860f840ab8043007601ec72e808b00aa00e416d804900c64aac1428bb91ccd00ee01d807b853a01ea01dc0550122022402c800717723a0c02c800705b600ec02483331fe23d4406187f10fee1fcc11781e31e2a221479687e508aa03c416b8e6e812338e4044c153027d01560448054811f001c001808d8afe03da024c08d053a010c2678048811301640448006811b0164003812101130f842aa827880ff00143ee407d809e38ba03dc059008638b40188e4080b3000c06c8059027d01c69ba813e80b3303412d807a8083010431281608093393c09080588083000c03f807d00920fe402080711c6638bc0aa81250c5648fc606825b1c7a0cac2b18dd30a0a1e045e68f5b1c764a3c39982d10dae1b4405685450a41021e91f8081981a096c1a0816680ff032471c404980fa38c40fe804880fb010401b407b975a0c3c03cc08722610106020804302a901c60388037008601e4001937502a901e6318816080e301c4267800a80e307f4001937500920552037c5fb019901b60af80e480cf088406b4063885a013a02fc971009d017609e800a80930124001804b1c664bf414b81bb004e356c10a832b010a112471b80e31c724a3c3438e3d0ac6330405e404ba49a000a024c0030432) (ReplayFast.packedGroup 4 0x202c6ee400180120004311804f01960f7c001851b007204fc2468de104d201ba000c0090036013c0ac8001002a39ac0028293002608ec1fd8d2113ea007c19980351bc90006004801b009e0494001800f007200f400e805124560fec0008e6f028e39b200ec0090036003c01c803d009e049403f8e6d000a0fec00081471cdd003e00d800307ba0a5c14988b7092639b413f8077001e041c3b380a91711006e004801d0036022c0278003004200940138039008e0a4c24987051a09009e004804f024a00f40b18ae4804b0024027812500264c5c01c40218036000c27e871700721414012802100fe01446ab40258012013c001801b09fa1c5c01c803d02860494008802502763a12012c009003613f402780030e2e00e401e81250116004408181471d050076004802f009a006c045804f024a01fc008810302b600e43658de480370024027813f00720a4c00d8333004a349401a801c804b0024027801b066604fc01c83dd0006011c28b808b00c600446f2401b801204fc01c83dd0006011c14985170116007c11d801a803f0024027812506be0f4200dc009009e04fc01c83dd0006011c28b808b1016377a00cc1fd0011005e85d856316bd004e1ee801b09fe01fa004c0090026005c00f8b25052600e400c813e803f000c14e80411a4e)) (q (ReplayFast.packedGroup 3 0x1401b808b0006019c01d8038800b003401b85630006002c0aa8005008e356c01f8449258638e44168833222a0b2440a8f5f114e0cac08c400f8002003a003c00d001600040038e33001f00340058e39001a188c001800b21ba01d40aa848d00dd001e00680090002002c0088e3d066600dc092808b0ac638e4003805b017a139c419926f1e863d7c453928f002e3fc2003c00d0002002c22480051ab50006004800d02b2000439f800d0012001c73480051aca1124933804f00d600e401e808b00e61df487187e908be0034004801122d21f4473c40078032027c01c8007001a002402781bd1cf20ccc9338d650106) (ReplayFast.packedGroup 0 0x680090002002c011800700fa003c71980111c7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43341 : (runProg 6 (evenMask 217) (s43341,get4 s43341 0) p43341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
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
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h82 h98 h115 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s43341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1056,Z4582,Z1056,Z1056⟩,⟨(R (R Z1789 u33 33) u51 51),Z6168,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2515 113),(R Z7339 u75 75),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1218 32),Z4859,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,Z6444,Z2013,Z2013⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R (R Z7564 u18 18) u58 58) u82 82),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z378,Z4068,Z378,Z378⟩,⟨(R u32 Z1414 32),Z5531,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2199,Z6744,Z2199,Z2199⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4302,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1559 96),Z5837,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2339 77),(R Z7057 u75 75),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3328⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3647,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u118 Z1125 118),Z4650,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u116 Z1854 116),(R (R Z6284 u58 58) u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7392 u58 58) u75 75),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z269,Z3867,Z269,Z269⟩,⟨Z1266,Z4993,Z1266,Z1266⟩,⟨Z2029,Z6498,Z2029,Z2029⟩,⟨Z2988,Z7604,Z2988,Z2988⟩⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1452 96),Z5582,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2237 u75 75),(R (R Z6798 u18 18) u82 82),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R (R Z3180 u54 54) u58 58)⟩,⟨⟨Z724,Z4386,Z724,Z724⟩,⟨(R u96 Z1602 96),Z5982,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R Z7094 u18 18) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨(R Z1920 u69 69),(R (R Z6368 u18 18) u82 82),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7503 u18 18) u82 82),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u74 Z1336 74),Z5137,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2067 112),Z6588,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3026,Z7658,Z3026,Z3026⟩⟩,⟨⟨Z515,Z4190,Z515,Z515⟩,⟨(R u77 Z1500 77),Z5697,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2269 112),Z6825,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3236⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4454,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z6066,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z7141,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3454⟩⟩,⟨⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z1193,Z4754,Z1193,Z1193⟩,⟨Z1978,(R (R Z6398 u18 18) u82 82),Z1978,Z1978⟩,⟨Z2833,(R (R Z7535 u18 18) u82 82),Z2833,Z2833⟩⟩,⟨⟨Z334,Z4020,Z334,Z334⟩,⟨Z1377,Z5277,Z1377,Z1377⟩,⟨(R Z2133 u73 73),Z6648,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u116 Z3080 116),Z7780,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z565,Z4242,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5778,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2307,(R (R Z6950 u18 18) u82 82),Z2307,Z2307⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z988 u115 115),Z4512,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7317 u18 18) u58 58) u75 75) u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4602,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1800,(R Z6242 u75 75),Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R Z7345 u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3854,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z4900,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2017,Z6452,Z2017,Z2017⟩,⟨(R u113 Z2927 113),Z7569,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z383,Z4080,Z383,Z383⟩,⟨(R u32 Z1424 32),Z5547,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2206,(R Z6767 u75 75),Z2206,Z2206⟩,Z3141⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4318,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1573 32),Z5859,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R Z7064 u75 75),Z2348,Z2348⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3656,Z88,Z88⟩,⟨(R u118 Z1137 118),Z4666,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1871,(R (R Z6350 u18 18) u82 82),Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R (R Z7396 u58 58) u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z3871,Z285,Z285⟩,⟨(R (R Z1280 u17 17) u57 57),Z5053,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6506,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),(R Z7627 u58 58),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u74 Z498 74),Z4146,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1463,Z5597,Z1463,Z1463⟩,⟨(R Z2241 u75 75),(R (R Z6804 u18 18) u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3190⟩,⟨⟨(R Z748 u13 13),Z4400,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1606 96),Z6014,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z7100,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,Z4718,Z1178,Z1178⟩,⟨(R u34 Z1931 34),(R (R Z6372 u18 18) u82 82),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2795,(R (R (R Z7509 u18 18) u58 58) u82 82),Z2795,Z2795⟩⟩,⟨⟨Z310,Z3974,Z310,Z310⟩,⟨(R u74 Z1343 74),Z5163,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2074 112),Z6600,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,(R Z7685 u58 58),Z3035,Z3035⟩⟩,⟨⟨Z519,Z4206,Z519,Z519⟩,⟨(R u77 Z1504 77),Z5706,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2279 112),Z6838,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3251⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1649 96),Z6086,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),Z7156,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3462⟩⟩,⟨⟨⟨Z177,Z3764,Z177,Z177⟩,⟨Z1197,Z4775,Z1197,Z1197⟩,⟨Z1989,Z6406,Z1989,Z1989⟩,⟨(R Z2838 u115 115),(R (R Z7539 u18 18) u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z344,Z4030,Z344,Z344⟩,⟨Z1395,Z5312,Z1395,Z1395⟩,⟨(R u34 Z2138 34),Z6700,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u116 Z3092 116),(R Z7812 u58 58),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u74 Z605 74),Z4258,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1531 32),Z5800,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2319 u13 13),(R (R (R Z6956 u18 18) u58 58) u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z1014 u52 52),Z4526,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6136,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2475 112),(R Z7321 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,Z4618,Z1090,Z1090⟩,⟨(R Z1815 u115 115),(R Z6258 u75 75),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u116 Z2673 116),(R Z7351 u75 75),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z250,Z3858,Z250,Z250⟩,⟨(R u96 Z1241 96),Z4915,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z6466,Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7576,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z391,Z4094,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5561,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2217,(R Z6775 u75 75),Z2217,Z2217⟩,Z3151⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4346,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u32 Z1577 32),Z5872,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z7083 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,Z4680,Z1149,Z1149⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6355 u18 18) u82 82),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R (R Z7492 u18 18) u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z3875,Z289,Z289⟩,⟨Z1293,Z5064,Z1293,Z1293⟩,⟨(R u48 Z2045 48),(R Z6524 u58 58),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,Z7632,Z3005,Z3005⟩⟩,⟨⟨(R u74 Z504 74),Z4162,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1481,Z5682,Z1481,Z1481⟩,⟨(R u48 Z2248 48),Z6809,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3207⟩,⟨⟨(R u77 Z766 77),Z4414,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1627 32),(R Z6039 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2390 112),Z7110,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3432⟩⟩,⟨⟨⟨Z159,Z3710,Z159,Z159⟩,⟨Z1185,Z4730,Z1185,Z1185⟩,⟨Z1954,(R (R Z6387 u18 18) u82 82),Z1954,Z1954⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7514 u18 18) u82 82),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z320,Z3990,Z320,Z320⟩,⟨Z1360,Z5196,Z1360,Z1360⟩,⟨Z2084,Z6622,Z2084,Z2084⟩,⟨(R Z3047 u115 115),Z7703,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z525,Z4218,Z525,Z525⟩,⟨(R u77 Z1508 77),Z5728,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2286 112),Z6883,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3255⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4486,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),(R Z6106 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z7172,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3467⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,⟨Z1201,Z4803,Z1201,Z1201⟩,⟨Z1996,Z6418,Z1996,Z1996⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z7545 u18 18) u82 82),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1404,Z5417,Z1404,Z1404⟩,⟨Z2168,Z6718,Z2168,Z2168⟩,⟨Z3105,Z7817,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z647 77),Z4274,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1535 32),Z5826,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2330 77),Z6980,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3319⟩,⟨⟨Z1023,Z4550,Z1023,Z1023⟩,⟨(R u34 Z1730 34),Z6153,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2479 112),(R Z7328 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),Z3641,(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨Z1095,Z4634,Z1095,Z1095⟩,⟨(R Z1843 u52 52),(R Z6264 u75 75),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7369 u75 75),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z262,Z3862,Z262,Z262⟩,⟨(R u96 Z1247 96),Z4957,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,(R Z6484 u58 58),Z2025,Z2025⟩,⟨Z2942,Z7586,Z2942,Z2942⟩⟩,⟨⟨Z401,Z4110,Z401,Z401⟩,⟨(R u96 Z1445 96),Z5574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R (R Z6793 u18 18) u82 82),Z2227,Z2227⟩,Z3156⟩,⟨⟨(R u77 Z707 77),Z4370,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1582 32),(R Z5968 u75 75),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R (R Z7088 u18 18) u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,Z4692,Z1160,Z1160⟩,⟨Z1899,(R (R Z6359 u18 18) u82 82),Z1899,Z1899⟩,⟨(R u118 Z2776 118),(R (R (R Z7498 u18 18) u58 58) u82 82),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z295 u69 69),Z3879,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1306 u73 73),Z5106,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u112 Z2058 112),Z6572,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7640 u58 58),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4176,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1490 u13 13),Z5686,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2255 48),(R Z6815 u58 58),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3228⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4434,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z6052,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2403 48),Z7120,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3437⟩⟩,⟨⟨⟨Z163,Z3741,Z163,Z163⟩,⟨Z1189,Z4742,Z1189,Z1189⟩,⟨(R u118 Z1966 118),(R (R (R Z6391 u18 18) u58 58) u82 82),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2815,(R (R Z7520 u18 18) u82 82),Z2815,Z2815⟩⟩,⟨⟨Z326,Z4006,Z326,Z326⟩,⟨Z1371,Z5234,Z1371,Z1371⟩,⟨(R (R Z2109 u33 33) u57 57),Z6640,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3052,Z7728,Z3052,Z3052⟩⟩,⟨⟨Z533,Z4230,Z533,Z533⟩,⟨(R u77 Z1512 77),Z5741,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2300,(R Z6930 u75 75),Z2300,Z2300⟩,Z3261⟩,⟨⟨Z979,Z4498,Z979,Z979⟩,⟨(R u96 Z1657 96),(R (R Z6116 u18 18) u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7311 u18 18) u75 75) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3505⟩⟩,⟨⟨⟨Z188,Z3827,Z188,Z188⟩,⟨(R u32 Z1210 32),Z4825,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2006,Z6433,Z2006,Z2006⟩,⟨(R u118 Z2869 118),(R (R Z7551 u18 18) u82 82),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z354,Z4058,Z354,Z354⟩,⟨(R Z1410 u75 75),Z5473,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u74 Z2181 74),(R (R Z6734 u18 18) u82 82),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3121,(R Z7850 u58 58),Z3121,Z3121⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4286,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1549 96),Z5831,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2334 77),(R Z7034 u58 58),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3323⟩,⟨⟨(R u116 Z1035 116),Z4562,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1765,(R Z6160 u58 58),Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z7332 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4586,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R (R Z6237 u18 18) u75 75) u82 82),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2516 113),(R (R Z7340 u58 58) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1219 32),Z4868,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z6448,Z2014,Z2014⟩,⟨(R u116 Z2885 116),(R (R (R Z7565 u18 18) u58 58) u82 82),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z379,Z4070,Z379,Z379⟩,⟨(R u32 Z1418 32),Z5538,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2203,(R Z6745 u58 58),Z2203,Z2203⟩,Z3134⟩,⟨⟨Z671,Z4306,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5855,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2340 77),(R Z7059 u75 75),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,Z4654,Z1129,Z1129⟩,⟨(R u116 Z1863 116),(R Z6286 u75 75),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7393 u75 75),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z270,Z3868,Z270,Z270⟩,⟨(R (R Z1276 u17 17) u57 57),Z4996,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2030,Z6500,Z2030,Z2030⟩,⟨Z2991,(R Z7609 u58 58),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z421 1),Z4134,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1456 96),Z5583,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2238 u75 75),(R (R Z6799 u18 18) u82 82),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3182 u54 54)⟩,⟨⟨(R Z745 u13 13),Z4390,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1603 96),Z5987,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z7096,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3697,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1172,Z4710,Z1172,Z1172⟩,⟨(R Z1922 u69 69),(R (R Z6369 u18 18) u82 82),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7504 u18 18) u82 82),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z303,Z3884,Z303,Z303⟩,⟨Z1337,Z5148,Z1337,Z1337⟩,⟨(R u112 Z2070 112),(R Z6592 u58 58),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3029,Z7660,Z3029,Z3029⟩⟩,⟨⟨Z516,Z4194,Z516,Z516⟩,⟨Z1501,Z5702,Z1501,Z1501⟩,⟨(R u112 Z2273 112),Z6827,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3248⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z6070,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z7143,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3455⟩⟩,⟨⟨⟨Z174,Z3761,Z174,Z174⟩,⟨Z1194,Z4758,Z1194,Z1194⟩,⟨Z1980,(R (R Z6400 u18 18) u82 82),Z1980,Z1980⟩,⟨(R Z2834 u115 115),(R (R (R Z7536 u18 18) u58 58) u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z335,Z4022,Z335,Z335⟩,⟨Z1380,Z5279,Z1380,Z1380⟩,⟨(R Z2134 u73 73),Z6652,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3082,Z7781,Z3082,Z3082⟩⟩,⟨⟨(R Z588 u10 10),Z4246,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1522 32),Z5782,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2312,(R (R Z6951 u18 18) u82 82),Z2312,Z2312⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z989,Z4514,Z989,Z989⟩,⟨(R u34 Z1723 34),Z6126,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2472 112),(R (R (R Z7318 u18 18) u75 75) u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1070,Z4606,Z1070,Z1070⟩,⟨Z1809,(R Z6244 u75 75),Z1809,Z1809⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7346 u75 75),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),Z3855,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1235 96),Z4903,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z6458,Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z7570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z385,Z4082,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5550,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2207,(R Z6768 u75 75),Z2207,Z2207⟩,Z3143⟩,⟨⟨(R Z695 u13 13),Z4322,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1574 32),Z5862,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z7066 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1141 118),Z4670,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1873,(R (R Z6352 u18 18) u82 82),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R Z7397 u75 75),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z3872,Z286,Z286⟩,⟨Z1281,Z5056,Z1281,Z1281⟩,⟨(R u48 Z2039 48),Z6508,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u114 114),Z7628,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u74 Z501 74),Z4150,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1466,Z5671,Z1466,Z1466⟩,⟨Z2242,(R (R Z6805 u18 18) u82 82),Z2242,Z2242⟩,Z3191⟩,⟨⟨Z749,Z4402,Z749,Z749⟩,⟨(R u96 Z1607 96),(R Z6020 u58 58),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),Z7103,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3427⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3704,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1180,Z4720,Z1180,Z1180⟩,⟨Z1933,(R (R Z6374 u18 18) u82 82),Z1933,Z1933⟩,⟨Z2796,(R (R Z7510 u18 18) u82 82),Z2796,Z2796⟩⟩,⟨⟨Z314,Z3978,Z314,Z314⟩,⟨(R u74 Z1349 74),Z5176,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2076 112),Z6602,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3037,Z7697,Z3037,Z3037⟩⟩,⟨⟨Z520,Z4210,Z520,Z520⟩,⟨Z1505,Z5707,Z1505,Z1505⟩,⟨(R u112 Z2280 112),Z6849,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3252⟩,⟨⟨Z936,Z4478,Z936,Z936⟩,⟨(R u96 Z1650 96),(R Z6090 u58 58),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z7157,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3463⟩⟩,⟨⟨⟨Z179,Z3820,Z179,Z179⟩,⟨Z1198,Z4776,Z1198,Z1198⟩,⟨Z1990,Z6408,Z1990,Z1990⟩,⟨(R Z2839 u115 115),(R (R Z7542 u18 18) u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,⟨Z1397,Z5357,Z1397,Z1397⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z6708 u58 58),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u116 Z3093 116),Z7813,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u74 Z606 74),Z4262,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1532 32),Z5823,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,(R (R Z6957 u18 18) u82 82),Z2326,Z2326⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4530,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u34 Z1727 34),Z6140,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2476 112),(R Z7323 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1091 u69 69),Z4626,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R Z1817 u115 115),(R Z6259 u75 75),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u116 Z2674 116),(R Z7362 u75 75),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z256,Z3859,Z256,Z256⟩,⟨(R u96 Z1242 96),Z4923,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,Z6468,Z2022,Z2022⟩,⟨(R u113 Z2936 113),Z7579,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z392,Z4098,Z392,Z392⟩,⟨(R u32 Z1432 32),Z5563,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2218,(R (R Z6776 u58 58) u75 75),Z2218,Z2218⟩,Z3152⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4354,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u32 Z1578 32),Z5958,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z7084 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1151,Z4682,Z1151,Z1151⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6356 u18 18) u82 82),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 Z2770 118),(R (R Z7493 u18 18) u82 82),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z292,Z3876,Z292,Z292⟩,⟨(R Z1301 u73 73),Z5065,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2047 48),Z6528,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,Z7635,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z505 74),Z4166,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1484,Z5683,Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z6810,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3211⟩,⟨⟨(R Z775 u75 75),Z4418,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1629 32),(R (R Z6046 u18 18) u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2399,Z7111,Z2399,Z2399⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3721,Z160,Z160⟩,⟨Z1186,Z4732,Z1186,Z1186⟩,⟨(R u118 Z1958 118),(R (R Z6388 u18 18) u82 82),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7515 u18 18) u82 82),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z321,Z3994,Z321,Z321⟩,⟨Z1362,Z5213,Z1362,Z1362⟩,⟨(R (R Z2104 u33 33) u57 57),Z6624,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3049 u115 115),Z7708,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z528,Z4222,Z528,Z528⟩,⟨(R u77 Z1509 77),Z5730,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2287 112),(R (R Z6887 u18 18) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3258⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4490,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),(R Z6108 u75 75),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7307 u18 18) u75 75) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3500⟩⟩,⟨⟨⟨Z185,Z3824,Z185,Z185⟩,⟨(R u32 Z1203 32),Z4805,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,Z6420,Z2001,Z2001⟩,⟨(R Z2865 u52 52),(R (R Z7548 u18 18) u82 82),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z350 u69 69),Z4046,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1407 u75 75),Z5422,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u74 Z2169 74),Z6720,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3108,Z7828,Z3108,Z3108⟩⟩,⟨⟨(R u77 Z648 77),Z4278,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1546 96),Z5827,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2331 77),Z6990,(R u77 Z2331 77),(R u77 Z2331 77)⟩,Z3320⟩,⟨⟨(R u116 Z1024 116),Z4554,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6154,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2480 112),(R (R Z7329 u58 58) u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨Z1098,Z4638,Z1098,Z1098⟩,⟨(R u116 Z1850 116),(R Z6266 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7374 u58 58) u75 75),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z263,Z3863,Z263,Z263⟩,⟨Z1250,Z4970,Z1250,Z1250⟩,⟨Z2026,Z6486,Z2026,Z2026⟩,⟨Z2973,Z7597,Z2973,Z2973⟩⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,(R (R Z6794 u18 18) u82 82),Z2229,Z2229⟩,Z3157⟩,⟨⟨(R u74 Z714 74),Z4374,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1599 96),(R (R Z5974 u18 18) u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R (R Z7091 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z1900,(R (R Z6365 u18 18) u82 82),Z1900,Z1900⟩,⟨(R u118 Z2780 118),(R (R Z7499 u18 18) u82 82),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1307,Z5107,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z6574,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7641,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4178,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1497,Z5692,Z1497,Z1497⟩,⟨(R u48 Z2259 48),Z6816,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3233⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4438,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z6054,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z7124,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3439⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z1190,Z4743,Z1190,Z1190⟩,⟨(R u118 Z1970 118),(R (R (R Z6392 u18 18) u58 58) u82 82),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2821,(R (R Z7521 u18 18) u82 82),Z2821,Z2821⟩⟩,⟨⟨Z331,Z4010,Z331,Z331⟩,⟨Z1374,Z5249,Z1374,Z1374⟩,⟨Z2110,(R Z6642 u58 58),Z2110,Z2110⟩,⟨(R Z3075 u58 58),(R Z7730 u58 58),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z534,Z4232,Z534,Z534⟩,⟨Z1514,Z5742,Z1514,Z1514⟩,⟨Z2301,(R (R Z6946 u18 18) u82 82),Z2301,Z2301⟩,Z3262⟩,⟨⟨(R Z984 u115 115),Z4502,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u96 Z1658 96),Z6118,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7312 u18 18) u75 75) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3506⟩⟩,⟨⟨⟨Z189,Z3828,Z189,Z189⟩,⟨(R u32 Z1212 32),Z4840,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z6436,Z2007,Z2007⟩,⟨(R u118 Z2870 118),(R (R (R Z7561 u18 18) u58 58) u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z374,Z4062,Z374,Z374⟩,⟨(R Z1411 u75 75),Z5524,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2183 u98 98),Z6735,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7852 u58 58),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4290,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1556 96),Z5833,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2336 77),(R (R (R Z7054 u18 18) u75 75) u82 82),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3325⟩,⟨⟨(R Z1036 u82 82),Z4566,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1770,Z6162,Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R Z7334 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4594,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1796,(R (R (R Z6238 u18 18) u75 75) u82 82),Z1796,Z1796⟩,⟨(R u113 Z2517 113),(R Z7341 u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3852,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1221 32),Z4882,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2015,Z6450,Z2015,Z2015⟩,⟨(R u113 Z2921 113),(R (R Z7566 u18 18) u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4074,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5541,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2204,(R (R (R Z6765 u18 18) u75 75) u82 82),Z2204,Z2204⟩,Z3135⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4310,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1561 96),Z5856,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2341 77),(R Z7060 u75 75),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3333⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3651,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u118 Z1130 118),Z4658,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u116 Z1864 116),(R Z6288 u75 75),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7394 u75 75),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z272,Z3869,Z272,Z272⟩,⟨(R (R Z1278 u17 17) u57 57),Z5001,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z6502,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2993 u114 114),Z7614,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u1 Z426 1),Z4138,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1457 96),Z5585,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u75 75),(R (R Z6802 u18 18) u82 82),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨(R Z746 u13 13),Z4394,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u96 Z1604 96),Z5998,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z7098,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,Z4714,Z1175,Z1175⟩,⟨(R Z1923 u69 69),(R (R Z6370 u18 18) u82 82),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7505 u18 18) u82 82),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨(R u74 Z1339 74),Z5157,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2071 112),Z6594,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3031,Z7665,Z3031,Z3031⟩⟩,⟨⟨Z517,Z4198,Z517,Z517⟩,⟨(R u77 Z1502 77),Z5704,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2274 112),Z6830,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3249⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1647 96),Z6074,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z7150,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3456⟩⟩,⟨⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1195,Z4760,Z1195,Z1195⟩,⟨Z1984,Z6402,Z1984,Z1984⟩,⟨(R Z2835 u115 115),(R (R Z7537 u18 18) u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,⟨Z1388,Z5291,Z1388,Z1388⟩,⟨(R Z2135 u73 73),(R Z6692 u58 58),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u116 Z3086 116),Z7792,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z590,Z4250,Z590,Z590⟩,⟨(R u32 Z1523 32),Z5785,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2317 u13 13),(R (R Z6952 u18 18) u82 82),(R Z2317 u13 13),(R Z2317 u13 13)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z995,Z4518,Z995,Z995⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6128,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2473 112),(R (R (R Z7319 u18 18) u75 75) u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3617,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1077,Z4610,Z1077,Z1077⟩,⟨(R Z1812 u115 115),(R Z6246 u75 75),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 Z2671 116),(R Z7349 u75 75),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z247,Z3856,Z247,Z247⟩,⟨(R u96 Z1236 96),Z4909,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2019,Z6462,Z2019,Z2019⟩,⟨(R u113 Z2930 113),Z7571,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5552,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2209,(R Z6770 u75 75),Z2209,Z2209⟩,Z3145⟩,⟨⟨(R Z697 u10 10),Z4334,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1575 32),Z5870,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z7067 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u82 82),Z4674,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1880,(R (R Z6353 u18 18) u82 82),Z1880,Z1880⟩,⟨(R u113 Z2724 113),(R (R Z7489 u18 18) u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,⟨Z1284,Z5058,Z1284,Z1284⟩,⟨(R u48 Z2041 48),Z6520,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2998 u114 114),(R Z7630 u58 58),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z502 74),Z4154,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1475,Z5679,Z1475,Z1475⟩,⟨(R u48 Z2243 48),Z6806,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u77 Z764 77),Z4406,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1608 96),Z6030,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),Z7105,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3428⟩⟩,⟨⟨⟨Z141,Z3706,Z141,Z141⟩,⟨Z1181,Z4722,Z1181,Z1181⟩,⟨(R Z1948 u54 54),(R (R Z6385 u18 18) u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2797,(R (R Z7511 u18 18) u82 82),Z2797,Z2797⟩⟩,⟨⟨Z315,Z3982,Z315,Z315⟩,⟨(R u74 Z1352 74),Z5189,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2079,Z6604,Z2079,Z2079⟩,⟨Z3044,Z7698,Z3044,Z3044⟩⟩,⟨⟨Z522,Z4212,Z522,Z522⟩,⟨(R u77 Z1506 77),Z5726,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2281 112),Z6855,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3253⟩,⟨⟨Z941,Z4482,Z941,Z941⟩,⟨(R u96 Z1651 96),(R Z6092 u58 58),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z7168,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3464⟩⟩,⟨⟨⟨Z180,Z3821,Z180,Z180⟩,⟨Z1199,Z4778,Z1199,Z1199⟩,⟨Z1993,Z6414,Z1993,Z1993⟩,⟨Z2840,(R (R (R Z7543 u18 18) u58 58) u82 82),Z2840,Z2840⟩⟩,⟨⟨(R Z347 u69 69),Z4038,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1399,Z5362,Z1399,Z1399⟩,⟨Z2165,Z6712,Z2165,Z2165⟩,⟨(R u116 Z3098 116),(R Z7815 u58 58),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u74 Z607 74),Z4266,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1533 32),Z5824,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,(R (R Z6958 u18 18) u82 82),Z2327,Z2327⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z1021,Z4538,Z1021,Z1021⟩,⟨(R u50 (R u34 Z1728 34) 50),Z6142,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2477 112),(R Z7324 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1093 u69 69),Z4628,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨Z1818,(R Z6260 u75 75),Z1818,Z1818⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7363 u75 75),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z259,Z3860,Z259,Z259⟩,⟨(R u96 Z1244 96),Z4928,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2023,Z6480,Z2023,Z2023⟩,⟨(R u113 Z2937 113),Z7584,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z398,Z4102,Z398,Z398⟩,⟨(R u96 Z1440 96),Z5564,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R Z6777 u75 75),Z2223,Z2223⟩,Z3153⟩,⟨⟨(R u77 Z705 77),Z4358,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1579 32),Z5960,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R (R Z7086 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,Z4686,Z1155,Z1155⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6357 u18 18) u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 Z2774 118),(R (R Z7494 u18 18) u82 82),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,⟨(R Z1304 u73 73),Z5067,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2048 48),Z6532,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,Z7636,Z3009,Z3009⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4170,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1488,Z5684,Z1488,Z1488⟩,⟨(R u48 Z2253 48),Z6811,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3222⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),(R (R Z6048 u18 18) u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2401,Z7114,Z2401,Z2401⟩,Z3434⟩⟩,⟨⟨⟨Z161,Z3733,Z161,Z161⟩,⟨Z1187,Z4734,Z1187,Z1187⟩,⟨Z1959,(R (R (R Z6389 u18 18) u58 58) u82 82),Z1959,Z1959⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7518 u18 18) u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z322,Z3998,Z322,Z322⟩,⟨Z1363,Z5226,Z1363,Z1363⟩,⟨(R (R Z2107 u33 33) u57 57),Z6626,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z3050 u115 115),Z7710,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z529,Z4226,Z529,Z529⟩,⟨Z1510,Z5731,Z1510,Z1510⟩,⟨Z2292,Z6899,Z2292,Z2292⟩,Z3259⟩,⟨⟨Z967,Z4492,Z967,Z967⟩,⟨(R u96 Z1655 96),(R (R Z6114 u18 18) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7308 u18 18) u75 75) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3501⟩⟩,⟨⟨⟨Z186,Z3825,Z186,Z186⟩,⟨(R u32 Z1206 32),Z4817,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,Z6422,Z2002,Z2002⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z7549 u18 18) u58 58) u82 82),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R Z352 u69 69),Z4050,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1408,Z5453,Z1408,Z1408⟩,⟨(R u74 Z2172 74),(R Z6728 u58 58),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3109,Z7832,Z3109,Z3109⟩⟩,⟨⟨(R u77 Z654 77),Z4282,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1547 96),Z5828,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z7007,Z2332,Z2332⟩,Z3321⟩,⟨⟨(R u116 Z1025 116),Z4556,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z6156,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2481 112),(R Z7330 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4642,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1851,(R Z6268 u75 75),Z1851,Z1851⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7375 u75 75),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨Z1254,Z4971,Z1254,Z1254⟩,⟨Z2027,Z6488,Z2027,Z2027⟩,⟨Z2984,Z7598,Z2984,Z2984⟩⟩,⟨⟨Z404,Z4122,Z404,Z404⟩,⟨(R u96 Z1450 96),Z5577,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R (R Z6795 u18 18) u82 82),Z2232,Z2232⟩,Z3158⟩,⟨⟨(R u74 Z715 74),Z4378,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1600 96),(R (R Z5976 u18 18) u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7092 u18 18) u58 58) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1162,Z4698,Z1162,Z1162⟩,⟨Z1911,(R (R Z6366 u18 18) u82 82),Z1911,Z1911⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7500 u18 18) u82 82),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1330 u10 10) u58 58),Z5114,(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨(R u112 Z2064 112),Z6576,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7652,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4182,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u77 Z1498 77),Z5694,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2260 48),Z6817,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3234⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4442,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6058,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z7126,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3451⟩⟩,⟨⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z1191,Z4745,Z1191,Z1191⟩,⟨(R Z1972 u98 98),(R (R Z6394 u18 18) u82 82),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2822,(R (R Z7531 u18 18) u82 82),Z2822,Z2822⟩⟩,⟨⟨Z332,Z4014,Z332,Z332⟩,⟨Z1375,Z5252,Z1375,Z1375⟩,⟨Z2121,(R Z6644 u58 58),Z2121,Z2121⟩,⟨(R Z3077 u52 52),Z7732,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z536,Z4234,Z536,Z536⟩,⟨Z1519,Z5764,Z1519,Z1519⟩,⟨Z2303,(R (R Z6947 u18 18) u82 82),Z2303,Z2303⟩,Z3264⟩,⟨⟨(R Z985 u115 115),Z4506,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2437 112),(R (R (R Z7313 u18 18) u75 75) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3510⟩⟩,⟨⟨⟨Z190,Z3829,Z190,Z190⟩,⟨(R u32 Z1215 32),Z4843,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,(R Z6440 u58 58),Z2009,Z2009⟩,⟨(R u116 Z2872 116),(R (R Z7562 u18 18) u82 82),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z375,Z4064,Z375,Z375⟩,⟨(R Z1412 u75 75),Z5526,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,(R (R Z3127 u53 53) u57 57)⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4294,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1557 96),Z5834,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2337 77),(R Z7055 u75 75),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3326⟩,⟨⟨Z1042,Z4574,Z1042,Z1042⟩,⟨(R Z1787 u33 33),Z6164,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2485 112),(R Z7335 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4598,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1798,(R (R (R Z6239 u18 18) u75 75) u82 82),Z1798,Z1798⟩,⟨(R u113 Z2518 113),(R Z7344 u75 75),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3853,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1229 96),Z4893,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z6451,Z2016,Z2016⟩,⟨(R u113 Z2924 113),Z7567,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z382,Z4078,Z382,Z382⟩,⟨(R u32 Z1420 32),Z5543,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2205,(R Z6766 u75 75),Z2205,Z2205⟩,Z3138⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4314,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨Z1572,Z5857,Z1572,Z1572⟩,⟨Z2342,(R Z7061 u75 75),Z2342,Z2342⟩,Z3335⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3654,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u118 Z1131 118),Z4662,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1866 u98 98),(R (R Z6349 u18 18) u82 82),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2718 113),(R (R Z7395 u58 58) u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z284,Z3870,Z284,Z284⟩,⟨(R (R Z1279 u17 17) u57 57),Z5012,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z6504,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2994 u114 114),Z7616,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u74 Z497 74),Z4142,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1458 96),Z5586,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u75 75),(R (R (R Z6803 u18 18) u58 58) u82 82),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z747 u13 13),Z4398,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1605 96),Z6002,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z7099,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3701,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1177,Z4716,Z1177,Z1177⟩,⟨Z1924,(R (R Z6371 u18 18) u82 82),Z1924,Z1924⟩,⟨Z2787,(R (R Z7508 u18 18) u82 82),Z2787,Z2787⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨Z1340,Z5158,Z1340,Z1340⟩,⟨(R u112 Z2073 112),Z6596,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,Z7671,Z3032,Z3032⟩⟩,⟨⟨Z518,Z4202,Z518,Z518⟩,⟨Z1503,Z5705,Z1503,Z1503⟩,⟨(R u112 Z2275 112),Z6837,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3250⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4470,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1648 96),Z6076,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z7154,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3460⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z1196,Z4769,Z1196,Z1196⟩,⟨Z1988,Z6404,Z1988,Z1988⟩,⟨(R Z2836 u115 115),(R (R Z7538 u18 18) u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z343,Z4028,Z343,Z343⟩,⟨Z1390,Z5309,Z1390,Z1390⟩,⟨Z2136,Z6696,Z2136,Z2136⟩,⟨(R u116 Z3087 116),Z7801,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z591 u10 10),Z4254,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1530 32),Z5788,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2318 u13 13),(R (R Z6955 u18 18) u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z997,Z4522,Z997,Z997⟩,⟨(R u34 Z1725 34),Z6134,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2474 112),(R Z7320 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1089 u69 69),Z4614,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R Z1814 u115 115),(R Z6252 u75 75),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u116 Z2672 116),(R (R Z7350 u58 58) u75 75),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z249,Z3857,Z249,Z249⟩,⟨(R u96 Z1238 96),Z4912,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z6464,Z2020,Z2020⟩,⟨(R u113 Z2933 113),(R Z7575 u58 58),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z389,Z4090,Z389,Z389⟩,⟨(R u32 Z1430 32),Z5560,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2214,(R Z6771 u75 75),Z2214,Z2214⟩,Z3147⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4342,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u32 Z1576 32),Z5871,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R (R Z7082 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z4678,Z1148,Z1148⟩,⟨Z1886,(R (R Z6354 u18 18) u82 82),Z1886,Z1886⟩,⟨(R u113 Z2725 113),(R (R Z7490 u18 18) u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z288,Z3874,Z288,Z288⟩,⟨Z1287,Z5061,Z1287,Z1287⟩,⟨(R u48 Z2044 48),(R Z6522 u58 58),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R Z7631 u58 58),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z503 74),Z4158,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1477,Z5681,Z1477,Z1477⟩,⟨(R u48 Z2247 48),Z6807,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u77 Z765 77),Z4410,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1624,(R Z6038 u75 75),Z1624,Z1624⟩,⟨(R u112 Z2389 112),Z7107,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3430⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨Z1184,Z4726,Z1184,Z1184⟩,⟨(R u118 Z1953 118),(R (R Z6386 u18 18) u82 82),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2807,(R (R Z7513 u18 18) u82 82),Z2807,Z2807⟩⟩,⟨⟨Z316,Z3986,Z316,Z316⟩,⟨(R Z1355 u82 82),Z5192,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,⟨(R Z3046 u115 115),Z7701,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z524,Z4214,Z524,Z524⟩,⟨Z1507,Z5727,Z1507,Z1507⟩,⟨(R u112 Z2285 112),Z6880,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3254⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4484,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z6094,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z7169,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3465⟩⟩,⟨⟨⟨Z183,Z3822,Z183,Z183⟩,⟨Z1200,Z4799,Z1200,Z1200⟩,⟨Z1995,Z6416,Z1995,Z1995⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R Z7544 u18 18) u82 82),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R Z348 u69 69),Z4042,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1401,Z5416,Z1401,Z1401⟩,⟨(R u74 Z2166 74),(R (R Z6717 u18 18) u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3101,(R Z7816 u58 58),Z3101,Z3101⟩⟩,⟨⟨(R Z616 u75 75),Z4270,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1534 32),Z5825,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2328 77),Z6969,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3317⟩,⟨⟨(R u116 Z1022 116),Z4542,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z6144,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2478 112),(R Z7325 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1094 u69 69),Z4632,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u34 Z1822 34),(R Z6262 u75 75),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7368 u75 75),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨(R u96 Z1245 96),Z4929,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2024,(R Z6482 u58 58),Z2024,Z2024⟩,⟨(R u113 Z2939 113),(R Z7585 u58 58),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z400,Z4106,Z400,Z400⟩,⟨(R u96 Z1444 96),Z5565,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R Z6778 u75 75),Z2226,Z2226⟩,Z3155⟩,⟨⟨(R u77 Z706 77),Z4366,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1580 32),(R Z5966 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z7087 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1159,Z4690,Z1159,Z1159⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6358 u18 18) u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 Z2775 118),(R (R Z7497 u18 18) u82 82),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z294 u69 69),Z3878,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1305 u73 73),Z5092,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2050 48),Z6570,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,Z7639,Z3018,Z3018⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4174,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R Z1489 u13 13),Z5685,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2254 48),Z6814,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3224⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4430,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1636 32),Z6050,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z7119,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3436⟩⟩,⟨⟨⟨Z162,Z3735,Z162,Z162⟩,⟨Z1188,Z4737,Z1188,Z1188⟩,⟨(R u118 Z1960 118),(R (R (R Z6390 u18 18) u58 58) u82 82),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7519 u18 18) u58 58) u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z323,Z4002,Z323,Z323⟩,⟨Z1368,Z5231,Z1368,Z1368⟩,⟨(R (R Z2108 u33 33) u57 57),Z6628,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z3051 u115 115),Z7716,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z531,Z4228,Z531,Z531⟩,⟨(R u77 Z1511 77),Z5738,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2295,(R (R (R Z6918 u18 18) u75 75) u82 82),Z2295,Z2295⟩,Z3260⟩,⟨⟨Z968,Z4494,Z968,Z968⟩,⟨(R u96 Z1656 96),(R (R Z6115 u18 18) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7309 u18 18) u75 75) u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3503⟩⟩,⟨⟨⟨Z187,Z3826,Z187,Z187⟩,⟨(R u32 Z1209 32),Z4822,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z6424,Z2004,Z2004⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7550 u18 18) u82 82),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z353,Z4054,Z353,Z353⟩,⟨(R Z1409 u75 75),Z5464,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u74 Z2178 74),(R Z6732 u75 75),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3115,(R Z7849 u58 58),Z3115,Z3115⟩⟩,⟨⟨(R u77 Z660 77),Z4284,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1548 96),Z5830,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z7014,Z2333,Z2333⟩,Z3322⟩,⟨⟨(R u116 Z1034 116),Z4558,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6158 u58 58),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2482 112),(R Z7331 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3645,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1124,Z4646,Z1124,Z1124⟩,⟨(R u116 Z1852 116),(R Z6280 u75 75),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7381 u75 75),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨Z1255,Z4978,Z1255,Z1255⟩,⟨Z2028,Z6492,Z2028,Z2028⟩,⟨Z2985,Z7603,Z2985,Z2985⟩⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,⟨(R u96 Z1451 96),Z5580,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,(R (R Z6797 u18 18) u82 82),Z2236,Z2236⟩,(R (R Z3179 u54 54) u58 58)⟩,⟨⟨(R u74 Z716 74),Z4382,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1601 96),Z5978,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R (R Z7093 u18 18) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,Z4702,Z1164,Z1164⟩,⟨(R Z1919 u69 69),(R (R Z6367 u18 18) u82 82),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7501 u18 18) u82 82),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z5132,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨(R u112 Z2065 112),Z6586,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7653,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z513,Z4186,Z513,Z513⟩,⟨Z1499,Z5696,Z1499,Z1499⟩,⟨(R u48 Z2261 48),Z6818,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3235⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4446,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z6059,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z7138,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3452⟩⟩,⟨⟨⟨Z172,Z3759,Z172,Z172⟩,⟨Z1192,Z4751,Z1192,Z1192⟩,⟨Z1977,(R (R Z6396 u18 18) u82 82),Z1977,Z1977⟩,⟨Z2823,(R (R Z7532 u18 18) u82 82),Z2823,Z2823⟩⟩,⟨⟨Z333,Z4018,Z333,Z333⟩,⟨Z1376,Z5257,Z1376,Z1376⟩,⟨(R Z2131 u73 73),Z6646,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3078 u52 52) u58 58),Z7774,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z538,Z4238,Z538,Z538⟩,⟨(R u32 Z1520 32),Z5767,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2306,(R (R Z6948 u18 18) u82 82),Z2306,Z2306⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z986 u115 115),Z4510,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2453,(R (R (R Z7316 u18 18) u75 75) u82 82),Z2453,Z2453⟩,Z3512⟩⟩,⟨⟨⟨Z191,Z3830,Z191,Z191⟩,⟨(R u32 Z1216 32),Z4848,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6442,Z2010,Z2010⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7563 u18 18) u82 82),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z377,Z4066,Z377,Z377⟩,⟨Z1413,Z5529,Z1413,Z1413⟩,⟨Z2197,Z6739,Z2197,Z2197⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4298,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1558 96),Z5836,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R Z7056 u75 75),Z2338,Z2338⟩,Z3327⟩,⟨⟨Z1044,Z4578,Z1044,Z1044⟩,⟨(R (R Z1788 u33 33) u51 51),Z6166,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2487 112),(R Z7336 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43341 ok43341)
