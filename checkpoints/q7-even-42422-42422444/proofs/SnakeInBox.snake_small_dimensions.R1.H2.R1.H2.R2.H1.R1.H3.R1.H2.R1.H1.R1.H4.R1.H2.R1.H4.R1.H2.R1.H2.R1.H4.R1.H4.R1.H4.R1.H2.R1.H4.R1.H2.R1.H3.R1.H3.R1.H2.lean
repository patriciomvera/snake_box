import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s34822 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 5829855753602429288464) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145800) (lf 9372026965513663807564) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270277) (lf 74774172827656) (lf 14564270277) (lf 14564270277)) (node (lf 15772246187) (lf 7453223278585886048278) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 7896134284241535614992) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015105872015) (lf 765700456734605324) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 747674506507747340) (lf 7583965263) (lf 7583965263)) (node (lf 16712130745) (lf 9076563786369625047076) (lf 16712130745) (lf 16712130745))) (node (node (lf 79724190736521) (lf 9372062967922403770396) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 738678859641421846) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 1125977980355641358) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 882798992835510314) (lf 3211535) (lf 3211535))) (node (node (lf 119859250954378) (lf 8855274920576303972398) (lf 119859250954378) (lf 119859250954378)) (node (lf 499761) (lf 141298653577258) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 891795194289242132) (lf 6376087583) (lf 6376087583)) (node (lf 3162443) (lf 9224471030620763357266) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 7600761199080276983824) (lf 11208302727) (lf 11208302727)) (node (lf 11879653513) (lf 9372026969911710318676) (lf 11879653513) (lf 11879653513)) (node (lf 8634058124478226456770) (lf 738665113061720072) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 69826572574767) (lf 7305676347593705472022) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 7600770210677578252312) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 88520215658510) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 7231862344203410636812) (lf 16174948497) (lf 16174948497)) (node (lf 1144052860663447770) (lf 9076707901557701165092) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 29139004497941) (lf 9371756724247253647390) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107371) (lf 1098966829831716886) (lf 12685107371) (lf 12685107371)) (node (lf 16711885015) (lf 7453223274187839537166) (lf 16711885015) (lf 16711885015)) (node (lf 3490077) (lf 9076743933653255077930) (lf 3490077) (lf 3490077))) (node (node (lf 86441664369572614550765582) (lf 9150548926545760272430) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 1157560357318737988) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 1125990074983677972) (lf 761937) (lf 761937)) (lf 3473761))) (node (node (node (lf 1188989886728896521) (lf 9371702673355143708688) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 33538124898341) (lf 725157614459142152) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832738507) (lf 7305793433487435923464) (lf 14832738507) (lf 14832738507)) (node (lf 68727597867061) (lf 891795196973989910) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1216014783430656015) (lf 7896107267041817853976) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 64324987297813) (lf 945844441963970574) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 7453367388276404027404) (lf 134704738771155) (lf 134704738771155)) (node (lf 2089087) (lf 765703203500408870) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879239) (lf 7600842277067709333544) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107757) (lf 90170758905892) (lf 8389107757) (lf 8389107757)) (node (lf 14832853203) (lf 7453250295785603809294) (lf 14832853203) (lf 14832853203)) (node (lf 3506473) (lf 9224281871739832057924) (lf 3506473) (lf 3506473))) (node (node (lf 1319065) (lf 9372080995515052818484) (lf 1319065) (lf 1319065)) (node (lf 954873085387358340) (lf 1107996569813041226) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1712289) (lf 1107978974740693012) (lf 1712289) (lf 1712289)) (lf 3539313))) (node (node (node (lf 7379382255801213173892) (lf 9371729694952907980816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185293) (lf 1157536164036034568) (lf 11611185293) (lf 11611185293)) (node (lf 61028197523471) (lf 9002956938666584981512) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684415537923154006) (lf 9224470997635414523926) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 113811198828687) (lf 7379472334386467536924) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577405111) (lf 93469293232148) (lf 16577405111) (lf 16577405111)) (node (lf 65426781003799) (lf 9076743917160580661260) (lf 65426781003799) (lf 65426781003799)) (node (lf 3187075) (lf 7748542329347709157414) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507017) (lf 9371765739143089799212) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 91270270533670) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 909805197436993550) (lf 8389369941) (lf 8389369941)) (node (lf 3440961) (lf 9224317901636362715206) (lf 3440961) (lf 3440961))) (node (node (lf 161631833489447) (lf 8855364999165921312826) (lf 161631833489447) (lf 161631833489447)) (node (lf 7896134315035445444742) (lf 7748263089678137262088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175128777) (lf 111058056986644) (lf 16175128777) (lf 16175128777)) (lf 3277179)))) (node (node (node (node (lf 1597575) (lf 6862873421732043227152) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 8855401038958056620110) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 6051207670890045292552) (lf 1663051) (lf 1663051)) (node (lf 16980467885) (lf 9076536757075279380502) (lf 16980467885) (lf 16980467885))) (node (node (lf 1207006484530069517) (lf 9371900831738748370960) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 855780697969082510) (lf 891801246301208588) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7583965257) (lf 945832893064839180) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302812229816) (lf 7748515306650433257508) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 114910844559503) (lf 9371702681051725103134) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639129) (lf 765700457405693974) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 7231799294908138962958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440913) (lf 7453376411968333201450) (lf 3440913) (lf 3440913))) (node (node (lf 10478164998020239958036) (lf 9298059828740921819182) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564857) (lf 1157560355573907498) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 1098960780235292692) (lf 14967070935) (lf 14967070935)) (lf 3293515))) (node (node (node (lf 13355835527) (lf 6198817656675055681552) (lf 13355835527) (lf 13355835527)) (node (lf 1342104577880981547) (lf 9372026971011221946454) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8634058124478159274122) (lf 7231871349203642138632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1648386740367253550) (lf 9002776802378071228438) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6346382602072256233604) (lf 7379454317788934766616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686313) (lf 738678859104550926) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 9224110704167666089996) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144052309766652090) (lf 9076743930354720194596) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1237015) (lf 7600959365160463040542) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1125988427595989014) (lf 1564859) (lf 1564859)) (node (lf 14564368537) (lf 9076536752677232869390) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 9076897056040585953322) (lf 3490079) (lf 3490079))) (node (node (lf 12819095695) (lf 9298140893534214635566) (lf 12819095695) (lf 12819095695)) (node (lf 1663171) (lf 1157540566243360838) (lf 1663171) (lf 1663171)) (node (lf 1827033) (lf 909818389160312852) (lf 1827033) (lf 1827033)) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 7822194185559232315408) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318390292645) (lf 725162012505718792) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 9002893888271801679880) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905641074869) (lf 7748542320551616135190) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113809185431691) (lf 9372026936926361485336) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443187381) (lf 1098966829294845966) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771141) (lf 9076680866765797359628) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118619838) (lf 7453367402570055188518) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118209782145159) (lf 7379517376979811090472) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107357) (lf 1125990077601628196) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 7305793436785970806798) (lf 138003676356819) (lf 138003676356819)) (node (lf 3244331) (lf 9224317900536851087428) (lf 3244331) (lf 3244331))) (node (node (lf 1315079681447624741) (lf 9150512902146787754038) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757857351) (lf 115459526344786) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925315) (lf 945863679390810132) (lf 1925315) (lf 1925315)) (lf 3277175))) (node (node (node (lf 7379454317793767399556) (lf 8043600150440423374864) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189349415) (lf 141296371875848) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 1125974681821495304) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204310192311) (lf 7453232293481722200100) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7600842271574581174410) (lf 7527055294175667142684) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292311) (lf 108862456250388) (lf 12819292311) (lf 12819292311)) (node (lf 119311441748167) (lf 9224470992137856385036) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 9224281855247157641254) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 9371873825534146887724) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 1157560355305472038) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 945833994456023054) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 9224471024023693590598) (lf 3178821) (lf 3178821))) (node (node (lf 100616656707719) (lf 9298122885732774887482) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 7305550239107557474312) (lf 1646665) (lf 1646665)) (node (lf 16174882985) (lf 115456103563284) (lf 16174882985) (lf 16174882985)) (lf 3416479)))) (node (node (node (node (lf 11074084997) (lf 7822104113566684741648) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335497) (lf 8855419053356566134862) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459003467) (lf 9002686722688942260232) (lf 181425459003467) (lf 181425459003467)) (node (lf 16174915757) (lf 7305658333195195957270) (lf 16174915757) (lf 16174915757))) (node (node (lf 112710479093899) (lf 9372080975723843518480) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719377) (lf 945844441829752844) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 1125976880844013580) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 7453376408669798318116) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850316) (lf 9371720695450234617886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 891801246972297238) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 675618016813301774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391763) (lf 9224263843047671382058) (lf 3391763) (lf 3391763))) (node (node (lf 14832345229) (lf 7822347324439237607470) (lf 14832345229) (lf 14832345229)) (node (lf 1548465) (lf 1157533969039278148) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 765702099425329172) (lf 14967038159) (lf 14967038159)) (lf 3490125))) (node (node (node (lf 7305658333200028598407) (lf 7379409277394614468624) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 9372081016405773746266) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132458688525) (lf 9002758780282980319240) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323012656) (lf 7453367393773962166294) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7527046286980775231620) (lf 7379481339386699038744) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686377) (lf 765700456868823054) (lf 16174686377) (lf 16174686377)) (node (lf 119861130453186) (lf 747674511339733004) (lf 119861130453186) (lf 119861130453186)) (node (lf 14020102025499227422780) (lf 1125990074984284196) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 47830836387863) (lf 9150512888952648220702) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056379) (lf 1157518573728776228) (lf 2056379) (lf 2056379)) (node (lf 9150562459341049888920) (lf 7453232281387094294542) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3162407) (lf 891820485741428804) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843072142) (lf 9372026949020989390894) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5704851525) (lf 1157560357452955718) (lf 5704851525) (lf 5704851525)) (node (lf 1810649) (lf 1107976775717404692) (lf 1810649) (lf 1810649)) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 6862972500923845558288) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119232770189) (lf 747686057956655112) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 7748524298456525225992) (lf 13758931085) (lf 13758931085)) (node (lf 136355885252788) (lf 9224281846451064619030) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 96217938927759) (lf 7379409283991684235292) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 1157560353694859278) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070630109380) (lf 9224263826554996965388) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105473) (lf 9076680881059448520742) (lf 2105473) (lf 2105473))) (node (node (lf 963870386017198214) (lf 9372026945722454507560) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091061) (lf 882796797234806822) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 9002893891570336563214) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457325) (lf 9076897070334237114436) (lf 3457325) (lf 3457325))) (node (node (lf 99517413499013) (lf 8855401025763917086774) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393167559) (lf 1157562557281550418) (lf 118211393167559) (lf 118211393167559)) (node (lf 565285) (lf 1126007667169984532) (lf 565285) (lf 565285)) (lf 3408249))) (node (node (node (lf 13624254603) (lf 7600959357463881646096) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 88520081440780) (lf 61026049810447) (lf 61026049810447)) (node (lf 999913480378728646) (lf 6272532573176966791180) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1117028512710705334) (lf 9076545771971115532324) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 9346855575561) (lf 7379517370382741323804) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388695) (lf 141301337702420) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415255) (lf 765690004797292558) (lf 135804250415255) (lf 135804250415255)) (node (lf 3482023) (lf 9224317884044176670758) (lf 3482023) (lf 3482023))) (node (node (lf 14698373277) (lf 7600869301964008489006) (lf 14698373277) (lf 14698373277)) (node (lf 12819292319) (lf 1157532867782803498) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1098956382189502478) (lf 14832804045) (lf 14832804045)) (node (lf 3260743) (lf 9224317903835385970762) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981531660455) (lf 9372080998813587701818) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 675614712372822024) (lf 119310502125765) (lf 119310502125765)) (node (lf 131956832010408) (lf 134148204118036) (lf 131956832010408) (lf 131956832010408)) (lf 927848737299611694)))) (node (node (node (node (lf 13221798021) (lf 5829873768000938803216) (lf 13221798021) (lf 13221798021)) (node (lf 11879653541) (lf 9298239990318203011150) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 6272631650169745866760) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957100478636) (lf 9002758787979561713686) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 112709673787525) (lf 9371648634557661675544) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703085) (lf 1098966829160628236) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 7748308127873434304524) (lf 16174948557) (lf 16174948557)) (node (lf 140204713140459) (lf 9224263839749136498724) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 679957) (lf 8043564129339985739806) (lf 679957) (lf 679957)) (node (lf 1531963) (lf 945844442500841494) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 6125057700878335901710) (lf 8120901705) (lf 8120901705)) (node (lf 3522841) (lf 9076707904856236048426) (lf 3522841) (lf 3522841))) (node (node (lf 34636696838159) (lf 9150512897748741242926) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515681) (lf 141300398407748) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 945846087204503572) (lf 14966972575) (lf 14966972575)) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 9371657637358869921808) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981860438154) (lf 93469293944874) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912724082829) (lf 7453250292487068925960) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974449) (lf 9076680872263355498518) (lf 1974449) (lf 1974449))) (node (node (lf 43432789811215) (lf 7379517368183718068248) (lf 43432789811215) (lf 43432789811215)) (node (lf 1491124) (lf 891801246435426318) (lf 1491124) (lf 1491124)) (node (lf 64327135158293) (lf 7748398199865981878284) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980598973) (lf 7231889380094826070054) (lf 16980598973) (lf 16980598973))) (node (node (lf 47832447049751) (lf 9372062969021915398174) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 1157533966891794468) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 9076545759876487626766) (lf 67626072694859) (lf 67626072694859)) (node (lf 3309863) (lf 7748542345840383574084) (lf 3309863) (lf 3309863))) (node (node (lf 270361) (lf 9371765743541136310324) (lf 270361) (lf 270361)) (node (lf 117111478853765) (lf 111061479833674) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777873) (lf 909820588183601172) (lf 1777873) (lf 1777873)) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 7822203192758487072784) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686309) (lf 1157532865501102088) (lf 11879686309) (lf 11879686309)) (node (lf 61028197556295) (lf 909801898902110216) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511255) (lf 9224317875248083648534) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198697611) (lf 6346436651858344083484) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424633159703) (lf 90170758299668) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 9076707888363561631756) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105599) (lf 891803993067012134) (lf 2105599) (lf 2105599))) (node (node (lf 31337759285257) (lf 7822203208151649861676) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228341815) (lf 909818394999078950) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 7748524301755060109326) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391803) (lf 9002920943954426413126) (lf 3391803) (lf 3391803))) (node (node (lf 98967590576260) (lf 9372062982216054931510) (lf 98967590576260) (lf 98967590576260)) (node (lf 127008023109831) (lf 1157560360539963508) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892519) (lf 1098987168514752532) (lf 1892519) (lf 1892519)) (lf 3506553))) (node (node (node (lf 1400971) (lf 7822338300747308433424) (lf 1400971) (lf 1400971)) (node (lf 97318524510351) (lf 738678858970333196) (lf 97318524510351) (lf 97318524510351)) (node (lf 999913480378695822) (lf 639588120282644492) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13872528070710259286072) (lf 7453250307880231714852) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 82208726765350394861289480) (lf 7822320292945868685340) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653869361651826838) (lf 134149076582420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 945833992576466958) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293449) (lf 9224471006431507546150) (lf 3293449) (lf 3293449))) (node (node (lf 14698373259) (lf 9150404811357684154414) (lf 14698373259) (lf 14698373259)) (node (lf 17114325151) (lf 1157536166317735978) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 738672804676943892) (lf 16980353181) (lf 16980353181)) (node (lf 3408201) (lf 1098993765584846930) (lf 3408201) (lf 3408201))) (node (node (lf 1384489) (lf 9372026963314640552008) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 882780298318872584) (lf 14564270279) (lf 14564270279)) (node (lf 1925323) (lf 6125057705276382412822) (lf 1925323) (lf 1925323)) (lf 1144034165206794330))))) (node (node (node (node (node (lf 1138821) (lf 6198790635077291409424) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218129416) (lf 9372062994310682837068) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119310502109321) (lf 1098953083653881864) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175161549) (lf 7748371183765775745046) (lf 16175161549) (lf 16175161549))) (node (node (lf 42333143965709) (lf 8043708236831480463376) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 1157518572118163468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465169) (lf 882782497342128140) (lf 5436465169) (lf 5436465169)) (node (lf 16712114393) (lf 9224137738959569895460) (lf 16712114393) (lf 16712114393))) (node (node (lf 97316511015053) (lf 9372080982320913285148) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639513) (lf 1157515274254319638) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 6051207674188580175886) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244303) (lf 9002893906963499352106) (lf 3244303) (lf 3244303))) (node (node (lf 119859250970762) (lf 9371783754641110941742) (lf 119859250970762) (lf 119859250970762)) (node (lf 466993) (lf 1098971778372239402) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 909809593067159572) (lf 6376054815) (lf 6376054815)) (node (lf 3195211) (lf 1126034055449444462) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 7822122127965194256400) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 9372081013107238862932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 9076536749378697986056) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856700463) (lf 7453250300183650320406) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112710479093893) (lf 7895918115857467949080) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702697) (lf 141296773791758) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (node (lf 1144052860663447738) (lf 9224281854147646013476) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 46731190542357) (lf 7527091324072197799966) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548475) (lf 1157559254720086038) (lf 1548475) (lf 1548475)) (node (lf 14564384921) (lf 7748371179367729233934) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 9224317886243199926314) (lf 3359007) (lf 3359007))) (node (node (lf 10671546511) (lf 9298122879135705120814) (lf 10671546511) (lf 10671546511)) (node (lf 9445588753034933305504) (lf 1157562556342026308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 729169) (lf 765703198936973332) (lf 729169) (lf 729169)) (lf 3490145))) (node (node (node (lf 1188989886728962057) (lf 6420241635954756255760) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 24741897609229) (lf 1157503178686709768) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 7453367386077380771848) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 9002902903167637831702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1216014783430770703) (lf 9371846792941266337816) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11363716799950966136852) (lf 1157540562485264398) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330785989) (lf 7748515293456293724172) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243729007) (lf 9002776811174164250662) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118209782161559) (lf 7822203205952626606120) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 141298250924068) (lf 8389107741) (lf 8389107741)) (node (lf 14832853195) (lf 7748398200965493506062) (lf 14832853195) (lf 14832853195)) (node (lf 3522857) (lf 945863681269973060) (lf 3522857) (lf 3522857))) (node (node (lf 1319057) (lf 9371846809433940754486) (lf 1319057) (lf 1319057)) (node (lf 954875284410613892) (lf 1157560357721391178) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9445732885817342951584) (lf 1125993373518610452) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211639))) (node (node (node (lf 7379454313395251101828) (lf 7379508356586416799760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992653) (lf 945844441561317384) (lf 12684992653) (lf 12684992653)) (node (lf 114912858300615) (lf 9076743914961557405704) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684412239320891446) (lf 6272640672762163413028) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 6420178585566483398790) (lf 8043555121041219354652) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 141298653020180) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 9224317869750525509644) (lf 65427317907527) (lf 65427317907527)) (node (lf 3219847) (lf 909818391576526886) (lf 3219847) (lf 3219847))) (node (node (lf 828750302635278472) (lf 7527172396562072010796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228243487) (lf 141298385141798) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 9002920913168100835342) (lf 6241820701) (lf 6241820701)) (node (lf 3473729) (lf 1098987168515080262) (lf 3473729) (lf 3473729))) (node (node (lf 161631833538599) (lf 9298086856935755857978) (lf 161631833538599) (lf 161631833538599)) (node (lf 8486430125394151096454) (lf 639585915219591176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128745) (lf 1098989367538040852) (lf 16175128745) (lf 16175128745)) (lf 3309947)))) (node (node (node (node (lf 1597579) (lf 7379382255796850196496) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 9150548944137946316878) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 6124994647185017716744) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772262573) (lf 9224110709665224228886) (lf 15772262573) (lf 15772262573))) (node (node (lf 95117487743115) (lf 9371909838938003128336) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780697969049742) (lf 1157533965281181708) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436416017) (lf 76973196083212) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 882795694300626980) (lf 2056315) (lf 2056315))) (node (node (lf 97316510998665) (lf 6420241643651337650206) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622839) (lf 1157518572789252118) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 7305586271203111387150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457297) (lf 7748524317148222898218) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020239958028) (lf 9371846805035894243374) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 1125993376136511530) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 1107967979624251412) (lf 14967070927) (lf 14967070927)) (lf 3342667))) (node (node (node (lf 11208417415) (lf 6346391609265000529936) (lf 11208417415) (lf 11208417415)) (node (lf 163830319906859) (lf 9372062999808240975958) (lf 163830319906859) (lf 163830319906859)) (node (lf 1679437) (lf 7305658325498614562824) (lf 1679437) (lf 1679437)) (node (lf 1648379043718479918) (lf 9076563778673043652630) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7526974222789667537028) (lf 6420241640352802766872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 1157515273717448718) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 6272640659568023879692) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 9224317882944665042980) (lf 2072701) (lf 2072701))) (node (node (lf 2080579607) (lf 7600977379558972555294) (lf 2080579607) (lf 2080579607)) (node (lf 16845889723) (lf 747687708901818404) (lf 16845889723) (lf 16845889723)) (node (lf 16711885001) (lf 9224110705267177717774) (lf 16711885001) (lf 16711885001)) (node (lf 3178789) (lf 9224471008630530801706) (lf 3178789) (lf 3178789))) (node (node (lf 14966579343) (lf 9371927869829187059758) (lf 14966579343) (lf 14966579343)) (node (lf 1728707) (lf 108862456578118) (lf 1728707) (lf 1728707)) (node (lf 1827025) (lf 945847186716147732) (lf 1827025) (lf 1827025)) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 7895981161854204739600) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292621) (lf 1157507576733286408) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432077) (lf 9076680864566774104072) (lf 14027432077) (lf 14027432077)) (node (lf 139104664330421) (lf 909809595483504662) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87420906365063) (lf 9372080980121890029592) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685058213) (lf 1098956383061966862) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206597) (lf 9224254819355742208012) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445881521099733975230) (lf 7748515307749944885286) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 819742003801809030) (lf 9371765736944066543656) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16980091067) (lf 1157562554194542628) (lf 16980091067) (lf 16980091067)) (node (lf 14967070931) (lf 7453367389375915655182) (lf 14967070931) (lf 14967070931)) (node (lf 3309867) (lf 1098986069003452484) (lf 3309867) (lf 3309867))) (node (node (lf 99517413531813) (lf 9371873831031705026614) (lf 99517413531813) (lf 99517413531813)) (node (lf 179225630408775) (lf 141301337931858) (lf 179225630408775) (lf 179225630408775)) (node (lf 15705358530) (lf 107759522054164) (lf 15705358530) (lf 15705358530)) (lf 3309943))) (node (node (node (lf 9597722763) (lf 9371765723749927010320) (lf 9597722763) (lf 9597722763)) (node (lf 34637770743847) (lf 1157559253780561928) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 9076897037348888281096) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371723990) (lf 7748380198661611896868) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 7600842271574581174406) (lf 7600842270470639566876) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16577454263) (lf 141300532297748) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415315) (lf 675618010907705358) (lf 135804250415315) (lf 135804250415315)) (node (lf 3350935) (lf 945847188595556390) (lf 3350935) (lf 3350935))) (node (node (lf 972878685320454280) (lf 9372026947921477763116) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 1125991177113255974) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 9002956941965119864846) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 945866979804856394) (lf 3162439) (lf 3162439))) (node (node (lf 100617059360903) (lf 9371909862027747311674) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 7453124191697502322696) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711753897) (lf 1098993765584617492) (lf 16711753897) (lf 16711753897)) (lf 3473789)))) (node (node (node (node (lf 13221568645) (lf 7895891089861657165840) (lf 13221568645) (lf 13221568645)) (node (lf 12416524455) (lf 9298140911126400680014) (lf 12416524455) (lf 12416524455)) (node (lf 181425459019851) (lf 9076473698983914684424) (lf 181425459019851) (lf 181425459019851)) (node (lf 16980222125) (lf 7453232285785140805654) (lf 16980222125) (lf 16980222125))) (node (node (lf 112711552835723) (lf 6346382606463792283672) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703087) (lf 1157540562351046668) (lf 7583703087) (lf 7583703087)) (node (lf 16174948559) (lf 6051207673089068548108) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 7748524313849688014884) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252850312) (lf 7379481342685233922078) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 1157533965952270358) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 9002686725987477143566) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 7748542331546732412970) (lf 3408153) (lf 3408153))) (node (node (lf 14832607389) (lf 7896134300734210031662) (lf 14832607389) (lf 14832607389)) (node (lf 1548449) (lf 909834887673495620) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 882795691481792532) (lf 17114587351) (lf 17114587351)) (lf 3277139))) (node (node (node (lf 1122313) (lf 7526983229984559317008) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 9372063014101892137072) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493409292) (lf 9076545756577952743432) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13577380161132323012656) (lf 7748515298953851863062) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7527046286980976582788) (lf 7600842268271616311320) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 1157518572252381198) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 9002758782482003574796) (lf 1744981) (lf 1744981)) (node (lf 14020102025498824769596) (lf 9076897052742051069988) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 47832447000599) (lf 9371873817837565493278) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856939) (lf 882795697723179044) (lf 16845856939) (lf 16845856939)) (node (lf 1794139) (lf 7748380186566983991310) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 9002902928456405270596) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 9298276001523035996206) (lf 1318945) (lf 1318945)) (node (lf 1459212463857270853) (lf 1157562556476244038) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1810641) (lf 1125991174495322132) (lf 1810641) (lf 1810641)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 7379481334988652527632) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234469) (lf 1157516372826439688) (lf 11611234469) (lf 11611234469)) (node (lf 8117504253868195217548) (lf 9002902895471056437256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554908508340) (lf 945838392502534166) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 113810124972175) (lf 7526983236581629083676) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460773) (lf 1157562552718147598) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 7748542315054057996300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1056893) (lf 9224254833649393369126) (lf 1056893) (lf 1056893))) (node (node (lf 963870386419851398) (lf 9372080988917983051816) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 1157532867514368038) (lf 12684992669) (lf 12684992669)) (node (lf 14698569931) (lf 9076680867865308987406) (lf 14698569931) (lf 14698569931)) (node (lf 3506477) (lf 9224471022924181962820) (lf 3506477) (lf 3506477))) (node (node (lf 98967590600869) (lf 9298122883533751631926) (lf 98967590600869) (lf 98967590600869)) (node (lf 127007486189767) (lf 141303619682414) (lf 127007486189767) (lf 127007486189767)) (node (lf 195720854929444) (lf 909835981346619412) (lf 195720854929444) (lf 195720854929444)) (lf 3424633))) (node (node (node (lf 1171595) (lf 7822320286348798918672) (lf 1171595) (lf 1171595)) (node (lf 34637770711055) (lf 141296639574028) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 7305550241306580729868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144050110474928310) (lf 9224119724561060380708) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 26939175854093) (lf 9371765730346996776988) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 10805428244) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 882783596853755918) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 1098969576329035814) (lf 3514795) (lf 3514795))) (node (node (lf 12550660235) (lf 9371756733043346669614) (lf 12550660235) (lf 12550660235)) (node (lf 17114325175) (lf 891806195512819754) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 1125977980356378638) (lf 16980353237) (lf 16980353237)) (node (lf 3293511) (lf 1098989367538335818) (lf 3293511) (lf 3293511))) (node (node (lf 1035923583082487942) (lf 7896134315027861192776) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 738665108095533064) (lf 13490512069) (lf 13490512069)) (node (lf 136354878521512) (lf 135247849963540) (lf 136354878521512) (lf 136354878521512)) (lf 1144021519950659638)))) (node (node (node (node (lf 882795696314450053) (lf 6198808649475800924176) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168319113) (lf 9372026966613175435342) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410282221707) (lf 7231862342004387381256) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554170245292) (lf 9076545764274534137878) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 95118293082253) (lf 6420178589958019465240) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 1157559254048997388) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 9002686724887965515788) (lf 14027432081) (lf 14027432081)) (node (lf 139105067032763) (lf 7748542328248197529636) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 679959) (lf 8855220868584682405918) (lf 679959) (lf 679959)) (node (lf 67624059232299) (lf 1157540563022135318) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901657) (lf 6272631653468280750094) (lf 8120901657) (lf 8120901657)) (node (lf 3375389) (lf 9224281857446180896810) (lf 3375389) (lf 3375389))) (node (node (lf 52228882882575) (lf 9298086850338686091310) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105529) (lf 1098986069003108385) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 90167335747604) (lf 17114587295) (lf 17114587295)) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 6346436645261274316816) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053944578930204810) (lf 17247879201) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 121509793849541) (lf 7748398197666958622728) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 9224254824853300346902) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 7527091320773662916632) (lf 43433863553039) (lf 43433863553039)) (node (lf 1523892) (lf 1157533965415399438) (lf 1523892) (lf 1523892)) (node (lf 64327672045589) (lf 765688909849247756) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549853) (lf 7305676356389798494246) (lf 16980549853) (lf 16980549853))) (node (node (lf 87421443301511) (lf 9372080983420424912926) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074909) (lf 909817295487451172) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185298) (lf 9224119712466432475150) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3326247) (lf 909834884250943556) (lf 3326247) (lf 3326247))) (node (node (lf 270353) (lf 7822320306140008218676) (lf 270353) (lf 270353)) (node (lf 117111747289221) (lf 141300801060938) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 945849385739436052) (lf 2105561) (lf 2105561)) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 7895990169053459496976) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686285) (lf 891801246032773128) (lf 11879686285) (lf 11879686285)) (node (lf 43435743043599) (lf 9002920909869565952008) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511223) (lf 1098960780236013590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96217938911367) (lf 6420223628153316507676) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437260579666835849238) (lf 141298250317844) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 65426915254343) (lf 9224281840953506480140) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105597) (lf 9002902911963730853926) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210772) (lf 7895990184446622285868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 1157536166049300518) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 891790798927478798) (lf 6241869901) (lf 6241869901)) (node (lf 3473723) (lf 945864780781600838) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 9372080996614564446262) (lf 1368103) (lf 1368103)) (node (lf 118211393151111) (lf 1157562559563251828) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 1107994367903711252) (lf 16577781959) (lf 16577781959)) (lf 3187075))) (node (node (node (lf 1663115) (lf 7896125277042280857616) (lf 1663115) (lf 1663115)) (node (lf 97318524477583) (lf 1157515273583230988) (lf 97318524477583) (lf 97318524477583)) (node (lf 999912930287337614) (lf 9002650696090946486284) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13872528070710125068344) (lf 7748398213060121411620) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 82209907429036952849072140) (lf 7600977378459460927516) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 141303619682324) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 78072707710990) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 7305793452179133595690) (lf 3326217) (lf 3326217))) (node (node (lf 102265185861770) (lf 9297978763947629002798) (lf 102265185861770) (lf 102265185861770)) (node (lf 9371806279240076607646) (lf 945849391041364010) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 747680004065902612) (lf 1826911) (lf 1826911)) (node (lf 3424585) (lf 1108000964973805650) (lf 3424585) (lf 3424585))) (node (node (lf 31338833174565) (lf 9372081006510169096264) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 891787497707831304) (lf 13490512009) (lf 13490512009)) (node (lf 1925291) (lf 6272631657866327261206) (lf 1925291) (lf 1925291)) (lf 1144046259834699888))))) (node (node (node (node (node (lf 1597573) (lf 6346364587667236257808) (lf 1597573) (lf 1597573)) (node (lf 97318121824421) (lf 9372081008709192351820) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490495625) (lf 1107960283042840584) (lf 13490495625) (lf 13490495625)) (node (lf 16175161517) (lf 738672809643114518) (lf 16175161517) (lf 16175161517))) (node (node (lf 42334217707533) (lf 9150512881256066826256) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780697969082534) (lf 882794047046451212) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7583965261) (lf 891789696731086860) (lf 7583965261) (lf 7583965261)) (node (lf 16712114361) (lf 7305793448880598712356) (lf 16712114361) (lf 16712114361))) (node (node (lf 114908697059469) (lf 6346436652957855711262) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 747686058896179222) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 6124994650483552600078) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 9076680883258471776298) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 7600959373956556062766) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 1157559256062263338) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 945838390622994452) (lf 6375989279) (lf 6375989279)) (lf 3244363))) (node (node (node (lf 10134610055) (lf 7895909104260166680592) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 9298140915524447191126) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 9224110701968642834440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438094895) (lf 7748398205363540017174) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835717) (lf 6346436649659320827928) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702673) (lf 725162012908371982) (lf 11879702673) (lf 11879702673)) (node (lf 5839167571) (lf 7748371178268217606156) (lf 5839167571) (lf 5839167571)) (node (lf 1144052860663316666) (lf 945846089083928612) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 46732801155093) (lf 7896026205547059920926) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845873339) (lf 1107974029086474262) (lf 16845873339) (lf 16845873339)) (node (lf 14564368585) (lf 738668411596603406) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 1098971775352291370) (lf 3408159) (lf 3408159))) (node (node (lf 12819095703) (lf 9371909855430677545006) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 909835987185123398) (lf 1614019) (lf 1614019)) (node (lf 106390194915959185433296928) (lf 882796790993436692) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 7379472327789397770256) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124898317) (lf 88519813005320) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980237) (lf 7748515291257270468616) (lf 13758980237) (lf 13758980237)) (node (lf 68727329169461) (lf 9076689879462610255894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87420906365067) (lf 9371864807339775852568) (lf 87420906365067) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 88520216395790) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206611) (lf 882782500161093644) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243728991) (lf 9224137740059081523238) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 100615985488007) (lf 9371729708147047514152) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685107381) (lf 1157559255659610148) (lf 12685107381) (lf 12685107381)) (node (lf 16846135515) (lf 765690009360875534) (lf 16846135515) (lf 16846135515)) (node (lf 3162411) (lf 9002956971651933814852) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 9371864823832450269238) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1126010968322555978) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 891820483057057812) (lf 1925351) (lf 1925351)) (lf 3228023))) (node (node (node (lf 7379454317793297612932) (lf 9371756716550672252944) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6936768500368374268044) (lf 1157540562082611208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 9224317867551502254088) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684415537855774774) (lf 7231871364596804927524) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7600770206283894702214) (lf 9371720694350722990108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802102669479) (lf 107762944606228) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907479) (lf 1098955282677874700) (lf 65427317907479) (lf 65427317907479)) (node (lf 3252619) (lf 9002920926362240368678) (lf 3252619) (lf 3252619))) (node (node (lf 972865490711134344) (lf 7600977387255553949740) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341855) (lf 1157559255793827878) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 9076707889463073259534) (lf 8389369933) (lf 8389369933)) (node (lf 3506497) (lf 1107994367904038982) (lf 3506497) (lf 3506497))) (node (node (lf 100617059377319) (lf 9371873833230728282170) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466154191170060422) (lf 6124958618387998687240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711999657) (lf 1107996566926999572) (lf 16711999657) (lf 16711999657)) (lf 3342715)))) (node (node (node (node (lf 106661890015364) (lf 7526956208386795044880) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318121824393) (lf 9298122896727891165262) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290627659) (lf 7231799291609604079624) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16980517069) (lf 6272640665065582018582) (lf 16980517069) (lf 16980517069))) (node (node (lf 112709673787531) (lf 9372026932528314974224) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780147877691534) (lf 909815644810723340) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583965201) (lf 1098955282677137420) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 9076680879959936892964) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6493974569610265067656) (lf 7527046288075924013086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 882794047717539862) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 7453160223793056235534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490065) (lf 9002902914162754109482) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 7600977388355065577518) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 1157562554597195818) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 1125982378402168852) (lf 17114587355) (lf 17114587355)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 6420178585559972954128) (lf 13355901063) (lf 13355901063)) (node (lf 163831125213227) (lf 9372081014206750490710) (lf 163831125213227) (lf 163831125213227)) (node (lf 44535388921869) (lf 7748380183268449107976) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648386740299874350) (lf 9224137731262988501014) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7527046280383705464964) (lf 7527046284777389129752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 747686058359308302) (lf 16174686381) (lf 16174686381)) (node (lf 117661972979906) (lf 7231871351402665394188) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727732084797) (lf 1098968476817408036) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 7896134291938117009438) (lf 3691192343) (lf 3691192343)) (node (lf 1532075) (lf 1157516374705487908) (lf 1532075) (lf 1532075)) (node (lf 14564270233) (lf 7231871352502177021966) (lf 14564270233) (lf 14564270233)) (node (lf 3309861) (lf 7453376426261984362564) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 9150666020136072118318) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 141300532625478) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 91266847391764) (lf 2105567) (lf 2105567)) (lf 3260783))) (node (node (node (lf 92918464454789) (lf 8043555114444149587984) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686315) (lf 738678858701897736) (lf 11879686315) (lf 11879686315)) (node (lf 14832738501) (lf 9224254817156718952456) (lf 14832738501) (lf 14832738501)) (node (lf 138555110105300) (lf 9002920917566147346454) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 96216999387271) (lf 6346391615862070296604) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443220149) (lf 1157559254183215118) (lf 16443220149) (lf 16443220149)) (node (lf 990910679573217476) (lf 7453376395475658784780) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153061709118423230) (lf 882796793812254758) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 963857191877664902) (lf 7822320299542938452008) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058221) (lf 765703206922960934) (lf 12685058221) (lf 12685058221)) (node (lf 14967070923) (lf 7748515294555805351950) (lf 14967070923) (lf 14967070923)) (node (lf 3326251) (lf 1107993268392411204) (lf 3326251) (lf 3326251))) (node (node (lf 95119098552453) (lf 9371900852629469298742) (lf 95119098552453) (lf 95119098552453)) (node (lf 179226167279687) (lf 1157559258746617938) (lf 179226167279687) (lf 179226167279687)) (node (lf 958533) (lf 1098986069003108372) (lf 958533) (lf 958533)) (lf 3342711))) (node (node (node (lf 1155211) (lf 7896044212248988041232) (lf 1155211) (lf 1155211)) (node (lf 25841409253391) (lf 1157560353292206088) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439694991) (lf 639588114242846732) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144050661371723958) (lf 747687705479266340) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 7600842271574514024582) (lf 7895990175650529263644) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12282290327) (lf 111061479538708) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748119) (lf 738668406630416398) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 9002956955159259398182) (lf 3416479) (lf 3416479))) (node (node (lf 12550660253) (lf 9372080991117006307372) (lf 12550660253) (lf 12550660253)) (node (lf 17114325179) (lf 1157562554328760358) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 9076743918260092289038) (lf 16980353243) (lf 16980353243)) (node (lf 3211591) (lf 9002956974950468698186) (lf 3211591) (lf 3211591))) (node (node (lf 127005875364007) (lf 9372026955618059157562) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039078920) (lf 7748272096877392019464) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136355549855944) (lf 1108000964973576212) (lf 136355549855944) (lf 136355549855944)) (lf 3506557)))) (node (node (node (node (lf 11074117765) (lf 8043465042451602014224) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 9371927887421373104206) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 9224047651573859532808) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573144268) (lf 7748380190965030502422) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 86321394720901) (lf 7379400274593406222360) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288703017) (lf 88520082178060) (lf 3288703017) (lf 3288703017)) (node (lf 14027448465) (lf 7231799293808627335180) (lf 14027448465) (lf 14027448465)) (node (lf 1702428837122097210) (lf 891802893555384356) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674638256168252833928) (lf 7600842271570151194654) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 909815645481811990) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 9076473702282449567758) (lf 8120901719) (lf 8120901719)) (node (lf 3424537) (lf 909820590599782442) (lf 3424537) (lf 3424537))) (node (node (lf 990895282853224588) (lf 8043708253324154880046) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105533) (lf 945863684692525124) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 891802890870751252) (lf 14967038111) (lf 14967038111)) (lf 3293523))) (node (node (node (lf 22541666230281) (lf 7895918111459421437968) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199746654346) (lf 9372081028500401651824) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 9224119709167897591816) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657395039200477232) (lf 882787997719232534) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1171471) (lf 9371729699350954491928) (lf 1171471) (lf 1171471)) (node (lf 12550856885) (lf 882794047180668942) (lf 12550856885) (lf 12550856885)) (node (lf 64327135158341) (lf 9224119711366920847372) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599029) (lf 9224471005331995918372) (lf 16980599029) (lf 16980599029))) (node (node (lf 3691241495) (lf 9371900839435329765406) (lf 3691241495) (lf 3691241495)) (node (lf 4094124077) (lf 1157532867380150308) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978123) (lf 747675610851360782) (lf 67626206978123) (lf 67626206978123)) (node (lf 3227943) (lf 9076689904751377694788) (lf 3227943) (lf 3227943))) (node (node (lf 270367) (lf 9372062977818008420398) (lf 270367) (lf 270367)) (node (lf 117111747322053) (lf 945866983227408458) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 882798990016725012) (lf 2105565) (lf 2105565)) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 7527055287578597376016) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234445) (lf 765700456466169864) (lf 11611234445) (lf 11611234445)) (node (lf 1695823) (lf 9224263824355973709832) (lf 1695823) (lf 1695823)) (node (lf 1135043461982617780) (lf 9002956946363166375958) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 113811198713999) (lf 7600770212876601507868) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 88520752545812) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 909804097925365772) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056889) (lf 7453376409769309945894) (lf 1056889) (lf 1056889))) (node (node (lf 1253401) (lf 7527055302971760164908) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 891803996489564198) (lf 16980091053) (lf 16980091053)) (node (lf 16846119123) (lf 9224254820455253835790) (lf 16846119123) (lf 16846119123)) (node (lf 3391797) (lf 9224480030123436720196) (lf 3391797) (lf 3391797))) (node (node (lf 94569275629700) (lf 9371927874227233570870) (lf 94569275629700) (lf 94569275629700)) (node (lf 113812943986823) (lf 141303753916526) (lf 113812943986823) (lf 113812943986823)) (node (lf 2023655) (lf 945864778902454292) (lf 2023655) (lf 2023655)) (lf 3449251))) (node (node (node (lf 11476787339) (lf 7896107262643771342864) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 725162012774154252) (lf 61026049777679) (lf 61026049777679)) (node (lf 936862535504150670) (lf 7453124193896525578252) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2039929) (lf 7231889378995314442276) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 7896044218846057807900) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 17247879188) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068499) (lf 891790796242714638) (lf 135804653068499) (lf 135804653068499)) (node (lf 3383707) (lf 1125991174495911974) (lf 3383707) (lf 3383707))) (node (node (lf 14698143883) (lf 7600878309163263246382) (lf 14698143883) (lf 14698143883)) (node (lf 12819226783) (lf 1157533967294447658) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 9076897040647423164430) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 9076897073632771997770) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981128999046) (lf 8855365006862502707272) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 747672307484491784) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355549610152) (lf 1108019656671526932) (lf 136355549610152) (lf 136355549610152)) (lf 963883583041880142)))) (node (node (node (node (lf 9597689991) (lf 6420169578360718196752) (lf 9597689991) (lf 9597689991)) (node (lf 12416524453) (lf 9372062995410194464846) (lf 12416524453) (lf 12416524453)) (node (lf 129207314800843) (lf 7453223270889304653832) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554572898476) (lf 9224119716864478986262) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 112710479126669) (lf 7379409281792660979736) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 1107974028415385612) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 6125057699778824273932) (lf 16174948553) (lf 16174948553)) (node (lf 140204578791611) (lf 909817292064899108) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 150638596112404) (lf 9371729702649489375262) (lf 150638596112404) (lf 150638596112404)) (node (lf 67624193450027) (lf 88520753266710) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384981) (lf 7231862345302922264590) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 945849387618811946) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613844549654) (lf 9371873826633658515502) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1450145) (lf 1098986069875916868) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1098968476816801812) (lf 778329) (lf 778329)) (lf 3408225))) (node (node (node (lf 1188972293469110281) (lf 6420223621556246741008) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1053944579064422538) (lf 725156514947497992) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13758980293) (lf 765686710825992200) (lf 13758980293) (lf 13758980293)) (node (lf 8389599349) (lf 7453376400973216923670) (lf 8389599349) (lf 8389599349))) (node (node (lf 43433863667727) (lf 9371765728147973521432) (lf 43433863667727) (lf 43433863667727)) (node (lf 1523894) (lf 909815644944941070) (lf 1523894) (lf 1523894)) (node (lf 64327135043605) (lf 9002776796880513089548) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549821) (lf 7453250308979743342630) (lf 16980549821) (lf 16980549821))) (node (node (lf 100615985504407) (lf 6420241649148895789096) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 1157536165915082788) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439179) (lf 7231889366900686536718) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424553) (lf 9002920942854914785348) (lf 3424553) (lf 3424553))) (node (node (lf 1319071) (lf 9371864822732938641460) (lf 1319071) (lf 1319071)) (node (lf 954875284611965122) (lf 1098989370558283850) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777825) (lf 93465870680084) (lf 1777825) (lf 1777825)) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 8043564121643404345360) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 1157533965012746248) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 9224281838754483224584) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 1125982378402889750) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113810124955783) (lf 7379454319987958022172) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416639143) (lf 91270269943828) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003847) (lf 945832894944395276) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105593) (lf 9076689888258703278118) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210760) (lf 8855220876281263800364) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 945847192018108454) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 9002902898769591320590) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 9002956972751445442630) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 7896134307331279798330) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007486173319) (lf 1157562559697469558) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 1126008766681628692) (lf 16577781927) (lf 16577781927)) (lf 3195259))) (node (node (node (lf 13624500363) (lf 9371864802941729341456) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 747686058225090572) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465229) (lf 675616911396077580) (lf 5436465229) (lf 5436465229)) (node (lf 16712130805) (lf 765702103988781092) (lf 16712130805) (lf 16712130805))) (node (node (lf 82209907429036952849072136) (lf 9371864809538799108124) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 135250735710228) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164759) (lf 1098956382188765198) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178765) (lf 7453367404769078444074) (lf 3178765) (lf 3178765))) (node (node (lf 119857371906186) (lf 9371765740242601426990) (lf 119857371906186) (lf 119857371906186)) (node (lf 516145) (lf 1157540564364312618) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 765694402843820052) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 1126015363751723090) (lf 3457353) (lf 3457353))) (node (node (lf 22542605918217) (lf 8855365009061525962828) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399365) (lf 909801896485748744) (lf 14027399365) (lf 14027399365)) (node (lf 16846250187) (lf 7231862349700968775702) (lf 16846250187) (lf 16846250187)) (lf 1144052856904466556))))) (node (node (node (node (node (lf 1138823) (lf 6420151563962208682000) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 8043744299713359953998) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 1125974681820758024) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980467917) (lf 9002749780780306956310) (lf 16980467917) (lf 16980467917))) (node (node (lf 42334217805837) (lf 9371873810140984098832) (lf 42334217805837) (lf 42334217805837)) (node (lf 792729753094504590) (lf 1157532865769537548) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5436448785) (lf 909804095509004300) (lf 5436448785) (lf 5436448785)) (node (lf 136905641107641) (lf 7453367401470543560740) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 114908697059465) (lf 7379454321087469649950) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 1157516373765963798) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 6272568603073497448462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326223) (lf 9224254835848416624682) (lf 3326223) (lf 3326223))) (node (node (lf 51129237020685) (lf 8855337970971087274030) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 1107978977626996778) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 82470754238484) (lf 8523603999) (lf 8523603999)) (lf 3260747))) (node (node (node (lf 11208351879) (lf 9371648630159615164432) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 9371927891819419615318) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058123378647646346) (lf 6272640657369000624136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1648386740367253582) (lf 765694407407386646) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 112711552966797) (lf 6420223625954293252120) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 1157507577135939598) (lf 16174686383) (lf 16174686383)) (node (lf 6107619411) (lf 738667312084975628) (lf 6107619411) (lf 6107619411)) (node (lf 1135045110511911098) (lf 9002956954059747770404) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 46732801187861) (lf 9371765731446508404766) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325099) (lf 1157560354231730198) (lf 12819325099) (lf 12819325099)) (node (lf 16711885013) (lf 9002749776382260445198) (lf 16711885013) (lf 16711885013)) (node (lf 3473695) (lf 1125993373519167530) (lf 3473695) (lf 3473695))) (node (node (lf 14966579351) (lf 8855419035764380090414) (lf 14966579351) (lf 14966579351)) (node (lf 1630403) (lf 1157536168196784198) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 891803990382395412) (lf 1827037) (lf 1827037)) (lf 3506533))) (node (node (node (lf 110510650499207) (lf 7600833256674315042832) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068316686594672459788) (lf 141296371138568) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432133) (lf 882780301137838088) (lf 14027432133) (lf 14027432133)) (node (lf 139104933028021) (lf 9224263832052555104278) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 96216999387275) (lf 7896134288639582126104) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622757) (lf 141296774529038) (lf 12416622757) (lf 12416622757)) (node (lf 134704470319301) (lf 9002893890470824935436) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061709118619870) (lf 7305793449980110340134) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 118209782210711) (lf 7379508369780556333096) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 1157560355171254308) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 9002776797980024717326) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 9076743947946906239044) (lf 3195179) (lf 3195179))) (node (node (lf 3020234789) (lf 7896134305132256542774) (lf 3020234789) (lf 3020234789)) (node (lf 1468220762757857351) (lf 1157562556744679498) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892547) (lf 909834881834975252) (lf 1892547) (lf 1892547)) (lf 3252619))) (node (node (node (lf 7379454317793767399558) (lf 7379517363785671557136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 88519813742600) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 1098953083654619144) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310323383) (lf 7305658340891777351716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7600842263877932630150) (lf 7379481341585722294300) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292327) (lf 141300398063636) (lf 12819292327) (lf 12819292327)) (node (lf 65426780905495) (lf 9076897039547911536652) (lf 65426780905495) (lf 65426780905495)) (node (lf 3285391) (lf 9076707902657212792870) (lf 3285391) (lf 3285391))) (node (node (lf 972878685320454294) (lf 8855364991469339918380) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325111) (lf 1107976778603741222) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 9224281842053018107918) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9076897071433748742214) (lf 3547567) (lf 3547567))) (node (node (lf 96218610196615) (lf 8043744288718243676218) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 7231763262812585050120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503794345) (lf 1126010965704917012) (lf 15503794345) (lf 15503794345)) (lf 3391869)))) (node (node (node (node (lf 9463472261) (lf 7600743184681767469072) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 9371909873022863589454) (lf 11879653543) (lf 11879653543)) (node (lf 181424653697099) (lf 7748308125674411048968) (lf 181424653697099) (lf 181424653697099)) (node (lf 16980517037) (lf 7231871356900223533078) (lf 16980517037) (lf 16980517037))) (node (node (lf 95118293049483) (lf 9372062961325334003728) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719405) (lf 1157536164304470028) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 1107962482066096140) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 9224254832549881741348) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674566190327676371080) (lf 7600833264370896437278) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622745) (lf 1157532866440626198) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 7748308128972945932302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522833) (lf 9076689890457726533674) (lf 3522833) (lf 3522833))) (node (node (lf 12684861581) (lf 9371864819434403758126) (lf 12684861581) (lf 12684861581)) (node (lf 2105535) (lf 891820489163980868) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 747687700647411732) (lf 14967070879) (lf 14967070879)) (lf 3457357))) (node (node (node (lf 13356032135) (lf 6862900443329807499280) (lf 13356032135) (lf 13356032135)) (node (lf 163831125229611) (lf 9372026973210245202010) (lf 163831125229611) (lf 163831125229611)) (node (lf 42336231399437) (lf 747672312316477448) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 7305793441184017317910) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582794) (lf 7895981166252251250712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879653521) (lf 1157516373229092878) (lf 11879653521) (lf 11879653521)) (node (lf 119860996235458) (lf 7748380185467472363532) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727329235005) (lf 1107975676206366756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 30238650343447) (lf 8043708244528061857822) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845856939) (lf 765702107411333156) (lf 16845856939) (lf 16845856939)) (node (lf 16711884953) (lf 7305658328797149446158) (lf 16711884953) (lf 16711884953)) (node (lf 3326245) (lf 7748524331441874059332) (lf 3326245) (lf 3326245))) (node (node (lf 122606218043535) (lf 9298239972726016966702) (lf 122606218043535) (lf 122606218043535)) (node (lf 5167980613) (lf 1157559257941311558) (lf 5167980613) (lf 5167980613)) (node (lf 1826977) (lf 1098969576328445972) (lf 1826977) (lf 1826977)) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 9371720687753653223440) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059301) (lf 1157515273314795528) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 7453376393276635529224) (lf 121509793800333) (lf 121509793800333)) (node (lf 138555110105268) (lf 9076707893861119770646) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 113809185431687) (lf 6420178592157042720796) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 1107974028549603342) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269854716114) (lf 7748524300655548481548) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153061708849987774) (lf 9002893904764476096550) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 963870386419859607) (lf 9371873823335123632168) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058205) (lf 1157518573862993958) (lf 12685058205) (lf 12685058205)) (node (lf 16846151899) (lf 882783599672721422) (lf 16846151899) (lf 16846151899)) (node (lf 3391789) (lf 1126007667170328644) (lf 3391789) (lf 3391789))) (node (node (lf 99517145063557) (lf 8043744286519220420662) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167328839) (lf 1157560358258262098) (lf 179226167328839) (lf 179226167328839)) (node (lf 958501) (lf 1107993268392067092) (lf 958501) (lf 958501)) (lf 3375481))) (node (node (node (lf 11476770955) (lf 7527172381168909221904) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 725157614727577612) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439662223) (lf 5534662810227242549260) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371592886) (lf 9002758795676143108132) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1187857) (lf 7379508363183486566428) (lf 1187857) (lf 1187857)) (node (lf 16577388711) (lf 115459526115348) (lf 16577388711) (lf 16577388711)) (node (lf 119311441649815) (lf 747675606019375118) (lf 119311441649815) (lf 119311441649815)) (node (lf 3449251) (lf 9076743931454231822374) (lf 3449251) (lf 3449251))) (node (node (lf 14698143901) (lf 7379508373079091216430) (lf 14698143901) (lf 14698143901)) (node (lf 12819292335) (lf 882798996258062378) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 9224317870850037137422) (lf 14832853149) (lf 14832853149)) (node (lf 3227975) (lf 9076743951245441122378) (lf 3227975) (lf 3227975))) (node (node (lf 819750800968704134) (lf 9372062984415078187066) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614661) (lf 9002650693891923230728) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549855912) (lf 1126015363751493652) (lf 136355549855912) (lf 136355549855912)) (lf 3383707)))) (node (node (node (node (lf 13221601413) (lf 9371630615761105649680) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 9150666037728258162766) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813212455051) (lf 6125057697579801018376) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573144236) (lf 747680008897871894) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 95117487743109) (lf 7526974227183351070744) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 141296640311308) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 7305586270103599759372) (lf 14027432137) (lf 14027432137)) (node (lf 1702429936633724986) (lf 9076689887159191650340) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 188437) (lf 7895990176750040891422) (lf 188437) (lf 188437)) (node (lf 16711622809) (lf 1157536164975558678) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9224047654872394416142) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 9002920928561263624234) (lf 3490073) (lf 3490073))) (node (node (lf 1302559) (lf 8855364992568851546158) (lf 1302559) (lf 1302559)) (node (lf 1515697) (lf 107762944950340) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 909817289648668692) (lf 17114587343) (lf 17114587343)) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 8043492064049366286352) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944579064430763) (lf 9372081032898448162936) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027432139) (lf 7231889363602151653384) (lf 14027432139) (lf 14027432139)) (node (lf 1974481) (lf 9002893895968383074326) (lf 1974481) (lf 1974481))) (node (node (lf 25840603766799) (lf 7379508360984463310872) (lf 25840603766799) (lf 25840603766799)) (node (lf 12483739828) (lf 1157532865903755278) (lf 12483739828) (lf 12483739828)) (node (lf 46734814781461) (lf 7453250294686092181516) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599005) (lf 9224480012531250675748) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838725143) (lf 9372026940224896368670) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 891802896977936420) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195851) (lf 9002758783581515202574) (lf 67626341195851) (lf 67626341195851)) (node (lf 3260711) (lf 9224263857341322543172) (lf 3260711) (lf 3260711))) (node (node (lf 270365) (lf 9372080992216517935150) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 1157540566511796298) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 891806189405683732) (lf 1810593) (lf 1810593)) (lf 3408241))) (node (node (node (lf 92919001391241) (lf 7600842263873569800208) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390243469) (lf 882794046778015752) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 7748542312855034740744) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023543) (lf 9076743922658138800150) (lf 2023543) (lf 2023543))) (node (node (lf 113810124955787) (lf 9371657643955939688476) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 141297310679060) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9002920912068589207564) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 7748524314949199642662) (lf 1056881) (lf 1056881))) (node (node (lf 13745439023113) (lf 7600842279266732589100) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 1157533967026012198) (lf 16980091037) (lf 16980091037)) (node (lf 16846119115) (lf 7453376396575170412558) (lf 16846119115) (lf 16846119115)) (node (lf 3359031) (lf 7748542346939895201862) (lf 3359031) (lf 3359031))) (node (node (lf 98967322140804) (lf 9372026953419035902006) (lf 98967322140804) (lf 98967322140804)) (node (lf 118210990497927) (lf 141304022384750) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892551) (lf 108859033698324) (lf 1892551) (lf 1892551)) (lf 3473785))) (node (node (node (lf 13624270987) (lf 7600977371862391160848) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 1157507577001721868) (lf 97318524510375) (lf 97318524510375)) (node (lf 999913480378728590) (lf 7748272099076415275020) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 113643749955258445950812216) (lf 7305676355290286866468) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361882121) (lf 7527172387765978988572) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 134148203487252) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 909805195020632078) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178761) (lf 9076897053841562697766) (lf 3178761) (lf 3178761))) (node (node (lf 14698373279) (lf 7896026214343152943150) (lf 14698373279) (lf 14698373279)) (node (lf 17114325167) (lf 909820594022334506) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 9224470993237368012814) (lf 14832738461) (lf 14832738461)) (node (lf 3375433) (lf 9224471026222716846154) (lf 3375433) (lf 3375433))) (node (node (lf 1035927981531652230) (lf 9371873840927309676616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027399367) (lf 765686706262409224) (lf 14027399367) (lf 14027399367)) (node (lf 2056427) (lf 1126034055449444372) (lf 2056427) (lf 2056427)) (lf 1144031966183538774)))) (node (node (node (node (lf 10134560903) (lf 7379400270195359711248) (lf 10134560903) (lf 10134560903)) (node (lf 11342749833) (lf 9372081009808703979598) (lf 11342749833) (lf 11342749833)) (node (lf 120410416439435) (lf 7748371176069194350600) (lf 120410416439435) (lf 120410416439435)) (node (lf 69826572574799) (lf 7231889371298733047830) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552868493) (lf 7526983234382605828120) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 1125988426924900364) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 6272631652368769122316) (lf 14027399313) (lf 14027399313)) (node (lf 140204578660539) (lf 9002920925262728740900) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1946361877) (lf 7379508364282998194206) (lf 1946361877) (lf 1946361877)) (node (lf 1414197357364871227) (lf 141297311399958) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384969) (lf 7305649321597894688782) (lf 14564384969) (lf 14564384969)) (node (lf 3473693) (lf 9002956957358282653738) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613844549646) (lf 8855401021365870575662) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105521) (lf 1157559257807093828) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 1107975676205760532) (lf 778321) (lf 778321)) (lf 3440993))) (node (node (node (lf 1188989885655154697) (lf 8043537100045640073232) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1417261) (lf 1157502079175065608) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 9002776794681489833992) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867093) (lf 7748524306153106620438) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1215997190170869775) (lf 7822320290746845429784) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1482805) (lf 1157536164438687758) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 7305793435686459179020) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445872513900345000124) (lf 7748398214159633039398) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 8043555127638289121320) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 945846092506480676) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139091) (lf 7305676343195658960910) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457321) (lf 9076707919149887209540) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 9372026952319524274228) (lf 1319069) (lf 1319069)) (node (lf 918844288368394372) (lf 1157559258209747018) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105553) (lf 1098971775351734292) (lf 2105553) (lf 2105553)) (lf 3506545))) (node (node (node (lf 6198790635083801870468) (lf 8855220860888101011472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992677) (lf 909815644542287880) (lf 12684992677) (lf 12684992677)) (node (lf 61029271330887) (lf 945830695921139720) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826975031351) (lf 9076897045045469675542) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198697607) (lf 6420241642551826022428) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416639127) (lf 141298384551956) (lf 12416639127) (lf 12416639127)) (node (lf 47834326425623) (lf 9002956940865608237068) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105585) (lf 9224263840848648126502) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107194376) (lf 9371729710346070769708) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 1157540564095877158) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 7748542316153569624078) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 9076743949046417866822) (lf 3408193) (lf 3408193))) (node (node (lf 161631296618535) (lf 8043708259921224646714) (lf 161631296618535) (lf 161631296618535)) (node (lf 8486466157489772093634) (lf 630578715964833800) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 945866977925742612) (lf 15503777959) (lf 15503777959)) (lf 3219847))) (node (node (node (lf 1155085) (lf 7822347307946563190800) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 1157516373094875148) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465225) (lf 738667307118788620) (lf 5436465225) (lf 5436465225)) (node (lf 16712130777) (lf 9002776810074652622884) (lf 16712130777) (lf 16712130777))) (node (node (lf 82209907429036952849055752) (lf 9372026939125384740892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 137449758998548) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 1107963581577723918) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 7748515309948968140842) (lf 3293453) (lf 3293453))) (node (node (lf 119859250970780) (lf 7600896323561772761134) (lf 119859250970780) (lf 119859250970780)) (node (lf 499769) (lf 93469293789226) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 882787994900283412) (lf 6376087631) (lf 6376087631)) (node (lf 3539273) (lf 9076897078030818508882) (lf 3539273) (lf 3539273))) (node (node (lf 31338833174537) (lf 9371873843126332932172) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 945830694041583624) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 7305649325995941199894) (lf 16846250155) (lf 16846250155)) (lf 5756068777307456864272))))))
set_option maxRecDepth 524288 in
private def p34822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c4ed86d10b7616d431881c504c2258430e82990682091c228875109aa1bc44e687eb0c7e1584359463187360e5416a82b8811f1b6436f89d7090a1b6c4ed856500fe1b744ec87f30da2429c479809b011e028443581bb053e0af4006817102da427c4ea8927117a160428d85a50f421bc438587bb01f618c405a909aa14f159436881b7214b0d0c35987ed0de61c840c550998db21b744ec86db13b61b7c2df85b5073e0e5413286170c3a17142fc85ed08a60ed432689cd0c7e4262851c6df0db616fc2da80190c2e18742fc8452a1371b6436f89d70b7e16b41cf838f051211dc4be86231395425e36c83950b6a0e840ca88f30fe616fc2d68afb2142426484d90a3212e00345d7807300f62b342398bbf08b6272a851cafb0db20e542da83a1032a23cc84f811f1179428619682bca13f16ec1d0839b02ce007c0b5509d832a23ca84bc6d90fe616d41d0839b072a2bec0ca88f3212e003484d82d521320cb415b509b8db216ec1d0839b1fb600444e6816b024622f284ccb8515361b641cf839521362d1284bca9b0db216fc1d0839f072a426403c80730bbe044484b81f510d60824040826512c1426e132824312c142665b286d9073e0e3c03c8073170a2b34141826d12f9425e56686d90b7e0e841cf8a6b022603c4435509586620af2849cbb308b22f5a848c0730305423e198817aa11b068c0be508b80da0032844c0410fb71cc437bc7db0ded420600185b507420e540be9001812a0652374c6db0db21ba4350473b8e7640041e6507f8dbe1b6c5dd86150b8a172483f8b9921022f4c57a85cf022e04645a18b1f17960064844802d004a2eb422d8ac6a11300340398ac708b62eb4843c4fb20e542160169072a10701cc00650818dba1b6c32684c715ea04645e5507f8b9a2f4c7e4907d8ba22d0a83dc6df0db641e62fd8614a0ef0aa40e58222a0eb1b5428a857d0b4941ce1d383e6a0d7125c83550718b5a11e2837c06d015941b63e98678913702ec05c889aa0d70ed420350698a4a133a80bc26d202d24a61d284910b16419449485c3082a14941e14a87950a2a1c1d15067876a15c422950658ad215ac1e14adb95b62b641d1505d882a11ca450c8a1016e22ca494c49120ba170a489c929017602e44894929925202dc4c250638bb207da830c3a5078140be817866ca0bf0e941e1505d87e211ca82dc3a707aa003282cc20f05f1415e03680a8a0ab1fa43a747a38de61e8c2d247538aca091c21987530f231e943c850538bee186a828c32b209f0b9c15e504d8bee1862825c2a9069a072c53dca7b14f20e8a824c2a9069a072c1324b4996922d2c1d15047838240d42dd83a2a08b17fc2e550438bbe172a0b1c1c102c541062fb85caa07f2b7456f83a2a07b2d345a783a2a07717642e5503995c22b8c1d15037881e3f0c1165035838205a2819c45b1e5d1c0638087df0f0540c61d285caa05f171c2ee85db006200323f1c7990fc540b6061902b8e061dba814cf8f0f05409e06190258e6a1c0e3e38702a04717fc197823c8dcb1c0c372873503bd0f7e1d383dea0430e143dd87bd0ec5407e0378251015140767e18410a0371d1c11550199f5a08aa80bcfad2021405636f86db0db2287c3108a18a02709bc13a8ab29ff73fec1e547738f321dca808c26d045d403e00e80e49fc701ac7f1500d845e1bae375874ca017104c804cfc3045d401e7db83caa00b1bac39d50038e760f3c800c6eb0ee93ffe3ef87009ffb1b7c36e85ed0bde0fa40fc83cb03be3fee3b987990e713fe60fc81e09fef1e0c20947858f8e1e1259acb35173e17445a24b358b9e173459a4ff5899e2732397c6eb0e5d3fa636f86db1fd13fce1d48017087e0f0a7f8c2650c2d1e4e3d787929fdf1b7c36e86db0db228cc3208a349fdb0fcc2f64feb84de08aa7f4c43d0c293f9e13a81e29fcb2f5422c8bb09fc7005c00646e98bee1b6c36c86a30aa20cbc3744fe1824a2bea7efc6df0dba16fc2dd85d71fbb101c2fa4fdb8b7616d400c84d49fb3173c5df4fd78fb61caa37ec7db0df91d2602381128dd30c6429986df0db61d245c086e90c293f56080801d1fa701ac07346e997761b7c36d842b08221e24374874b045a3f3e11f86168e933f1436f86db0c2a10ac2998319071e076c1cf82850e921b9439a876f1f9e14cc2158f890e961ba43c484110baa175c5e1826f0dbe1b7436c8ba71f2e077c0fc85f507d20f3432e8fd18cbe26d27e7c3190e921b943b787350b7e16b45bc85d708e22dd422c83cf07960fa42ea86df0dba1b645c485f503f2078432f8fcd8cba28723a4c7490f0a3e242088b789f9701ac7df4fc98dba1b6c167864e9f8f3f042094fc58756172a7e1c74b1f831e643c44fbf805200327dec4591f77104c7dcc3cf1f6f1db43c147698fb61da27dac6dd0db213e43354fb3847e08aa7d8c6df0dba17b206bc5bf0b7616b41d0839b005a13ec1f283e702a2054c23b80d7001a014c0b54faf84de3e247d6c7470dc61ccc0ef4fab804a00327d4c06b1f4f00740064fa580d600327d1cf91045d1db63ef876c9f431f1c3a44f9f83c61b9439a4f9d8dba1b6c4b889990c82266a7cdc66b05e214227ccc4fb09613e5e1378f959f123e4e0f18f918e8e3e3e3ef87329f1b11641e74f8b963e09bc5854f8984de08ba7c3c45908253e165e5826f16bd) (ReplayFast.packedGroup 6 0x190442089bc90fb1b6c36f861d04aa01fc36c8a010da216fc2d6839f071e18542fc88d711fa026c43e81bb053e123431a87bf0de61c3407d80b5051211dc4c780bb13fd235e36c86db140a1b440db85672149231637887ba90831b6c36f861d04c20e6c1ca87f78c760b523bbc6db0dbe187436e86d91406281436885bb07420e6c1ca8777014223f4007816b0fee23144de851b06061b8431d8839802a0b523fbc6dd0db2280c17f86db140a190436885bb07420e6c3bb80a111fa05ac370851b11891dde36e86d914061b6c50286d10b7616d41d0839b072a0bec00881d1137a05ac0ca864105fe231447e851b0dc10bee1cf839520f6099214cc6df0dba2d1410f85f481a304a4047812f08fe0bec36f86dd0db61b6436885b507420e54068863b0eee24ec49b89390dc219ec46b87d3032a1bbc3dc863505320a7c488809b10711dde068863b0252023c097847f07d204cc3bb82fb0dbe1b742dd85ad07420e3c0d880730e7e3f2415e832d02ee21043fb84b10a1e00a400688f314da0b6452985df0bd923ce36f86dd073e0e540078265117b17b436f86db10d7171430b48418dba1b643bd47f78dba1b6436885bb0b6a16b4266850b075a28ac3cbc67b07da1f5c3de877c8d5f1b7436d864e81a304a4047812f08fe04cc2d683a1071e03443cb86af03611e5e1f486df0dba1b6c36c839b072a24ec49c89350c7e049453589210bea087c16a46af825201cc04781330eee1b7436c839b072a0ae416a86af001a00740138a5305b229b43bdc5d50cd91dde36c85bb0b5a0e9c1d585090fed1abe00a81d1214514ee00a800c88ff1b7c36c85ad07420e3c244848b08fe24dc4468a1b01a606c2068c5bb0b6a13541d284cf05f61b7c36c85bf0b5a0e841cf838f0a7603440d8893705320a7414f8911121220e408981110116003c356c045001903462dd85b509aa0e9436f86d90b7e0e841cf80d1126e0a4c14f891d10720334063800d1fc6004c08a40d18b7616d426a83ad0dbe1b7436c83ed0efa1bc43eb86ad14660a4c14f89b501a2223a356c5bb0b6a16b403984d5074a1b7c36c86d107360e5433d86790cae1ab45148fef0a1e26fc01482d51fb60032356c6db0db20a4c14c829d053e1ab4320889101a226da356c6d907360e5435680d110ca213c3a788408d5b1b641cd839512e6257c3a789448a770eb42d683a1071e1ab429d81b08d5b1b7c36c86d1126e0fb431a877b0faa1ee229dc0b509460eb417d81b90dbe1b7436d86d90da20fb43bb877b0efa1bd437786f10f2e1c243dc87d701fa18d44468a35146628a443580d30cf612ac35686af143628bc2bf853a90d702d417d81b90dbe1b6436887090ec203f41c2888d06be03444d847f38dbe1b740e585f48fbb087c0ea4751a13e00323a7c1cb05a91cfe36e86db0c991cc61da84d48e5701ec00646e98cf618ec26a42338b760e841cd816a814f0a7c24680fe811f023c36c86dd13b21b7c36d85bb0b6a185411980a70a2e14644e689c3076a1332373c29f091a18d21c1c33d0d65029e11986df0db6023c30a86170db216d41d083950dce0e0c47980a703290e0e36c86dd13b21b7c4eb86db13b61b442dd83a10736159c1a186b30dc21f9c1c1830106061bb44a588bd0f6e05ac31a805d0912270a373c6d90dba276436d89db0b7616d431d863f1fe91b861a185670cf61acc3e886318fd21f9a119c6df0db6023c30a86170db21b744ec89d713b61b442da83a1072a18c44a58301053a1b9c119867b0fa21f4c37686ef0fce1ee431a85a1091a1acc4358343013e4272119c6e1038a1b7c36d808f0c2a185c36c86dd13b21fcc2dd83a10736146428d89c3117a05ac84f8053001a024c15e823321311b8637386d90dbe275c318894b053a1b744ec83010da216ec1d0839b0dc219ec2d1851b0c6a22f43dc816b0dde00cc39e82028dcf1b6c36c86dd13b218f44ed46e39fbe17ba370c6d90dbe275c14e86dd13b20c0436d808f0c2a185c36885bf07420e7c3e987d70dde1bc43dc873f0c6a080c246803310d6027c08a46318dbe1b6c0478617047e1b643f986dd03f21b8c326864f0b96131c15f81cb057a0c642ec85d50dc20e7c1cd8395071e2cb45a386e90c622d22370c1c90e561b8439885d103c22d4a371c6d90dba27640fc86db011e276c3f985cb057a0c6431e85d90baa2d945ec86e917b618c60f087330e6e1b8c37387dd0f921a5c332853309ae12c21c0c5e70b95023e3a8874f0dba1b6c2fd86310c9a18ec2e286d90bf21b7c2dd85b50bde17b41c084cd08a2187404789c4870301fc31d86d90fe6131c15e806d0702012402ac05500190e0636c86dd13b21b6c4ed86d10b7e16ec1d0839b02d6101c45e81b90606146c33d87d10fa61bb4377871d0fce1ee41c0817111e61fae2b3834303150e0636c86df13ae1b6c4ed87f30da22754258855d07a21acc4e58381090218d23a8c5fb21321d3e36c86dd13b21b6c4ed863d124e071436c86df13ae1b6c4ed86d100fe09844b082990682091c3a787510dda1bc43db87eb0d66168431a4927924e17e42e286d90dba1b7c4eb86db13b61b442df85b507420e540ca88f30ace0d0c35987e70dda1edc84b864d1f62419c30e89c5039612144a5829d0c69249e36c86dd13b21b6c4ed89b90c9e190484b807f0db21b744ec86df13ae)) (q (ReplayFast.packedGroup 6 0x5b43f588fe86730d7c36c86dd0dbe28cc84d88c9060606e436d8a350da20ad40f289ed13620ce41ad838505220a3c446809712d51b8e00b800f0dbe1b74371472394da2eba1afc0df0dbe1b643fd835f21151c2e37688fc88bf0e6c1ca82d486bf1b7c36e85bf0b760e7c1cd8015001e005c1118961080e0b162eb85ee81f3135416a8a21127226fa06fc6d90dbe1fec00380df008a00a40128027019a033c4d88a1b01f22c4c5838b1f1f16116458b86010472027c21240f98db21b7c06f909b119201140658937019e286c2c280cd13620d8c0148027004a02d436e8a330606146c0dc86d1214e195c1af8678808b1b7436f85bf07420e7c0898047008a17d206fc6d90dbe0e7c1c7888d0e7a037c019801d003e008c010804913f2122c07c828b136103e636c86df0b5a0e3c1d081b1126e1b74519909b11920c0c28d81b900fe1b4414880b701fe2a9c38490a70dde195c83640df8db21b7c446909b1192249c06f89f9006e03e45218a5d0dbe1b642df85ad08f229a42308a1a81f31b7c36e8025004e292c85385d50bd9037e39e86d90dbe223436e8a3321362324181851b03721b6c51a86d10736117c05a8025004e037c50d8483058a26c406d89370b0a03e41be829712d641dc4df86410cf60d7e0cf87ce81f31b6436e86df1466426c46483030a3606e403f86d107360e3c07d87090e161bbc1b080f8858b1b6436e86df1466426c46483030a3606e403f86d107360e3c14880fb0e121c2c377835f01f31f4c04786790cae0be206fc45f004e02d439e86d90dbe426c464888d124e0b1436e8a330606146c0dc807f0db628d436885bb01ba037c49b89b106c60a4438580fb01f2167c24381570eee0684835872314421bd431f87cf0cf51c2e36c86dd0dbe28cc181851b03721b6c51a86d107361c2438586ef0de21f4c3b1867b070a19041a089bf20ee25aa22fc6d90dbe426c464888d124e16ec2df8407213a41c439e86d90dbe223436e8a332136232428d81b900fe1b6c51a86d1143642ac4d880bb05222b1c55d80fb08be11643858abf0de210fc3d087770aca1692855c39f071e42960f3828a924f001c00086df0db21b742d683a1071e00b401481b1126e175c85285ed1452416c0988a1b01722a9a39ec6d90dbe22340038001213623240dc807f12a200d414d892712c21cf4377870901fe03e424180b51436416c84e473d853600d436c86dd0dbe28cc181851b03721b4438a873d0fa6057409490a9040219e40ed8657214d42a600380010dbe1b642d683a1071e416c0148a1b148606c405c8936924f1b6436f888d12a20a6c84d88c9006a1b7451983030a3606e403f86d1003a007c0118021124e03fc38486ef0e2a1f4c854815c924f1b6436f85bf0b5a120c23c8a1a858b1b6436f888d000e000436e8a3321362324181851b03721b441628927090e120c2458777143627e482d90ad12a200d40af8a470e2e007c01090aaa15b000436f86d9000e416c36d8a350dba28cc2dd804920d6288431f864d15f50b1636c86dd0dbe28cc84d88c90606146c0dc86d105220a6c14b89b112a225ac0f382c502be291c38b801f004642ae3798ad70fb242a685386570cf1249e36c86df111a001c00086dd1466426c46483030a3601fc36d8a350b7616d41cf839b215200cc01b803513f225448568223058a02b4493863b0c7e1cc451049279f922bea162c03307360e7c36c86df006a25448568223038a1b7451983030a361b6c51a86d1215641dc4df8641124e0b12856c6df0db216b41d0838f004e00ac0f38aa3036226c405b8936a1571b6c36c86df146a0e6c1a1833d067223fc4df89ed20ee05b401381e7126e2a8c05b89b0a15306e40af80ff0e2a1f5438450a78dbe1b642dd85ad07360e3c28782f9145204cc04750a58dbe1b642df83a1073e0f6c01183d71436044c4fc888d006e02e4521509d8db21b7c2df839f0742044c44685bb0b5a120c2458487143627e43bb8473087e101a84dd09f1fea426636f86d90ff6422a84bc27116c53fd62dd83a10736003c0b54fef87420e6c2dd81669fc316fc2da807b08a53f7626f8a289f631f643d28716973f0a4c31a4b6596ae2dd41378bac96932dc45cc826f16a529b653583eb173d28ae03b8027001906361a1818c88fb1b7c36c848508fa286a1c1c6410705280e36f86db0c2d22f636f86dd117928062e285ec8f371fbc3cd413b8b7616b41d0839b071e04ec81a801d0361067e37a8723033d27663da87ef8fde1c8a4ebc15f10fa06323e1c7df0f85273636e86d91399275636e86d90bb619b24e6c5050cd5022e045800c9397045444649c58dba1b6c36c8a370cba28b24e1c9b70c46287a4dec39f07360e541c780210056411a4dcc94b0dbe1b742dd85bf1fb9258636f86dd0be9252e36f86dd0b7e16ec1cf839b0446101c2ec85ec927319047f049358c820cf416189278cf61d543f487d0924310141df49118dbe1b742ec82150bdd242636888fd8fa219ea479c5bf07420e7c02d811490831b7c36e85d9041617ba3bbc77710821b6c36f861d0dba0bec0e588d78c2a17142f7477790821ddc36d86df0c3a1b6436e8a03140a26f4357864105f6094c0eb820b17a62e1436c839f071e0a145b2826f131d0bee36d86df05f6187243ec71d0fd21c4a420c6dd0db2280c36d8a0510fa) (ReplayFast.packedGroup 6 0x1dda161c6d90dbe0e7c1c78395073604a482388c90b7e0e8406f8115111a16ec2d689f9006e249c53285091fba29720a0c6d90dbe0e7c1c78395073603640949047119216fc1d080df022a22340708a2f0aa606144fc8961006e28fc040808312d61ddc0e68141149e174452c41858b7616d41dc84cc81c301ec06c81290db61b6436f8a35068606143fd86dd14661b442dd85ad07420e7c1cd8395071e14cc245859d0b3e15fc2c0857d143624dc51481b1016a034c07080dd08d622344d885090a1e0a4432b8181001a12bc374904711920c0c2ea86790cda1f4415a86ed137e1d54320812105851ba606c8129036e1b6436e86df14661b442dd85b507420e6c019801301fa059c26a8709119218ec37783030fa619da245c53300f606140c0853300f6036409480df0dbe1b643fd86db0b7616d41d0839f07360e541968167091623240918a210bf2109c21e84d51f923fc209dc5ad02520e3c1d081b10dbe1b7436c85bb027600a401388c90a1219ac853448b81b204a406f86df0db216ec1d0839b02ce29cc46486d90dba1b7c51983030a361b6c51a83430ace06dc06f86d10b7e0e841cf81890e3a1bb4389879d02be169401980f71395120e06c81291fdd0df60b388c8853712ac26641418dbe1b6400983b7077627e4510814105350d661ca839f04ca08c636f86db0c3903ce2ea85ca81b31b6c36c86df146a0d0c2b386dd14661b441cd839501b21bb43f380f307061acc3fb89be81e7036437687e70f1a1b6c36c86df146a0d0c2b380df0ff61b7451986d10b7e16ec2da85ad07420e7c079801104621acc31d863f14420d643bb86150bf213541d683f508e211f4219836381062234088804721050d6636f86d90db628d436e8a330686036437687e70ace1b44359863f144218ec11885bb0b6a1cc2118c0f3043e25820c6c6df0db203bc040896b0022072c031909f00d103ce06c86ed0e3a1b6c36c86df146a159c0db80df0dba28cc2df83a1073e045444683590c7619044df8231031a02044b581cb12c21b6436f80d90dda0a5c0798a2084631b7c36c8297144216fc1cf83a101be0454446878d0db628d42b385bb0b6a08c426a83ad076a1ddc041848708650d6636f86d901b21bb43f386db146a0d0c2b386d10d6508c636c86df07420e6c2dd816b119204844df85bf073e037c08a888d13f2258411881cb010225aa14dc6d90dbe16fc1cf83a101be045444685bb073605ac523803711910a5e36c86df0fce1b6c51a83430ace1b7451986d10c7e1aca0a0c6df0db216ec1d0839b02460502118c6d90dbe16fc1cf83a101be045444685bb073628fc01b814182d62322079c6d90dbe16fc1cf83a101be045444680d90dda1c7436d8a350686159c0db80f3076a1ddc041818a81e716ec2da8fc909a9036636d86d90dbe28d41a181b701be1b7451986d10b7e16ec2da83a1073e1c4c3e880f3137e0364464851b060605740ad803302460454510888d006a00dc4a889f9027a07140e5896b01021ba414b83ad076a1ddc2438752827b1b441cd8395027903662dd83a10736059c06f86d90dba1b7c2df83a1073e0364446811500ae01642fa40d98db21b7436f8a33028228a406c83010536254206cc6d90dbe03cc4df814114521d7c0db86db0db21b7c51a83430da21f4436e8a330a2a08c41c2879d0b760e841cd839502d60a6c06c8011027b0b5431d867a81b3427c1d0839b0b7605ac07786d90dbe1fec031800d0db21b7436f8a330a2a1b6c51a8567036e037c36885bf0b5a04f449b858306c616944d8848709061ddc50d8fe101b2105c1fa8472827b1b7c36c813d011e0d640b989ec85370e841cd85bb02d6427c36c86dd0dbe28cc28a879d0db628d42b381b70ff61b4402e805113f2122c2d290750b0628bc49b8175001908c606f86df0db21fec2dd83a107360a6c14b829112a225ac4d89049046205ac028875082831b6436f875f0db628d41a181b70dba28cc368813f0286050449b808f05fa0d841c286d90dbe03cc4df86dd0b760e841cd816b06fa1bd444680570be91bd606f86df0db21fec14d8297052225444b589b100a24124118800c86fb1b7c36c805900ba223414d895081e71d7c39287130db61b6436f8a35068606dc06f86dd14661b442df83a1073e0bfc1af88c90dea167428a8519145227e47f7813f028624dc0478361070a068405a8111111a1cf436f86d90b760e6c1be829b01e625440d0805d126e04fc81a473d8db21b7c36e8a330dea14644fc851514521674389835f11920bfc3af87250db628d41a181b701be1b4453b813f028624dc0478361070a068414d80f512a2017451f46f58db21b7c36e8a3305fe1b6c51a864112111b8e368867a86bf0bfc0db851b0242056a07cc6dd0db21774177866c81bf03e406f9098867306e44eb42db8dba1b6c263864c81f31b6436e86df1466426c4648015002e03e431d83030a361b44371867b0fa61bbc3b087cf0dea1d5c357873d126e0d7c0ed8339011e04bc1b082da81f31b6c36c86df146a1b7451985bb0b6a0e6c1ca80f88e7b01b406f86d90dbe1fec0068017002a426c46486db146a1b7451985bb0b6a0e6c1ca80f90d5e18ec36c86dd0dbe28cc84d88c90606146c36886e30cf61f443e986ed0dde1c743b08339057a1b6436f909b119206e403f86db146a))) (q (q (ReplayFast.packedGroup 6 0x18ca1acc6db0db21ff40368750866f0e5404886df0dba17d410f86db030a1b643fe839f066e232c3a888bd00f2099219bc0910dbe1b742fa821f0db61b644fd8185006618ec51b87fd008e1b441d085bf0b6a0e7c0aa830300c2145c08883ad001a01d403b845306b10616048863b0db61b6436e8a37008e1b7c368833713f617d428c8051009a232c448830303090cde36d86d90c761b7451b80470da2014c02788cb11220c0c28d81858cf61f4c3ea81338f721b9a048c6db0dba0e842df85bb0b6a0e7c1cd816b0b3e04cc048840701b20b1419b801504460bb4326815109f61332048c6db0db21b7451b83a1073616ec0b588cb0a360c0c31d86d10cf61f643d28717037204cc094815d0b3e16fc2da839f072a061404883b5066e065408a890311220d7c01a89c112a6038411843378db61b643fe908a81231b6c36c87fd0b3e0614368863b07420e6c2dd816b11961b7451b8133025211fc2da839514460f0c0918903032a02441be41338b3e16fc2dd86770266101c0c2c3b90e7d04ce33b859f0db61b6436e8a370c760e841cd85bb02d6232c18186d10a3619ec3e987d50ec21e7c0dc8047073e036416280150d5e088c07c864d030a156c09989db056a07944f889b705260d6c1c28337066a240c050896c8ab7011c36d86d90da20f442558a1f146212042bf85a50abe156c48180a3140919de36d86d90ffa19dc84580d88cef167c36d86d90dba28dc31d83a1073616ec0b588cb06061b4428d867b0fa61f543dc80470dbe16fc2d6838f080e0b6c284864d076a2814242866f0266276c17c85d90bde07945cf89b68cdf1b7436c85d50cd5167e36e839b0dbe0e7c2fa85ed0bb23f24111459d8a1e04ca2bec3010606254c02e88ca8a2f122428c879689cb088c162448b8cde04ca23ec13313b50bee27d814c81b30bec11883a701b211f41bec6dd0db60df43264483874e004c1fa83be88fb16fc2da84530bf2280a099c6db0db227140998a2c85f703641d3839f072a0bec23e826488ff06e4181851b02b63ec433d43e7874e175c1f342c58dbe1b7416242fb81b20e9c17d847d801a0744357413382662c9a17dc3950b6a0e840ca83a705f6182c82183a7073e0e6c1c7832d0b9605ec15e823d0bb60be40d1828a86fb0eec0064363874e175c82043438bf60b0e1d385d70b950a5e2e88a7a831b0e9c7cc41418dbe1b6c2fd861682770c04810863481ef3f2413240d98dbe1b7436d807901b21abc30e904911ad037e06f8827010e213a06fc083010a239206cc07b00f216fc03980030dbe1b7436d80d920ce03dc30b80df0c9d03de1d385bf0b5a171423b83e281bf0e7c1ca87f304c903662da85bf08a603461d383f30781011e36f86d90b6a0e841ca80df008e065447f404781be1b6436f85bf07420e7c1cd8395071e03640948047022a411c44688c901a21ddc0418a3f02ae29ca070d07b2091034636c86dd0dbe28cc1cf838f072a0e6c06c8129008e411c46485bf0742037c08a888d01c21b6c51a80d101ee18fc3208a21137e419c4fc8961006e28fc040874f12d503de36c86dd0dbe28cc1cf838f072a0e6c06c8129008e411c46483030a361b6c51a86d10dc103462df80df01c216d422986d90dba1b7c519839f071e0e541cd80d90252011c82388c90606146c1d08115111a1b6c51a83430ace06dc36885bb0b5a18ec16d86b30fce1bb43ce87d10cee195c2858a2909c213945498a6501ee1692023c6db0db21b7c51a86dd14661b4424188c90a360c0c023863b0dc1011e0db86db0db21b7c51a8567068600cc09d8a21008e062c06f87fb0b7e16ec2da83a1073e135400980d10eee0d8c1df40d18db61b6436f8a350ace0d0c019813b1442120c46486dd1466146c18181410b7616d409089bf07360e5426a801305aa06dc023818b01be1fec2df83a1073e0ed40c6888d0222031600e9082808f1b6436f80330276288424188c90db628d42b383430dba28cc28d8303028204844df80d902521b442dd85b50e3a1c8437686f30ef21fb414b863b099e13541d680470eee0ed44fc80d10d620ad44f68691145e12ac514813108fe0fb2023c6db0db21b7c51a8567006604ec510848311921b74519851b0b7616d414b863b09aa004c1d6871f0de21e3c38e86ed0f3a03840db80df0ff61b442df85ad07420e7c21583bf07ea0b0c041888d0222011c238800d143611f406285a50b0a24da161c5bf0b5a10cc238847c852f1c7437687d10db21b7c24188c90dba28cc28d83030dc505060db814082771b6436e86df14661b6c51a80d902520d0c2b385bb07420e6c14b40e181b204a436d86d90dbe28d41a185670dba28cc2dd83a1073604ec01980e114420a5e1be8517036e0c0c091814182be21f40c440e182761b7c36c80e1145e154c03d80d90b7616d426681290dbe1b643fd85bb0b5a0e841cd838f0026003400e80230362142449b8a2902620df209dc6df0db2050409d8a2082831b6436e86df14660e7c1c7839507360364094904711920c0c28d86db146a1b4431f870b052d04ee36c86df073e0e3c1ca839b01b204a482388c90b7e0e8406f8115111a0384517855300f61fec2dd85ad02820034161848b006a254449385e70a1204ec5148131126d122e36c86df0b7e0e7c1d080df022a223406c81290b7628fc854808320d6) (ReplayFast.packedGroup 6 0x123414f81bb006e03fc1f6870f0ece1dfa100c6d90db60e841cd85bb02d6232c04885bf0b6a101c26a89fb144600dc0918a4681f7024436d86d90b7e16ec00b8015080e0a6439189fa814f011436d86d90ffa01b400680a301420d6c4b6409f81221b6c36c839b072a240c0918121144627041da82d5039602ca02ec0910db61b641d085b507360e540ca82d5120604844e040598db61b6436e8a3701f615f407d8337080a0d6436c86db00b2224401980a70f821d9c3a187bb0f7a1f5c36e8a370da2027c4a9805d043e232c28d82990cf5029e02386d10c69027e10081db0199016607d8405066e00cc04886db0db21b7451b83a10b7e0e7c088805b00b201fc4a988cb060206e428d809f014e288c1ad896d0136240c091833902be0cec38b89c10f4a117c3a081c504050d6e36d86df047e1872053c0910b7616d426a409f8db61b6436e8a370a3601fc04885bb0b6a027c04e896d12060cfc05383398246158c19c43598066024436d86d90dba28dc02383a10b7e16ec2da839f0b461684246848511222814088805b00b2027c04e807f12a6232c4b6890306020cfc19c8123014d0cde02386db0db20a7414f895300b62242160c6db0db216fc2d6846108f2287a0aec0910db61b642dd85b5075a12f405340fb8db21b6c07d88cb0dba1b7c2fa821500ae2244066c5bf0b5a0e7c1c780cc81f703ec09486db0db21b7451b89fb0a32011c24480330dbe1b440dc830302ba1c5c38c87a50ece1f643bf867b07da0eb42fa821f0533024436d86d90dba28dc2dd85b507360e5416a84d503d727043218a228337154c28340fb8db21b6c7f788cb13f600cc36f86dd0bea087c07d86db0db21b7451b83030122011c36885bb0b6a0e6c1ca82d51382066c28b8afb075a049405340fb8db21b6c7f788cb0b5a0e3c1d081b1127627ec019809105322c0c07d8aaa83371b6c36c85ad071e0e840d8893b05822b5c55180fb833606d436d86d90dba28dc28c80470912024436885bb0b6a16b41818131145a143c32b86790fa61f5c3ec87d50f7a1e943cf877d0e2e16941f6815f09760eb4053c4d51445011636d86d90b5a0e3c0538021004616fc1cf80451122033623c828b0199029e36d86d9014e27ec1d085bf0b7616b41cf839b071e044c44880fb005e00b40b481b1119624ec01b8a43016e0a2c4db40fb8db21b6c2df839f0742044c44880a70dbe1b742d6838f0bea11e485280cd8db61b6450f8047136e188c19b40a781f61b6436d80cd11220e7c1c78a1f014e07ac015828b066f1b6c36c8a1f136e02ec56341eb8db61b6450f80a7019a22441d085ad071e06c449d80b9158d061e3df81858f4a1c32066c3a10b7e0e7c3a440a78002001c36d86d9008e1b742dd85ad073e0e3c31189b7051626f40f5802b004200bc46589db205e1672048c6db0db21b7451b80470da218ec048909f119606e4181851b0cf61f4c3ea87090f72029c03f80cd008a224414f848d0c6603fc01b803513f6254c07d8a1f21560cda07dc5bf0b5a0f5423c40cd814e01fc36d86d90dba28dc31d8091213e232c18186d10a3619ec3e987d50f721c240dc8047016a03dc44880cd019e26dc50f82930902188c31940f7853e123407d40a78db61b6436e8a370c76024484f88cb06061b4428d867b0fa61f5438481b9008e0e842dd85b507360e540ca8903014e224414f848d01ee061405a8029004e03ec07e8081010600dc01a896d140a27ec4a9907720d619520c2c0470db21b6c04880a711220a7c36886dd146e18ec84f88cb0606146c33d87d30faa1ee424686330b7e16b41cf838f030a061c016802b08f20a2c4e143378c4626da0c3c18701e22a8c0ab8aa6830f29cc0ab8a76830b1b6436d8091014e224407b8047091a0e542da83a1032a240c36e8a370c76427c46583030da2146c33d87d90f4a1c5c3e987d50f3e06e42d6838f148628fc523815d030e04a42d281b1033624ea07bc047053e1b4436d86d90dba28dc31d8091213e232c181851b0cf61f4c3ea848d0e1206e41d085bf0b5a0e7c1c780330046008400f801d01fa06c423c828b1276287c05e89b6814f0e842df839f022a007408840918c761b6c36c86dd146e1b7c36883a10b7616d42d6839b072a0e3c048803312220cdc1fd80a7032a240c0db80f711960c0c28d867b0fa61f643ea87a50f721c5c0ae8129030a23cc2f785d50a1e0be423e4185808e1b6c36c86d10dce224207bc6db0db20e542da83a1014e065448181b701220cdc0c280330dba1ff42df839f00b22244326800d06b20204041896d140a419c03e80f686b3011c246829f0da203fc38687a50f7e1b9a053c091066e061448880330db61b6436e8a370ffa011c368839f071e01fc05388cb00b20174448895303760a7c246830101fe1c3400687a500de01ac3a087bf050608043199013136d029e03f8091006618ec36d86d90dba28dc02386d103720c0c28d867b0fa61f543848359014e22421acc6db0db21b7451b851b0606024401981b90c761b4433d87d90f4a1c5c0ae8129066e0fec36f83a10b7616b41c7810100b606c42f7893b0baa04c42878a2c866f061404889110c761b6c36c86dd146e011c36f86d10b7e16b41cf838f13f617b424485190bae0cdc1ac88cb00c20c0c080867b08f20a2c3e98a1f136e1f5431182930f72)) (q (ReplayFast.packedGroup 6 0x16864ae861f12ad167e2e286df0db6185c03c84bb00d2171436f86db047e185421585a10b3e103a2d0c4bb08ba116c2eb8bac8b3f1e243cc874b045609c413685d916c516762df85ad08ed12ee03984ba8aff0b5c0f144bb897601ec55f44bb8b8a1b7c36d84bb0c2d15f610481d4897708fc2e286df0db6185421580730975158e80e822c8ac31894311804689772b1c25d840f0ab711642eb8aba897701e403487890f321d2c115848ba0261764557448990aa21dc05e883288fb0cbc35143ed87da20dc05e885c87db02e405d891880d3171436f86db0b7e16b40348615087a2de45c08073156611dc22e845f171a0fb45c282db16fa046457143ed87da1b7436c80450c7a287222fc5c50db61b6435181790d410fb636185d517110f0e4c289f70c4227d21bec91310e101a65b8839f071e175c2ec828517022dd40368a8300d201ec5bc40698dbe16fc2da85ad08121164217847108a627f43bb86211319019e034800100cd0d7e155811086b7103c7e087b086b31634367433792f23f444d0429985d20af41b5814a8527128415981128523123c82e4233892e15ac2e142318dae18ca100c49f022107ae32585730d7d06860df819482d30e8c163826482bf004c490409d82860c2404e415d8a3e164424885c282b7009407141338b4a1e6c0d040ff81fe2184149888c81ff0a7c14889b081fb1b4c2b086450d65027e0388422813b148c0b34091803e0032022c395073616d42dd83a10db21b6c3fe8091008a08c404f807501fa03fc46584d5013a04cc51181951206049c4e082d500221d4207fc0ff0267011407e801d013e01d411880910db61b643fe8afb001a004414c40ff8462024436d86d9074216ec2da839509aa027409940fd8462024436d86d90dba28dc1d085bf0b7616d41cf8395013a045444881bb01fe04a411988cb0606146c07e87d50e2a056c26a8133832a080207fc6d90db616fc1cf83a1013a045444881bb04621b7451b86d10b760e6c0b488cb0606146c07e87d50fa61c5433d80ff13f600dc52c815d02bd03fe2dd85bf04621b7436f84070bae17bc36c86db0b7e0e8404e8231073616ec0b488cb080e011401486dd146e1b4428d830301fa1f543e9867b013e01d43fe813301fe0032099c0290b7e0e7c1d0811500ea16d41cd822304fa039c235845320f503fe04886db0db21b7451b81cf1fb607aa07ec6d90db616fc1cf83a1013a045444880470da204ca04fc0fd013b0cdc022806b0db61b643fe8fa70db61b6404885bb046216d426a8a23066e011403587fd074216fc1cd816b119602744818123001a2b9c5238029080e2bac1f589fa813b024436c86db0b7608c42da84d514461b7451b83590c86270407f8337008a01ac03f87fd0b7e0034014840713f61fcc04f896d112202741ad43598db21b6c1d0839b0b7605ac4658091066e01143fe8a6b15f6055c5918339804a422a19bc231001e005407f40fd8462024436d86d9073e0e5407e83370022099414c896d168a2a6c1218b84866f16d42df8231066e114c022807701fa007436d86d90ffa003219bc6db01fa1b7c1cf83950c3a099430a85c5043e0c0636e86df0bdd03f636c86db01fa28142df839f0742045444881bb0462011405a80470dbe1b441ca838f0c3a1b9c13286150f7e21042fc87a5050a1c344db80f7169210bc5bc8b5b04de2eea07ec5bf073e0e8408a8231008a1b6c36f85b5072a0e3c22980770bf203f4014846b01ce0a144208ff081fb011c36c86db0b7e0e7c1d081151122123414f81bb0462011405a86d10b760e3c20389b913f61b9c42087bf050a1e944db870d16922d941f580fc84630114180807304610c0604886db0db21b7451b83a10b7e16ec2da839f07360e5400980170032065408a82d502d6240c44889c11196048457d8a470c8600dc51183b913f508c636d86d90ffa003436c86db07420e6c02280250b7600740b488cb004e017436f86dd071e08c416b82f90baa17bc2f6866f03f20fa426b8301066e0b04583815714a50cde589815714b90c0656f8aeb05831cec0f042318db21b6c1d0839b008a00942dd801d02d2232c02e86dd13b6122c36e86d90b7616b43bd850e840709f411e42019446048c48140fb8bb63ed202cc26508a61872022c04500b203ec1fd83f301ff024436d86d9074216ec2da839b072a0b540b5829909aa27044658afb024a288a02ec3f300b903ee02c805d8dbe1b7402e404580b21b6c36c86dd0dbe0e842df839f008a224408983fb00bb175c2f6404580b201741fd805d002203bc022821f00c5017602286db0db21ff402e80cd802a422a04fc6d90db60e841cd85bb02d6232c04886dd146e011c01b80ff14d60574523405d8db21b6c1d0839b0b7605ac46581c500b202442da8395032a03ec48181230242288c4e084d500ba02044b681cb058901761d686db0db21b7451b804707360e3c51f80ff006a27ec4a983b5209608c202cc6db0db20e842df85bb073e0e6c02c81131122027c0b588cb01f6017436c86db0b7e0e7c1d080590226224442080cc81f729cc52380f11545029e21f80710155027e36d86d9014e240c03f85bf073e0e8402c811311221b7451b80470b760e6c0b588cb01f608041d680ff13f6080c01a8953013e2a8c57582c115e9080e02c8a4314ba0b0453440ff8a36) (q (ReplayFast.packedGroup 6 0x13665d9874f17b9066e2ea819a896716b42df8139016a11e403485c70b8a1b6c36c842905fa26744cd89951f3a1a345ed42fd8ea61bb45d6419b827202d42e286db0db216fc2dd85ad073e0e3c28384b317622da45e7871d050611e45ea8461033e13640cd86db02722e24136899b0dba266436c899d0da22f74347868d12fe40444ca81710e8e23ac3ef87331fce18f417e86e08c7f1b6c36c8a0f141a1a3c19689dc896716ec2d68507027202d42e286df0db60e7c1c7871d05061d9c13482d709661c843af87611fce1ccc3ef87471f9e08aa259c26905ae16b42df8139016a11e403485c70b8a1b7c36e86db0db2264c4cf89a51346268430f8b63175a2f2c0f1845b0e722eec3cc84290f2a14cc25484b30c7e19345e947678ece09b413a8b808ecf425c5a74763874216ec1cd8001002205ac0a6476196ae13745af475f96fa13745ba4757879e1d563b687468ea711742308ba68ea32d5c16c8b128e3b04e405a871c8e9f13745e847498b5a16fc05a847917ae2eb45dd872108b61d22390cbad09ba2f2a376c45b177504e62ec81388ab7053437680e2827304e439085d50ab51d361e7862b0c8a1dba1e1c6df0db20f0a3a4c6db0db22834507868d140d1d0e7fd81e28cf71b6c36c867b0cee27ac34689e88e831c541e746798dde1dba322c7c70f55156e19686790c8a156c391c41520f5156e03485c70b8a1b7c36e86db0b7e16d41cd8395071e08ec15e82bb05f20094006872303a2185422983bb0ab51cf639e8b388e771cec596473d8ba22e4239dc5d116a51cc62e88b468e47171c034800d073e0e6c7f1800f002a088c7ef467b8db61b6433d89e68e4304e438ec0690b8a0e7c1c7871985161c5e196823c8ddb3fd41d085bf073e1bb2384c0250e111c563b7870b8d861bbe3e387ab0c591b16362870b17611b1636286ee8e2728744cc8621142d067e36f86d9033e264a387c24304591c364e3865b14151c2e5d484e116251b1626e84e71635188e1768152827304e422bc5c50db21b6c0cdc3310d4504e61cf838f0272066c55986230bbe0a1422b46238baa17645c08b8d17121b0c5ba86d9073e0e6c1ca838f050a40f438586c505ae1bc45be84dd0c451b1604782d90d8a2c2a385c0690b7616b426b850f004a1b1416b81470cca03b43e584550d61066e2ec819a8ddf2f3c26f8b268c47011c4d286650c461f2c358c773079d156e32682d48337175c0cd44578bb601a42e385c508d600a42ad8428833717541cf838f050a04e403485c7074216fc2dd85ad0736066c17c8457034600940ad800d0d62141c377814c8d63154c840445780d2171c2e286d90b7e16ec2d68ad3158e2abc5688479157609bc36184290aa62b0c28384dd1349066e1cf838f050a04e42dd85ad08ae066c362850f0e161ac41348b270de2046c5e746f18b8e154c25846b18b5a16ec28785c70db21ac45b2856104de1b0c58386f109ce283c20a84b102363e12385c5ad0b76143c36d8bad16c62f5458f84e705b2023c4e9868d139e154c08d8bca8d8b01a4362419b80d2171c2e285bf0b7616b45638aaf15a211e41378269033610a222bc0690b7616b4569845717ba09a428786c583460094362815a8e13068c0a946f58e9a1a5c3ae87e48de71b0c3168f9f0f551bc62e286df0db61852377cff50ddb012c08a413982722acc2ec85d500d2175c5c4839f071e0a141cd8395207a2e045bc85bf0b7616b45ba847108b21ba4585850f05f20b6427389c68d8b171c034800d074216ec1cd814b009605aa09cc139157e17642ea8bbb16b609bc1cf838f050a01a45e185d70b7e16ec2d6839b071e11c4374850f05f209a209cc5d502711a464c0868f135d197636d86d90c6726744cd848b8d1e1a34805445797ae09bc5b641398bb204e219bc6c30c5909a636e86d904d1067e5078621141104e624580690dba1b642df85bb0b5a0e7c1cd838f050a1a442eb84710dd2143c17c819f027209a619b82690cb619644bb42698db21b7419b808f0cba269209cc39b071e01a437482f90b5a16ec28786db0db23f945938975133a266c4c9868d027219e44ca81771229067e1cd838f00d20e7c14286e905f216b42dd850f0db21ac45b28679033e09bc2b086c3160e139c507419f8dbe1b6c3688a3b16c62c7c134826b05b2139c04789d113a6271c362868d08ae273c31981770f6a067c49246e9804a068c07646e38f0618b4359c7df0f511ac65ea826f16d11a4636e86d90b7e16b45eb8b6d17ba09bc2eb84711766424c4cc899d0cb619642ced00303c5156e03480ed02ee19e2245c39f071e2b4c2ce8ac715a20a24361848b0db2156c4ce467b944a1a3c513467980d2171c1d085b507360e541c782bd05f200940d1800d01ca40040bd46778d261a44022464580d20e6c1c782bd0306068c17c459f82ea28543478a128977158436c90150d1e285222fc5c7002e0efa0bac6db0db2277c4f2868d13c501a622f807900d2167c03d8bbb097609c45e380b50b3a0e7c1d085bf00da04441c782890b8a1b7c36d86d90b6a185422981750baa2f0c361899d10c20b6c05c817312390b6e36c804513561a444c1417580f62f1c05a839f074216fc03681110dbe1b6c2da85ad02f215640ba82db177e1914321899b0d1e25fa322c6dd0db2011431e89b48c87187c42f80b91235) (ReplayFast.packedGroup 6 0x1f8e136822a8fc307e40ea47df88b63ee4207457980e6068c0ad4325864a0aea1abc57906ae06823ecc20503e51f56227905e8fa70dc40d847d181e202223e7c2d721291f2603981a30742039413d81148f8f0bb415e47c185da42523dec06d002e0e9400647b5859e1e923d3c01920bd033601683a701991e9619882ba8f4300640ec479d80e63eaa3ccc40f0eff0fa421583be8c870fd401180608b4b116c1e7423184620a7646285a481af0eac06b413b853a04ea0b4c34d02d1189631286428da71b4c49a46e18da61b8236ac45520fd145e36a85168ecb226c450475d80f61dfa1c1c6d5070506de02a8b64831706dc0c54189836e062231ac6d70c691ca63d287288df71d7437d46ff8f321bfa37cc7990df104763f4811c8eb31fa43ac45d38f4e174a2d2c7a10b491c463ce85a4870b1d941c2411d8e2204721e0c3a51fc506760da819c8523162c14843598db20d620f5c6db03d50d7e0e1835e8403070c10040a7802e029a19ec0190781027e1d4809e81fb0cf407e40f7837603da373c6d70dcd1eae00a90a28ea300b4843474980d22732391c3a520c91c66292906a8e1b0c3483b46e9802a407a367c561202904560e18114821f070c087410d83860432089c1c302250efe1d283be8223070c0884425875210920d8c1bd036112b61d584ac877b0e941de43e5874e0f921f0c3a707c10f8e1d383e2895f0eac25744b1875612c2210c3a9084110a61d4842882d707040b54165838205920b3c1c102cd108e1d48422884f0ea421346cd8bf23fa2365c6d90d9d1a2636e86888d931b6436646c78db21b2a362c6d90d911afe36c86c68cf71b6c35f463d80de1ef2149c1c30525057e1d2815e813b070404e459f80aa2dd226cc191030111ee0d180e488eb00a4839445780d6040405643b7834642421d0c0730dd10c0626e85391f750a3623d85ab08e90a1e143838b051909a642080690dbe1b742f789111295080e2d685bf08f22f5456382fd0cbd066e13a899c832b197c2b0826880ab17ec3e0805481b7197c5ec85cf168d01560cd84570b7e16b402a8195075201f4300820308f219ea02ac39f071e065403e86010e3201545d98bad17621b0c18081950c02036c1d0430197620e6c1c782f90ea2023a0cac05517662eb45d886c30b7616b42838ba900d21b7c36e86db0db216fc2da8471174e15643868539144e2aec3fc86c500ea009400683010bda0edc83c405588ae015426c86010b3e065202ac5bf0b5a1364300847100d21b7436f85ef0bda172436c85bb00ea18f4335866d0a12051c0a4805501ca0034203801711e518f603a85bf0b5a1364300847100d21b7436f85ef0bda17240ca8841122209f4013863d129506562d685b509b218042ac85c9032918f60738fe311e5136622b84d88743009403e83a9074216fc1cf84250346003418080e501321ed226cc4d90b5a16fc31e84790b3e0ea403e867b884a01a436f86dd0b7e16ec21e85ed1222101a2cfc5ad0b7e11e42dd8507074216d41c785590b3e1eac3dc8bdd0cbe01e419682ed0362060a2cfc5b50b5a15642dd850717aa1d2456344d98c7a0e3c1cf828b09b201f438b44d98c7a0e3c1cf828b0b5a16fc23c85bb0a0e167c5eb84d90f72067a2cfc67b0b3d036e1d48075065a08f411d872301b518f63c7863c876f16fc2dd8055076d080e19682028c7b16d42d685590b7e11c403a85bb0a0e167c33d84d9178e424c196863d0fea036c11d467b8b6a16b42ac85bf08e216ec283867b0dda116419681748ddb2f0c26e8bb68b3f16d42d685590b76141c5eb86ed0b3d1c365d98ba90db216d42d68ba70ab20bf429c8a14840701d4101445780d21b7436c85bb0b5a115a0cdc5ff0335197e32f86dd0db21c323e0c3ab0e39188e01586228f131a5c3f187888f7b17ec12a823a8f772b442738aa68f730bf422c8abe8f6b013408a47af8056054a3d5c5bb0b5a141c33d86c50f530bb4850467b8b6a16b434585590b3f0cb433d417582ea19dc2cf479f808e1b7c36d879e8b3f1b6c36c859e8f3f27843478a18897719dc25d419580f20e842da839f07360e541c7832d057a060c0c082f9028a068c006828b046a02840ca40db8b6a0e54848818101b6003405081a080ab007c02a43b7876e101a3cdc00f21151e5e0348ffc8f2b0b5c26b859c8f1f0ea438ec0690b951c1e3ae87068e0b409c0f1447f8f321c1223ec4e7079d115e7cd866c860301a4180419b8db61b6423e413997122f5413884b280d317642eb81390e3a16b42df80b508f2066c03485c70b8a1dfc22b847e8ef724cc05b88868ef324c405b88848cbf1b7436c865f1f9a023a32fc6590cbe2722399c6c3133911fe2d685bf027202d423c839f071e0a0c3b382fd0baa11fc259cbc317ba19745c4447f8b5a16fc09c80b508f21b744cc819b0db61b441cd838f0cae1dec3bc873305f21e3c4c98129056a050c32784b31f3a25c445984ab08fe04944c8478f8db61b644ce899b12fe1ccc3478b6d0b3a2eca3c6c3a10b7e0e7c089800f02211dfe2a984288efb2ce42e78bae8ef725d43bcc6dd0db2267432d89988cc70f3c33187618ee21d7e3d787c88e9f1ebc3f0419b8bae066a399c6dd0db2267432c8998833717640cd472190c202e448e470d8e1a283a376c72117a918fe05d80bd106918f60cf863f17ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1d24177855905b609bc7c2811b160d1cee3668b710e762e147e485d116611cee36685cd16e11c667e3874a8e27257c36f86dd0db21c4a366c05d009119be3378bcd096e2bea337c4b5097a2bc232fc39f07360e541c790130cbe40f22d0cb8504e22b322cfc1cd05890bf67ec8b3c840717444208b4282731b7c03486dd07a217b2024c1390d9a01245d68b6304062b1c2df85ad08e20e8458f811715e9080e02a82fd0cdd06de03980e6827301244208b4304d2244436686dd0dbe01a42f785ed00aa0e7c1ca813904ca28743de80690dba1b642dd85ad03d200ac336850f040504e636f86db0c3a1c6439f80e18b9e2f4a024c6df00d21b742f683e90d9a16fc2d6847100aa1b6c1cf8395009204e4070884104ca18742d0842b036e12ee22c819e836f167c59c82431515067e803840e81c31b7c03486dd0bda1b3409c819f080a01242f781f907d216fc2d6847100aa1b6c39d81b70e7a12ec1e5876f0eea1e14802840f03c210ac16b861d01c20ae225dc6df0db60e7c1cd8395071e40f453f8a5307961dac3b786f71f421e14020840f082610ac04285330c2a08b42fb84bb16d91cf60db86df00d21b742f683e90bde07e402481390d9a067c202873b00aa16fc2d68471073e0e6c1ca838f0f2e40f432e86ed16d906de36f80690dba17b41f485ef03f2012409c86cd033e101439d85bf0b5a11c437681b68e771b7c36d856108b2167c5ab8a5d1516077c39c87350df23f047d08041045608bc11f80850c2e10442fb867721251bb62fb90308cdf1d9c3cb465f84e209bc55741b78b3e06dc32e8bb2833f1b7436f80690bde17b402a85bf0b76101c10f805882731b7436f80690bde17b436685bf0b5a11c402a8139033e087c7ea84050cbe404c376873c8cbf1b7c03486dd0bda17bc09c819f080a087c39d419f8dbe1b6c2df85bb073e0e6c203822308a2098430e413980921b7436f80690bde16fc2d686cd08e21b6c13484510c2a17dc50e81390b3e2aec5d9875304e2197209cc5bf0b5a11c402a80690dba1b642dd84590f7a07a4015866d0a1e067c32f81390f75012636e86df00d217bc0fc85ed07d216fc2d686cd08e201541cf8395174e2de4337804904ca1ee42b0827104de2afc5ad8fd5004e3f4c53080ef00820f2c37d87748f730e5402a86cd0cde0e7c0248265047e2de45d386dd0dbe01a42f683e90b7e16b423886ed16b609a450e87b90796287e3aa822a943b009c1e046ed8dba1b7c03485ef073e0e6c0ed879704463f543dc40498d9a19bc59e805516f22e9c36e86df00d217bc2f685bf0b5a11c436d85bb0c3a185c2e485f7178e16841218a8f08a209a42038b5b1faa003c024826f0f7225fa2d0c6df0db21682337c05516f22e9c36e86df00d217bc0fc85ed07d21b6c2df85bb1082087c5ad840704de077c39c87350ee63e841e684d71f6618741da866f095a1bb250dc01914230ad40ec49ad8412261a367c6cf0dbe1884346879f12ce28424bfc6db13361b644ce868f0d1a25fc4ca896782f200324afc5610dbe1b7436c89ad0c3e26d202cc6df0db616fc2da839f072a01622d0c9670b42257a4b3c5610dbe1b644b3862112d128662fc8071088a10924c3c02103e50f0e36f86d9078615844c3861f13151b3636685f900aa01a436f86dd0db616fc2dd839f072a17b430b86150bde101c222821f04c9285e2fc8424942b01dc0064a1380320efa506c02f03ed282e1438289005e0a8c0fa4a098a4a14741ef4a07956a2adc2e14a058aaa12ba501c3e90be127f613782cf13f70aec15c831905ae3e524fcc0ed01ca27de152811493eb04645fc49f1863240da4f6ce0f022e36924f5c459081d27a6137901893cf38fc08b8dd493cb385408b8daa93c7052c4f0c52302d5277e08b8e3493bb155425847e1847e1f824edc455079d275e1d5908a93a70eac84149d1859e07624e7c34d05420e8a4e6ca9315220e8a4e5ce37022e37324e4c2cb0649271e72989c5822e37a24e1c75f0e6d270608d8e40937f0b3c0eb499f8bb2267a4dec14b0a46141a4dcc1191b8926de72189b1822e37624d2c4dd0799268e08c8dca9343124c1f1499f841607ca4c9c2cf0571264600a8fa4931b087c1fd85f0930b0fa426b83e4911b22343c5498389ae19924c0cdfd022e364a4bcc6eb0f6525de7e087ca92e3175c1f1496d88b225ae49d8f8c92c3116423e4855880a2152059c267045d02be0598003015d257625784ad09d215224a9c6a70d460dcc1ac495186161a224a5c45b0f331e641e5493b926a104a49cc3f3077d24de08b8d8e926b14cc498c4d70961249e18a86888a9314fc2a485c2924b005c1df49218ae61a9a48dcecb04da353248cc4c70959242608180a89207176410982e303e923fe22c840f0f061db47c648fd823223ce08d8d7891cb1b0433248d7841e07ca465c17d037e06442e148c98d1217d245ec47f0e95228634485ee913700bc3f9489182323652446c6eb0455221e1f783e2910b0fcc1de487d8bae0fcc1f148718232366a42fc11b1bf12176138822a90ab004c830484f8232363a3fec48f077d1fce2eb87f2878f11641e347fb85b2078a394c1191b250e1639483848ff314cc1db47f784da078a3facf9304551fce1f983e48fdb17c42f683150fd7148434447e9863205ea3f3c31920211f9618c82d70579) (ReplayFast.packedGroup 6 0x11402483a700d2172c2fb86cd174617347e48bda808b1b3402d8b9920fa16fc2d6804508ee011c035804900520e9c29d4047809216fc2d6804508ee00a422a86cd00b62e645c08bbb074e1b7c36d85b5152e114c02c842f0c3a08fc81b831900e603dc006404580b601140248af500d228341768117163d011602d80450ece2b1c02480290329011602d8bbb17021b345cc804900d2011422a809717aa011c33b8539045e2f2c3a387511f1e2c7c10187fb16c5011e02d80491702011404b80a10daa10ac22a86d917761a2c03485b50b5a0e6c1c789ab082215643c387510e9e1a5c18c82bd0576062c17c40458db2028436e89b5008a011c02d8bbb170228ec34586cd00921b7c36d86d10b7e16d42d6839f0736267423b802901b226ac20985590f16274c375808f045608bc430823f06820c6418e848d0c3a1eac09d8453128a0aec00780d30445036602485bf0b5a1b64050899d08ee00a436e89b5008e016c5dd8b8114761b3436f86d10a6619dc29b85390a6a08bc5e5874b0962274c7e083d1011e103c4c580ff090a146411840a180b62eec5c086cd1732012436d80a10cba122c06c85330cee14e41178bcb0e9612c47e083d1081e0ebc4c440d98db6016c5dd8b810d9a2e64050848b009216fc2d6865d08ee00a434585b51352156403980fb13a6023c07181a301f102865dd868b009201a42da85ad08aa025c07e80d90ab21d4405080f997aa1b7436d839b071e26cc32d80f881fb2f5403486dd0db60e6c1c7868d0a7226cc5e5865b0ea203e64bd820305f1036636d89a901431a3c36a822f0856407204bc0fb0e922f2c08d8b1e80b71a2c02486df0db616fc2da85ad071e016c3618097005200b4017847701b206c432f80a10c3e18944d78ad10d1a03ec2ac89a681431a2c36d85b50b5a12cc4cd80fb0d1a15644ca409780b601241d385bf0b5a028423b80fd0ac2197c36780f9012d03f6024805b0b7e16b4050847701fa0364361868b0dbe1b6c2da81390c3e26bc34689a70ab205dc07d862515a104e602485bf0b5a028423b805b0d861a2c36683a712fe12cc0dc89d505de0b6a07ec6c30d1616d42d680fd0272187c0ba84b301f6156209cc6df0db61a4207ec5610c421e7a07bc1d1057502863668049074e01a436e86d900e6003404780e7012e04e4335409780b61b0c3668ba1012e005439840978d9a06e4024408f8b7e0e7c07b405b8d9a01242df839f0142025c02d802913a6023c07bc0f700b2004408a40f78dbe1b6c181408f81420124366809700b600a403980e301ce05dc09c84b080b703ec1c7831900d216fc2d684770ea206c402d82b5141a023c06c80f7155e2b4416c8aa681b30e9c2df839f0222044c3c6806d0046003202dc5ad071e06c403485bf073e0e6c15c82d705f200bc0f983e320e6135c06c80f700b6044a07bc6d901ee1c844ce40f78db215843bd40d98dba1b6c2df85bb0b6a16b45598ad1140e19943e28fa1045e173432785a0812f1a2c1c780a1009201a436e86d90b7e16ec2d6839f073604f415a8097005200b4011802f08ee06c481a811305f2197c335899d123a22d443083d701720f0c01b8a42812f16d42d68559008a011c3668049074e1b7c36e86db0db216ec06c80b500e600340dc807f099a195404b8099014603fc07b86350dce168c4448865111e209c09382ff0da503de3df87b7030a18c407b888901fa219204bc07f008a011c36f86db0db218743bb80970aca121407f86350f7e06143c880f7086619bc44441b98dbe1b6c2df85b508a601642cf861c832b01241d38073001a01a42df839f07c606dc16d8143809e045206cc0450d9a012403486d90b7e16ec2da85ad08ee1c4c83981430a160bbc32f82db135625cc4ce845301b219043bb840b177d050e3898045008e1b6436882ed0286051c32f88b5123a26ac4b9899d0372146c2c2855d070612043188710827b16b4366804900d21b7436c85bb141a19b415c81950a1600b416d813d0589065615c86dd00d21b643368049141a1b341d386df0db616fc2da819500520b6c039800d08a601640e8861c85b70e9c1cf839b00da003400a800f09c906562da868b0b5a156436c85bf08ee197c0ca89ab178614e45e740a1857a1a2c3668049074e01a436f86db0b7e16ec2da85ad0e7a0b6c01781f305da0c6c2ac850b20e611dc03982bb001a0604050813c86370b6c176873b03160aea181c097013218720c5c6cd00d2012401781f3027a1b7c36d89d70316028605080a30c39062e3668069009200bc0f9813d00da16b41c7818102f6034c0d8413d8dbe1b6c2df85b508a6412430e40d380d2012401781f3008e1b3436e86db0db20e6c1ca80b513a6073c02c807f1fea0b5432684ab20e6156c069816f031604f444581878dce061c07b418b808a011c36e86d913de2404447831b031504f602280470db2145409e837f0606226440b818b8ace062c37388c50e3d04f61cd839505aa18ec02280470db21b8409e88270fae1d4e46286e68ab701cc0bd809501c50b6e39e873b0d16012403485bf0b6a16b41cd838f05f200b43a9826f05b615643a884fb08ee01cc0d1855b13a51d4e024802d0d9a01a42df85ad16a61d4c3a884fb08ee17440d189d30ec62cb23a9c68b0b6a16b42ac82db076e197a39ec73b0d1601242da85ad01f6)) (q (ReplayFast.packedGroup 6 0x1e3c00d8797000216f40de85b7024604840ab8a75029a135c3d58035129a0b0426684fb15111eae2de81c30b6e21cc43182cf09a91e7e0e181c1129222e401a88668f2f1e3c54280010b7a06f42db81c105ae052c53a815705720b3c3c8c4d5153212f445f404394fa001400085af073206f41c9838d038229c402182d7029629d416c8a9d05720af40e782d50baa03cc33e866d0d3b1a74364404383f2000400181c3037a07043c8880b113a010c0eec267016e038c53740438f1e2a141cc8393073a0e340218a3d00220a5a021c0430fb607723c8c1f90f1e2a1400085bd073206f41c985b7073a0e340e081230242174453d8011039e28f44dd8157099a29d40a684d709f60b04544412580661e3c00085bd0732070c0de81bf0b6e0e740e0881f112a00d446e879104ce1e5c16b81e5044629f40e781dd14e223bc39c8157024a1dcc53a88f9029a133426b84fb079a2a223cbc1c1037e22540de88d10002052c478812f14e91e460df81bd11a2070c40f80010006038c3c8478f8002000c1cc81c3037a06fc1ce81c10032004c00b8a71147a1e3c40f88d1112a055c01a8a7511ba052c11181e502b61e463cb88e68f1f004c00b8a3d071a0e741cc8393003229ec3c881f903fa1e3c53e4791802e29c408f87908f2f02dc53747918026005c538801900020e641ce81c11152088c0c5811714e91e3e00b838d03b6001400085af038217640fa878f05de2a742e58a950d9617dc46186c3153d1e3e538800102ae15223c6c30d060a07d2075c01504c20762074c0e9000e03aa3bec32306051dde03981a3076e1d9e0bd87638ade06823a4c3fb00460f8a39fc05f00ca127c1af473d906a04bc409473b96b20b6458a4731857214461a282bc8a1b14442d4850c8e5b007c0a9445f887e117a390ca010c291c7e2e2871d83ee07d415c82bd06d20a8c18682cd06051c4e292851d07c91c462d385b308ed097612f82590605095e12b825d06051c361b985930cd21b2a0f5c35103d51bd62ec85f08dc317742e546df8dee010236ec02b05e607da36dc4950b1611e236cc5d903e91b5600a844504c202b2331c5ef0cea198a369c209002200842ec899f03ae01a4368c1f506de0c1402246cf81821c0c3b783ca8d9b00040e781f28d5f08e400181d48d231754822468f8b1a1a7c363466f8b120c6c28f851d0679195600c905f084e284c292858b0ad2124418d42338b1208ca128c49b0229025e00a8251012e195433781d88cef01e411d466f868a0a8c18146618aee068232fc575034119760ec830d03a9086e008821b03ad19561288015012e0c340ec4641896212bc28e850e8a2b00bc28a46318022082430f46218ae20c6a30fc1d5069a075a2ffc20b0bb2075400081f48b8700bc839424f8bf6093c1c88387046e08ec001807503aa082c14545bf891e11da2ddc5970d910c4e189814a8b6b008410881ee8b5b177c50645a3842a261a119c51f0465168622e84128b3f1d7c3d6457d8ad6114a2b0c3070ac1159e1b881470b2a06c22b2c45d08261c0406140fb8c0203ea2b0c2a9068e0c0a2aec20b0bb217ca13ec02704f9146e0e181c10042146a2a4ca7d031629d228dc0110a35062e0de81c1031514ee0de81bf065a05ea28dc20900bd09f613e80e28787176c1e14519838606f40e088c7102602e445145158bbe0f8a272c01f211512ce28e84858b220c6a240c51d0956142a23dc4fd0959115e21e8a16886714bc18b816a883310640418087108910664708085103d102e1598114878700b42829072876b10042f943a38b8e17ba1cfc45112490e6e2b58571095d0e5605880ab0556044a1c7c21305ca07d2022c045139d0e0e02288ca86ff01144ae4341808a1522119c04504650576022815c82d301140b4431d808a24a218dc0450b850c0e02283a2849b093411c42ff8832172a17ec55502f90b6e05c80b701a50b162ff8333047509a600c81d484630e9400c800c8407139c16c82c083cf0fa41e541b980e611ea0cac0790305062e176814a830b003c22b41759f821cb20a0c02f03e904f601581f2827700744e941398042003207fc8bd018503ee03e823a81f301f411e40e180e210fc21240db87d2035e22d819e814300bc1f2409784a200540ea4069802215f202ec013077d01563618660808f402420740458142025c023805d00aa01141cf838f050a210417e8097008a0e7c02e8055071e0a1442080a100d21df422c80e1168501a636e80690db21b7c04b85ef008a0e7c02e8055071e0a140f2866d1082011c2df85ad08e20a2405085ed080a036c36e80690db219b401385bf0b7616b428783c10f91028604b805d00aa1b7c03486dd0bda10142f78045073e0e3c05086af0e1a41240f383c10511025e07c8045073e0e3c04b82690509025e07c809710822cd407c8045073e0e3c36d86df0dba01a42f7809703ca210402385bb0b6a0e6c1ca864d099a035c07d85d1160603f608b8ada81f72c3c08b8ae681f317ec02386df0db616fc2da81410c2a095422940d988aa1672069c88d081d028636f86db0c3a0ed439f4097808a0e7c1c78284811f1bd411740478bf21e3a022c0450bf2011a024c27503bd011602483a700d2011402dc5fb0b9501662fd825500de08e2022c0450bee011e02483a70e39011602286cd1746011c2e88b4a808f) (q (ReplayFast.packedGroup 6 0x58a523d02d0795290e2ab84288e9b09c4230874c947f04040544a3b87d60f2a51bc5a70b6611c251aca3100bd28ce26e83ce9463058c0b3852d00c510e603884390636118c2124a2f88d210e2149c61d052602b2516c1bf038602a2503c34f069a281c1c8834f069a044c0544a298a3a1352513c2ef03e128961b782bc94470bc484a4a2186de0112506c5b90a1d0dde1bb866c940f02c424d80a888870d9c18144398872110a444c3eb07991a6e34d834b0cf51216214888909090c4e01582e3062607d2500c5a70b5213524fdc5b30b7213524f7c02103e90d4e05583530159275625684b10ad21352050c4e907f202824e7c3770d9126ee14481f284c711cc2c585910961096e131825b060526d617682b893670bbc15c49af84de350a4d5c02d07f213bc1f249a98ad215c421349a789da12b24cac4550e9112ce2598428931b14cc258498b80460fec1f24989865a0aea269c1fd17d5134626985b109a1110e221831a92ff115450c495d84de27ea36bc02b12b90a7636b829c8efb0d9c3be455b8002156a1c1c06d070519be1d2866e812f0da404b46558caa10924a3c48f128d204e21e881289cb003c27242378bf608da460c5d5118122fe2ea88be911f17e444748278802209a41ac07110691b5603886d489031624240438f8baa0e3a13ec07504f9065619681948e2f01e438b497b8bae26323aec3ab0eb924a601589288d3f0db434f429b805a0a6a2e1c5df0b851d262eb87488143177c05046d38a361b4a29dc0790a75102e250840a8d1f0db434740f98c0203e2481c02b120525ce0ea8003047525be1d3904292bf0b4c0e9495d85da25743c682b892bb0bb44a6c2b9057a25261a282d4928f12441df494588c209d42ce492f86422112494c5dd05ee07da492c2f10571247e2b6867a923b005413081d48d3f1a7c488c58d0d91233e0ed81bd037e0e741c680b504ea0a2c467429d891a0a74373423784a608da483c1bd038200040a6490180e2109a471c1c3037e213404188e291f306f40df817e91e30e9c02d48ef874e176c2e54883838606f44978883016e2652473c4f9096123162d7838d0d9118d6462863491c30ea42fc903a91bb1b0c33248d18bf201c422284269197131c25747598e4a1d6418f48c7843e017a461c01913a1230633e85ec917f19f42f748b988ba09c40694669857a19a425848b7860a0be2454c5330851228e19182ba818b171c062489d861e14a40b5489984e218aa44ac4c909960c6a447c43d084d22361f2849120e5222e1aa82a104c903fe07f822e9113109c247842890eb19ec1a5887385960aea433c003211903ee19680fa90cb0b3c32948638aa612c2422c27f04f20c0a3eac0170fa9210615d8305057920d621f84228ac30d9c0ec856103ad12ce247839b096212cc2574827897e418219ec3a50679207e19582eb0579205e0078fa89027115c2c584269017175c1f985f08fdf082c0fa47db8ba22d023cfc79f171d1f5e2e68ac88f93070c0de839d071a03a4072802705091efe0a5814f005a141a3ddc5cd16191ee60e181bd201d1ede1f480608f570fac3cfc5d1166d1e5e1f580428f1f174459d473d8ba22cba38dc5d116a10bee52481fd16010a6e0de81c105f5062633e864e824f2dcc1f58a54824306240ce87ef0e35010e0e181bd037e070400180010f1e010c00a8121103e202c093812310e61cf414d817c8e7b070c0de88310382202c0a6887502622c042e88b0c824f010c00a878f15ca0e4c1cc839d071a049a090c043002a1e3c1cc8393073a0e340908ae5024f174456d412180861e3c09081bd037e000c0bd8003000200540de81bf02fa1cf409381170ba22c023c8c5d114991cf614b8549024e045c5864127838206fc44a81bd029a052c14d88bf024e0ad445b4549837a06fc0bd4297837a1eda090c043001e00543c78001037a07040908a5702ae00d4586814d02960b5c0c584d714ae055c58685bd073206fc2db839d16a2088c16088dd171e048c27d84cd1299048600180010086005400785d10241049633e85f282430e640e181bd037e0e740e08a4d02ae00d4580814b0242234446e822303ca038c14b88e6824307040de8a4d02ae2c040a580350732070c1ce8121024a251c48f822303ca038c4b78297816e2aa2092c1c1037a052c0df82b502f5010e021878f150a0e641c9839d071a29c42e88a7b002228f408f812483bb070c0e081f9006a019c51e4043837e070444a8043052e070445c81c3101606f444e81dd116207b43dc81db000216bc0c5854905de2a743c884810e791e460e088c107ca139c544473d8386070402182971172202c0de889d03ba22c40f280670f1e2a1445f8a71097a049c3dd801a852f010c00085bd0b5e070c0de81c105ae052c53a829703f2019c0fa8a3d0bba177c54e850f1512139c39e803511810a5e00081c1037a0b5c0a58a750f22010c105878f150a0e641c9839d071a0a5a3c8c1bd0382241c09788a88087010c53841dd8002000c0e181bd03b9010e0e181c10086019c51e878f150a16f41cc85b7071a006c3cb879f0f561efc17c85d50be619f43c847bf8f561ee402181c30382019c3c7801b150a00040de814d053622fc25e81270f772a6416788b6853716f42db829a8f7306f400187b7837e05f23d5c043038607040338a3d14fa) (ReplayFast.packedGroup 6 0x16f41cc85c10c9d20c61c085b70b820eb43c7872b08a517960e181bd10610e063c785b70b820eb42298393073a182c30986110de217941d48265047e21940e58381075a16dc2e084530752219410581f90b96001c2e085af0732070c0de839d071a175c2ea828505760ae418c82d705f2056c23c891306fa078439a8fa10b9a08b45c1437d96aa29441be8aac90cb16f41cc85c10b96193e2eb85d5080e23222f2c39d072609941d688c70b7a16dc0e585e5099a21922f2cfc50bca193a463c001137d1bc62db85c1075a1e3c2298393073a0994463860b003e008c5a08fc50baa2d042de85af0a1e1bc2463c011038607044634a15875228527e5c26d03bd1e3e130878e9f7316f42d781bd0b820e0a7d9caff022e2ca25a0cb4114ce2b525a0ca6702322c62533c11b022e2bba1bec46107d60df2489c5c10b5e11e41d685bd080e070c0de8bab14ce2b141f5883192260df442980bd10610df60e181bd06f91e3e5a084450f1d2d061d6823f085617042db840908a6098412a80a501263ecc7dc85d116823f262d781c3037a17040138fc788e203927ddcb1d161222e45524fb9874e00bc0064fb38b6e17041d6840908a6024c12a826108563eca7dac3eb033d3ece20485af038606f42e0839d071a0a147d980e301d200a42384fb3847e17445a0cb2f168222e45544fb19f622eac55c88b916e53ec61cc81bd07260e741c681c11f522dfc81e8ab11612117413a87df116604c448a4fa99f4a2b145568fa784de11640694fa588b622e4069826d16c1285600e8a149f3f15c42674f9d858e0ae27cdc2cf0ca12e461b58b909f33148c0b3451185de14444d9458d8b1a12c2513c5dd144d3e5625884af0a3a16442874f8b8a1e27527c2c07701d93ace0fa82a303ed364e2fb895286b31b2c1ac85930961148e29185290959349e157811497bb34c469a84591a5d2f6e28e857306352f661b7836905792f5e00f814a8e570ea43954bd580e20032404c807100a089c4044bd3802207525e8c36705f10ace25082b297030b3c5c042ab855607525e7c575099d2f361a781a0979705fc5e3c34f0cbd2f1626284ae88870c14221471d8b8e002438e4a2184de077a3ecc27b0fb10b1618282c51442408a34bc3370d861a5a5e1c2f7005607d254bc2b905762a5c72881171bcd2a5e1b380191e820b7c5e18bc517622a5a5e2cbc504b92f0e5e288a304320c0a5dfc02b029528a651484ae977700640eb4bb785ce07ba5b4c9a916d101f603e860104712ece16382e105712ec616781d28f5b11ec27e82f1124a1cb444e814e8d2f1a5c3a787ac975f0b740158b9f05712eb67028eaf09ce3a52357c2770d5d2ea617785dd0ce522de15e88b705752e9e3c18ba38d660cda5d0c45508ad2e7e16f830f02952e660bd8b9186e20af2357c2050d5d2cc601381ee8d5f092435785c516612e3601582ed03dd2e26196807904690ace15981108d5f092413b86ae970b000416782b91703158415d4b7d895a00041194b7986de0a9c1814b75841618140e94b718c0a17fa5b6c02d09de05ac0a544b38c3218541aa85730cf5109e2e284b3084d2da628e848496cb15a428e8589063508ce119906096c704646d14b5f885e10425adc3050616193a119d05f046612ba5abc58b06352d4e2c884768c4341841df851d0c4126861fb89a10bd92d3e21f83be96973c0413a8eb8961f09b41388eea81bb03740c14aa381461982214c06d08510a7603d8aa2837706ec14e49ad804226b253dc5d714f529662ee8b0e902717e440946438026190a521c07b14b126ae03d8a429317175c4d5454d8bae262a0c5c02b031510e60078101003a018a214c4390a9a10a25a4c0c30a660c640cb8182887310a42a18438968f09bc6b84b458ba239da5a1c5d11ccd2cf61d38fca967336540088bfa966b082c48e4b3183a61b340ea4b2d893a147c20349ef8bb208544f74b27843e00440eb4b2380ea08ea58fc00500121b42515c3a9145511d6235847495a72b4c5014b1b8d6a414a58bc6b50c2d280e3b68f8f0796280c0ef4a598bfa2962521c5fd148515fe137857e8db3082c36c4b138d8609bc3164b0f85ea0a040fb4b0b8bf203ca368c5d90da12c1e33e864c9607087c48e4afb9386237257ac2af02252bc62c986be954717e455145bb8cfa16ea575c6c3011d2b9e16780ea940707e45014ae384da35a21bcc3790d952a16329864f13522a1256fc5cd1d652b5e2e88e7095a718bc3154ad18ba23642566c6b50ca52b262f4861c958f082c0ea4ac384a6075255fc5cd1d3d2aee2e68d36956f17346934ab38b9a337a557c5cd1e3d2aae2e68dea954f09c41174aa388c611a418d84410a86109a54fc0ef047e41ba2ddc5db0b752a762e68f80953717347b64a978b9a3dda549c5cd1bc52a3e2e68dae9517173470c4a858a4e1332541c5930d9129fe16b814e94f70fe434185ec94ef1d7c46e4a738aea0e524d6c51b135929b633e865094d706441ca4a6984de08ac3f081de94cb19f433549ad8c6226b4104806903ea075c150836f0f1a0c0a368c99f0416075c36881d494c30b640f045bb8ce219ac2dd907294bb0db43654185847e0612237c46f08ce0c6a52cc557084d294e08080aa945f1c1c3d94429885228bc21345bb86e616ea527c45b1f7506162158184949714e470541638612)))) (q (q (ReplayFast.packedGroup 6 0x35c04989bf059e0aec15c81e912cd1cf61ce838d00020a244cf43ed8bb24102114c02f045107c610585d903e108a62ef87ee82630bc40a541278662155447c40d781ae049c11f8007045206f40e08131029a1cf426b8b59169a2d845aa85a507da287a098c1c3037a16bc2e08471073a0e3414280e904520294312873b026209b41388b608263001c00181c3037a070411588b310ae24543a3876d07960f3c1f480370262018452440a58f222e940528baa8f23116c2308bb88e7b06f40e0814b029a0b5c26b873d16fe25145b9473d8fc61b2e7c887f68453070c0de85af0b8211c41ce838d050a03a455c8ac515622af455680a504de1b2c114473b96221c6608b8ae88c4b189458440d984ce0362365d01b0cd706f40e0876d1f1e0f3c0f184d714fd196e01d8039100d0f0e0de81bf11d602dc46a41dd803e018206bc127012608fc2d78399038606fc1c985c1073a0e340e08471050a1f2413081dd16ee2dfc81e8b7315622a04052827511d6215c078808314aa0f0c06b80110f6d077604982610b5e170409384710f920e741c68285047e070c0df865b0c9e07745d58b61158a2a5422d826d0cd50776327839d071a0a140e181bf014a07745568a6f04de19ae475808310ad07761ce838d050a070c0df81c107da08ac47588b310ae1d1c041876d1f1e29f454481df03ce077232dc5af0b8211c40df81c1174a2d645dc8abd08c209d447588b3023e2bb2327cfa9157222e45d543c3873a0e3414285af0b8211c41cc81c3072607045bb8b7f207a2dcc55880a51f6209d406b801f1166215c01b8a54824f049c1e1829b15e604645e443c3824e2c7409383c28c4b045c57045eb822e2bb21e1c11715e5049e1e18073024e17aa1e1c12707860e741c68285038606f407185eb9542045c552829b0b77046456043c3805a00a4114caa50397045c5504127824e08a42ed81ca8453049c2ed85af0b8202d423b8093037a06fc1c686c9045213e41ef90730ce619ac003800102f60ad42f581d6845316bc2e080b508ee049c1e18b4083970e9c8204127874e049c2dd85d702eb18142e5412787da16bc2e080b508ee0e741c68285047e06f40e0802d0536052c16b8127029a135c15d8319039605d419882291fce2d645ae853916d508a639a87371f421d7c1148b8711ba2e2a0e5c5af0b6e0cc42ac412785ae0fb4049823f038607040e881cb00be049c11587470e963e3c7e082b51fce23e45ac860b8a6616822ddc38d0b5e1b2c1f685c1016a11dc1ce8285012616f41cc81bd03820be430588b3122a26744ba812f164a196c4cc89930d110fb61cc8393073a0e342dd41278b5e170405a8477073a0e34142839907262ddc52a903d08ba09d41f64093838606fc1c9839d04ca024c0218017024d182e1cc838d05f2070c0de845d0c4a2f0439d897c8b7709c413a903c87db070c0e088b310ae00d44a0419f880a0e7a0bac1c3037a0fb44414043873a0e4c1328093038606fc021812780da02aa052c45908ba2ae2021c0a5073a0e4c132807f0b7a1704002800f0f2205d40218aed024e101c3cb8ba4824f16bc2db85d72082156414d81171629010e002839d07260994007800302ea14cc11f80a500021e4403f85af037a06fc2e085b7033e010c2eb85cb208218240bd8319024e16ec23b90730ab2135c299829b095613e432686750e7a08b43a3874b0f863f047d984130fb6015422e8ace8b77070c0de80e501c611541e88267082616ec805878316fe2e1c5d18b8a824f175c2d781c3037a17041f1845508ee038c133900b0e79010e00080030b7a16bc0e181bd0b82101c238804301ca0fac0938ab9175609c422e837d8e3208aa0cfc005073a0e4c132800f02ea16f42d783990b8216dc16a819f0baa172c82086050ab2275427c89b3080e088c2f8419f87320e741c98265001e05d429980a50f22024c03f85bd0b5e17042db838d0d961a240cf8559123e0df42e286050bda101c14d85d115b2045c580437d800a172c30a85d70bc21eac021419f873a0e4c0028265001e000400180a500fe16f42d78399038606f42e0838d0bee41042ec85d704460a1420384710c9e038c48980430c1e0df41f581270d4609bc55c831908ba402a0bac39d07263ee413240a581260e741c98265047e01b40e181bf015600040de81bf02fa2b945c98b6f0b5e070c0de81bf0b6e14cc0bd8319045a02943a585591f82045c2098b0d08aa0a6c0728b8f08b62ad2052c1bd037e423a049c39d0726099411f842b039a0294049845116662e4c5b7819f14ae182c5a881fd02ea2cf455a88b9172d05d65c987b9063223e415d8533057e10440ba81c88f732e3c5b78b93206e11645cb460b839a0e741c9826508a208fc215860b01262dbc5c981bd037e25bc7e48b8f156a116c4f8817a833f070c0e0819f0042085402f419f97262dbc0cf801d00462ad47d28b8e833f070c0e0806107d20fec5c780d7033e2ad422a87b88de316bc0de81bf0b6e05f40bd83330ab1105e23083ce839b14ec0e643dd8bb2016a1c0c5af0b820f7423c41cd875a06f40df85c10b6e1e3c22981cd082a105c0be41cd87020e4c1ce878f0c26182c2db85c1075a114c13281cd0e56000c0e883ad0eba2a120e6c78f0b6e17041d684530752182c2e5883107260e743c783ad04ca073437886110c9f) (ReplayFast.packedGroup 6 0x2caa05cc0a5038216f42d781bd01720b5c3df8149029502e605280b90262052600383a902920e0420e85ca8293175450b83a905fd02e61ce838d03160a0c05283a90b7a16bc0e181bd037e17040e087bf017201c405380ab001a024420c8415005a05245b78b51156a295c203851904da179401b885a81730e741c6818b050602e41608ac102322a82160c0a505821cac2fc8007084a115c0e68b9502322b92160c1c10b7a16bc0de87bf014a0ea40c58455083e0034048802d02921de41e3859d04da0b045bd43c783860f1c5b942c18b3a09b408c8ae084c72d7408c903e817307042de85af037a1efc1ce838d03160a0c05283a9038606fc05c8aad14fa098c20a841f001a02440a48a5101e22094425808710f5098e1d4818b038606f405b841b001a02440a48a5104c603c431f8880817307042de85af037a1efc05280b90e5502de0e181bd037e074424480b712aa020447440b7816e02ec49540b9873a0e340c58283014a070c0de81bf005a007c0a480b915622a0452a826301e218fc412884b1102021c20a887a8173070c05c8ab914de290413182c11096089c121886d14222aa2160c1c10b7622bc01b8035058116ee0df8227048602045548a1111e9098e0e181bf11da216c040895a8173070c0de81bf04da23b448b885b12b602e4040859d151102960c585af037a06fc2db8093014a1564847909500e601b416b85bb04c51036299840c8b7716ec3bccb5d02322b722ddc39d071a0a0c3bc85bb0f2204645bd47918a661fdc39c8fc10822104c22a81d10ef7046454847798a660e641c9839d071a2a8481c8a710fee1ce47e0840d8822104c22a81d084c72ed408c8aec814b062c0de81c1053602945d28b590ef206f40c5829b014a2e945ac8b77012617041ce838d0382098c1418abd04da103426b877b02960b5c3c8859c8ef7024c14d80a50b82098c1ce838d03160a0c5ac8b77157a09b420684ab09ae2e9429981c3037e07040038001003e28b452f8a8d122603c4403881d02462162206cabd174a070c0de81c1120e0534003801f145a297c54680f10f22215a052c29b0126062c2998399038606f41c985c1073a0e340e080a516e640f43bd826305062ac422d87db081a23543c184d70eda3e3c0a7814d07960b5c00f81e114aa00e401d880e8fb7070c0df842b03a202bc540477b871a0e641c9818b073a40f414d8b73037a07043bcc025029a052c26b82d700e61de2052c0a50316070c0de839d071a1dec3c7c28502b51dee03980a48ef300940e181bd02b6036407246c78f061e2c7c786598dd60f0e3fb87e52021035e18c82bc814b0e741c6818b05060a6c0de80930a6606fc0e080a515722ab406b831902f60af4001800700da0b5c0a68a6f09ae12ac3ed86590ede1e14208842b085e417c55a40d781260e741c6818b0506029455683c30eda1b1c16b818b155a3e3c06b81e28d8f0a6c55c81bd0382053c0a58bd709ae12ac000865994820f3444483e920c22ad21e1c747045e035e1378ac4814b16bc1c681bd0f5a049c36385c10536098c1d5818b0a6616f41cc81c3037e16dc0e080a502f60c6406b8907029e415c04882d70f1e1e7c22d900b04da1dec5b38a5114fa19641e1877908a62464344479f96aa1b2e36590108f1f070c5278b55078f2a2452d826d01e2216a06bc29b037a06fc2e081c109ae293c5aa901104da1d1c3a58f8f03c63f0416b841102962f5c21581d100020e5454440a5837a170414d8263031614cc2db81c10006001c036814d09ae12ac3278453014a07742f280d70786293c52d40a58a6616f40e185c103820fa4203805f043e029420987830eda0f1c3cf464fa0c2417c299842b08221e0c3b683e90c9e0f1c544464f87d2070c0e083c71106193c0528ae90102047c4074419838606fc516878f015507760e181c103b90f260e181bf083223dc437808112c50f1e1e48abd078e2b12489ca4f15d90f2605283c891ab116c2d28fb70819233e21e83be87770eec25748c98bb240c2372c6e50181231e0fe81de91072d545d585af038606fc2e0839d071a2ae423c828b04ea233c40e80b911d5219623b887c90630fcc19e47ef80f605ea3edc1c30382017c03087b983f20fa41604131837a070409843c3838606f40e880f1091107460e181bd03a20f0c3dc8087105602f442147b9838606f40df881d017a20621e1c1bd037e021405c8083119907460ba8083078505d60e181bf108e021c41040d787320e4c1ce838d147a2a241f58a868127074406b8175012616bc2e0839d071a11c43dc82890416289a3dcc0d7038606f4013807301c9074606b802f02ea177404982ef0fdd05d606b81c3037a06fc0ba802700e6038c072817b02fa062c1338455063214cc3d581d12016045c58441d1837a06fc0ba87db00e61ee40be853302f60c6406b80270386038c133809313a607445bb8bc1152e2bac5dc47db8f720eac1f680d68f73035c0ba87b70f7205d43db80d71f92002c1f647b9874e177c82047b78b5e06f40df85b70ab21cf6039817c82eb035c0ba85df005e0e741c6873d13751eae1cc8393073a0e34576900b20711cf606b820b012507a622e8271066d05d606b818b1682024c2de80d7031616bc28784b10e7a07a41d583990b7a1a2406b8093041617640ba85ee8f2f3eec58a41e98756)) (q (ReplayFast.packedGroup 6 0x10ac2d783990b820e740af85cb01e60bec11185d7164a2c442388b1d08b21b0c4a740df807602e459480bb0856070c0df80af14ea17ec462817501bd095601d8123164202ec21585af038606f42e0809316361edc03984c71232417c1de800101ca0f4423840bb807602ec0c58b1483a306f40df87e9045906ce121822a831700ec14740bb881214ec049803b1612048c59081bd037e02ec7dc8a7502fa000c0e8853b081202ec01d80b70f2d02ee29d840900762c2404981c3037a06fc0e0853308221e043c586fd0dd6062c0bd826b000601b45528a750366090c11587d10112292416d80bb0ba224344878b0d0c860a420d9c03b024606cc590418b8076048c59080931612070c0de831902f208b4117826703162a940718001145a29d40e8c24303672744580418b807609c458e4175963a1b0c0798b24824700ec1cc81c3037e0e4c31d81b3024629d40ba86e905a905d60e181bf0076048c53a863b0366062c0ba8071012602bc2e684511619062e1cc8393107105d601d81c3037e1064516818b1619048e01d8123154a16bc2e085cf160201cc29d8b4104e6095400c89d3005211c43e4415991a60204486412380762d04091803b03ba2c5422e8b1c8247074409181750c7616dc2de84d502b2006414b8ac682b300ec56a80b5038606fc1ce838d03822c1458e828b04ea201c08f881c824700ec0ac8123052f00ec29d8093051f07745a0412383a200ec0e181bf03822b541478821101e048c43f428f807607441478ad50386070414d8297023e204214dc1d1038606fc411829780762b5425c84bd16322c3425683d106790a3e0e880b50076070c0df8297051e208c56a84b9097a2c6458684af05221e9a147c03b03a2070c0e0829b100a0a3c424429b8b8202d42d78473007607440e181bd037e021c56a81dd00f62c640be84b9052221e214bc1d10076070c0df81c11042203c43f828f82462b520e8c03b01e2292405a81b30c7616f42d7839903860e4c2e085b7073a0e340e082d50a362c1414784d5099e190c588853b03ba2c240498283162a11cc363845b03a2103a0eec1bd037e0772147c03b01e2292442a825580761eea021c255008506ce01d81b30f7509ae0de81bf04d509ce2a980b6836700ec0d98b190a76173c580801903b2024c2a9807b111d09ae039817a817301d405c41dd8aa601ec0be41b38076046456a418b814e024a0bac03b02b3173c58040b9817205262eb83a7208902e605c8691029102e61d48009017105260e181bd04fa0e641c6803b05f204c619782bc824300ec39d40b98b5e070c0de85c11f8d00ee29d803a814b29c40788aa0807702942de85af037a17041c1818b007629f453880b915120a6c3bd40b9807602e45468a81014a23e418c8131016e29ba01dc0a5007602de0de81bf0e7900ee05c81490126029447c831902520e640de81bf073a0e340e081dd007629045548ab10316090c1418223155a08b40fe8745127e241446c88a5127a3f5c2c0855f04d6047c0e4833b024100ee0ee81490172024c05281290732070c0de81b3037e0e4c1ce838d0382062c1418223007628e481e8a55165e07f4078883f1036200c414883d1076157c19f8581051e09cc090819d02b20e1201dc39d02920e640ee818b04460e341418297016e02e404980a511f20c640e181c102ea2cac526813104da03c459b883d100e00ec1f9885282eb070c0de81bf048608b43a586ff02ea294413688431216237c04182da82eb090c2d781c3037a17040e080f105fe1f444158805107602f42158175007611cc1f983c883bb077405b4297816e052405c809303860e741c68b77157a2cec0c5828316b209b417f8a5f03bb004c20281dc84c7090c81b40b78292098c05c839d071a062c14185b70b8201fc22980930b5e11dc05b4149814a06f40df817d0172024c05288f9037a070400180071422052a098c45b04da40443358746823b03c442b40b980f60a5c052c1c3037a0e741c6818b014a02e403b878e817302942a9818b037a070405c84d7029e0534178802d023a2d745b384dd16a904760e081bd0172135c0a6802d000e053c17882d7023a05240988b8709ba2dca0a4cacf09ba2ae2098c1c1037a135c0a6802d000e053c17882d7031606fc0bd83190f3e137408c8afc823b2dec56087f70e6a3e840de81bf0fce05ea05cc39d071a062c14185bd0b5e0e640e181bd037e0e4c2db81c10172000448381310296141c16b811d0c86004400784cd04ca05241608b7b158227345778b3f04da090c4ac88ab0246237a160c00307320e4c1ce838d02320b0481c42639552174455a411d837a070405c800102960b5c2de80a503160e640e181bf072616dc1ce838d023a029c00a84cd04c60e741cc822300060e3414183c707020b045778b3f03fa10541368ac0882b06fc0e08943114e048c46d42c1837a06fc0bd831905810f1e5318119148904760c580b900021de40de81c102960b5c00181bf07020474520826d0fee05ec18c8fa287030e641c9839d071a2dec08c9038823b06f405c8003073a0e340c58283037e1fa408e42ff81e2090c421411d837a0704000814b026204a41cc81c3037e0e4c1ce838d05fe2b044e6826d01e2201c40e882d10a21a3c430811f023a161c1b2872503390bfe16b82c182321b2c55041498e36) (q (ReplayFast.packedGroup 6 0x2b7c74644278346052a20fc1fd17e110767088e1b09ba385220dc3f702f110662e78f28882b35e408d8d98881b0e2c13243f58ba23b3a1f3c5d11e0d0f4e2c583e68793177c2e1888d0b1605e20a6c58b0ad212fc131817903161ff2040c14d02a614a404043c7804a068c0a6439d8f5a13f405d81770961021e01280868733175c1c9c02d0ea2063427d898b0b1622342a0817884ef163c2ca84b08497092c13b8234871b11745d3841284230834108817487070ff41df43818b220efc247830286ff0b5c46e4341898e08ca19fc3ab2081022e01183a7001e04b410f808b067b0fec0118062867739ec2e88efe866709b407f4233846612b206dd05f20c210ac06d431da006077a01dc03b17010c6e01d8b84861300ec38e4233807608ca181c03b0c410bfe01d8bda85fb00ec5bc42fb80762da216dc03b09090b1601d8b7c858300ec213429d80760b1214dc03b16c90a5e01d8442851f00ec214427d80762c7a139c03b0da109ae01d829c84c700ec237425b8076096a12ec03b1129095e01d892e84ab00ec12b422780761df20eec03b04b9074601d8844839b00ec2b041cb80761c7a0e1c03b0cdd025e01d8096838300ec32a4045807601120dfc03b06fd06f601d834082bb00ec0ae4169807605a20c5c03b063905e601d831a82eb00ec181412f886a04bc0018424825f0fbc21a83be825710f4003800108ae416c1df4127887a221206fd09506620b5c47286a881770bc415e40a9803207545dd8a1320c218442f885f50baa149c32483110d11029e03b8812814b07ac564409380e606ac4fc408783461c24041c14d01030c240b540438076004c1fa84fb07c20f940979061031a0e6c24784bf16ad00ee0df81c3010600ec00b80a700da02a429d809280770204039807900f6000c0418043007616f42d785c1022e072c5708aed1542021c2638919095e135c2998179014a0af4239850f05de193a043c043022e020403981cb154201ec576812715fe01e457085af072617042db839d071a19ec364828915e611dc04382710c650206021811b022e2bbc0de81bf02f60cb40be853301be0f1418c8043022e020421585af0b8207745768ae108221e2c375822f08e21f2457982711541020629d818b0126010c0e181c1022e29c405d812b010104be1e983be824300a43f940df8316010c0908719014b14ec0e080830386190c02185bd0b5e0e640de83930b820e741c6809302ea2b8452280df11f20e0c53880a5106e213440a812f048621a450d8ada81bf020c0ba81c10386190c5228ae101260e741c681cd014a07440018179044e0a0c15e82ef01bd089e02181c3037a0704404812b105e20b4113882a83a3020c04981cd14e22bb42d785c10a920c640e8802f10c907465508ae107320e4c1ce838d050640fc2068fc320210736041801700da28b2090c043038606f4039826b0632048401480e501c61154133853b022e1eaa0e5ca670085056621e845700060efa091c013142903f622d840e81bf020c01d889b0902034205bc00700c102be21e85f90c29021e576845d15e502167e089ea8107062c2db85c1015e114c0e181bf03a2073482b801500860e641c9839d071a174407e4081810202140418087100902160e181bf0382020444980850ffd02be05b80af0086049c09140af831602dc0e58159016e070c0df8093015e2c6c06f41cb837a06fc03c82fd0de1056605b81cb02b102ee12a80ba810306fc0e08081112d072e02181bd037e01cc17e8a6682b302dc0e5817504c62bb4049815915c1098e0de81bf00f20ccc0bd4081838607044568081101909560e181bd037e09544698081106509560e181bd037e021c0428818825b00443ee40b7816e14ec12a412382362e5205bc043016e09ca05dc1c3037a06fc48688cd010620aa05bc123025a062c13e80b70bd6010a05bc225012610bc05b840f04c61e2c05d86eb016502de0e181bd08aa072c05b80e90a66099c8048b5e8397072c0214263838606fc43b8965010223ea05dc2250126010c0e181bd08aa098c147826b00e6038c000811701760ad40ec8ad8851f16bc2e0847684fb062c0968043044a024c08b8aed02b306f40df842f02b104b60c58225038606fc04980af0086045c538412386320aec096806d04fa07440918a79059e037a091c31902460aec096807903ba09ac12a827d03a2024c147842f052e2aa416787d6852f06f40df8159852e056414b8043037e070409582db0102225a14bc043038606f40e0883302562032147c31905762cec16785cd177909f62e881d084e7045c5724255807618920e8cae502eb045c021412d86321522091c8f90b5e06f40df85b70fde156206fc5cd153102ee02181bd038202ec491812b117502ee02181bd038204d4096889e817317e430d40438a7600ec0918b210086062c05d842b038606fc5848093015e29d405c824311862c0205cc03b02462c8405d842b0086062c0498b15038606fc0578a7516362ca42d785b70172000c82f84c71632156429c88e28173062c01d80bb0856010c0498b15038606fc0578a7501722a9458481bd073a0e340e8817d0e963f04144840c808700ec0c58b15017610ac0e181bf161a10bc53a80af04c2010a05cc18b074a095406f80b9038606f413e85fb04a6231401d8b0516520e940c58b150176) (ReplayFast.packedGroup 6 0x9e413f80450a762c8a449c8af1125149e29384ac91a7164407243c9805e0f22190c2bb057a22dc182838705a909361908075049a05d2466c1e308aa099c1d040c7800e000c032805f018e0a9410046a5857a1c34352482380060cc43d28a430aae208c0c0424b89ae1c22106c20d0495231625782bb178e06023abc4610eae2a9a461c45b06011ede48c88cb09ae1eda45ec2bd0576159c5e540398072030245dc00f11550d2e1b4834a91630c3429d405780ae2f5a2c2c5850339127e187816a809f013c24f8114915f0c1c18682b8915b171448182130d0219c42c985f30a13147c28448ab87522f52453c45d04e2402a452c46108f90c9619282b905ba05d244fc4dd1b3d225e4d48525112b11b40bc4893844205d2445c8bd0181214e08b8e2e8cb709bc359862a806b196c42980351161216e445885b1a59222e5a5826d04e23b32442c53d02f1220e33e85c10ce20dcc488478d85de1e3243fc02d16da054a43dc2d3043a08640ba47af98ee090c691471385ee1eba1e4c5690e260f220e6c2bb039a0ae243cc67d0baa22fc2f9849d080d120601284808f4f0e2c3d34779860e1de239ec45d0e79024e2d58092814b02943d043c9805e0f22439c32917311bf61b481dc812f0ea404b424b804e1bf2037c06f0495010e01180428fb3009c3ec469b864221ca2b8c011135915ae2b585708b4715b434d459b8bb2168a1bcc59b06f11af633e864d06a229b22c9c6710b2619b2169c2d30d7a062243bc39f08a2098448e80eb0bd24134052c2690032417c0528a1290df05d412a821904d121b684481de8703175c1c04869903a0a6a3cfc52102f10dd61ba836f02951286250879e90b7216c6a748659b9609bc6da485b84de34f242bc5cf1e1921462e78ee4909b18dc0bc484b8236361a298c6830a6101860888060909307f4422c24313d1107620e88451dba137c777484589c2139c76b48438b9e3dd241fc5cf1e9520f656686b50bee2c1c34790949077164c52e480f8a9e05e220fcd7b083e35e2403c369008920062d885b908a51d962b5858902f102f63b2880f100202f440348399006152c0bc469d93660bbc2ee878c847701e419687170c2a08ea17ac02d074e0bc405d85db0d3a172a172c2f505ca05d241bc2c9059a05d2334c00f16790d662aa8a050f4a0cc484a864b0d4a0dcc3348358906717f42a88420905f10f4467852520bd1a6634c90308d5b2a9c138863d97461d1a04bc071002a247435686d480b318f404b8058905b09b47d687e290570a8c1b781e5050920a601785df03e512f610f840501510c562eb83f30bda29ec33f8527062912e6230804904ea1cd4322862a87030fcc1c044b780060d0225ac4b51b1238dc25b8e54896b12d46c284bd1c6512d625c84b51afd02de00180b6904b09bc13a8d0690470d3c551482180560bb440a481d8b5616e4284481b82ba0efa40cc43502f10ac633e85c5118217cc1588222902b0ae43c6c78d05791d762fc875c825f118c0974811814e01dc12e846508ad2036338866d06da2a0a3c6ceb303ee1e3429d480989f600b4402c0810959200e25884af0fff13cc3fec4c302f11fbe17790948bc7178c30b44918922127c072438187ca0e041f147e7802e2d3a3eec55f076e0d261a481a08fb700643ebc02b04e51f2600c82728f7f00941e0415182a210cc33847bb85720aec18c82d70d951ede2998a4e8f5b009c52c47ab84ce0b5c0f847a78a760dd40bd479f893618623cbc06b12111e465d982548f1f1c24278c14b09e205aa3bec17504aa1dee10c81d48ef30be410281748ea30b747ce4745858e011239ec6e30b41023610a808c8e77065c26b81528e3f000438ec5db09f21c6e25884ad20e622342c585690e2605e234ec5db20e619cc2cb836d0d391c6627c89d48a5314b429485b90b624184229424d8bf6093214bc345052d15c62c5848f02f114ae29586888907004c2a6885509061d2428e85710b22251c0bc40d187e6175c27c83e507be0004068814d096109f613e903a8b831754532408d8bb2261c01083a5080a004c0af8063093604e4063808d0b811bf613d81ee8de3116c1e546e98aa610fc21a843b00f612fc0bc86e50b2a218a372c18302fa0d2433046dd90ba11843aa83ca8da312540bc444591a228642c58445002e233c4a3905f0a4a1c8c0bc469188ba10bc207468f856a254a0a0c5df02810436157810c8cf701e432ec5fb04a62b0c11d823903b21974151853a8cdf09c4060466b88fe0302240c15b090203b232ac6dd05e60dd45df464f8942126c30e464382fa06c40c0463f805a0f8a319c58b0a8611940bc4625a066353217dc4b105f612ba310c2ed0b59185615d884100890a7603c9095053a26222f5c01f0e55179619586a906e60af2058c007000202c22e1c38707220a222e0c2a5022116f62c584768b77130c25745b78c2a222c30c45af8846000c82f431581a23fb44058001062a1fac3f945618a3e05e21a5c34b02e900ee01d899286d71a0c0bc41b186d606c22afc8670f3914be24b8178862f14bc18b86888a9334cc5878ebe8a770d141b481748a37176401582ed03960c242e5451988ae223c0c588ce899b12fc0bc44898b8a1fb2242c45904de402a162c4c70589120624a8d2688e70e441c3828b046911be23082750dc9110e24881788853)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29962e88d3c94bb174452e4a638b9e337a52fc74b0e7209bc7c487e503c529762e78f4494b7173c7a8495b88aa256a52cc5cf1e3d295e5f688491ad129564228d4e924707f448949018b9e3c0a18bc3170be9225e2e78c488aa317442e78d5088bf174442d418b8d6a0b52070c55108be005c21f80e1031624022a8c07108be3fcc0708947112d110e2a884b1095e14742fe82fb000610f4491844294a317442e78f32949b173c7bc4a498b9e3d7245dc01f1175291616f82b8948709d41c64a418a660c644534a3d80260d0250fc8370571253613a8336849b01d41268045057519e648c8679119524c632c8a1f0eea14cc4988f8c915b10bc27388fe8dc30bbc37088ad0606253251cc013001928be344895106220ae2516cfc112950c0e33e8302864f00bc19348d7804e09ec46b47898f12104a513c17907ee0f92512cb9f05a9287e22d8a1b8d8e104a50bc449077d284e49a85a49423116441e8ff693e300a41c04065880a01924e8c48307e606224e7c80d057925ee05d82f11019249e44184b0916313e444188e6907b09bc22c881d8d662b4a40cc42b02bd108631785ec87e340c41f986030c6e0fc421083bc862b202c7f68315124d0c0622c83008e170e9402d46c983fa116413784dd06391a6625784ad0cf314cc26b8fbc8ce309bc2d6845905ae0cdc06b900d0f65184636188188b5b09bc0f1859388b21426385873487cb00a433c83e4874717dc41e82c9106e192431c8b170746096c824443987d210e2282c4b109ae23fa27fc1dd17610dae2ee8bc31252249405d820f11610c0e2ee866d0ce2164c4e7892903ee2074284830285cb19f42ee802f11360dac4d0838f09fe083c172825d0d790dde53b877086d700bc43e889b0b220fcc2ef880b0be6124c1b5825d067b11341de42e58bba0b940ba83770b590c9e1778814861b137444442f5906e0aea158c15f080a175430885f080cb004c032816111a906262ea83a50cfa03cc15885f307120c1c18685930cda062434c86c88567141417a4257805a0e0211ec01900750116022823c849b095c193824c8193118413a831c81170e9c0088023001a004410f8749011625ec19e80c9056521ee008803a85a70b4c43d81750c7222fa37ec20b0ea20b3c18d8bb105761bf44cf486181e221824e6c51f13a9270e2ec820b0bde2cb42ae49bf84120084034880703dd26a60f888070bfd19e64d483e288073e3422c867887ff0ea4585413988060ffa063c027078208341088013027205d4598830f018d26ee82c81748f3f16243cf45618b1215820b3c5b902cd26be2e68e5e935b1d9c0c149a989d2098a4ccc243040d261e2cb86be92eb2b5c768495ba00607822c0c2d70b0125161298b229227090c416436986d20a123fec455066d059629181648e8b07f4627458f944a1d121f7c02d09f60f840c683ef0b1e1ff4256454787de118c2a383be86db0db43644159892612740ac4835898e24640ae83bc86ab17e4057888f06aa186240dc4c30aa612c440d8834912b0ff41de44b38bf212ca232c46511290d561aa891e8b7716ec13a82711d7916ee698826f1a8104be1f8812e8a8f000400184250b8a0f8a29ec54904ea26ba0d7c4f7004a06bc040451f8a4a147c25644cf8b4e16a426744698a7a16ea21dc4c30a8e05e449184b08843130c41c43f1897e0fc41de412f887604bc210854708d2244a21dc43b095a25141f7895b096125162e2894507c9020e041815292cf16f40c64965804a020233dc0190cf506e601281b892c712c425684cd8a96133204cc01302750136157849b0132013408a495b897e151a4accd691ade1b0c6b64955802604e2032c01f00c90c0e00083028b5f14743fe443b8b5e13cc274843b08c60f443ff83bc8b5f13cc274843b084217142d783ef128a221a2d7c4f309d210ec3ff85470b5d1086097854708410f5e0388017001a0f5c3f3494f87ee01dc2a381790736108a455c0151155251600083be928705e43eac4c30fa924fe2d985b9099e20ce1f79061077a0004247888687ff0ffc0bc44438876130c4198443077d206613788e4887710ec40c493d85fe1a9a16dc07b05b61d962fc807b04d6109216dc5f9088210dc3b282da925f175c19f47ed8bae18dc3f648a1822a349c2058397114124ae2fc8127087a04bc14d888f0842000c1e888ce924716242c88420922f099c2cd49138b7605e202ec44707fe0172488ca2f0181050e3ce8073074203941528142921f00b443e898b04c5243626b872c9217131c41e4909898614fc2574905904e2414483c447070524160bc81bd11f713dc258475986a21a3a365c1a300e60edc0bd82b7069e1d8a2c0c26d0fea1fdc3658705066a1ce41ae8fc1082616043ac819c911b177c25683c909610fe62eb888d07f20f9247cc5dd11ce13e41e484ac8cb3401432c42c180f6154c16048f7823223d608d8d7e910b17346c4408f8632023a2a3c547110923b6220843702f1239616c88e50ff523a616c8a6111cb270c33248e39dfe237e08c8db48ef71dec0ba452f8c7e4214280852e87f30fe40bc420784de3e4c7f54205840a081c0ba482f80ee10f4417888f20be1c8c40884ce88df03c423748db859e3e6c4c982bb14da1a145e8478d800e1e3246cc449002e41ba46ad0611f3e0efa29dc4dd0b4909fe2928178808b) (ReplayFast.packedGroup 6 0x396c73082130bae016c714414d829a176e2e681171be905361d385cd022e37dc6f885d700b61c32021c02d09f6006402184b1029a08ca27cc019022e36d21f8c6a507e2239c2ed840901a21c6427c888287e30fc41cc87fb13a3340c08b8cec8ff710241cc83f10ba21fec2cf8ac28ff70c542ab43f187e202dc20483990b3e1fec4e1c8f90ba2263671c81171b9d1fee1cc85d7074e016c4c685d113761fec70582131bf51fee13a87fb022e1cd46c88da10c8a07a24ddcd9b022e38124c6c9a10852045c71d82131c3d10a66e882131b690fc61d385d7062a016c4c6842907e217347458e8f042639d24c6c5d10b9e3d4c7a88f0304263d2a1f8cead1d6a084c73f431587e20c524a8c9510ba21e524a8ce070b9a37f22abc5510aad0fe62d885a909d20fe23acc1171ba10c9616e82e7064a1d640ba4947923a03ac16582048ecf045c6f8469b8d5e1a6c0ba471f865a01e40ca869b0ecd1c361098dbe8a2b15544ee8331212a1c3435443ef84e215921f1c3e31c2d05360a684bf07de020a154c5151d1d02de20480b7125e251405b85d7072602841d382a9022e38746828e1b00b6385c1098e0c855333bc6d88db300b636b46d18213855209c426b898d071902862eb83a704160284017822903e609cc38f86fd0ea2172c10985ef16ea0b2c17e494581a224de38f85d700761c6205bc92f016d249e36989c287e3175c1f8443b897e10ea0a1c0250285220e2ea88829163169c55b4869802e299a419c5d511610c9e2ef832690370c1c4dd4803802e206a3f6c3f70fd90d5621e83548f4f0e243d3456d8b4e15b2126c5fb04990b9617289d08b1f163c15d43158bae0c523ffc4bf0ffd0c96828832487a716241e940e1802e03823c6c5fb128902e621e80b887af0e9c1eb47178bba1e321e4c5df0791151e2558868886b10d42a343738bba2f0a0dac1c506e504ce0da81328e232ae438d86f589d2289a2cfc5d7058a20ca20dc41b1c3914562e78f5288e70b541a684728477428411d836f0e2d11de3e9817a8837045c6d943e3822e36b21edc3db1572106a1edc51508ee124c37a8488816f0f8c05b839907ab24dc6fc42a988ba167c3f286ac816f0e642eb83e3100602dc38d854d07aa0004258854b081211dc2df85b90926251c4ea89270bda17c434282a9044502de1f1880307a20f6c27c84f308120e642eb84770e2216fc24a849312a20eac2f685f10d0a0aa4111879b016e0af415c8647865220da05bc567044e02da154c38b05520be430e8647057125461f18803081213cc23b83db09f213a42eb895090070f7c27c84e915920fcc43e8803058a1fb21efc5d7095a12c41ef85250a96150420d4ac987322b162e889ec8adb15b417f84ae95873424560c11719e5277e2e68e5a9343277c6e5459f91ba167c0f446f585ce0b7437a4951945e268247cce09022e367a41cc271071902de15d8bcd1f3202dc0bd48039072150440143e38bbe00bc40a82e705ba22342b384f309d223e4410895107c60fdc0bc8541157212bc517857502fe0c8c4dd81f305fa17ba4a8c5df005e205417382dd111a13cc27488f9104210241e88477092626844a886f58dea26ec55ec2cd1145084e34489510426050255cc54117892ade2a086430aea12ba4bcc1e912f22172419c7f310fa131c279883308ed2ad64bc81b2956301b42d381910a82190a443c467110d2ab60ab803c94cf11445334aa98aaa26ac5024aa580e628e2551c53306620eda550c5d510792a662e78dcc86e70a741b94a278bae13cc51343738d4a0dca54bc26f08b20c7254ac7bf13552a462e78e28951b115418e49ab8abe15d43ee41bf8e920fec0df437386e60e944d54a89822e394a543cbff022e303a4d5c7a5212a0cc44d5483b8f7e20ea425c11910952a1608d8bf08287068c0a143a38f2e05d21b9c3730ba21e9484a83310b9e0e8c7a243738ba204643d290950662173c6e68373135717dc18280f30d1e0e8c4d54a83874e3efa2cec45904de16723fcc3190ff12a0608c8dc694ff046408d8d7c94bf046c717496b822e38ca41dc3310f4a01cc0d18777069e423a350c5cf1be115ce22c8a5f0ee63f044b5443983f210e229fc5cf182106fe23385d707ca13e40df853f0ae617dc350883b0d4d29f62ea86ec94730e9400e8a38907f174441f49018ba2240226fc4dd09be38e21cac39f08a20ff41ca4a79878a118414387f1851a1fc253bc5d11b6929d6121837c897318bc25c4091874a02424a9c3051b260d4416a43a38bee1ad41b980f312a50dce2fb83a30d6a0dcc35146a593ba15541ac87a5212a0cc43528305135517062ea85c094e3173c2e88f3c94df3f042d04a6d8092032439c84d71f82182c258471989f2239c38c84ad0b7216f450447958b9e38da336c5cf1ca9170633e85c10f2a19b24d5c6b905a904962ea81249047174479c481d88c209d440e473b8ba2352a0a2c5d11df904be21e812e81bb03740a246df8236387a051c79d0146157a358c5d11df5155e55b8d1c81bb155c4d580770752208c19880dd210517f623086b10785165e36f876a828b01ec2ab89ab0bfa165c03d81448b2f0cc439d85970d511cee84a83310fa6060a0a2c5570752208c84a8331001a05140c1433388c21d5c39d83328123004c0484381800e0e021e1c7390e960f0a533c25b0159)) (q (ReplayFast.packedGroup 6 0x1d040d180250802135c04083bc8ecf11841388741066e137427387b1194a380c23f8091018203c460f46658eb20b5c33287cb0f9a1dcc80288cd079d1d6601281a305721c240a582c913c11cee23082750e811ba675481191b3d124e2fc88c883630f140d844898cb21ecc211c461129906c637a807b05f6154c37184af0962232c46284c30dd20c8c0d0842302fa164423c815d0362124c1ce84888e3b1184519471188c22262234c43d096e11a4388468789820b2434386508e3739ec38cc1191b211c4641a84568e1b2494178802503462e7c3c7470193ee06e2371c553095e12c428e807b09861ba437146f5887e200c7f943938bf201dc23288ed08490b8617083928dc71194211444f802e01b42278a6a8d131e7470745db9316135c04343f787ee050a1c0c0030701167e19b8ea889f3006c3ce43f98ba23b2a1edc5a108ba09c45a48aa68733068c24041578e020302050c53916bd027629c838c80870e6402180290e3a0f6c0508043005202742eb871b0dea0fe4161859f09f226342ed89ae8143270c04ec3a701421a240ed8157008600a41d3809d1322175c1fc871b09ae1bd427c8a2f00e624bc2a088c506321c342e68e611c521b8c72d470d8b9a045c6df8df70c221d9a344c157008600a41d3809d0bae0fe438d85cb0dea167c27c8a8b022e2a3a27cc4c511b5055e1d385d700b602740218029074e26442eb871b0dea135c1fc868900e624bc4e981570a8228bc462831909f238ec70f8e350dc71b0c1378faf045e07e43a385ef0d6618bc31444f989f2045c6e886111b95145628a8e308d370e5c14241bd837a1792344c043005202742eb83f9058627b42cfc7510416267c3ec86fd0d1217bc140817505962dd22c6c75105ce1a6a04ec34301390e4e16482b8813b1b8c497809d0bae0e4c2e8858d008600a42eb871b09ae167a371c09d0ba213ce6c881171bf502761c9892f013a010c01485d70e36135c38884f30dc607f438685cf02ae38da388ce751e0e387c61b81fd11d21b0c780470d85b229844d087370ebe045c46e8dd08dc7303408b8bf88d7f2fcc08b8c0887270e4c2eb86bf02ae1734362c5d11cdd1afe4f68393808600a42eb871b0dea16cc2b6881505ce03441c986bf0b9a17444a881171b39064e03985410646064c0c046bf930219d63ca8669822e2a62226c7591c750e4e26282cd0ca506fe08b8e1e81a3175c014881505ba206c0ba827b105102760218669013a0e4c2a6874909ae06fc22a80d1089a13cc2cf8e011926382c702842f0d8609bc371840e8b3f167c313c1171b35167e2eb86110b9a055c75a44f39d163a3c3088dfc889b39d464f8e791bf639f4741842f05b2103c4bb88dc81a31534021874908aa06fc26b83fb0cd2174406885d7089a090c279858d82ae2542279c2d90fea045c432444d992a332c3088cc481a3175c2e88f011e0e387c36182d911d223740fc87c50be219143178626813b010c33483930a9a1d241fd84d7037e115404e844d13da0344210c5d11cd103462eb842f081e1e0c35987c30ba239cc73680550d8619d42108626813b0fec3a4854d0bae010c0148815042a166c04e80d0889b32742e88cac87cb163471843db808600a42eb812f07e61fcc3ff83bd089a0f921c9c04300520fe42eb846b08ea25c4279894e842f2bc44c3907282cb173475c4163842e2f4a0abc04300521c42097c029110d03562e685d11cfd034606a806680870f8406883a7008602862eb805a8087010c0b1812f125e022c050893707322fac6868cf702ae05946b28d671ac20f7c14386c30b7622d20b1c0d106860f6c09785d70086058c1c98e311c461eec167858d8b9a39320b1c12f01420a1c021892f07b6022c28a893707be058c3dd82cf0a57045c549416382523c6c78a8c391e3236e413a82d90d86055c4be81631169145608b8dc687b704bc05085d700860f6c1c98e1287b704bc0508043022e36a218ad0410b8a1452097c3db025e0f6c068c0d1062913a670081171b2d0c562cf83148853045c6f243db87c20f6a1efcaf10b1a1afa17dc55300f60bea1edc39900861a942148e9d1a42380474383db1cd20f7c7508833157d0f7e13a86a507be3a8a1edc0430bbe00bc34e888d102a13a427985cd12de0f6c74f442988521a9402185d11e7e20cc53844298852010c352873b0086174479d8e311d923d0413a83df85b21b0c0f188e50e6a135c32287fd07bd10a601785df102a223427984e90d3a010c1d38a7107b6172a1f8c5d11d910f862fc82c2831b14ac2f7414d857a159c0bf40b7942e05e2021c3f10812251449783f1081202dc02183e100760b3c008818d057502de0a680b707e210a4362870d1a111b166888d151a2e1b0c0ed85cd1a26264c1678ae7057631bc1b3842f0d8a0be41cb88af16b60a2c5d882530c2620944c7442987e210244a2814d016e0fc4214870d80320d0418a442983b604a43868993059e0aec1b384288e1b045c67e85cd19e5149639c874b14d1053649783f1081225141f880b7029a00ec1678011057614940c6c18d02ee2022292c993059e0aec1b381db08530be44578b5b17621824161414d862a10241f0814d085238e471d8e35042613ec70f4429931a045c6e5842909f717ec11d43e189f600b425689d513f614944b383e0829b05344d783a70b9a) (q (ReplayFast.packedGroup 6 0x121629c84848b6b1164345814315463ef20fbc83503ee167e47e88e8899b25fc3a041f7807203742da84cd0cde25fc0fb86cf183e14f47558a3b0ede1a04322859e8d9f0464346c6811b1e33b46d08d9f09ba1cea337ce8f1a3a1184138819b06d602ec73283190baa2a9c40e8746899b037434684cd02321b3c5f984cd023228ec3b7870318fe33b4078866e8d9f1184676468d9942306c7478d1d01e2118413880c1033611fc1b583c31cc916d606e8039078a1ba42da81b10d021154236868b0d1a0b5c3678a3b183e04645f946cf8ee21dd43af9005056e39ac73986e11ce11a3601281a3137a1c22345ce651d1e09bc0cd45b587521e7401c801a8b5f00940d18f8503720a94142832906de1b2a266cc1f194a348c1b4c3eb01e2118413886ce84970b5c12541b1804a0ea43ce81a300f63e140dc809502060da40bd419b82861d0474641439d1213747464039833600e473e81b11d3a050c00980991a4a02344728e6c828700e44dd803903361a947588e7d03623a741e2839d07be221c7368143051a3494143845b04da286c3dd899d0a661a342d784ae82870f140d18073004a050c25684af09ee13b42a0849b82f212441de8321893615ac0dc419b80723a944388039836200e473c83211cf6133401c84f300720c8473d86a51d0606c473c8459078a0e7474083df0d321b0c0fb8e6302860a3468d828703350c8601c8718818f28f41d289b505da1cc416a8389072e16d4063828880730c8401c81b11052133634c84c3099a135c3454829813234840468e690bfa215426b84c3099b01744b143b989fa12c2190c03910520ee434c867906420e7449785330962135c26688ed00e601b418c88bc925f0f542f6c45908261e0c7c784850fca0ada266c699078a135c2a388ed06320aec42088c50302063c16a4321905200e41dc8679099a0c8418c88ed09ae12c429984850bda39c2476cf8d0ede3e84117826f07a917b67de848509ce37e22cac5470a1e16540be44cd80721a941ef882907721a6422c81b1078a133475b8e7104de050c14682871a522674245c7bb091616be0f5899a899b1a9434c8459078a050c2f684130a6612c426b8f8d0ede1c0c7d086450b5e233426645ed8f061acc2d786c7042639ca2d7cd19162634aa266c69909ae13dc2558f8d11fe16bc3b7842b0e063e843c284cd00060e0a266c8c507b60c647c48d18828712fc3df81430956021a1dcc0390d4a20a433c83b9136614442ee82ef11d90ee644388f9105200e444383b90d3212fc35283c509ce3ef429984b11f2a143c266811719da084c6d044cd804e1ef404943b9807220a444386790d4a1a6425f8a2f1c16084c681802700e6274c3de83b9098617642f988150bda22bc10782270c6e133446241518bba00ac17b84fd02a120a601c81b1105239a46cb892f1d420e7408b8e00925f09bc3528ea3078a1f342448e011a421efc0d18073028614cc2a08aeb06320aec5e6817a905300e4352882911e71a744d985110bba0bbc16288ed939e20ee18882d4905306c401c86a51d460f1475083df0d8620a4690828d08c209c43568741133a0c6426b85c30576210448c82d490531ba427443338bb2205201cc82900720ccc0098aa51a4620ec73588e58cb2217e3ba878b129520ee5528d2304e2004c010869d1d5223a422c87c10dca3aac0618741094f065c26b86228667023422c8333154a217c08d8d030bfa129c50d47cf9f421e141ed433380260e9400f879d01bf0ccc06f468b903223fa199c2f10176288c18c88e5090a0ccc29c8d2a81bf04646c787cf1b3d00e606f88ed007223a22c0c4e705b2167201cc829183e39ac22c85810d1600e43408ea88b0304a4755883b212a1604691403984de11642d683370e820b5c3d887b309ae1dcc23f90050e120f2c51080391a4523b644388e99c06045c6cc48878bb2208206fc829110e22d406f811b1bf238241d285d51422410452540df88b2137418083cf1f7a046c3b885331c161d7c2fb80de916b046445a48e78bfa34aa472cd19111a39ca466c06d07b522d66c787cf1132367a3e7c4dd060216743e78da09133288c34048879052221c47e488d8a72229a443c11906d6367c18087c11b4120a60d888291d3520d63ec8e9a906740ac060482983621f62412c46104e21d02404c271100703c406086e58e063ffc3b787831295050e1d289ab034601cc37287dd077a16cc51b81428fb304646cb4795983a0c0461146ef88020ef2370c4dd11b91b0603d8090882b1b0437742b784de078a0d8c41503620e941e280dd0dc206c43c780dd03620adc3ca47678232368215bc445036210541d2807b12aa07dc3ec876711e606c420a87d902321d9a0fbc5d9120600ac176851b0dd207dc75985c305120b5419482b68ecf0e9403d89551b323aa43b38d230ff61ba6013890305da068c4f18708882b06c406e86e90d02105434081190ff51ffe33e880c8ff7045c70146818baa25ec49280bb0d0219f44a446e9888a1ba23ecc1b10e351ba60d886e90f1f366c08c8ea48dd306c406e86e90e361e3c3cacda102323aaa3c7c78f0f2a363c3e68d788f2b1e543e681191c051f3627386108f1f01ec3c78d8f1b3209bc3e2c4dd17421d023c7c78f0f2b0464735478f80f602443b3826f087a223c40984570232150c22a8d230726) (ReplayFast.packedGroup 6 0x11a401c4377872e0b7c50f435589f6007a19fc1e30b82105439a429186ee3e3210ac4e705b20ddc23e414381e219aa07ac5d50be102062d885a90ab100fe2ac87dc8073115c409835502b211e200fc03f1cfa007c0408d2501ea1a2c74e845b0072050c73681618cb2286c3ba8a12807300fc01c801f1cfa0204692868b1d3a3a2c0b08e6d0d8e196407e8775075e1bc20b0c03f0102349400f80f50d163a7422d8eaf078a221c2ec89ef0b3608545d682d706de0a24153866281eb00e400f803f1cfa02046928e8b18420fac3458e9d0de21dd432c8e6d110e26ea040c01f007e03d401f801f00723a2c1d58081102e329c0b08e9d0c4e38144438e6d00e60adc0d185330a9615045af85cd0f063ab406f8179020e18dc19081b902b616dc22a82670b8a280a0b0c01f013e0f141234081803e00fc04080f5873a26ea040c03f137600e401f8e8b18420f1400f85cd1d5a02044448775200a0eac4438e6d0f3a068c039875900360b5c16f82e903c6099c0ad855b02060c8c0ba408189ae2eb425684c1010d00fe00f86a5010213cc0408e83007239d400f83c5073a3a041ef86c3007e346c23088871cc60a1c13a84230e7626743d884d70ee612c41e583af0522263a01fc0811d06007c1ce8e81007239d41d5802501ea116401f8817193e10bc4f588ff0f06135c359833704ce068c3ce8073078e012c071403f88b210240128039010239d400f83c518320fac51d876b0ede1bdc322833704ce068c03983a101c603bc24a803f08e2055427b83c681eb027c73c40df8a3e13040b084ed0a61027e1d58245013e16d2051c4c1134d020600f86a50102028c07a801f0072037c4e8893107a9037e34c845913a209c406f89b305de177415e89cf063219243ab80ff026e254206fc98101be084c47c40df9c163adc45284e70ede1f7c3818fa10f0a10bc4668ca88147007c35280a281af176419f40a3878a03d42048081051a116400f8887050e0e7434c83df01ae028c1388213133a122c73840d79ce6037c059c9350bd9028e69486711a31020607a801f0072020405186a50756205c059898106fe045c1ea80d718fd0dfe6fc8c9301af17b421785330a0902ce1d5881713020e1405981171b3e22b463f40b388b2382c6498e09085e27ac3c186b309d1028e35280a30166116449783d50d7e14cc13783eb09621d0c26b82d701ae23b2059ce8f1cca09bc2f686710a663a342ea84b1107a135c3a384030d2608ba051c027070a2604051811708b2367c6d0896109ce12243b882670ebe0dfc83140a388b230247058e0914761b0c3b787710f0a1d7c2ec8413102a14cc16b89830961020607a801f0146020444386a50756205c1ce8459056e14cc2f68e731ce21b0c3c485cd063239bc15d82cd0eed020600f80f500721a6401283ab03461e7403984f90102135c2558f8d076e157c3b78319012a3e84059815a89f30eac27c44e9922e0cda051c0f5003e00e42b980a281eb03d434684e88913139c3a04385804e1a72123c553095e12c428e850f0b221d72122c0771f5503d600f868d01ea348412286a51d4509161ce8ea10582122418c87c71cd103d634680f5003e0e7475083ab102e068c03982451d46091c734826f056e14cc1aecaeb06321ddc15d8335869e05ea15bc3ab056d091e0d182ed175e26d415e8731041a191c16a424587562aa20cdc245070903d6094819b0d1a30741f586651a42118413886dd148e28ec3b787031f421914060822f0c5a03c407a833506ba161c0ce872520aa091a332c19b0d1a007c4438e69073a3a8401286a503463a8c36185cd1d3e199426b88048d1b007c345c5f905f519be276816a85831184356409f8756154c04f8866833700e474389810072066c45d801f073a3a341608e6501ba3a3c24485b51a390b061608820833700e400f839d1d1a221c732826f01ba3a3c244819b1a3916d61d58553056f26ac257419b803e0eac03b8fab00720374747839d1d1a006c2a981b10962115426b87408147221c732409f81460644431809f09da119200fc78f003e23a400f88fc8287008434e40df91ce39ca00fc0df1cf600e47448143003e10242da8e6b04de066c6918a7909ca32943638690833711640cd876f0e6a3e3412582b6803f037c73d81431d36037475585b51cd609bc3408ea9003e122469146558cb21eca00fc07b003e1cac45d83c50b5e167c22a82d70de5037e38c81430caa007c2da80df08b2066c44c876f0232227c7c646558fb21c641ff8143023216d445d80dd1b3e36843468d8f09ba16bc13784550e81167e0d1859e8b6b0bb44f7459f803e2f5c39681610096234c2834051803e0bdc49483730bba167c75980510caa068c144459f85ee0dcc0fbc05117ad050e3c7871b0b3e050c0fb85b50cde1a2c45a8c1e8d1716d4337845907d628ec25d876f085e1c0c7d08785116a32944668d228cdf1024015869d0f8219bc60f8795184919be22c8a3b0ede1e1432284130cde3aac69181e91d5119be2e685390a363ad22dac4590dd2066c3b787351f1a28ec26b8c170afe1c220cdcfa10f0a104c29983b706320cc4117826f1cd614e47394143807207dc0cd8e650b6a3474744866f1cca050c2fe419b807207dc2da8d1d04e21164015869d0f82066c74745b58dd2399474485b50cdf288c05d8e8f0632)))) (q (q (ReplayFast.packedGroup 6 0xf84338802f0a16167c7a48f431e723d1c77f897903d2090c3d887b31986177e23f8fc10dd623322cfc67107c200bc285859f0236177c34685390c4238d428d883e8c4320e41c68e1f04ce1882346c2a90a3638ea2efce310a3629c22cfc1191b9d142e2ef88f0805f00bc43e83f31136167c2c885bf03ee146c28541278702049a338c5d9104219b41b18a5f1e5d19b62ec86ec8ccb340467b866399f60c0467f46558e061f3a2dbc5b71bc9146603d85188c8f090c3134401880207da31ec46108b63dca313c46104e2222c42e461188c228ea070c5c501c1181e63083eb1e8916de38e8de08b6b1c746fa45af847e158a2d3c01706810e5600b806d073e11441ca8401179e417a2cfc02f0bbe010c44d887d127e2d4a2c5cf8d079a30f41f58f008ae7370c08b8e2c8abf116431e455b88b20cda2a6c3bd0c9a181c4644507834605ea282c5f9075640ea281c8271285091e04f8246864b378c08b8e4c80a301442fb80270d3a17641ae83251029140642b8e7689f300fc74a44c988e213ca24dc03f1d49120601f8eb088db173c64d446b9c6238d41808e3887a70d5474943c98ba20d521c7ca370a09024e2c58092849b1eb4013835d071e1af40ba4051849a01420a0c11b1b1501461e980511b32009c2e781b11bd5014602883d30792050454443c980a20f4c01f85cf0282009c1ae83c90817045c72a43d98b9e3c921e9c051018a046408d8141004e173c0d88d888627046c6c140c5807e21c2028c0270d3a01440628e9307a60b9c16e85cf06263d721e9c02706650d4e08c8db6818b014406283498232046c6c043438b9e3da408d851b1c8d0c4e1ae834885ef045c6dc42119b76045c71240fb822e37ba028c05106860d5407d802714ba06c61ae83c881f70e94013835d039606c202bcddf022e3922028c8e1018a1eb4039802703460c4c17b837300a21c4c10880570a0603942388a37091e15641a980fa8613046408d8d8c818b01cc01386e905da167c84180c506121b5a1a1c8e1004e1a741a181190236212c6c58d8d0602360a1e4c1cb07920c220e5c5d90b96072c1e4c2e705ba0d220d8c66d0b9e06c21bac1191b110d762ec88d68693089c17a418d831a17c21a1c2ed13de1ba2028c05106250b6e4298dc4841b08340ba41f789920ef20d8c1171bd5052603b85ab08da27e207dc1a300e60edc1a4817c81f3169c2d88507010500fe01f86a5007e010c1aa81491a3e03ec7338275036203e48508e9105ae11747f387050e72065c7e0860b032903ee0d8803f00860d546ca80d1104203ea0d8c03f00860d540a48d1f1cee3a646ca81171bfe0e7474b82130d163a420a4c149007e010c1aa8d95093603ea0a4c355007e010c73b8e991b2a0eac0d88e6704de05240fb8e85022e37fc0d1839d004a3a5c16d879b06ea328c22a842f06b50b6e01f880509ae13b414782d70572127c0a5428f95f6078a0fbc26f00e60d5401f80431b2a045c6ff87bf056e068c1ce853306ba3a5a0a4c03f00860d546ca81491d2106c601f804306aa365444380fa8293027c07dc1171bfd00fe2af803f029203ea01fc55f06c600fa07dc03f0686157a07cc32d01f615cc07c40d18b8a08ea01fc1f71b3200fc73d8eab0abe034469181b11cd611ac754828f08163a6a147cd99022e380c147854d13160b6a147cd99022e380c016872b0036262c2fc828e81a307dc6cc803f1d1239ec755855f074e00a484180d107923a6c1e9800f194a10bc1ec8ea908d70acc3fd43d99cf639ac137899506b70d6c19b43d39b323a240688e6b04de045c70183d3063208bc3a385cd1f1e3a9c0f182d70eb10f262af8029074e420c235874908d6156a068c0290d3a05042ef85cd1d4e20541738abd01a100fe0fb8e7b1d5636642af803f1a460f2473583d91d36045c70182b31d52102e32a81e887b307dc6cc855f022e14c470143c983ee00fc0d8cd990abe16d43fd403f83ee39ec7558d990abe0e9c01483c100e62a941e48e6b04de06c408b8e0303460acc01f8ea9010e140420583d90a6615642b787e915d50f667358e7b00520f0455283a7076e1f7418c83290b663ebc14284f303f20a9c1ec83d10be1102e014848101c6102c40541b183621fea1e4c1410ff507de27c81f707921c643b38539109e0464676845d14350f263ec83e10abd04ae09583c889f31c642af85b70ece23f42d785390812157c0fb884f04de04646cf8aeb06320f4e0d1807300520edc0bd83d309f1170616b83190d9500fe2d885a9007d138627086108b6f0acc47e45af91fa157c0fb87d9036311ac0d885ae83ef157c0fb85b6813b09c404e41f78abe23f40a0c02f074e420c37482ed034607dc0a045b791fa16d62ef82ed0c422f64505418b86a2062a2b9c2a117b20a2a2afc35511223a4a278d06920bd0c4e2ee802703460bdc389831309e1156e50c801a8a6300b41e445058b16156227cc56f0ab10f2649587f2824f24ac44783c9024d0dd63ce83a103720a940258375050913ce38083a088ef152c23b44e989ce0a4224dc07507563eac1968989034621041db817b0a822f341a781d10ab50dde1c4837689170eac1ee447380f20cb44c4884108e5093685082dd04990ebe1d789ea88fb0fac23cc42f097511260d18964870711241c144158a9611c21eac4ed09350dfe1fe85608073) (ReplayFast.packedGroup 6 0x173c2e881590826159439e87830b060d940ce8fff0d661c9c06087530e21056672684c71c61043623084170ede1c0c322834280df221c01780fb02621a2c0ac8e271c9601bc26b810c82b317440ac406f8962152c2568569065a42844c48079032a0b9c3e9883700de05ea0acc13101f600bc3458158832b0cb4850898900f221043e9833505a905662e781371c46387c33c8e28826f0eac068805a826b392c2e78e5b0ba21edc71a413181f600bc09881351366144434e85dd05de0bdc15e84d706321d5c35289cf01fe17440cc41358ba2056409880fb005e04d426b84e7096214cc12084e7032a04dc79f419589ae24642738843026f04dc1f741358262056401780fb026a0652120c1171be506560ca8199822e372a0cac195022e37820cac7b7022e1a8209ac46104e2105c3a687570ede1c0c7d086450186030442e862d033209041218135063e20943498fbd0b9e336479f85a71ee904d6246829f0c6a1d6a098c5d1026a065409842f785de0af4258869f175104c601789b30bba0bbc35289cf0622428434e851101f60d3c09882f71e0104c64d985dd05de1a944e783110a2204c434c434f9dfa0bde16282d4832b0ffc09ac0fb005e04d40ac85d1032a3c6478287b708310656094832d2142262403c884105ce22c40ca84d70962152c3e9834f02f506560868428826b03ec017804309ce0bdc204828d0d4a0434021812909ce293c299864104ee0f7c2b981171b7a139c148813503290436850810d149d0bde2e8802f02b20bdc2458efc85ef056417b830381a21c2a0cac4610d8624ca0acc505005d00e602184690bf200e421e800320be12cc0ac843a830301b450388a2821b14cc2588567032903ee2e8802f0912043407d818111e6010c4438e448303010c18140fb821a00bc02180fb110e390207dc10d091203ec0178181110e010c72382131c41060601787a903010436244802f00860f740868f3111e63d92086c0fb005e12241ee84930252043423b80431e6a26cc2ee82ef0e2e0af4520836a88ef00bc479804308ed124e02190a105de11de08b8dda87bb04a424480fb005e06041ee804309250f7602183dd0426045c6ee43dd80860f720c0c079065a42844c488b110820b9c1a7847703010d3e1a7817500df01bc5e64493822e375a244c0d7005d0f7608b8db686d712c4257851d116226cc17789cf0c921352181cf35073a38ba07dc0fb005e010c47088871c79031e06382ed0c462ebc3378bbe8263192416a410d80863bec4798f0e81ff0b1441d40fb805e1a2c02181171ba500be2e8802f01f604346a688e1078a3d0c14680ff06d60bbc71983dd21423bfa07fcf391e863d1c07f8f490d8604c41818e328263146c52e40ff9e86122471982ed01fe04c477f4489822e3722086c0fb021a11ae08c8cf2821b043447080fb05de0dac3f790a1057a0c64235811b1c6a38ec4468e1e88d7046c718410d805e03ec4708489023611ac08684931e76230c7a7449385da00ac230871d0ede146c831864504ce0cdc154446b88d638ea244c11902361f046bf410d8a36296a07dc08d021a00bc1e2832709260a3433680fb1abe12241b58d0f022e33e2244cd6f1ad225646b68587060711641e2812909ce14341488a0f026a0de449640fb8cda0f1407d82ef0912129c1818a4c894f0bbc1b583dd1c921a7415e800700020c6432a8aa70ede28b43a543dd84e2118415e831907b9122617783c50b9e0c0c78f40fb8cda129c07d89c50a7503ee07d848918c6395c01587bd19c2142e0788646891303ec13885cf0912146c7248e590ab625e43d882430ee63f0464c8017129512267c08e551eda25e401582430f7a337a07dc27101f6045c6f640fb88c2122407d44a78b3e142a07fc27108c21f1c18c80ff094e1d5a2cfc1171b75161e68785cf0a3635aa29dce530b9e146c7bc450b9c4a146c52c43dd8eae04dc07f410d811a0c9c1d2802f078a04341b582ef07ba0fb418185cf0236344a1eec3ff05de0dac1e282bd06320f743f783030b9e046c7308e4d111a396a1eec2ef078a0dac3f783030b9e07d608d8e28821b0c9c017849307ba043408d8d150b9e146c6ba410d878a0a3428585d90a76116c2e7811b0b0e00ac176851b0f7a418c0fa8eb318d6339c2e1810d048603c413288468b0f04646c5453b8236393c28d88428a17046c2e78e2b0a363ca21eec3a507ba0fb42e7850b0a7635c428d811b1a2114ee180811b1aee146c68b450b874a0fb46b1851b1a1a045c33243dd89ba0e941ee83ed0b9e046c285845b118614ec3b787030c8a0d0c72e851b1f05142e28588251ee6146c725450b9eee146c72843dd874a0fb42e783dd0a3629fa1eecf1711863caa1a1c2710e9a0304061862d0dce161c1b289d903390c9e2ec870a805f0d0c0178d590236049e68585cf0a363572017c343005e35342a8851b02363422017c327024e00ba1a1c6710a1623841ee83431ec23cbc7ad8f571e16167c7af82ef060629222cfc97903d2090c3d887b30bbe333a1a1c50b0ce20f74470834306d60bbc2cf89c1057a0c6431085390236229c71043438a1619c41ee88e10686173c3468f630a362702346c68d0a72046c2d087830d661a4428d8f0d03d23d9a348ce4510723882346cf590a36188608d8e3c87bb0f742e4823a8b3f046c723450b864e)) (q (ReplayFast.packedGroup 6 0x400880350b9a3c1478084631dfa36d478381170d321b0c70f89fb140211c4279828710b6267201ac3df0c76010c0ed85cd055e09bc01a8f411e7e15cc3618e31011e0a1c1468d4b08c22672047c2b70eee14cc047403584de010c0ed86990bda27ec32f8533096214ec0be84d709da0adc09f8a97080e0a1c08780350b090abe6e58f3b021a353c08b8e350eee068c15b88050b46152c2a0825589da28bc0bc86370922091439041bd8c76060c0b8809b039a0b1c1dd8b9106520af44d682e900e614ec29981bd0b9a3c147808efd1e0e290c69e41bd839a0b1c0b883bb06520af4174863b030614ec29985cd0ada14520c1c17100862ecc29585d5077605d40ee801102de18e42f780f50cfe101c2d9849710ea18720c0ca2f0fd6149a0b8c2cb114505be0e78219114605d20a9c2e902a5058e2fb8019039a0b1c1658233097e241c0de83ba827305d40ee816282070ddc05bc175043209645d840b18b9a36fa04dc1db002a01b402c809b04661f540e684bf05960b1c058850d17220ca40c1854b027202da058c015039a0b1c1658233097e1f54058850502ea095413482af0a3902c600a81cd058e0b2c43783830a220bda04dc0150076040c1d580b109ca05c429d854b0135040e1988a050aaa27742fb89fb140224f2058c0150756076c058879d030214142c140b1802a00ec0ed89d7008600c4058853b0a9614bc2dc83e501d60b2c48e88af03f2033c1dd83df08e22e4419482bd076a0dbc39c80e90df203bc29140b181d60b2c48e88af04c2010c067801513ae14ac1cd83a3016205d42a5882b0896040c3cb847102dd165e08b8dbe8a47148c2e685879b7e045c71445239b6a30dc5568e1e86570ba419582bc87cb0f9402180ce813714bc28f852300da2c9c10f812d058e019c12a809b10e505c600a803b0756139440b8ab101f62ecc295825502e20aec165850c82e30c8c0b881750216415a1f2cb0303360f922c2cc43021a2f9a2c1c015039a0b1c3be43e5802a073416582c70efa0f94295c2eb0a050f9600a81db0a0a2e4400a83ab008621dc01d806b1f560ca428883e5057a14bc16b836f0b7224740fc847103c203a439c80ef0df214ac2e68c531bb22ab4721452b9b8a38bc5568c4087cb005401d887700d60eac7d5853b0a6615b41f2852b0ae73cfc79d87cd1e8115b62f68565022e277c71a45659b9615462e68df08a7712bc500820e816302c4837818f020605d21d1c2bd0e6205c41d1452f80863e2a1cdc06b002a0eac7d58991007612bc07d8a01073615d41078791016105be0b780e88a3b010c4eb88d90062250c27b89628a0b010c4eb83290a0a00c2288cb910652152c848450d82ea09540b1450585d20af2281c329057913e60218f351b8a0e744294099813228f46ae44e38022285226ac01d00e6038c0d18a3489670e946c38de10f3a12ca0a1c4b31bc2321c67b826f0a4a11840a144b3864e0c5467d44a78f3a35f2218c02d0e550de6354837902fd10b613784590806174c1ad84e309b610b421887a2838317e421e81c0888300641a0426b8bae262c3b2826b088214ba249c883096110de2fc807b086e1092050cdf70142378a219c433029510de21b84f2834f13dc0d3814e891b116c22e8f3086d70fac1b542358492075415182348917094c09643118622343a244c5cd1eba181c72a82031efd11de4f48e5a889f049c7bc40cf889e22ac50c80cf0da90216042852488df09b45a344639dfa1164780412788c2049a089c08b123a286436a821908c6044a188c1d706220762227ca190daa1b6c4684443834600940a5443b84de11641be44298b9a3d721d7c4590a4a1dcc7e083af0795106613784590b0208bc20987f91c65105e78685cd1df50fbe078826d0a4a117433543dd84de2b8a18ac85f200a1bac18a8fca823b334c7b58c5708c204721ddc1dd0ef50ed60f081df05ae099c1bd436b81e2165c378436583fa11ba1a7c31f205228821a1ccbb04ea31c219ac2b917a20aea193c52508b21dcc7e08798864314947e0831f8a723e1a032c21f00c90c563f087e2862308fc0fc882c85ef005c281429f874a1f7214ac909120909162dc8320848316cc227420f808619020ffc06b14a5072e0218f94833b0ea4122419b87560c520cac5b30ad905a60288e6a805f0714017405180a2031a0abc0ff018a126a05fc0f102ae104a020c0f104da1bec38390050dd6010406080bf0fee1f8c14a81ff06c2066c2c241618026217a0acc45b026314e450d4127947603c4419410d88b6058207fc04300dd031e06380ff005e010c27c40ff805e0d52063c02f093600bc062406f86aa13e2017c02f018e0bbc15e869d13661774288806f0912203407f867d0aad031e063806f021a17442a8851b1a11043603780c70ba22b02063c131005e01bc0ac810d0912049c0ca8225018e34442e786791a25031e1d5802b10420bb44da80c70f7a171415e8731172205cc0bb800d095e232c1dd81eb05aa186c1cb8168832b221c686412782b201bc0178043024d0566037802f0252173c09a80430756232c16289190a96072c2ec850f041e1a0c1da4135822e33f2086c10d005d04c6098806f064e221c683413180de0c9c08b8cf0821b110c01c40fb945212c2037c88700de00bc09880fb0d1604d42308271021a135c25684b10a66) (q (ReplayFast.packedGroup 6 0xd4030806501b72a6c79c406580c200d40328a9d1e910196030803500ca02165558dc880cb00d403080650022036c7a28f5d19be10bc0428f7881b7173401a81171c660044041812d03ba08fc19480db017635347a389791e85019601a8061039e01840a18001006a01942e681171c66092c03080351986076c6a68625123603c4060847f0785092e79781a3046a3d1c7a1826f08b216b4124c24b0e8108d62ea82f10866273a0a1c0350286073e7a28f5d19be181c23c8f788287173401a80651986045c71980db027735341f78f4281b7020c0b8877706520eea041c2c7043a075a032c5cd1889018600c803b01060194030801904ae29fa041c06500c2020c1a9406580c200d404181431e15018600c803b01b6006412b806500c2020c09d406581b600d403280db00c2020c00c825702322fec0e788771909073e00c83a50f3a33d41f78dd6837b046418941438bae050a06dc1bd01b5050e00c89f1028506f600c803513e2175c0a1c3f3106224e446a84cf0b7e282209dc1191ba5036e041834900c3006401d8877006a020c00c80611eae036c12b8e4881b700d408b8dde80c312f4041803500c2036c00c83a504ae04ec3ce8d58827700d4667801907de3d6a06dc019006a095c6284061810612f401a801901b601846ea8c89027627c467c413b806a00641f78de880c300d400c814300c204ea0a1c4cf022e20c471f413b806a045c71f8019074a00d408e83110596013c1c08642823b00a484140db806a2a1a04dcbf106722f8a041c877003200ec01a808301363c4c08c8db8813712f401a808300320e9404d811d1b8614e408d8d7d094e33c446180db149e370426784d70baa0bc405d836d0ce5047608c809b806a020c00c83a503b630ec6dd8cb91e3a116408b8e250f3a350c29e8802810712f404d808300320e9408e8bfd0236360c3ce8142823b046404dc083006a377c1e28019074a076c7b5826f022e39243ce89071abe0a1c146810f0239020e00c83270106046408d84b28107006419380351bd2020c00c8327006a045c6b48019074a1e74729408380320c5203cc1191bc501863918558809f197c330905e806b026c0b8804f006a0cb44c480790e3e03448508841059e2e440ba8249046a2e2400c81cf03a20a9c2b389d50a3e17c2027c331140a15544ee88c50cbe013a01ac68b010600d402180611b6e04ec01d82cf05760ca40a7c117074638820a6c16f176104ee0218083006a105c030c061059e0aec19483190076000c43d81710136010c3dd813b06ee07740ba8bb103f20a8c1cc8faf1ab504ee16787bb05760ca418c817101362ae40d0803b0006264c18d804303b604e417c877916b60c2c3438bb11f3608fc3078595096214cc2a5817702f20b6c09d8d57092217d209dc563085e321408b8c9682730b3c15d832917660b4a030c09b029a05c400881cd058e04e41c58b91065214ac15e89ad000e0ba409d8f990a76152c29785b90a3e01820a6c1710136010c0a6814f073a17347b48f591ece3d8c13782130d86023c6ae414f808626dc04d81710b9a05360218f2d1b8a3cdc08b8e2f073a3cd40a68d4900e6009415b81a3100a152c2a0891f04a9053602180a584263cc2041c019039a0b1c0b8809b0466197c2618083014900d601a8019039a0b1c0b8809b0466197c26181bd010701744b1814d029e020a0dec035014b00640b8809b0466197c0e682c70149053e1948138814b130c44e80a50776241c194808312c5029600c81cd058e08cc261814d12c6111c052814f03b905361d580190f3a07341638233097e130c25584f7029a05e4194844703ba02920a7cb9105d2053a09fcc03022e3042081cc8d022e326a041c0430a8e2314027c073029900d634580350136040c09f81bd0636264c43d82cf05ae0aec041817101362ae40d0803b000621cc1d1817101362ae40d0803b000621cc4c982d710f6076c17c881b009e2d6c3428bb10c1e17d41f482af0686350465b8c390b76049a1a1c45908f20d0c3a142af9b7a045c71340839e0a3c0477e8db51e0e1a6414881170982135c70f84b102ee020a0dec0431e563ca47818f17197a10bc79283df0d32116447f86c313f6280426b847113aa20044ff4103827e06f415782cf05760ca40b8809b157206840ed839b076a040c027c2cf05760ca401d800313260c6c0b880430ef20be446d8bb1072e2d6c34286870c1e0a142ca85f50962013c0bb80e2876b0b3c3dd89fd1ac10e6e16787bb05760ca40b8809b1572068401d81db13fa0e6c1d1c37702de13fa1cdc2cf05760ca418c803b0006264c18d817100861de417c88db17620e5c5ad86850d0e08fc30782850b2a08b42fa84b10e96013c29981771f82038c5af8c78855f06f416782bb065205c44fe8dcb022e040c71a41bd827e0f7c04d803502e2010c0ed81bd055e3dcc6f18f771eea09bc08b86c31c9a023c143828d1ac618f44ce42af813605c4021810d055e0e6c1d183af0d3211e400889fb14020fac2648bee87470eac6b8879d056e00940d180110a6620146338b5f09ae1e0c3b68888873733a46728c7b19ce1b0c137808e855f14ec29985ed030506f604d81c5173a2e6c7a98cc71e7a3d447a586c30859060e6f881171cb504fe2958bb305a6060a01ac68b0c7605c404d804303b6060c1ef81bd0006) (ReplayFast.packedGroup 6 0xc402080850076264c15d836707c2053c6db4085821201040508031010a264c16b83ff0232370c6de8bf71b820c343b086e0810b02840188035010a36ea084c031006a028411e88e2819f005406740a18212010401880a101c304646df85cd1b69033e06786d5123a09842fc8b3d01c1042601a80311e3e010405080618b9a3bfa018c04100c200c400a8b3d022503862508af480c3010406780318062018401d8993059e0aec1b3831905ae3e5c1d1884a81171f742d8808680cb32fc6628cc904de137414740318062022c01880610082038403284e30022159429283ff0ee6043c2e68dd90b6a33f2070c4bd00630184020803100ca038408d80e50b9a09ac6c440e584d635fa070c041025600c6018801900ca04ec032803100320004001806100820ffc070821b1b89038607080e50b9a37d46f884dd04de20943a08cfd08aa10da072c1db1b9e21946e584dd104a0a3c3a08cf305ae11540d186cb1f0a0394279832902120a1209dcdf70b9a3742018c1cd058e0b2c02081db00620eea087cdc51b9e1c7467940e1823622146bf40bf991a17346414031865200c205bc117192901c627883be806301ec39589ad0352069401840658232018603082cf006a01944c982bb05ae0c647cb8de880cb0194030c061008201c401a8aab0286033a038c03500c22aac02080b700c200d41358070816f010403080b7006a2aac00880350bd601c205bc03500c22a7401a8061085200d4020806115560eb455983ff00e2173463086071efe02dc6b5846f089d02de21b84551ef20f2c137871480e3173420540618082018405b808b006a005403880351b9210c44b5407180e200547f9843507ae038421f87e720d211d453940b780c2033c0204061808200d403d806103823722030c04100c200442f58035097a25aa030c041006a018405b812b1b9102de01a812b04d625aa030c041006a01840508dc880c300d403080b71e91018601a80611e5e02de02080a180f60702030c0b7006a01040ed807b00c2070466183ff1e8e045c25a80a11a9a246c0788f4308c2244421140b7806a01040ed807b00c217e40e084d119860ffc7a381171c6602846a6891b01e23d0c143862710b208fc250810e814310dc22a8f4304de1d0419b84d70f661c24802857e80c3070462240418082018416780a10076264c15d8367074629fa050c035008236ec0308085859e045c4c982bb1c4a0ba416f8079864602da030c07900c2010408c80b080f3010401a8aaf00c301040308db5006a046477f404180820b3c03c80a10076264c15d8367010a00d46ef8993059e0aec1b3811b017e360a03cc04100c2028409d816f039e2ec44c982cf05760d9c03c803a839f0b3c15d8319047e08b43a586ff0076004400a811b039e32446038309085e02243e8903701de34040f4c4550371073e16782bb063208fc116874b1f82264c1b3803b002a14e45af80bf18f905be167803512ba37a209dcae7006a3724167803b000600444c982bb06ce046c6bf837702e207740ba8bb105461eec1cc8cf28143046405040cd93260b3c15d8367017f0ddc0ee40a18082019601d811713260b3c15d836700ca08fc042cbb100f30c1c0b74065806a264c16782bb06ce0c6416b822d0e8e3e3c03c837703ba019203cc2071ca501967fc8bb08083019402080790b9a0282020c041002a021403280a1167a04642e68df719fa14e4136891d03f2077c39c8a6f1be10286020808500ca018408c80cd11e9010602081cf0082018409d8dc68083021403280bf023217346468df715f22bdc21780a10a721e0c3c087870f161acc3b4879302363624159802d1bea022c2eb898b180607a41d8804119fa021c3f68df109e609bc3fe41e98766261425440bf810a01940308119023635fc04582b31b9e374429c898b017e33cc41c8dca817f0acc6e7808709ae372c432828f0b822baa042c06500c2021405f81cf00c201940428a81017f02fc08c81e9043717346ec41e9802a17341d78df0817f04646e28dd1002a0c846e5408580ca018404280bf039f2a4c09dc11900c902fe03080651502021604281190b9a37646468df7014214e43c187870eda1e4c05f84a507620f3205fc4a909ba37d45508df0810b04646e28dd10a72046c6bf8085025a08fc21d8dca810b374429c8dc519062fe40428cf3004a068c11a8dcf0602372a042c26d08b602fa032c06100ca021409d80351556018403280850276050e2e68035019a102a09dc0351b92045c0668e32810b019401a8061010a3db401a8deb1f023d1466f842f074e04ec00081431efe045c72a8f7904de0d6c22a845d12e20fdc6b541438566102a09dc035011631841d3811d1ad60fbc7bc408580c200d404285cd1e7102162e6803500c2330c6e48065011631147a481db010a04ec6a6891b01e23d0c22e80db01823d1c23f87b103d104ee00080031b92175c0ed8f4304de036c7a381171c66262c0d1808709ae1fb414788a105ae038c365887f06521a6a06dc2b312d502160458035188a0e9c08e813a80cb00d4030806501b600d40a1808483230b1c10d4143806a050c7ae80351e8a00541d78f788287173458180150106247407581f904320b2c0ba803500da0ca40a18d4d1f963d0c32a8734828701b40d4909102f6064408b85591c6616a42c4808680cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc1c940eb98c607f44228f7a81d301dc0da8ce119c62f840fe845708aa337413780df8a12288206ccaa5036a0e9406c8093016d036606c81b5074a037c07481b5012606f4184811b0602361a074c3a50236024c6c540df8232036655283a5036a032c049c025034603e43ee80930ab102ae1ff83a5011e02ac06780d900d61efc40b80df016e06d408d81191b0e360c6c6831f15421e0a06fc2e1073e0fa454381fd138e09bc7d7886d063203bc15e82eb10d1036605f80b7154a032c08d81bd036a212c184811904de116429c8a7518f9032e54381fd0196045c64c88451ca5032e6f48845191102fe552870c8157023c05f8017078201ac228807120be1c8c2ba80ab019605f205fc00503b62a9405980cf017e046408d841f0b9e049205fc9c7150e07f44228a62816f0d244f340b3924a02ec01281a3068a2892047c0eb017e03a404740958e6a19143fe8a18811f091c09681b50756023c035881701663cdc6e28f35188207f4798826f022e3ebc5108e2f06321cd419c85070c8a02540f4833681670eac0478817025a06d405b80b315720eac40b806b06ee00940d1880509ae13dc276816b02f2109c08282d7037203640ad40b3889a268413787cd0d8638c40598402816f312c79f8f4d03fa03c2047c12d036a02dc79b8dc51e623cd4361826f022e38bc55e808e816f04b40da83ab00e62ae40a7813f030a02dc15b81a301be14cc2a581790286041c12181b902b61154133822b06fa1d1c7a08ba31e7502de0da80b7048605ba0c2c5730b0206620b7ce351c6238ec137855f1fd504fe79f8f4d131a04fc2f6414f800a06d400d879d131a113405b89a1108a1f340fe8c0c828733042f68cc4816f02dc641413f8a660ada074c4691232232c2d38a3d0b1212dc263800503b62ae409d85b90a3e13b4290868708e207dc326860d06ae17d443982231a4e0a8c45b817701d104ee2c481790a1e091444a40eb8d1602fc1d580eb025a04ec40b883f036a001413785cf055229c45288f51198e2ad42ad413b825a294441f81b504de225c2e781fd1e7a3d4c7a88593144104b6002822501c103ae05f80ea821306d403740eb819e03ac3df810903fa005c2e787d5025a396c7268e43120e2a5c26b8962825b26c408b8df11bc616046fa410981d62a943df8109019d03ae0678aa500e603ac08481fd025a11b412185cf08ed04b60fe85cf022e049664688451be1042629f85cf021103ae01282b70346024c2a0880509560f5205fc3ff017e06d4067c00500dd02fe06780eb017e0eac112800501c2205c092865709f2175433e8493139e135c16b89990b3a3302092c39d134102fe07580cf073a02fc4d0839d0cae145427c80f18bda24d454b40eb819e001411280e1073a19d2070c01f1d09033e0678a3d11962464263800503b6062458383fd0d761582067c0e1002e004c067800500de03ac2e780f1108a07f409f4109822e300a078c46d022e3232075c00500de173c0c140e1846612fc261890702f213d44b140cf88f613f422440bf83f2049428f88788173094c04b85fb0f1a01d411c827903a20d2c2f1895e8083116413780410e8e1e0c1158185081d028622d87750f1624ec2d2409785a20282030cc4d117638ea020cf8f0eda0f2c21c81de806301ac51f400583b600c42fb87b5000a0cbc129878d046e0af44b9836f05460a2a01ac097019d001601880dd03b600c401a8005032204b40ee832b04b2087c48e8b27002217dc84a805702761a3c003860f146a1cfc1008316806b00c405c801501d60b2c163803501e200d405c80eb058e0b2c00a804100620d8c1dd832b103e02fc2e68060817f04642b28dc71b8a373c2c08d7e80c3046c1ba4035808200d405f8f1f006a018205fc0b901d60b1c165891d002a0104018806d017e0d8c01a8031212a0b5c0fc81e10e721cd47e080e107760cac24440e19f423d0c79c8f2f1e8e195420c8d4c817f02e400a8108817302e401a804101c2018478f40b9817200c41b18005008217dc0ed90950f4a0cc402b82d70d1e0d5c1bc85330286046405f855104de078c39c8fc116be2a4a0a1c1db1502216c0f187391f82104c08c848d19e500162fb80f3000a020c4e4881f077502e601a803106c601042fb81db212a1e9419882d70172015c34783dd06ae078c1bc87390a663f040a18ab316be3dac62b8f57024e357a0a1cf431e7216846a640b9806217dc0798005021102161638a44808300c42fb80350032010421e807101061c8c35b85e503ba02e2020c4bd010a0104018801902e2020c078c3bb065629fa042c8770082050c01a8f131e3a30ec01a8cb90062076c84a805705ae350c29e845d1fce03c481280c0808300c400c808313920104042811b02320d8c1dd832b1b01021601880190106272402083bb065602144254057866227243bb80730275010600c8877006227240278083006a050c2fb833106f215142a7836307760104195842b00ad050e53e8030810b0c9c0de4057806a271c02b80850a4904ee4e490950f4a0cc44d682c706e20be2020c041077e09fc82f411384320754156818c8213020c018803502e2425451182d705d605d410c81d5047e1fd413789c6810b3f044f389eb138d00c601882530bf60212050c21d03a502161968676808316e41fe88d48063028443d80a1059e) (ReplayFast.packedGroup 6 0x5643ba87b308fe14dc29a86f10b4a03042898f4303761c4202ac05500cb11ac6a6405599e635240028157036a355411281db022e34241ce8d53050e0a3442d8d4f07be1164399404b807a0154025800502ae019404c8017000a055c04d8451033e417c5fd81fd00da0e54416823f0f76192c149409b802e0e940028157016e046403684e518a209040fe882d202e08fc18c845120be01c4149864b0575026604c8dd302323d5a04cc26d036a02646ea8ddd190a14e4121837d08ba375a04cc1b5000a02dc08c8f61199e090c7ad868112f23d7a032cd59023233d2025c00502ae019402585a7036a173c7ac8dd91ed2045c04c404b80ca00140ab81b50d8e173c05580cb01363da46688a3d0096244a065cdd91bae182c46540ab9eb2333451e87451225026e08b86c70132246446584c7157214cc208842b06fe0ef204cc5cf1c860e747b182131ecd01960328c730b4e357404ac0050b9e055a032c00502ae173c04c8be903fa21146ad4055807a0154002815700ca026c05581b50196046404a8de6819709b40da8f7119c6116c121892301a62064632409b800a055c0da8d6f02323402032c00502ae019404d80ab802e19643ba885f019604641cf83e901563782065c39f1ed60fa4055c4610795026e0da80050cb21dd404d80ab02b206f434085b6815732246ef892311ca004c5ff409b8cb21ecc0da8005022e046404a8e490d023dac2118f6e812b0f0c23f86590f161dd43dd826d01fa239422d86f10856000c0618a1b07d2065c29983bd178e05f2032c00502ae06d40328cf919ee046c67586810cc50196032811900fe00140ab822503b6357c1cf819f07d22fb46b48287051a0f740fe886d08b2061c4a085e9132d02266b5811919f90196002815700ca33e467b8c6d0a72090c21d8cfa80cb019408c8d5e80cb0464002815718ee1ebc6b488451f4e07f4215815f17d9018663b811918d901560028157036a01942d3806100aa0222030c5a70cb21dd42e7839f0c7a079a02ac5a7002e00140ab822503b60e7c1f485cf00aa358c5658383033e0bdc5f78287051a35c4237857b04ee07f443685ed08b212ec08b8061122a2a5c24385350e86136c1b0813280cb00140ab81b500ca02540868cdb0b9e248c7bb8a3d18b902560028157036a359c6b986790113173c6bb4065800a055c11281db00ca043432c87b30b9e0a1c1468089123228f426b85fd19aa248c62c408984da335c31e8f730486244c4918957066e07e462d82b11ee9019600281570b9e019448c88cb147a162404480950cf2134c4224095898e33ec08b8d11157213b40bc808f888e2252044cc750cf231e2032c00502ae31ec6b1846f1ae2090c115874700c21acc2ad40619aea01541ce81171a2501566f1810d19f9012e0fe8c54807b023c04d80ab036a00f479b8f2f00aa0ea40258f351e6209bc2708e2f0bf2018465f88171432310422a81fd01bd0186137807704863fac3a3874b0d661bfc19b845503721094077842b0111015601e8f2f036a3cdc11281db1e5a14e40258f35023638bc0128f3104de2bac18c807303460edc283838f0ade06e41d08559054a16240a98284809700f479781b514be0bc405d8a51008317543ff403d836a01041d480cb012a012c40b80550252268c137803d09ba01942668060807b09bc03f80b51896036450c81fd09ae115451083c70e721cd40aa86f90c8a00f40c3862a80ab06d426f805504de03640328c0d09c2313206ccc4b00cb28640fe8a8c80ab3d3471a8c4705b228640fe895a809706d447b819d0b9e012c12189a304de3fac422874703fa07ec08c876d0d661f0c6e88dcf09ba1b0c4d280550a2e18a2025c025000a33246658cc500ca137413782d70e82109c00d8455009606e204ac077075206d47a48f471e8609bc06c8cc3102e31140fe809503bd0366137824313323fac16b87470bf21acc15e8337063211544548aea81970ffc020c0cb1502032c06c812d024a01044d14125836a04947aa8f4f199613741218feb0eaa3e32092c539024a33247a68243087504b606c80cb036a04b47aa8f4f0d923132096c12d03fa0d3c4d1412d98960c0462341258602268a083c1191ba103660658a810196041c06c82bd05ae001408d8e3512a209bc22c833e81b306d418c80d8820f06d4002868081b3046c71a84851c75032e0da8f491e72032c7a38f4304de160422c85ad049238ca065c1b51e8609bc22c8a5d0cfa175419f82d7139d02ae002809b011e3a2400287288137023c05580cf0196036422283a5102e1efc05a8349013607f408c814109ba046c6c18a971b0d026e00b83a50232046c04d40f98236304a06cc3a5102e1efc22280b701b22ffc6f68d8503fa080c075c3e9073d03660da8a8703fa271c1378a210e721cd47e08fa10c8a036422c822f022e104c31686931cb103667248f6f0f9a3dc2065c0d90246032c07580f181e204645fd88491bad03c608c8c8481d7048c03b81b501d60464078826f108a07f460287c5180d03c603b85cf087a029c447854301e237c2075c12300ee04645ef8c8f03fa137422b8455191609bc18e40e9999e31440fe88451eb5032e09180e9036a032c63281fd108a3df2065c3a5024603a407580cb0b9e00940d1814901f21f74299810704de26643f28aea820f3de421e80f19022)) (q (ReplayFast.packedGroup 6 0x415c518852d0aee011c1434125874a0e9c358404788560fa413385c904760eac06d83a5074e0ea40dc806f08aa05742b58709076e0b5c18c8125025a2d8c02383f0825b0e941d3874300461ac2092c3f90e86008c78540db8b8e036a089c5d90226063415386cc823b1d4417382ab02e904363a882ed136a26fc15e4089821a0484044410d80b6031c3a8810d10ee006410587c9158e2eec30f800703ba013c17387a703e104362e68d4d0c76031c2ec820b023a046c684802b06e604f448186d90b860bf40c640e5835a05fa06bc3f3119d025667780d7023234ca02dc3ab021a175404a808900b6039204ac10d012a043e08780c6821b04940968089021a025604a80d6825f05d45ad8a1e824b049406b800502ae173c044812d826e0392094c4c71232232c1fe864d032a1582092c043018e1d4409285d9041609f40c681810aba147c24e840716e209a417381dc824b031c072858d1325039609080d70086008c69f8d4501ca2464465846909ae14cc7de8d4081cb0394090c6fd018d039606b800502ae008c53240898112048400c80e48243031c69b802308e6351a072c0051a6e04d43eb8d1280d307343a880e500d208245c688070b1d03963a882090042039403440df848201c2044c08901be04d4689411d84161abc12985fb12e617fc14b81d281bf155c0028d37005604742ec820b12061b644cf818d01be0bcc15382fd03a60a241a2824e823b17742b8815081af1a2c08e8d05025234b418181251a6e048406b83df050e173c0ab8171003202141dd832917220ba41bd4129957604960928d31008634bc69688cb123214cc26b8fbd1a69049669880431a5e048469c80d71a76049429984b109ae34d414885d105ae264c0ab41259a62010c6978bdd082617443c181570eda21ec51d8be482430e74682811d822e33ba086c6d3018d035e06b810c821f1d4417789b313520af2086c107021a0d6469b410d820e043467785cf02ae006414a81171a09043608385cd1a59041e00281b502ad03f60eb81d904be0812062c0c51d75037e17180de81e31ba406340ef97ea0464616403f807e39b2074c0e913f612ba074c4af0962280417f40e5946a1cfc0b3835e81bf0bcc0ee40db8ae2014206cc75103ba01a2069c5d102ad032e3df80928027004c61640c5800a39dc0da8f10815711647da40a58086385404dc1191af50196065890e80c3174476340298ba23b32011c0650ba2019401e809b0052018401183a70f35018605280ab036a018408d811919e635fc6e88dc7056614e46e588391b9d02ae05281b5044a046c08c8d7f1ba2068c1598dcf10ca173c6e6837710fe262c6e582d7010e135c1474061823604640724029807a019404d80290906268c01e8065013600a424180ab0e9211541fd85d7048609bc7f587470d6618ac31785f103f22112014c02900c202ac4fa81fd12262952055c1191905018601483a7000a006c08e4029818a07f40148061108a244c08c8cfa80c3010c1c0811b023201846458c7d009214c439a8655190d00a606281fd0b9e00a406988450bae048443e812f0b2202ac08c8df081a700a42eb812110fa04bc2c880ab02323232062c1b5018a175c1f9811b02322fc45f18c070a6218fc5fe8455026103162e780290bae048443e812f0b2202ac08c8c0281570fcc2eb83a70b9609741de833d0c0629ec0bc409b80ca00f41d3809b0156008c3cd40ab807a019404d81b5008602ac7a48f43188a09bc0fe81df07c21ce439a8f3908fe3f047d0822f06320af403683db1b920b5c6a680db022e3d1c71985db051d02ae052803c813706d402180ab0136090c2418f491e8629741378feb0e920fec3a384550d6618ac19b862f11823d1a055c04301563d0c6228849198502ae055812b0086173c0da8005018a07f40e38c6518be318462b8bed05ca25e463140c580860f7400281df0e721cd423f8fc11f4208ac12187af19ba334c1c083da815700a42e78043015607e40fe81c71016317c7f5887d0c5e1d1c22a865a815700a40da80ab108a0312067c90f07e6032e265833c818b09bc021800519c6337c43e82e5144211542848ce0815700a40218f790bae0fcc3f9887d025e164412e89c7067a243a052c3f3073d026e021848319850196032800501890266002848080cb001401e8043093500f601e85d1019d012e2e8804a80ab175433e8493139e135c27a84eb05ae05e431b88c10f7222fa025c00506a900f60258055007a1a2c4dc8f2e807b00f40258055000a055c032868b07fe06d432c87750f66026408c810f1b9502667a48f4708463d0a032c68b00c901560258005007a055c04c80550136111421e815f01e203a204dc00502ae17e4222843d07fe057c04d8119014a08fc12181c70c3212e464540a58fc620b43a381fd0eda300438e8c048137026c11f8243038e186425c8cdc813706d43f1882d0e8e07f43598c5f18c6108c632409980aa00140ab843d02be026404d811917c6212467d409b800a295c0ab4099888a018202ac00502ae06d401c404b807a012c02a8f2d01322a0479c40999a9600140ab86590f66026479f839d0a2902660da8f4108463cea02ac00502ae015404c809b1e5e02644dc409b800a055c02a81b501323cdc05284f8813306d40868099020e3d2204cc10d08b609b432c83c31436) (q (ReplayFast.packedGroup 6 0x1f402f8ef501ea03bc76f407d9dea173402c85d11ce60ea401a83ff0bf232d416185cb1dbe01f4762836901d202541238ef080fb094c05c807d012a099c09340f587d611e465a85d10b9a39cc573805881df36cc02180ee801b36cc00680ef82323bc2006c03d00b236cc2e78e73022e387400c8043039a021411982cb097a0eec006889d000e0a62006c019074a003461a8edf10ee070432e8cb500be3b1477a804d012a009420d40eb9de203a608c8db281cf30fc01e8c3681cb00f46df40df85b2139c46e409d9b5a36cc04e8db081bb173c02c80231201036e01e80ac818b07ac48f84ae817b05a40218e668167009c0634047804e420a01bc047074a0fb401b40578c36185c24c857c808f42542fb87a5060a011c0c5868f0bee23bc08480478bee09f43da80050bee011c02c8057023201c62e68da480af1734765404f8a560eea023c33106b2155407486a6806f00dc0b186a4806f1e9484a83050bee0cc437680c50d6a1ae40648a7d0d6e0a7406e82d5003221dc038804f00ae111c3098379050e16f405981d5038614a42eb8095003221dc02384bd0bce08641dd80ef04a20ba41b8841d017a220401b89f28193001416a40c58d1e199c351407180e2417c2b48920812f025c194814d007502665d9852b00320b2c1dd408f811e0b2c12f87a0811f00641dd404d88b2202201ec4c7095e169c04782cd0ec614cc256803d096e010c062809901b6147c29084ed077a193421586ab08d20c0c43988b70632013406484110f0e1d3c34a40c980be008c784404d811e131c25785a7059a1d8c25b80db0a3e12b4290864d10e620dc1de860d0bea0a8c2c4804308d216e423882c506820134073805b03f20c0c06284d70f6e017c01180c91e29036e0628099011e0b2426384af095a162451e82c50086143c0b580df01b60af206fc08f098e12b40628099095e1624021850f0b4e0b343b184b7056a051c0bd408f898e12bc25686530ca20654047879e818b110416280c481b705dc0a540c58362031a04cc441147a062433e8128807b131c021803d0132232c25684410b120314287851f0a421532062c24d018d026628d803d921600f40218edf08d2017c33c8ef4807b010c002810903b6010c01e80230606031201ec4c7095a135c04c8775079a0fa41de842b08d202643c584c7095e14cc021803d0606104478d4099947a026406d846918d219e462e40db8046401439781fd03be078413382d705720afc0e4823f01b611a478d86791e4d036e25b85fb0471035606a890101c102ce391880e815b173c02c407f8b9a0162036c54b03564242031c54b11f5016677980591c32045c6d7405980c639bc05683f500c639bc02c8ec30166025413880db1db601fc02f806d1966142c0d98c310dd60582036c0951db6118402c8ec300da19543b780eb079501fe06d8edb00b23b0c059809500c639bc03f86c11862142c6598017087e037a06dc0b3012a3be402c8ec300860acc7768ef7013a14c402f40b39b5e02cc76d804301b502ce03180b300b23b0c3df8daf154a0e94068805f00fe036a068c3c50346009420480930d320adc2558804815b018c19887a5212a288c4a9406381ca066c0318095015a3bb41d580f5003203446d740f5815a3bb476780fb00be018c04a8daf013e03d207dc0ad1dda010c76d80fb00220054618847d196503ee0568eed00c602546d783ab01a3045c3ce8e1880c7039477c80591d86018c02f80d10632084c15e8ef71b5e0bc407ac1171c3103460218edb00b23b0c45389350ead018e0218edb08c23be402c8ec300fe3b3c0318aa70d5a1d1c77b876d0d6618441e5871118620fa4317821f01e9018e18c807b0aa603ec26c806280b301641818ece80b31b1433d8059196603442458c3081a33b3c6d780db01a2017c0218edb07d611e477940e59b5e036e08c8eec81a3180405682fb1dd902b608c8dae80ff01fc37a8cb280ff3be46d780431db601fc03d855300c6045c70c809f0772025477b82c11de5018e18c88c480731b8c01c405f82020fc40698e69015a017c06d885080bf018c770805f01a23af2056c0631dc21c2c75e80e5015a39a2072c0e510a102b643b80ac820339a4069c0d3015a21dc76485cd15ce3b92072c0db00be034a06dc5a701a5017e42880db1d92010c76a84c7121636a477484ad095e135c55c8ee3022e017c7098ee709da209409d809481b71084056c083015a3b22041c019104e08cc0e6808309862f1c48382cb077605e42a5832901c9034e0318ee0815b174473485cd1dca36a401d82cf05760ca408b83a31c25018e08c8da880bf36a408b839d1c25002640b8b030011011e0238ed508ba3b62023c46108b63b8a018c5d102d100261d580db00120e94069800f9d96002e08c8da48013008c00481570b9208ec1d283a9001e002c0a2845b00460492005c0230015003e00480470b9208ec1d580db074a0e9c1d480d310b61fc2005c3a514c900260048397008e0404007822109a9002600480470016040407181a9001e017c15d884102ea063c1a6803080bf0024023800b0202038c7ea8599074e0ea4007816d03fe123c23840478b9208ec1d580db17b21a6c5ec85c904760eac06d800f008e0a0c0ba8323031e185401840478b9208ec1d580db0012002c00782a302160a8402f8063015a) (ReplayFast.packedGroup 6 0x173c0818243064a060c16b806f006e11640348df51bee13a46c44069806e045c72f8e61044e228c361806d069a03144b44043802a020c0334015802a21dc02180678072008c02c85cf01fd010e50e80c6802b1a2c0208039004613ec02183ab002a3b447a88f3f00f2173c034813501c100563458041002a01e40338a71166a3a1a03cc4fb008620fc59a80e080cf01a4004806680d300e4037805b018e028413889470dd608bc18c904e80cf13ec02183ab026a0384078866912a1005634580410072008c01b84fb0756003402f80dd024e3b3400a82131b4a014e02d81170d110106037804100a617441aa820b123a001a029c039004601fa020c03900460eac2fc85cb0bb201fa01cc04100a600e403784fb00ce04b42e6801f10f60162033c6d3079101060298041007201bc01b84fb07563ae478380e91e0a3c0436188870bb2166c70f85cb04ce139c2fc84031df9014e034806701d2014c31d804100de00dc27d804307563c1c7808f050d86221c2ec8e1f0b96139c2fc8efd0522100c3d580d480d31734029406780a6010401c84fb02c9014e01c84fb00a601646138ec100de13ec01c80411d720fac09680ff15ce32ac23c868b00bd014e037805306aa010427d85d11b6a010427d8887037d014e074804100861d4437e8181124e27342ae402181b201a4104802105022eda020c03d00a603a4020806f09f6007c02ec751003201562ec820b04fa2b1c302818c80a7010401c84fb1b46398c00c8233098612fc08b8e0d00c6241c0bc4041838a00f427d804100a6173c078858680a700e4096404180720234096403980820b5c002806f09f6007c0ed85d10b9e014c073805501ba3c9401c87391fce2a9402d405589f60014037801f0ba200dc01e8f011e0e36d402e805b00ce3c141ff80551dfa131434c406789f600f4780806f00ce118c08b809f1c3d019e27d803d006e3c1c03782151c3e1bcc133813080bb3f9c23082750e6a0cfc32284231e09014e002806f09f6007c2e88037006607f40f087390e6e1dcc3af8039007a3c04783868b15723bf402a8a6d0b163c1402d84d701be12b42248e1e80733f043b9800500de13ec00f85cf03b600dc06e8f25007225b478b4041800a01bc27d82b90e62014c020803d00ba0c3c069801f05ee069c2e7859702650106029806f000a076c27d801f01ba001403784fb003e00dc1f38037057a0104002806f09f6007c2e882bd0632076c03784fb1e023c14033805b10b6118439d89350d2d019e27d8db50572002408b8e1f0146009424f842680bb00f4064405380de001427d801f0ba2001403784fb003e0ae40ed80430d16014c02e805b051a0a1c03380791e0200f41ec407980de116c27d869904ea29b444e8bc711d622cc0fe811f17ed019e002801f196e3c541b28c3880bb014c39882b900ba00f4064830f0886001403784fb003e039408b813280bb001427d83ab1b6a006c3ce81be80a70af4194868b09f61cc415c806f006e0eac449805d007a010450f8f071e0236d477e8f050c721a6408b81130c92387c02d85f50f3a014c221405d857a0ca43988893000a01bc27d801f0572076c16a8397061e017455280dc80bb001403784fb003e076c06e805d02221014033406f80de001402184fb004639dc0ed8079007a04fa03cc06f000a010c27d80230a0101be03c807d00de1a2c02b8947024901be03c807d166a102403c807d01d2031c059806f00ae02f408a806b8646042c035827b0276038e16e8a1e80d701ac02180e301da041420a81ca822b015c1ae82f480df01e4063804300fa01bc50e813680fb01e403e8409000e02cc08a82dd0665045603e8409000e031c05980bd01d2036c1c888a3059a1cc40c98323069a0d440c0806d025204540f681e50be6063428f884c822b06dc327859b022904a620480c5808611c431b80c481b7015c06d8174821709dc0bb820e81b7001c1ae80c6818b00dc021813d091e12b40f5861c817b015c4da82ed0dd2068c5cf87310419001e02b80370ea205c437e81dd040a05d400381d3171a208406282a710d5015e194904e800f001c01b86fd02e21d4407481dd040a074c13480c50a76042c2a0805708a6171430e881505fa07ca003c1710ea2001c0008027005622c40d08873010b077410281d480fb010c345807d1d22374c13e85c51042045c71e407d838a049203cc04300f20e7470881171b4d01e603e80790d1602e203cc0bd0252010c03e8da70b9a0164167899305760d9c08b8e11010a01e205ec0431dba13ec75d80371dbe3b64109809500fa369c00c84bd0466241c41384c302f2045c0d78e1080fb128c05e80db00f904fe2e88128827b16ac506413b84f60a040ba413780862942099c4fb0ba204ca09ac027132104ce70f803d152103962e880e4825b13ec09641319572028c1d0857900c61b42096c5d101b63ae2072c5cf09f636d427d80e4825313ec0218efb00463b1a093ce65004639d203ec043094601f2092c0431d22173c2e88f59007a3cb2089c275071a24d439d410f887a1002085c5ab0b7214ba084c0010db101c608c807100b101f603080bc801b003403e8ed28203082c0894069802201a207dca19086d03d642589c681df0e9454a40e9870a043a069c017070502e600280d280fb17442e68e7300b201f443d8c3480fb)))) (q (q (ReplayFast.packedGroup 6 0x6d46e1803d948636f201cc0031b8236e46e183c50126230c6784031838a06d43404013823207140da8dc314fe004c6dc80210f7e1ef4678802d004a230c3408dc0804300846da40138ba211146da400b80062a943df84f30b6616ac2ac829e800f004c08c8013023635ec01b8dad000e017c0188025002607140068681060236c2003c5d1000e004c222800a800f011c0188025002613ec2e88037195a3ae400683ff1da213747668825007a001c3b98039079e046c019845501f6383a023c04700620ea4012801309f617e401b85cb1b5a00346d18c810baa36c426e803d00f61dcc4ed8456806317440238da507c2017c02380130062173c02c81c506c60fcc172809d000e019402240478232004a01fc003010e0204045403189f62d8a009c01300be00c4095800307f100c6001802507f2000c77580030026017c2228caf087a17e41d484fb1d7e173c02c85cb021e057c616850b000e029c4088393007e0ef2009c00313ca000c2e88ecb008e0094775804b195e004c00383a5154a00dc38680d08027000c27d8ebf0486142c00980308097000c775845909f63afc00b84510f7e02542a486e500622a7c060404780063bac056800305663bbc01685d11d9613ec75f80370f7a0034657824312f2033c00340458236026a018c8b90efe1b72012c003006200940288da7000600c40128051008900c600280311b4e000c0028031008b046476b4043800a01643da800c8083000c27d81191e1500c600180b7005700ac021402580460092014c457111e043c3194025800613ec1a98f0a8023009401486d3004a00a425e804100520094008887b00e100a60018025008201440148e67154a0182014c025154a000c020805112ea000c02883550022011c020805f006e00342e883011d99009600180110082011c0128051186630ac001805100be30bc180803701d500960088041006200a46148045004a046c605404580e608c2018c011008e009c0e2803104e6046459c40318062046460040318096009c029803100870bb436c40318602046c01b8c148023000c020805700062a940088ecb0062000c765801d90f601fa008c00300a200440c8801d041204343188a35027604740f74041800600140118041008630ec73d85d1154a3bfa021c041008e000c021805b020e01146228c5f00060e946328c5118c6116410a80cb181d0116001807514723d1c797807514720cb400181071e92001474480751e86116410a8a5d1c6617ec15d83770089010e001804280b7000c03a800518ae3a6c51c882280a704645fe404189f60104011805302322fda029c023154a237a025c00905da03e2023c039008e012c02983c900b600a6014811900bb00445fa405b8da6002408c82ed1509014e001805300af30b4028800905da2a1a029c003142a0044018404b8006012c615805100120bb405b404b8006285400880511685011e01c80050046011c27d8b44808f012c01c4043800a17441e940418046001408c8ad08073000c03b80390046010451c84fb17ee046461d40418072008c020800309f63bfa020c4fb0046237a01cc0030072048c50a801100a2003a01ec74b0f961c3c3f286e08073000c01c89f5188900e603b83a9007200f460b85cf00b2115c21e85f9021e20441de85cb08ca00fe2f086bb015d00f603b81c08073000c0288019145500be43e8b530fe500a601d807e804300840028ad0804336d46d180b1003f000c37e80508037000c6dd401580060cea004c0270db1001e01780948007000c003805700120e5c07140098d160024001800701b60b3402e40098d16000c07480070dfa048400480f1004e045402b806a800700e40118007007a007c0018ac5007d000e00380390046007c01f803d00520084012800701461a2c1ce84fb007a005401c802300be00dc006806f08b201046d28ed10036000c55c80630262068c0bc826717b212441ad828508560a8c31c85f10b8a1862020c0390046007c2e8803e80431a2c1ce80390046007c01f805b0ba200e4011805f000e00dc006803d1da2084c766401f802a00e4011868b00be001c01e806f09f621ec4c982cf15ce2ec415d81f90632007c010805b01421bac1178aa710b632c41b58c2e804313ec003882b0261007e00382cf002a2ec445781390669005601c80230d16017c003806f047e0054130803b1326097c12c80f700060c641b3822d03ba04bc3a5837705c20d5c7e0810b02fa0f8c2998f86802b00e40118007007a00fc562800706ee005412d82e90a050056003868b0072008c01f823f00be00f403784fb002a0a84098805b01421bac22f822a802b0054132834705e900561c3840c800f005400380e900cd00560038bb30072008c07480590a56077400a85cd1b4a02643d04015822e001c5d980e90072008c1ce80590b9a383c295808e800f01bc0038015008e0084020804309f6007c2e788871395011e003868b008200e4021802309f6017c76880dd024e00446d28ecd003700dc01c8023001a0eac1098052800f005434580410072010c011806f006e0eac003800d00be3b4400d8ecd0426034402d401b8086005401c80230d16001c02089ec800f0eac00380c70036011a02ec8a301b5010e021805d018e0d742ec80b3102a0b741738175002a01bc27d801f110e00dc1ef868b0072) (ReplayFast.packedGroup 5 0x2400c84bd185a21dc657804d1dd50046001882f0a31002600880010006004c028820b001217fc11480a9011208fc01283e90dba03d2009c00300a2006417380128023000c3ed8050801f055c007801505ce007c3a881dd0021005600a8157001e005c27d839707120a240f84017932604240748054802b003c0ab80150ea2009c4cf82cb027500563a880270416267c0e9828103b900460748751041617fc0e982e705960042009c75101fa0b2c0424011820205d2007c01102ae000c002800e8023055c0088003000a173402c8013002a36ac002805f000a1ed40068539000200141678ae70576320418c8097085e16ba00ac00500be000c0028119185a2b9c657842f059e264c15d83671dd602ac012809702e20b0c12c8609025d004e002801c8023055c00980050b9a016401a85f9002a0f8401280050b9a016400880950002001401d805d1b5a0da46404011800a173402c8025075203cc00b899300220b5c6d683eb1b621b843b089a4802f000c0028daa802b000c00282cf0576046408b8e15019a025a009c1570b9a010a005c023000313ec00580010076004c2e6800b000a000400a80590fae07d2000c0010017002c38c80148003000400b820b0bb21b644cf875101d21bf40c682fd0596097c0e94017800a2d8c00ac003001639ec0028ebf00560842009c0030016004c73d8eff000a006475f87d70421004e009800b02ae00145b140138026000c028802b0dbd004e001805100321f5c53f400b8016004c08b801a8027000c00a80171a86389405f8003002a005c6a18021002200cc2e78f1f002601dc0144013800600541d280171a8638940da8013012500860018015002e350c71285cf019e3c7a00ac1c50029005e0e280150006389400181c500a2001c00980b5036a3c8c65c8f1d0d020a1c29e8f21002e009421184610e761ec43d986f309ae11fc80282d70186231c0cb872d1875005e0018f1d1e463c8436180b5005a120c2eb853110fa00bc61d8217092a2182009c1c50026002c00a40138006004c3df800b0421004e0018017038a0144003800b1a86006c2228451033e3c4c49c8c3b0082217c0fe900500923c72005c003023207140288007036a370c53f802100262fdc005803100f604ac22b8dc1004a115426e83cf0ede19146de85cf084636fc0148cf08043046453b4013823229fc3608aa5012236e467885390026370415980bb05e200940b9890d149d004e08c8a7f0d8236e429c8aa5007a33c2005c119036a370c01083a51b7214e453f8013006600c401c8025008e33c401f800b09de0f442338263067a0a6c0774047800637040e28051000e)) (q (ReplayFast.packedGroup 2 0x2400c8a8308560294008836301d5004600184fb000a002404a80b902363bbc775854908ba0d6a006c00f00020e040124001801e055c00c800500120e940008119008a36c43ce8095006e003446180108003000c00280091b56045c70a800500120e9400c879d012a0004008c011017100060018001000a) (q (ReplayFast.packedGroup 1 0x142002c1c50003000400781570032073416582c7009d00060ab8001004a003c00c80d7001e000401280191272003c0008025001a000c118802d000a) (ReplayFast.packedGroup 0 0x58003000e0002001c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34822 : (runProg 6 (evenMask 217) (s34822,get4 s34822 0) p34822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h74 h77 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34822 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4734,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u52 52),Z5813,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1858 116),(R (R Z6760 u74 74) u119 119),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2726 113),Z7312,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z261,Z4877,Z261,Z261⟩,⟨Z1191,Z6054,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R Z6904 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z3087 116),Z7510,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z380,Z5191,Z380,Z380⟩,⟨(R u32 Z1431 32),Z6238,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R Z7052 u74 74),Z2233,Z2233⟩,⟨Z3384,(R Z7648 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5538,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1633 32),(R Z6480 u119 119),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z7179 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3661,Z7831,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1034 116),Z5849,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1918,(R Z6802 u119 119),Z1918,Z1918⟩,⟨Z2796,Z7334,Z2796,Z2796⟩⟩,⟨⟨Z290,Z4929,Z290,Z290⟩,⟨(R u96 Z1229 96),(R Z6102 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z6949,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3152 u121 121),Z7544,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z471,Z5246,Z471,Z471⟩,⟨(R u89 Z1497 89),Z6282,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2274 112),Z7087,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3456,Z7671,Z3456,Z3456⟩⟩,⟨⟨Z749,Z5574,Z749,Z749⟩,⟨(R u96 Z1657 96),Z6564,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z7214 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4798,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1100,Z5958,Z1100,Z1100⟩,⟨(R u118 Z1958 118),Z6839,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2959,(R Z7366 u119 119),Z2959,Z2959⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5015,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1327,Z6142,Z1327,Z1327⟩,⟨Z2165,Z6993,Z2165,Z2165⟩,⟨Z3211,(R Z7574 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z547,Z5332,Z547,Z547⟩,⟨(R u32 Z1534 32),(R Z6386 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2328 77),Z7110,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3514,Z7747,Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5652,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u114 114),Z6622,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2485 112),(R Z7236 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3832⟩⟩,⟨⟨⟨Z189,Z4825,Z189,Z189⟩,⟨(R u118 Z1140 118),Z6000,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1996,Z6866,Z1996,Z1996⟩,⟨(R (R Z3020 u51 51) u57 57),Z7396,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z346,Z5092,Z346,Z346⟩,⟨(R u89 Z1390 89),(R Z6186 u74 74),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2205,Z7020,Z2205,Z2205⟩,⟨Z3318,Z7605,Z3318,Z3318⟩⟩,⟨⟨Z600,Z5453,Z600,Z600⟩,⟨(R u32 Z1578 32),(R Z6434 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),(R Z7148 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3616,Z7781,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5728,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1813,Z6724,Z1813,Z1813⟩,⟨(R u116 Z2660 116),(R (R Z7268 u74 74) u119 119),(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4740,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5824,Z1018,Z1018⟩,⟨Z1871,Z6765,Z1871,Z1871⟩,⟨(R u118 Z2769 118),Z7318,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4888,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1198 u119 119),Z6066,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u48 Z2047 48),(R Z6910 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3101,Z7524,Z3101,Z3101⟩⟩,⟨⟨Z389,Z5207,Z389,Z389⟩,⟨(R u96 Z1445 96),Z6246,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,Z7058,Z2237,Z2237⟩,⟨Z3394,Z7652,Z3394,Z3394⟩⟩,⟨⟨(R Z694 u13 13),Z5549,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1644 96),Z6488,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),(R Z7185 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4768,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5859,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1923,Z6808,Z1923,Z1923⟩,⟨(R (R Z2809 u51 51) u53 53),Z7340,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z294,Z4942,Z294,Z294⟩,⟨(R u96 Z1238 96),Z6114,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6958,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3157 u121 121),Z7550,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z512,Z5269,Z512,Z512⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6290,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u112 Z2281 112),Z7093,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3465,Z7685,Z3465,Z3465⟩⟩,⟨⟨(R u77 Z764 77),Z5579,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2473 112),(R Z7219 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3820⟩⟩,⟨⟨⟨Z177,Z4806,Z177,Z177⟩,⟨Z1122,Z5966,Z1122,Z1122⟩,⟨Z1963,Z6845,Z1963,Z1963⟩,⟨Z2988,Z7370,Z2988,Z2988⟩⟩,⟨⟨Z330,Z5053,Z330,Z330⟩,⟨(R u89 Z1337 89),Z6158,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2176,Z6999,Z2176,Z2176⟩,⟨(R Z3259 u119 119),Z7589,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z558,Z5353,Z558,Z558⟩,⟨(R u96 Z1548 96),Z6398,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,Z7128,Z2333,Z2333⟩,⟨Z3521,Z7753,Z3521,Z3521⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5684,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6638 u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2516 113),(R Z7250 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3855⟩⟩,⟨⟨⟨Z193,Z4844,Z193,Z193⟩,⟨Z1149,(R Z6016 u119 119),Z1149,Z1149⟩,⟨Z2014,(R Z6880 u119 119),Z2014,Z2014⟩,⟨Z3044,Z7493,Z3044,Z3044⟩⟩,⟨⟨Z350,Z5106,Z350,Z350⟩,⟨(R u89 Z1398 89),(R Z6198 u74 74),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2217,Z7035,Z2217,Z2217⟩,⟨Z3326,Z7611,Z3326,Z3326⟩⟩,⟨⟨Z616,Z5487,Z616,Z616⟩,⟨(R u96 Z1600 96),Z6444,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R Z7154 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3632,Z7795,Z3632,Z3632⟩⟩,⟨⟨Z970,Z5741,Z970,Z970⟩,⟨Z1818,Z6739,Z1818,Z1818⟩,⟨(R u116 Z2673 116),(R (R Z7274 u74 74) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4744,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5828,Z1023,Z1023⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6776,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2776 118),Z7323,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z282,Z4903,Z282,Z282⟩,⟨(R u32 Z1209 32),Z6074,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z6916 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,Z7531,Z3115,Z3115⟩⟩,⟨⟨Z403,Z5221,Z403,Z403⟩,⟨(R u96 Z1452 96),Z6258,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R Z7064 u119 119),Z2241,Z2241⟩,⟨Z3403,Z7659,Z3403,Z3403⟩⟩,⟨⟨(R u77 Z706 77),Z5559,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1649 96),Z6536,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R Z7203 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3677⟩⟩,⟨⟨⟨Z139,Z4774,Z139,Z139⟩,⟨Z1071,Z5868,Z1071,Z1071⟩,⟨Z1933,Z6815,Z1933,Z1933⟩,⟨(R Z2864 u54 54),Z7354,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z298,Z4969,Z298,Z298⟩,⟨(R u96 Z1245 96),Z6122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6967 u119 119),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3182 u54 54),(R Z7563 u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z519,Z5289,Z519,Z519⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6356,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨Z2292,Z7099,Z2292,Z2292⟩,⟨Z3498,(R Z7737 u119 119),Z3498,Z3498⟩⟩,⟨⟨Z775,Z5583,Z775,Z775⟩,⟨(R u50 Z1726 50),Z6596,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2477 112),(R Z7225 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3824⟩⟩,⟨⟨⟨Z181,Z4815,Z181,Z181⟩,⟨Z1127,Z5978,Z1127,Z1127⟩,⟨(R u118 Z1969 118),Z6849,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7376,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z334,Z5063,Z334,Z334⟩,⟨Z1348,Z6164,Z1348,Z1348⟩,⟨(R Z2186 u74 74),Z7008,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3264,Z7595,Z3264,Z3264⟩⟩,⟨⟨(R Z562 u73 73),Z5414,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1558 96),Z6410,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z7134,Z2338,Z2338⟩,⟨Z3531,Z7766,Z3531,Z3531⟩⟩,⟨⟨Z926,Z5694,Z926,Z926⟩,⟨Z1796,Z6652,Z1796,Z1796⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7256 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,(R Z6034 u74 74),Z1164,Z1164⟩,⟨(R Z2024 u119 119),Z6889,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3049 u121 121),Z7499,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z354,Z5128,Z354,Z354⟩,⟨(R u89 Z1402 89),(R Z6208 u74 74),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2225,(R Z7041 u74 74),Z2225,Z2225⟩,⟨Z3335,Z7617,Z3335,Z3335⟩⟩,⟨⟨(R u77 Z654 77),Z5513,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1604 96),Z6456,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),(R Z7167 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3647,Z7802,Z3647,Z3647⟩⟩,⟨⟨(R Z984 u81 81),Z5752,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,(R Z6748 u74 74),Z1846,Z1846⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7287 u74 74) u119 119),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4751,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1028 116),Z5833,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1905,Z6794,Z1905,Z1905⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7329,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z286,Z4920,Z286,Z286⟩,⟨(R u32 Z1216 32),Z6090,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2070 112),Z6925,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3133,Z7538,Z3133,Z3133⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5230,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1466,Z6266,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z7082,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3439,Z7665,Z3439,Z3439⟩⟩,⟨⟨Z741,Z5563,Z741,Z741⟩,⟨(R u96 Z1653 96),(R Z6556 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),(R Z7208 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3756⟩⟩,⟨⟨⟨Z160,Z4783,Z160,Z160⟩,⟨(R Z1091 u81 81),Z5907,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1954,Z6821,Z1954,Z1954⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7360,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z309,Z4992,Z309,Z309⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6134,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2146,Z6975,Z2146,Z2146⟩,⟨(R u118 Z3193 118),Z7568,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z531,Z5311,Z531,Z531⟩,⟨(R u32 Z1523 32),Z6368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,Z7105,Z2312,Z2312⟩,⟨Z3505,Z7741,Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5597,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1753,(R Z6614 u119 119),Z1753,Z1753⟩,⟨(R u112 Z2481 112),(R Z7230 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3828⟩⟩,⟨⟨⟨Z185,Z4819,Z185,Z185⟩,⟨(R u118 Z1134 118),Z5992,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1989,(R Z6859 u119 119),Z1989,Z1989⟩,⟨Z3005,Z7382,Z3005,Z3005⟩⟩,⟨⟨Z342,Z5073,Z342,Z342⟩,⟨Z1380,(R Z6178 u74 74),Z1380,Z1380⟩,⟨Z2191,Z7014,Z2191,Z2191⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7601 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z579,Z5424,Z579,Z579⟩,⟨(R u32 Z1573 32),Z6418,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z7138,Z2342,Z2342⟩,⟨Z3591,Z7773,Z3591,Z3591⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5706,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1808,Z6704,Z1808,Z1808⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7262 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4869,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1177,Z6046,Z1177,Z1177⟩,⟨(R Z2028 u119 119),(R Z6897 u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R Z3077 u52 52),Z7504,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z374,Z5150,Z374,Z374⟩,⟨Z1411,(R Z6223 u74 74),Z1411,Z1411⟩,⟨Z2229,(R Z7046 u74 74),Z2229,Z2229⟩,⟨Z3357,Z7631,Z3357,Z3357⟩⟩,⟨⟨(R u77 Z664 77),Z5529,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1608 96),Z6464,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R Z7174 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3653,(R Z7827 u119 119),Z3653,Z3653⟩⟩,⟨⟨Z989,Z5785,Z989,Z989⟩,⟨(R u116 Z1852 116),(R Z6754 u74 74),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7307,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1015 u52 52),Z5815,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1859,(R Z6761 u74 74),Z1859,Z1859⟩,⟨(R u118 Z2763 118),Z7313,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z262,Z4878,Z262,Z262⟩,⟨Z1195,Z6056,Z1195,Z1195⟩,⟨(R u48 Z2039 48),(R Z6907 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3092 116),Z7511,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z382,Z5192,Z382,Z382⟩,⟨(R u32 Z1432 32),Z6240,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,Z7054,Z2234,Z2234⟩,⟨Z3385,Z7649,Z3385,Z3385⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5541,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1636 32),Z6482,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),(R Z7180 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3663,(R Z7850 u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z5852,Z1036,Z1036⟩,⟨Z1919,Z6804,Z1919,Z1919⟩,⟨Z2797,Z7335,Z2797,Z2797⟩⟩,⟨⟨Z291,Z4931,Z291,Z291⟩,⟨(R u96 Z1232 96),(R Z6104 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z6950,Z2083,Z2083⟩,⟨(R Z3153 u121 121),Z7545,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z472,Z5249,Z472,Z472⟩,⟨(R u89 (R u77 Z1498 77) 89),Z6284,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u112 Z2275 112),Z7088,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3460,Z7672,Z3460,Z3460⟩⟩,⟨⟨(R u77 Z761 77),Z5575,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1658 96),Z6568,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2465 48),(R Z7215 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4799,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1101,Z5960,Z1101,Z1101⟩,⟨Z1959,Z6840,Z1959,Z1959⟩,⟨Z2962,Z7367,Z2962,Z2962⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5020,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z6144,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2167,Z6994,Z2167,Z2167⟩,⟨Z3222,Z7575,Z3222,Z3222⟩⟩,⟨⟨Z548,Z5333,Z548,Z548⟩,⟨(R u32 Z1535 32),(R Z6388 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u77 Z2330 77),Z7111,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3515,(R Z7750 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5671,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u114 114),Z6624,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2487 112),(R Z7237 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3852⟩⟩,⟨⟨⟨Z190,Z4828,Z190,Z190⟩,⟨(R u118 Z1141 118),Z6002,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2004,Z6867,Z2004,Z2004⟩,⟨(R (R Z3023 u51 51) u57 57),Z7489,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z347,Z5097,Z347,Z347⟩,⟨Z1394,(R Z6188 u74 74),Z1394,Z1394⟩,⟨Z2206,Z7021,Z2206,Z2206⟩,⟨Z3320,(R Z7608 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R Z612 u74 74),Z5464,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1580 32),(R Z6436 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),Z7149,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3617,(R Z7791 u119 119),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5730,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1814,(R Z6731 u74 74),Z1814,Z1814⟩,⟨(R u116 Z2661 116),(R Z7269 u74 74),(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1019 116),Z5825,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,Z6766,Z1873,Z1873⟩,⟨(R u118 Z2770 118),Z7319,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z276,Z4893,Z276,Z276⟩,⟨(R Z1199 u119 119),Z6068,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z6913 u74 74) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R Z7527 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z391,Z5208,Z391,Z391⟩,⟨(R u96 Z1446 96),Z6248,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z7059,Z2238,Z2238⟩,⟨Z3395,Z7653,Z3395,Z3395⟩⟩,⟨⟨(R Z695 u13 13),Z5550,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1645 96),Z6490,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),(R Z7186 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5861,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z6809,Z1924,Z1924⟩,⟨(R (R Z2810 u51 51) u53 53),Z7341,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z295,Z4952,Z295,Z295⟩,⟨(R u96 Z1241 96),Z6116,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,Z6959,Z2110,Z2110⟩,⟨Z3158,Z7551,Z3158,Z3158⟩⟩,⟨⟨(R u9 Z513 9),Z5277,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1505 89),Z6350,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2285 112),Z7094,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3488,Z7686,Z3488,Z3488⟩⟩,⟨⟨(R u77 Z765 77),Z5580,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6586 u119 119),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2474 112),(R Z7220 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3821⟩⟩,⟨⟨⟨Z178,Z4807,Z178,Z178⟩,⟨Z1124,Z5968,Z1124,Z1124⟩,⟨(R u118 Z1966 118),Z6846,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2991,(R Z7373 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z331,Z5056,Z331,Z331⟩,⟨(R u89 Z1338 89),Z6159,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2179,Z7000,Z2179,Z2179⟩,⟨Z3260,Z7590,Z3260,Z3260⟩⟩,⟨⟨(R Z559 u73 73),Z5362,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1549 96),Z6400,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2334 77),Z7129,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3524,(R Z7763 u119 119),Z3524,Z3524⟩⟩,⟨⟨Z920,Z5686,Z920,Z920⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6640 u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R Z7253 u74 74) u119 119),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1159,Z6020,Z1159,Z1159⟩,⟨Z2016,Z6881,Z2016,Z2016⟩,⟨(R Z3046 u121 121),Z7494,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z351,Z5107,Z351,Z351⟩,⟨(R u89 Z1399 89),(R Z6200 u74 74),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2218,(R Z7037 u74 74),Z2218,Z2218⟩,⟨Z3328,(R Z7614 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R Z617 u74 74),Z5505,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),Z6446,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),Z7155,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3642,(R Z7799 u119 119),Z3642,Z3642⟩⟩,⟨⟨Z979,Z5742,Z979,Z979⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R u116 Z2674 116),(R Z7275 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4745,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1024 116),Z5830,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6777,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2780 118),Z7324,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z283,Z4906,Z283,Z283⟩,⟨(R u32 Z1210 32),Z6076,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2064 112),Z6918,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,Z7532,Z3121,Z3121⟩⟩,⟨⟨Z404,Z5225,Z404,Z404⟩,⟨(R u96 Z1456 96),Z6260,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),Z7065,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3433,Z7660,Z3433,Z3433⟩⟩,⟨⟨(R u77 Z707 77),Z5560,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u96 Z1650 96),Z6538,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R Z7205 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3703⟩⟩,⟨⟨⟨Z141,Z4775,Z141,Z141⟩,⟨Z1076,Z5870,Z1076,Z1076⟩,⟨(R Z1950 u54 54),Z6816,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2865 u52 52),Z7355,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z299,Z4971,Z299,Z299⟩,⟨(R u96 Z1247 96),Z6124,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z6968,Z2136,Z2136⟩,⟨(R Z3184 u54 54),Z7564,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z522,Z5291,Z522,Z522⟩,⟨(R u77 Z1512 77),Z6362,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2295,Z7100,Z2295,Z2295⟩,⟨Z3500,Z7738,Z3500,Z3500⟩⟩,⟨⟨Z777,Z5584,Z777,Z777⟩,⟨(R (R Z1734 u2 2) u33 33),Z6600,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2478 112),(R Z7226 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3825⟩⟩,⟨⟨⟨Z182,Z4816,Z182,Z182⟩,⟨(R u118 Z1128 118),Z5980,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1972,Z6853,Z1972,Z1972⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7379 u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z335,Z5064,Z335,Z335⟩,⟨Z1351,Z6168,Z1351,Z1351⟩,⟨(R Z2187 u74 74),Z7009,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7596,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z564 u73 73),Z5417,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1559 96),Z6412,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2339 77),Z7135,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3533,Z7767,Z3533,Z3533⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5696,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1797,(R Z6692 u119 119),Z1797,Z1797⟩,⟨(R (R (R u50 Z2548 50) u52 52) u54 54),(R Z7257 u74 74),(R (R (R u50 Z2548 50) u52 52) u54 54),(R (R (R u50 Z2548 50) u52 52) u54 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z4861,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1165,(R Z6036 u74 74),Z1165,Z1165⟩,⟨Z2025,Z6892,Z2025,Z2025⟩,⟨(R Z3051 u121 121),Z7500,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z356,Z5137,Z356,Z356⟩,⟨Z1403,(R (R Z6218 u74 74) u119 119),Z1403,Z1403⟩,⟨Z2226,(R Z7043 u74 74),Z2226,Z2226⟩,⟨Z3337,(R Z7627 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z658 77),Z5520,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1605 96),Z6458,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),(R Z7169 u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3649,(R Z7812 u119 119),Z3649,Z3649⟩⟩,⟨⟨(R Z985 u81 81),Z5762,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u116 Z1847 116),(R Z6750 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z7288 u74 74) u119 119),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4752,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1029,Z5834,Z1029,Z1029⟩,⟨Z1906,Z6796,Z1906,Z1906⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7330,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z287,Z4923,Z287,Z287⟩,⟨(R u32 Z1218 32),Z6092,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z6929,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3141,Z7539,Z3141,Z3141⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5231,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1475,Z6268,Z1475,Z1475⟩,⟨(R u48 Z2261 48),Z7083,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3451,Z7666,Z3451,Z3451⟩⟩,⟨⟨Z742,Z5564,Z742,Z742⟩,⟨(R u96 Z1654 96),Z6557,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),(R (R Z7211 u74 74) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3758⟩⟩,⟨⟨⟨Z161,Z4784,Z161,Z161⟩,⟨(R Z1093 u81 81),(R Z5938 u119 119),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1955,Z6822,Z1955,Z1955⟩,⟨Z2946,Z7361,Z2946,Z2946⟩⟩,⟨⟨Z310,Z4993,Z310,Z310⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6136,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2155,(R Z6978 u119 119),Z2155,Z2155⟩,⟨(R u118 Z3201 118),Z7569,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z543,Z5312,Z543,Z543⟩,⟨(R u32 Z1531 32),Z6370,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2318 u13 13),Z7106,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3506,(R Z7744 u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5610,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,(R Z6616 u119 119),Z1756,Z1756⟩,⟨(R u112 Z2482 112),(R Z7231 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3829⟩⟩,⟨⟨⟨Z186,Z4820,Z186,Z186⟩,⟨(R u118 Z1137 118),Z5994,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1990,Z6860,Z1990,Z1990⟩,⟨Z3006,(R Z7392 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z343,Z5074,Z343,Z343⟩,⟨(R Z1381 u25 25),(R Z6180 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2197,Z7015,Z2197,Z2197⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7602,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z588,Z5425,Z588,Z588⟩,⟨(R u32 Z1574 32),Z6420,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z7141 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3594,(R Z7778 u119 119),Z3594,Z3594⟩⟩,⟨⟨Z936,Z5707,Z936,Z936⟩,⟨Z1809,Z6708,Z1809,Z1809⟩,⟨(R u113 Z2615 113),(R Z7263 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4870,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1180,Z6048,Z1180,Z1180⟩,⟨(R Z2029 u119 119),Z6898,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R Z3078 u52 52),Z7505,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z377,Z5157,Z377,Z377⟩,⟨(R u32 Z1419 32),(R Z6224 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,(R (R Z7049 u74 74) u119 119),Z2230,Z2230⟩,⟨Z3359,Z7643,Z3359,Z3359⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5530,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1624,Z6466,Z1624,Z1624⟩,⟨Z2401,(R Z7175 u74 74),Z2401,Z2401⟩,⟨Z3654,(R Z7828 u119 119),Z3654,Z3654⟩⟩,⟨⟨Z991,Z5788,Z991,Z991⟩,⟨(R u116 Z1854 116),(R Z6755 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7308,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4736,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1016,Z5816,Z1016,Z1016⟩,⟨(R u116 Z1860 116),(R Z6762 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u118 Z2764 118),(R Z7316 u119 119),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z263,Z4880,Z263,Z263⟩,⟨(R Z1196 u119 119),Z6062,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u48 Z2044 48),(R Z6908 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3093 116),Z7522,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z383,Z5193,Z383,Z383⟩,⟨(R u96 Z1440 96),Z6242,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z7055,Z2235,Z2235⟩,⟨Z3388,Z7650,Z3388,Z3388⟩⟩,⟨⟨Z671,Z5543,Z671,Z671⟩,⟨(R u32 Z1642 32),Z6484,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),(R Z7181 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z5855,Z1042,Z1042⟩,⟨Z1920,Z6805,Z1920,Z1920⟩,⟨Z2807,Z7336,Z2807,Z2807⟩⟩,⟨⟨Z292,Z4937,Z292,Z292⟩,⟨(R u96 Z1235 96),Z6106,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u9 Z2087 9),Z6952,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3154 u121 121),(R Z7548 u119 119),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z475,Z5252,Z475,Z475⟩,⟨(R u89 Z1499 89),Z6286,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2279 112),(R Z7091 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3462,(R Z7682 u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u77 Z762 77),Z5576,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2471 48),(R Z7217 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩⟩,⟨⟨⟨Z173,Z4803,Z173,Z173⟩,⟨Z1103,(R Z5962 u74 74),Z1103,Z1103⟩,⟨(R u118 Z1960 118),Z6841,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2965,Z7368,Z2965,Z2965⟩⟩,⟨⟨Z328,Z5028,Z328,Z328⟩,⟨Z1333,(R Z6154 u119 119),Z1333,Z1333⟩,⟨Z2168,(R Z6997 u119 119),Z2168,Z2168⟩,⟨Z3223,Z7577,Z3223,Z3223⟩⟩,⟨⟨Z555,Z5339,Z555,Z555⟩,⟨(R u96 Z1546 96),Z6392,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2331 77),(R Z7114 u119 119),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3517,Z7751,Z3517,Z3517⟩⟩,⟨⟨Z883,Z5679,Z883,Z883⟩,⟨Z1765,Z6626,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R Z7248 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3853⟩⟩,⟨⟨⟨Z191,Z4837,Z191,Z191⟩,⟨Z1142,Z6004,Z1142,Z1142⟩,⟨Z2007,Z6868,Z2007,Z2007⟩,⟨(R (R Z3025 u51 51) u57 57),Z7491,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z348,Z5101,Z348,Z348⟩,⟨Z1395,(R Z6194 u74 74),Z1395,Z1395⟩,⟨Z2208,(R Z7031 u119 119),Z2208,Z2208⟩,⟨Z3322,Z7609,Z3322,Z3322⟩⟩,⟨⟨(R Z613 u74 74),Z5473,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1582 32),Z6440,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),Z7150,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3618,(R Z7792 u119 119),Z3618,Z3618⟩⟩,⟨⟨Z967,Z5731,Z967,Z967⟩,⟨Z1815,Z6735,Z1815,Z1815⟩,⟨(R u116 Z2663 116),(R Z7270 u74 74),(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4742,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1021,Z5826,Z1021,Z1021⟩,⟨(R (R Z1893 u5 5) u33 33),Z6769,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u118 Z2774 118),Z7320,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z277,Z4900,Z277,Z277⟩,⟨(R Z1200 u119 119),Z6070,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u48 Z2050 48),(R Z6914 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,Z7529,Z3108,Z3108⟩⟩,⟨⟨Z400,Z5213,Z400,Z400⟩,⟨(R u96 Z1450 96),Z6254,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,Z7060,Z2239,Z2239⟩,⟨Z3397,Z7657,Z3397,Z3397⟩⟩,⟨⟨Z697,Z5551,Z697,Z697⟩,⟨(R u96 Z1646 96),Z6492,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),(R Z7187 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4770,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5862,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1928,Z6811,Z1928,Z1928⟩,⟨(R (R Z2813 u51 51) u53 53),Z7342,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z296,Z4957,Z296,Z296⟩,⟨(R u96 Z1242 96),Z6118,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6961,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3165,(R Z7561 u119 119),Z3165,Z3165⟩⟩,⟨⟨(R u9 Z515 9),Z5286,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6352,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u112 Z2286 112),Z7097,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3495,Z7733,Z3495,Z3495⟩⟩,⟨⟨(R u77 Z766 77),Z5581,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨Z1712,(R Z6588 u119 119),Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R (R Z7223 u74 74) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3822⟩⟩,⟨⟨⟨Z179,Z4808,Z179,Z179⟩,⟨(R u118 Z1125 118),Z5974,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1967 118),Z6847,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2993 u114 114) u121 121),Z7374,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z332,Z5058,Z332,Z332⟩,⟨(R u89 Z1340 89),Z6160,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2184 u74 74),Z7001,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3261 u119 119),(R Z7593 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z560 u73 73),Z5375,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1556 96),Z6402,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2336 77),Z7130,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3525,(R Z7764 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z921,Z5692,Z921,Z921⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6644,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7254 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3857⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4853,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1160,Z6024,Z1160,Z1160⟩,⟨Z2018,(R Z6884 u74 74),Z2018,Z2018⟩,⟨(R Z3047 u121 121),(R Z7497 u119 119),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z352,Z5109,Z352,Z352⟩,⟨(R u89 Z1400 89),(R Z6202 u74 74),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2219,(R Z7039 u74 74),Z2219,Z2219⟩,⟨Z3331,Z7615,Z3331,Z3331⟩⟩,⟨⟨(R u77 Z647 77),Z5508,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1602 96),Z6448,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),Z7156,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3644,Z7800,Z3644,Z3644⟩⟩,⟨⟨Z980,Z5749,Z980,Z980⟩,⟨(R Z1844 u52 52),Z6741,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7276 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4746,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5831,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1899,Z6778,Z1899,Z1899⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7325,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z284,Z4911,Z284,Z284⟩,⟨(R u32 Z1212 32),(R Z6086 u119 119),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2065 112),Z6922,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7535 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z405,Z5227,Z405,Z405⟩,⟨(R u96 Z1457 96),Z6262,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z7066,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3434,(R Z7663 u119 119),Z3434,Z3434⟩⟩,⟨⟨(R Z723 u74 74),Z5561,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1651 96),Z6542,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R Z7206 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3704⟩⟩,⟨⟨⟨Z158,Z4778,Z158,Z158⟩,⟨(R Z1089 u81 81),Z5871,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1951,Z6817,Z1951,Z1951⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7358 u119 119),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z300,Z4978,Z300,Z300⟩,⟨(R u89 Z1281 89),Z6130,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2144,Z6970,Z2144,Z2144⟩,⟨(R u118 Z3189 118),Z7565,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u9 Z524 9),Z5297,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1521 32),Z6364,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2303,(R Z7103 u119 119),Z2303,Z2303⟩,⟨Z3501,Z7739,Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5585,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1749,Z6602,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R Z7228 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3826⟩⟩,⟨⟨⟨Z183,Z4817,Z183,Z183⟩,⟨(R u118 Z1131 118),Z5982,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1977,Z6855,Z1977,Z1977⟩,⟨(R Z2998 u114 114),Z7380,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z336,Z5065,Z336,Z336⟩,⟨(R Z1359 u74 74),(R Z6170 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R Z7012 u119 119),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7597,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z565,Z5422,Z565,Z565⟩,⟨(R u96 Z1560 96),Z6414,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2340 77),Z7136,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3564,Z7768,Z3564,Z3564⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5701,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1798,(R Z6696 u119 119),Z1798,Z1798⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7258 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z6038,Z1167,Z1167⟩,⟨(R Z2026 u119 119),Z6893,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3052,Z7502,Z3052,Z3052⟩⟩,⟨⟨Z359,Z5142,Z359,Z359⟩,⟨Z1404,(R (R Z6220 u74 74) u119 119),Z1404,Z1404⟩,⟨Z2227,(R Z7044 u74 74),Z2227,Z2227⟩,⟨Z3341,(R Z7629 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u77 Z659 77),Z5524,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1606 96),Z6460,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),Z7170,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3651,Z7815,Z3651,Z3651⟩⟩,⟨⟨(R Z986 u81 81),Z5764,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,(R Z6751 u74 74),Z1848,Z1848⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7290 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4754,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1030 116),Z5836,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1911,Z6798,Z1911,Z1911⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7331,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z288,Z4927,Z288,Z288⟩,⟨(R u32 Z1219 32),Z6094,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),Z6946,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3146,(R Z7542 u119 119),Z3146,Z3146⟩⟩,⟨⟨(R (R (R u9 Z429 9) u13 13) u25 25),Z5234,(R (R (R u9 Z429 9) u13 13) u25 25),(R (R (R u9 Z429 9) u13 13) u25 25)⟩,⟨Z1481,(R Z6278 u119 119),Z1481,Z1481⟩,⟨(R u112 Z2269 112),Z7085,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3452,(R Z7669 u119 119),Z3452,Z3452⟩⟩,⟨⟨(R Z747 u13 13),Z5565,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1655 96),Z6559,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z7212 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4785,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1094 u81 81),Z5954,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u118 Z1956 118),(R Z6825 u119 119),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u50 Z2957 50),Z7362,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z320,Z5001,Z320,Z320⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6138,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2156,Z6979,Z2156,Z2156⟩,⟨(R u118 Z3202 118),Z7570,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z544,Z5313,Z544,Z544⟩,⟨(R u32 Z1532 32),Z6372,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2326,Z7108,Z2326,Z2326⟩,⟨Z3510,Z7745,Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5624,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1759 u114 114),Z6618,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2483 112),(R (R Z7234 u74 74) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3830⟩⟩,⟨⟨⟨Z187,Z4821,Z187,Z187⟩,⟨Z1138,Z5996,Z1138,Z1138⟩,⟨Z1993,Z6862,Z1993,Z1993⟩,⟨Z3009,(R Z7394 u119 119),Z3009,Z3009⟩⟩,⟨⟨Z344,Z5078,Z344,Z344⟩,⟨(R u89 Z1388 89),(R Z6182 u74 74),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2203,(R Z7018 u119 119),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7603,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z590,Z5427,Z590,Z590⟩,⟨(R u32 Z1575 32),Z6422,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z7142,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3613,Z7779,Z3613,Z3613⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5726,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1810,Z6712,Z1810,Z1810⟩,⟨(R u113 Z2616 113),(R Z7264 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3867⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1186,Z6050,Z1186,Z1186⟩,⟨(R u48 Z2032 48),(R Z6901 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z3080 116),(R Z7508 u119 119),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z378,Z5164,Z378,Z378⟩,⟨(R u32 Z1420 32),(R Z6226 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2231,(R Z7050 u74 74),Z2231,Z2231⟩,⟨Z3372,Z7644,Z3372,Z3372⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5531,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1629 32),Z6468,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z7176 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3656,(R Z7829 u119 119),Z3656,Z3656⟩⟩,⟨⟨Z992,Z5792,Z992,Z992⟩,⟨(R u116 Z1856 116),(R Z6756 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2724 113),Z7310,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,Z5823,Z1017,Z1017⟩,⟨Z1866,(R Z6763 u74 74),Z1866,Z1866⟩,⟨(R u118 Z2768 118),Z7317,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z267,Z4882,Z267,Z267⟩,⟨(R Z1197 u119 119),Z6064,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u48 Z2045 48),(R Z6909 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3094,Z7523,Z3094,Z3094⟩⟩,⟨⟨Z386,Z5198,Z386,Z386⟩,⟨(R u96 Z1444 96),Z6244,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z7056,Z2236,Z2236⟩,⟨Z3390,Z7651,Z3390,Z3390⟩⟩,⟨⟨Z689,Z5547,Z689,Z689⟩,⟨(R u96 Z1643 96),Z6486,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),(R (R Z7184 u74 74) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1044,Z5856,Z1044,Z1044⟩,⟨Z1922,Z6806,Z1922,Z1922⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7339 u119 119),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z293,Z4938,Z293,Z293⟩,⟨(R u96 Z1236 96),Z6108,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u9 Z2096 9),(R Z6955 u119 119),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z3156 u121 121),Z7549,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z478,Z5257,Z478,Z478⟩,⟨(R u89 Z1503 89),Z6288,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2280 112),Z7092,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3464,(R Z7684 u119 119),Z3464,Z3464⟩⟩,⟨⟨(R u77 Z763 77),Z5577,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),(R Z7218 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3782⟩⟩,⟨⟨⟨Z174,Z4805,Z174,Z174⟩,⟨(R Z1121 u54 54),(R Z5964 u74 74),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u118 Z1962 118),(R Z6844 u119 119),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2985,Z7369,Z2985,Z2985⟩⟩,⟨⟨Z329,Z5030,Z329,Z329⟩,⟨(R u89 Z1335 89),(R Z6156 u119 119),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2170,Z6998,Z2170,Z2170⟩,⟨(R Z3258 u119 119),Z7588,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z557,Z5342,Z557,Z557⟩,⟨(R u96 Z1547 96),Z6396,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z7115,Z2332,Z2332⟩,⟨Z3519,Z7752,Z3519,Z3519⟩⟩,⟨⟨(R u50 Z896 50),Z5681,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6628,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2513 113),(R Z7249 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3854⟩⟩,⟨⟨⟨Z192,Z4839,Z192,Z192⟩,⟨Z1148,(R Z6014 u119 119),Z1148,Z1148⟩,⟨Z2010,(R Z6878 u119 119),Z2010,Z2010⟩,⟨Z3043,Z7492,Z3043,Z3043⟩⟩,⟨⟨Z349,Z5105,Z349,Z349⟩,⟨(R u89 Z1397 89),(R Z6196 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2209,Z7034,Z2209,Z2209⟩,⟨Z3324,Z7610,Z3324,Z3324⟩⟩,⟨⟨(R Z614 u74 74),Z5484,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1599 96),Z6442,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),Z7151,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩,⟨⟨Z968,Z5738,Z968,Z968⟩,⟨Z1817,Z6738,Z1817,Z1817⟩,⟨(R u116 Z2664 116),(R Z7271 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4743,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1022 116),Z5827,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6772,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2775 118),Z7322,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z281,Z4902,Z281,Z281⟩,⟨(R u32 Z1203 32),Z6072,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R Z6915 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,Z7530,Z3109,Z3109⟩⟩,⟨⟨Z401,Z5214,Z401,Z401⟩,⟨(R u96 Z1451 96),Z6256,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,Z7061,Z2240,Z2240⟩,⟨Z3399,Z7658,Z3399,Z3399⟩⟩,⟨⟨(R u77 Z705 77),Z5558,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1647 96),Z6534,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z7202 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5865,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1931,(R Z6814 u119 119),Z1931,Z1931⟩,⟨Z2840,Z7353,Z2840,Z2840⟩⟩,⟨⟨Z297,Z4960,Z297,Z297⟩,⟨(R u96 Z1244 96),Z6120,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6964,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3177,(R Z7562 u119 119),Z3177,Z3177⟩⟩,⟨⟨Z518,Z5287,Z518,Z518⟩,⟨(R u89 Z1510 89),Z6354,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2287 112),Z7098,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3496,Z7734,Z3496,Z3496⟩⟩,⟨⟨Z768,Z5582,Z768,Z768⟩,⟨(R u50 Z1724 50),Z6592,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2476 112),(R Z7224 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3823⟩⟩,⟨⟨⟨Z180,Z4812,Z180,Z180⟩,⟨Z1126,Z5976,Z1126,Z1126⟩,⟨Z1968,Z6848,Z1968,Z1968⟩,⟨(R (R Z2994 u114 114) u121 121),Z7375,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z333,Z5059,Z333,Z333⟩,⟨(R u89 Z1342 89),Z6162,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2185 u74 74),Z7002,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3262 u119 119),Z7594,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z561 u73 73),Z5396,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1557 96),Z6404,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u77 Z2337 77),(R Z7133 u119 119),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3528,(R Z7765 u119 119),Z3528,Z3528⟩⟩,⟨⟨Z923,Z5693,Z923,Z923⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6648,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7255 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,Z6030,Z1161,Z1161⟩,⟨Z2021,Z6885,Z2021,Z2021⟩,⟨(R Z3048 u121 121),Z7498,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z353,Z5117,Z353,Z353⟩,⟨(R u89 Z1401 89),(R Z6206 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2224,(R Z7040 u74 74),Z2224,Z2224⟩,⟨Z3333,Z7616,Z3333,Z3333⟩⟩,⟨⟨(R u77 Z648 77),Z5511,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1603 96),Z6454,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),Z7157,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3645,Z7801,Z3645,Z3645⟩⟩,⟨⟨(R Z983 u81 81),Z5751,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1845,Z6745,Z1845,Z1845⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7277 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5832,Z1027,Z1027⟩,⟨Z1901,Z6793,Z1901,Z1901⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7328 u119 119),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z285,Z4912,Z285,Z285⟩,⟨(R u32 Z1215 32),(R Z6088 u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z6923,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7537,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5229,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1458 96),Z6264,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z7067,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3437,Z7664,Z3437,Z3437⟩⟩,⟨⟨Z724,Z5562,Z724,Z724⟩,⟨(R u96 Z1652 96),(R Z6554 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R Z7207 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3733⟩⟩,⟨⟨⟨Z159,Z4779,Z159,Z159⟩,⟨(R Z1090 u81 81),Z5872,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u118 Z1953 118),Z6819,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7359,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z308,Z4981,Z308,Z308⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6132,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2145,Z6974,Z2145,Z2145⟩,⟨(R u118 Z3192 118),Z7566,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u9 Z525 9),Z5309,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1522 32),Z6366,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2309,Z7104,Z2309,Z2309⟩,⟨Z3503,Z7740,Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5586,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z6604,Z1751,Z1751⟩,⟨(R u112 Z2480 112),(R Z7229 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3827⟩⟩,⟨⟨⟨Z184,Z4818,Z184,Z184⟩,⟨Z1133,Z5990,Z1133,Z1133⟩,⟨Z1978,Z6856,Z1978,Z1978⟩,⟨Z2999,Z7381,Z2999,Z2999⟩⟩,⟨⟨Z341,Z5072,Z341,Z341⟩,⟨Z1360,(R Z6172 u74 74),Z1360,Z1360⟩,⟨Z2189,Z7013,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7598,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z567,Z5423,Z567,Z567⟩,⟨(R u96 Z1561 96),Z6416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2341 77),Z7137,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3572,Z7769,Z3572,Z3572⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5704,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1800,(R Z6700 u119 119),Z1800,Z1800⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7261 u74 74) u119 119),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,Z6040,Z1175,Z1175⟩,⟨(R Z2027 u119 119),Z6894,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3075,Z7503,Z3075,Z3075⟩⟩,⟨⟨Z366,Z5148,Z366,Z366⟩,⟨Z1406,(R Z6221 u74 74),Z1406,Z1406⟩,⟨Z2228,(R Z7045 u74 74),Z2228,Z2228⟩,⟨Z3351,Z7630,Z3351,Z3351⟩⟩,⟨⟨(R u77 Z660 77),Z5526,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1607 96),Z6462,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z7171,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3652,Z7816,Z3652,Z3652⟩⟩,⟨⟨(R Z988 u81 81),Z5767,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u116 Z1850 116),(R Z6752 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7291 u74 74),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1031 116),Z5837,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1912,Z6799,Z1912,Z1912⟩,⟨Z2795,Z7333,Z2795,Z2795⟩⟩,⟨⟨Z289,Z4928,Z289,Z289⟩,⟨(R u32 Z1221 32),Z6098,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z6947,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3147,Z7543,Z3147,Z3147⟩⟩,⟨⟨(R u9 Z460 9),Z5237,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R (R Z1489 u13 13) u25 25),(R Z6280 u119 119),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2273 112),Z7086,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3455,Z7670,Z3455,Z3455⟩⟩,⟨⟨(R Z748 u13 13),Z5573,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1656 96),Z6560,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z7213 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4794,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1095,Z5956,Z1095,Z1095⟩,⟨Z1957,Z6826,Z1957,Z1957⟩,⟨Z2958,Z7363,Z2958,Z2958⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5014,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1307,Z6140,Z1307,Z1307⟩,⟨Z2164,Z6992,Z2164,Z2164⟩,⟨Z3207,Z7571,Z3207,Z3207⟩⟩,⟨⟨Z545,Z5322,Z545,Z545⟩,⟨(R u32 Z1533 32),Z6374,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2327,Z7109,Z2327,Z2327⟩,⟨Z3512,Z7746,Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5649,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u114 114),Z6620,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2484 112),(R Z7235 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3831⟩⟩,⟨⟨⟨Z188,Z4822,Z188,Z188⟩,⟨(R u118 Z1139 118),Z5998,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1994,(R Z6865 u119 119),Z1994,Z1994⟩,⟨Z3018,Z7395,Z3018,Z3018⟩⟩,⟨⟨Z345,Z5088,Z345,Z345⟩,⟨(R u89 Z1389 89),(R Z6184 u74 74),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2204,Z7019,Z2204,Z2204⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7604,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z591,Z5430,Z591,Z591⟩,⟨(R u32 Z1577 32),Z6424,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z7145,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3615,Z7780,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5727,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1812,(R Z6714 u74 74),Z1812,Z1812⟩,⟨(R u113 Z2617 113),(R Z7265 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩⟩,⟨⟨⟨Z247,Z4876,Z247,Z247⟩,⟨Z1188,Z6052,Z1188,Z1188⟩,⟨(R u48 Z2035 48),(R Z6903 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z3086 116),Z7509,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z379,Z5189,Z379,Z379⟩,⟨(R u32 Z1426 32),(R Z6230 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R Z7051 u74 74),Z2232,Z2232⟩,⟨Z3378,Z7645,Z3378,Z3378⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5534,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1632 32),(R Z6478 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R Z7178 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3660,Z7830,Z3660,Z3660⟩⟩,⟨⟨Z997,Z5795,Z997,Z997⟩,⟨Z1857,(R Z6757 u74 74),Z1857,Z1857⟩,⟨(R u113 Z2725 113),Z7311,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34822 ok34822)
