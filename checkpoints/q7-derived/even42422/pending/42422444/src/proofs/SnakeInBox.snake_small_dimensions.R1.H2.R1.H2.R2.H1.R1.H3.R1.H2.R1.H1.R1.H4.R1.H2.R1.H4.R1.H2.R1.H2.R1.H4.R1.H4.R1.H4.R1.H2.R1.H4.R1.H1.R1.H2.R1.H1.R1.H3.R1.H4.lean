import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25573 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9372062984415078187066) (lf 22541666230281) (lf 22541666230281)) (node (lf 67623924883483) (lf 1071972167417741320) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 909811792090644506) (lf 120410684874907) (lf 120410684874907)) (lf 3440993)) (node (node (lf 48929945346069) (lf 1157540562485264398) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515681) (lf 78068681179150) (lf 1515681) (lf 1515681)) (node (lf 1958119) (lf 945847186716246054) (lf 1958119) (lf 1958119)) (lf 8043708236831480463376)) (node (node (lf 1368103) (lf 115457378631716) (lf 1368103) (lf 1368103)) (node (lf 61028197556239) (lf 82465788182548) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 9002956974950468698186) (lf 16846332147) (lf 16846332147)) (lf 9297969746852769595420)) (node (node (lf 3288702993) (lf 1157555960211685458) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716114) (lf 82466727821334) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 16980549853) (lf 8855364991469339918380))) (node (node (node (lf 43433863553039) (lf 9372081032898448162936) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 747682203089190924) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 9224317877447106904090) (lf 14832853205) (lf 14832853205)) (lf 3473785)) (node (node (lf 120409073901723) (lf 134151224066068) (lf 120409073901723) (lf 120409073901723)) (node (lf 5772001351) (lf 7453178238191565750286) (lf 5772001351) (lf 5772001351)) (node (lf 136354878521512) (lf 9003083055948826001446) (lf 136354878521512) (lf 136354878521512)) (lf 6420223625954293252120)) (node (node (lf 12416524455) (lf 1157536166049300518) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 111055640756244) (lf 122609439662223) (lf 122609439662223)) (lf 139104933028053) (lf 9150566931048665137180)) (node (node (lf 33538661834773) (lf 93461307097096) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191327264458147414166) (lf 7453250300183650320406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056895) (lf 9150512897748741242926))) (node (node (node (lf 44531361882121) (lf 130852689133576) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091053) (lf 891803990382395404) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 1071950177184858148) (lf 14967070927) (lf 14967070927)) (lf 7822104113566684741648)) (node (node (lf 120958896832669) (lf 1157555956185153558) (lf 120958896832669) (lf 120958896832669)) (node (lf 1712329) (lf 7453232281387094294542) (lf 1712329) (lf 1712329)) (node (lf 16980222125) (lf 9002920928561263624234) (lf 16980222125) (lf 16980222125)) (lf 9372080980121890029592)) (node (node (lf 11879686315) (lf 945849391041364010) (lf 11879686315) (lf 11879686315)) (node (lf 14027448465) (lf 1125993373518610452) (lf 14027448465) (lf 14027448465)) (lf 8456421430) (lf 7896017198347805163550)) (node (node (lf 3691405335) (lf 91262015537160) (lf 3691405335) (lf 3691405335)) (node (lf 14564384969) (lf 8781559988681230073878) (lf 14564384969) (lf 14564384969)) (lf 3522841) (lf 7600896327959819272246))) (node (node (node (lf 47830836387863) (lf 141301337702412) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 137447141163020) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 1098989367538040868) (lf 1810649) (lf 1810649)) (lf 8043492064049366286352)) (node (node (lf 8191210140627843104910) (lf 1098966830100152346) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1495245659191222284) (lf 1098956382189010958) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 132507191861423) (lf 1126010965704917042) (lf 132507191861423) (lf 132507191861423)) (lf 6862945485923151052828)) (node (node (lf 105015105904807) (lf 909835987185123398) (lf 105015105904807) (lf 105015105904807)) (node (lf 133055269994707) (lf 1071972167417741332) (lf 133055269994707) (lf 133055269994707)) (lf 140204713140443) (lf 8043744273325080887326)) (node (node (lf 16711622839) (lf 945849385739436040) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 1125984577425539098) (lf 50033349713947) (lf 50033349713947)) (lf 3522881) (lf 9372026953419035902006)))) (node (node (node (node (lf 21991843299337) (lf 9371909873022863589454) (lf 21991843299337) (lf 21991843299337)) (node (lf 138001394393259) (lf 1126034055449444360) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1125984577425653786) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3539297)) (node (node (lf 972878685320454294) (lf 1157562552718147598) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105505) (lf 1071934784021889038) (lf 2105505) (lf 2105505)) (node (lf 16040911015) (lf 7453376409769309945894) (lf 16040911015) (lf 16040911015)) (lf 9372080975723843518480)) (node (node (lf 3624255527) (lf 141303216980004) (lf 3624255527) (lf 3624255527)) (node (lf 114912858300615) (lf 1098960780235292692) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 9224471026222716846154) (lf 2007157) (lf 2007157)) (lf 7527109337371195686940)) (node (node (lf 11879686313) (lf 1157559260625666158) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 1071939182068531222) (lf 47834326425623) (lf 47834326425623)) (lf 8523833455) (lf 7600878309163263246382))) (node (node (node (lf 42884040622095) (lf 17247141896) (lf 42884040622095) (lf 42884040622095)) (node (lf 4094074909) (lf 909811792090447884) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 765703198936973348) (lf 14832804045) (lf 14832804045)) (lf 3416479)) (node (node (lf 119859250954395) (lf 88520752660502) (lf 119859250954395) (lf 119859250954395)) (node (lf 126457663258823) (lf 9224065669270903930894) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925323) (lf 909820588183666730) (lf 1925323) (lf 1925323)) (lf 7379481339386699038744)) (node (node (lf 3087368235) (lf 1157555957258895398) (lf 3087368235) (lf 3087368235)) (node (lf 8191291231262545068174) (lf 765703198936973332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135043461982863572) (lf 9372080982320913285148)) (node (node (lf 64324987297813) (lf 115454224007176) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 891795194289471510) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105599) (lf 9371927869829187059758))) (node (node (node (lf 936845490254913678) (lf 88520752545804) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8523341883) (lf 1125991174495322124) (lf 8523341883) (lf 8523341883)) (node (lf 17114587351) (lf 111055640870948) (lf 17114587351) (lf 17114587351)) (lf 6346382602065745772560)) (node (node (lf 52228882915343) (lf 88521021095962) (lf 52228882915343) (lf 52228882915343)) (node (lf 6040420427) (lf 9224119712466432475150) (lf 6040420427) (lf 6040420427)) (node (lf 138554170245292) (lf 9224317886243199926314) (lf 138554170245292) (lf 138554170245292)) (lf 6715326497336932417564)) (node (node (lf 26941189349415) (lf 1157562554597195818) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399313) (lf 130849266090004) (lf 14027399313) (lf 14027399313)) (lf 16712114361) (lf 7527109338470707314718)) (node (node (lf 104465954168998) (lf 111055640756232) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564368537) (lf 9224317875248083648534) (lf 14564368537) (lf 14564368537)) (lf 3490079) (lf 9297996782744185028662))) (node (node (node (lf 47282624069655) (lf 725164211931660302) (lf 47282624069655) (lf 47282624069655)) (node (lf 17114325151) (lf 1126008766681628684) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 1126015363751493668) (lf 1777873) (lf 1777873)) (lf 7895981161854204739600)) (node (node (lf 270365) (lf 91268122460196) (lf 270365) (lf 270365)) (node (lf 1679563) (lf 9002902898769591320590) (lf 1679563) (lf 1679563)) (node (lf 9372026984762366017710) (lf 1099009158747635762) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7379472334386467536924)) (node (node (lf 131404458746027) (lf 1071965573770756166) (lf 131404458746027) (lf 131404458746027)) (node (lf 48933972369429) (lf 1126030756914511892) (lf 48933972369429) (lf 48933972369429)) (lf 138005018534075) (lf 9371927861033094037534)) (node (node (lf 12416524441) (lf 108856349179912) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439179) (lf 7453232287984164061210) (lf 121510733439179) (lf 121510733439179)) (lf 3457357) (lf 8043681238323460374586)))) (node (node (node (node (lf 42334217707533) (lf 9372062995410194464846) (lf 42334217707533) (lf 42334217707533)) (node (lf 138001528610971) (lf 891790796242665484) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956382669815962) (lf 9002902905366661087258) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408241)) (node (node (lf 32437673631771) (lf 91270269943828) (lf 32437673631771) (lf 32437673631771)) (node (lf 1745097) (lf 7305586271203111387150) (lf 1745097) (lf 1745097)) (node (lf 16711999689) (lf 9224263840848648126502) (lf 16711999689) (lf 16711999689)) (lf 6862891440528599253016)) (node (node (lf 126456052383911) (lf 141304022384676) (lf 126456052383911) (lf 126456052383911)) (node (lf 114912858267791) (lf 909811792090447892) (lf 114912858267791) (lf 114912858267791)) (lf 8121131061) (lf 9150422815860589019164)) (node (node (lf 32439284441139) (lf 1157562559563251828) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 7305658333195195957270) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711704186097745982) (lf 7600896323561772761134))) (node (node (node (lf 113260302041231) (lf 93469293232136) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107741) (lf 93461307228172) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 945847186716147748) (lf 16980353181) (lf 16980353181)) (lf 3383707)) (node (node (lf 33537051025429) (lf 1157518572789252118) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535120453641) (lf 891790796242845710) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1125993373518676010) (lf 16040943787) (lf 16040943787)) (lf 9297969744653746339864)) (node (node (lf 129205167055019) (lf 1125991174965772326) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 1071947978161569812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135043461982617780) (lf 7379472335485979164702)) (node (node (lf 16376070325) (lf 82465788182536) (lf 16376070325) (lf 16376070325)) (node (lf 5973401625) (lf 1098960780235522070) (lf 5973401625) (lf 5973401625)) (lf 3416479) (lf 9371765743541136310324))) (node (node (node (lf 46731190542357) (lf 93461307203596) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243487) (lf 945849385739436044) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 137447141163044) (lf 17114587295) (lf 17114587295)) (lf 7600761199080276983824)) (node (node (lf 86441664369572614550765582) (lf 1157518573057687578) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 119860593524939) (lf 7748398200965493506062) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574767) (lf 909835981346619442) (lf 69826572574767) (lf 69826572574767)) (lf 7822131141761518780444)) (node (node (lf 61026049810447) (lf 141300800766002) (lf 61026049810447) (lf 61026049810447)) (node (lf 5772050515) (lf 945864778902454292) (lf 5772050515) (lf 5772050515)) (lf 69827377979451) (lf 9150422816960100646942)) (node (node (lf 104465886920854) (lf 137447141048328) (lf 104465886920854) (lf 104465886920854)) (node (lf 51133398278219) (lf 747682203089272858) (lf 51133398278219) (lf 51133398278219)) (lf 3391797) (lf 9150512902146787754038))) (node (node (node (lf 118209782210711) (lf 765700456868823054) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564857) (lf 1071972167417741324) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 765703199473877030) (lf 1712289) (lf 1712289)) (lf 8043564121643404345360)) (node (node (lf 1319069) (lf 10804936740) (lf 1319069) (lf 1319069)) (node (lf 1695823) (lf 9002920913168100835342) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 9002920943954426413126) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 9297933718055750565916)) (node (node (lf 131403384938639) (lf 1126008769299300422) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 693636809342795798) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298289549712696230074) (lf 8043618178033072422952)) (node (node (lf 33539064487979) (lf 134148203626504) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139035) (lf 9224119719063502241818) (lf 138003542139035) (lf 138003542139035)) (lf 3473749) (lf 9371873833230728282170)))) (node (node (node (node (lf 41784394776589) (lf 9372026971011221946454) (lf 41784394776589) (lf 41784394776589)) (node (lf 1126004373065261210) (lf 693636807732150284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 9002920919765170602010) (lf 6241869853) (lf 6241869853)) (lf 3539313)) (node (node (lf 31887850700827) (lf 108862456250388) (lf 31887850700827) (lf 31887850700827)) (node (lf 47834058006599) (lf 693632410356760590) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711753897) (lf 9224281855247157641254) (lf 16711753897) (lf 16711753897)) (lf 6862900447727854010392)) (node (node (lf 22542605918217) (lf 141298384650278) (lf 22542605918217) (lf 22542605918217)) (node (lf 131406606491851) (lf 91262015537172) (lf 131406606491851) (lf 131406606491851)) (lf 139104933028083) (lf 8043699236229295472668)) (node (node (lf 1482805) (lf 1098956382188716040) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 9002758787979561713686) (lf 122609976631447) (lf 122609976631447)) (lf 1153061709118423230) (lf 9297996778346138517550))) (node (node (node (lf 1187857) (lf 115454224113672) (lf 1187857) (lf 1187857)) (node (lf 12685058221) (lf 115454224138252) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 93461844148260) (lf 6376087583) (lf 6376087583)) (lf 6420151563962208682000)) (node (node (lf 51131384569883) (lf 909815645481811990) (lf 51131384569883) (lf 51131384569883)) (node (lf 14564270279) (lf 1098956382188896270) (lf 14564270279) (lf 14564270279)) (node (lf 16980467917) (lf 9002902914162754109482) (lf 16980467917) (lf 16980467917)) (lf 8043618169236979400728)) (node (node (lf 1417261) (lf 891806195512819754) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 909820588183601172) (lf 7583965201) (lf 7583965201)) (lf 8523538487) (lf 8043564129339985739806)) (node (node (lf 3825655859) (lf 909811792090447880) (lf 3825655859) (lf 3825655859)) (node (lf 8120901705) (lf 8781541974282720559126) (lf 8120901705) (lf 8120901705)) (lf 3547567) (lf 9298113875234985246772))) (node (node (node (lf 46182978224149) (lf 141300532297740) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819325103) (lf 111055640870924) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1098987168514752548) (lf 1827033) (lf 1827033)) (lf 6346391609265000529936)) (node (node (lf 105014031999119) (lf 909815645750247450) (lf 105014031999119) (lf 105014031999119)) (node (lf 1679437) (lf 891790796242960398) (lf 1679437) (lf 1679437)) (node (lf 61580100878382) (lf 1126008766681628722) (lf 61580100878382) (lf 61580100878382)) (lf 9297870667660967264284)) (node (node (lf 97318524510351) (lf 134151224066098) (lf 97318524510351) (lf 97318524510351)) (node (lf 133605092925651) (lf 945866977925742612) (lf 133605092925651) (lf 133605092925651)) (lf 69277555056698) (lf 8043699237328807100446)) (node (node (lf 8120639513) (lf 1125991174495322120) (lf 8120639513) (lf 8120639513)) (node (lf 52232909905995) (lf 909811792090529818) (lf 52232909905995) (lf 52232909905995)) (lf 3408193) (lf 8855401025763917086774))) (node (node (node (lf 117659959279767) (lf 891801246435426318) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548473) (lf 1126030756914511884) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 8781415882289246978086) (lf 1990891) (lf 1990891)) (lf 8043618164838932889616)) (node (node (lf 3020234789) (lf 111061479538724) (lf 3020234789) (lf 3020234789)) (node (lf 52232104534087) (lf 9224317870850037137422) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974511) (lf 9003083073541012045894) (lf 1974511) (lf 1974511)) (lf 6862999529118679597084)) (node (node (lf 8781505959783715651726) (lf 1157555959674814538) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134705007206611) (lf 9002704744784033169430) (lf 134705007206611) (lf 134705007206611)) (lf 14020102025499227619388) (lf 9371729710346070769708)) (node (node (lf 67624193450035) (lf 1098987168514752520) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003676356811) (lf 7748398207562563272730) (lf 138003676356811) (lf 138003676356811)) (lf 3473755) (lf 8855419042361449857082))))) (node (node (node (node (node (lf 40133852274697) (lf 9372081006510169096264) (lf 40133852274697) (lf 40133852274697)) (node (lf 94905178124558541550665754) (lf 1098993765584617480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 945840589646479386) (lf 138003407855771) (lf 138003407855771)) (lf 3473761)) (node (node (lf 84628054252200188107210772) (lf 1071945231530573838) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105529) (lf 891790796242714638) (lf 2105529) (lf 2105529)) (node (lf 1892551) (lf 1071947978161668134) (lf 1892551) (lf 1892551)) (lf 9371873810140984098832)) (node (node (lf 30239724216359) (lf 141301337702436) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104501263) (lf 82466727706644) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662547) (lf 9224317903835385970762) (lf 16443662547) (lf 16443662547)) (lf 9371756723147742019612)) (node (node (lf 7583703057) (lf 1098993768604794962) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 891795194289356822) (lf 1761367) (lf 1761367)) (lf 16980549821) (lf 9298086849239174463532))) (node (node (node (lf 43433863667727) (lf 10805583884) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 765696601867108364) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 9003083049351756234778) (lf 14832853197) (lf 14832853197)) (lf 3506553)) (node (node (lf 102265185861787) (lf 141303619682324) (lf 102265185861787) (lf 102265185861787)) (node (lf 118211393167559) (lf 7748326143371455447054) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355549610152) (lf 9224443984833743274022) (lf 136355549610152) (lf 136355549610152)) (lf 6641584554839210524696)) (node (node (lf 101166882300070) (lf 945847192018108454) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405532684431) (lf 115454224138260) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028021) (lf 9298140883638609985564)) (node (node (lf 29140480991253) (lf 3355607048) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917878962176150) (lf 7748398205363540017174) (lf 999917878962176150) (lf 999917878962176150)) (lf 1056893) (lf 9371873826633658515502))) (node (node (node (lf 82209907429036952849072140) (lf 137449758998536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091037) (lf 909818389160312844) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 1098971775351734308) (lf 17114587355) (lf 17114587355)) (lf 7895891089861657165840)) (node (node (lf 1302559) (lf 1098966829831716886) (lf 1302559) (lf 1302559)) (node (lf 1777865) (lf 7748380186566983991310) (lf 1777865) (lf 1777865)) (node (lf 138554573144268) (lf 9224281857446180896810) (lf 138554573144268) (lf 138554573144268)) (lf 6198817663272125448220)) (node (node (lf 12684992683) (lf 945849388893880362) (lf 12684992683) (lf 12684992683)) (node (lf 14027432137) (lf 108856349179924) (lf 14027432137) (lf 14027432137)) (lf 2039929) (lf 8043591150937750011934)) (node (node (lf 3691307031) (lf 93461307228168) (lf 3691307031) (lf 3691307031)) (node (lf 16711885015) (lf 9002920917566147346454) (lf 16711885015) (lf 16711885015)) (lf 3391773) (lf 7896044233139708969014))) (node (node (node (lf 47832447000599) (lf 137449758998540) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 945864778902454284) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 1126010965704917028) (lf 1810641) (lf 1810641)) (lf 6420223621556246741008)) (node (node (lf 8191210140627843072142) (lf 1125988427864424474) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027432139) (lf 1125977980355887118) (lf 14027432139) (lf 14027432139)) (node (lf 140203773452463) (lf 1071972167417741362) (lf 140203773452463) (lf 140203773452463)) (lf 8043537106642709839900)) (node (node (lf 96218744414351) (lf 1157536168196784198) (lf 96218744414351) (lf 96218744414351)) (node (lf 133055538430163) (lf 1098993765584617492) (lf 133055538430163) (lf 133055538430163)) (lf 139105067229403) (lf 8855419026968287068190)) (node (node (lf 12416622761) (lf 1071950177184858120) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 6272640667264605274138) (lf 67626072694811) (lf 67626072694811)) (lf 3547567) (lf 9298276005921082507318)))) (node (node (node (node (lf 39584029343753) (lf 9298140911126400680014) (lf 39584029343753) (lf 39584029343753)) (node (lf 138001394393243) (lf 693632409685573644) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 7453376403172240179226) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391845)) (node (node (lf 972878685320454294) (lf 88520752545812) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9445588753034933305504) (lf 1098956382188765198) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 7748524314949199642662) (lf 15503777959) (lf 15503777959)) (lf 5829873772398985314328)) (node (node (lf 100617059377319) (lf 134151224066084) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967755) (lf 84664811470868) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389599349) (lf 9003083080138081812562) (lf 8389599349) (lf 8389599349)) (lf 7822257242551085383708)) (node (node (lf 11879686289) (lf 1157562559160598638) (lf 11879686289) (lf 11879686289)) (node (lf 5839151127) (lf 1125982378402283542) (lf 5839151127) (lf 5839151127)) (lf 8523833439) (lf 7896026214343152943150))) (node (node (node (lf 42884040736783) (lf 88520752545800) (lf 42884040736783) (lf 42884040736783)) (node (lf 8389107765) (lf 1098962979258581004) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 91262820859940) (lf 16980353237) (lf 16980353237)) (lf 3473789)) (node (node (lf 119859250970779) (lf 747686058896179222) (lf 119859250970779) (lf 119859250970779)) (node (lf 126458200129735) (lf 747675606019506190) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925291) (lf 945849385739501610) (lf 1925291) (lf 1925291)) (lf 6715425574329711493144)) (node (node (lf 3892674603) (lf 1157559255793827878) (lf 3892674603) (lf 3892674603)) (node (lf 8781587041621250719886) (lf 891803990382395412) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1135043461982863540) (lf 8043537107742221467678)) (node (node (lf 93091568025198314593337364) (lf 130849265844232) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401685) (lf 909809593067388950) (lf 5973401685) (lf 5973401685)) (lf 2105597) (lf 9372062977818008420398))) (node (node (node (lf 936845490254913678) (lf 141297310679052) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309039) (lf 93461844148236) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 115454224252964) (lf 14967038111) (lf 14967038111)) (lf 6420169578360718196752)) (node (node (lf 52231030431771) (lf 747686059164614682) (lf 52231030431771) (lf 52231030431771)) (node (lf 6040436811) (lf 765690005334343694) (lf 6040436811) (lf 6040436811)) (node (lf 138554572898476) (lf 9003083058147849257002) (lf 138554572898476) (lf 138554572898476)) (lf 6862900449926877265948)) (node (node (lf 25841409253391) (lf 108862456250418) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 134148203626516) (lf 16174948497) (lf 16174948497)) (lf 1153058410180837560) (lf 7822257243650597011486)) (node (node (lf 104465954168982) (lf 115454224138248) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564270233) (lf 9003083047152732979222) (lf 14564270233) (lf 14564270233)) (lf 3522847) (lf 9371846809433940754486))) (node (node (node (lf 47282624118807) (lf 88520215789582) (lf 47282624118807) (lf 47282624118807)) (node (lf 516145) (lf 945866977925742604) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 1099009158747635748) (lf 2105561) (lf 2105561)) (lf 6715398548333900709904)) (node (node (lf 270361) (lf 93461307228193) (lf 270361) (lf 270361)) (node (lf 14832738507) (lf 9224263827654508593166) (lf 14832738507) (lf 14832738507)) (node (lf 8855513644349823500462) (lf 1126030756914511922) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7600833263271384809500)) (node (node (lf 131403384971407) (lf 1157555959406379078) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 1126034055449444372) (lf 51132995624981) (lf 51132995624981)) (lf 9372081034555501134042) (lf 9372026940224896368670)) (node (node (lf 16711622825) (lf 111055640870920) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 7748380193164053757978) (lf 121510733439131) (lf 121510733439131)) (lf 3359055) (lf 8043699252721969889338)))) (node (node (node (node (lf 42334217805837) (lf 9372081009808703979598) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001260044443) (lf 945833992576417804) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869909) (lf 9224263834251578359834) (lf 6241869909) (lf 6241869909)) (lf 3457393)) (node (node (lf 50029859676187) (lf 141298384551956) (lf 50029859676187) (lf 50029859676187)) (node (lf 1745101) (lf 7453160223793056235534) (lf 1745101) (lf 1745101)) (node (lf 15503794345) (lf 7748542329347709157414) (lf 15503794345) (lf 15503794345)) (lf 7526974227183351070744)) (node (node (lf 126456052433063) (lf 765703206922960934) (lf 126456052433063) (lf 126456052433063)) (node (lf 122609439695047) (lf 945840589646282772) (lf 122609439695047) (lf 122609439695047)) (lf 66528305913909) (lf 9297996768450533867548)) (node (node (lf 3624304691) (lf 84664140267528) (lf 3624304691) (lf 3624304691)) (node (lf 119311441748119) (lf 7453232285785140805654) (lf 119311441748119) (lf 119311441748119)) (lf 140204578824415) (lf 8043618181331607306286))) (node (node (node (lf 113261375783055) (lf 10804936712) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107381) (lf 3355738124) (lf 12685107381) (lf 12685107381)) (node (lf 6376087639) (lf 1071947978161569828) (lf 6376087639) (lf 6376087639)) (lf 3506559)) (node (node (lf 51129237069845) (lf 88520752775190) (lf 51129237069845) (lf 51129237069845)) (node (lf 48933166964745) (lf 909805195020763150) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250187) (lf 7453376411968333201450) (lf 16846250187) (lf 16846250187)) (lf 7600878297068635340824)) (node (node (lf 128654538801323) (lf 1157562554328760358) (lf 128654538801323) (lf 128654538801323)) (node (lf 7583965263) (lf 1098969576328445972) (lf 7583965263) (lf 7583965263)) (lf 8523817047) (lf 7527046288075924013086)) (node (node (lf 16376103093) (lf 82466727706632) (lf 16376103093) (lf 16376103093)) (node (lf 5973385289) (lf 1125982378402398230) (lf 5973385289) (lf 5973385289)) (lf 3449251) (lf 7822257255745224917044))) (node (node (node (lf 46732801155093) (lf 93469293232140) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 1098971775351734284) (lf 8523341871) (lf 8523341871)) (node (lf 778329) (lf 909835981346619428) (lf 778329) (lf 778329)) (lf 7822122127965194256400)) (node (node (lf 87421577519247) (lf 88521021210650) (lf 87421577519247) (lf 87421577519247)) (node (lf 128656686547147) (lf 8781415869095107444750) (lf 128656686547147) (lf 128656686547147)) (node (lf 62129856700463) (lf 945864778902454322) (lf 62129856700463) (lf 62129856700463)) (lf 8043492070646436053020)) (node (node (lf 61026049777679) (lf 115459526115378) (lf 61026049777679) (lf 61026049777679)) (node (lf 6040485971) (lf 1071965570347876372) (lf 6040485971) (lf 6040485971)) (lf 68727731871803) (lf 9297996769550045495326)) (node (node (lf 3825639449) (lf 91262820859912) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 765696601867190298) (lf 51133398278171) (lf 51133398278171)) (lf 3359035) (lf 9371873831031705026614))) (node (node (node (lf 100066162573463) (lf 1157518572252381198) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564849) (lf 1098993765584617484) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 7305676356389798494246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 7822230214356251344912)) (node (node (lf 1319065) (lf 8657453092) (lf 1319065) (lf 1319065)) (node (lf 44535523139655) (lf 9224281842053018107918) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 9224281872839343685702) (lf 1974385) (lf 1974385)) (lf 7600842270470639566876)) (node (node (lf 7010555477762724118670) (lf 1157562556476244038) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262711230484) (lf 7305604289999667413014) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9372076526007534436538) (lf 9371873823335123632168)) (node (node (lf 67624059232307) (lf 137447141163016) (lf 67624059232307) (lf 67624059232307)) (node (lf 122610245066955) (lf 765696602404110362) (lf 122610245066955) (lf 122610245066955)) (lf 3490133) (lf 8043735281518988918842)))) (node (node (node (node (lf 1171471) (lf 9372063002007264231514) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 747680004065902604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 9224281848650087874586) (lf 6241820749) (lf 6241820749)) (lf 3408249)) (node (node (lf 49480036745243) (lf 111061479538708) (lf 49480036745243) (lf 49480036745243)) (node (lf 47284235075655) (lf 6272586617472006963214) (lf 47284235075655) (lf 47284235075655)) (node (lf 136355549855944) (lf 8781596026274342125606) (lf 136355549855944) (lf 136355549855944)) (lf 7600770210677578252312)) (node (node (lf 26940786663433) (lf 891803996489564198) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609439694991) (lf 93461307228180) (lf 122609439694991) (lf 122609439694991)) (lf 136905641320661) (lf 8043735265026314502172)) (node (node (lf 31339638579237) (lf 82464848642056) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 9224119716864478986262) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099197104318) (lf 9371783754641110941742))) (node (node (node (lf 9346855575561) (lf 115459526115336) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 130849265975308) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 891806189405683748) (lf 6375989279) (lf 6375989279)) (lf 6641512492847125954576)) (node (node (lf 85837127663781805736280076) (lf 945844442500841494) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646791) (lf 1125977980355772430) (lf 1646791) (lf 1646791)) (node (lf 16980517069) (lf 9224263843047671382058) (lf 16980517069) (lf 16980517069)) (lf 7896134288639582126104)) (node (node (lf 33538124898341) (lf 891806193365336106) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448525) (lf 945849385739436052) (lf 14027448525) (lf 14027448525)) (lf 8456699990) (lf 6715425577628246376478)) (node (node (lf 34638307680279) (lf 1071941381091704840) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 9002902903167637831702) (lf 5973286937) (lf 5973286937)) (lf 3490065) (lf 8855401024664405458996))) (node (node (node (lf 46182978256917) (lf 111061479538700) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819325087) (lf 115454224252940) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 1126008766681628708) (lf 1827025) (lf 1827025)) (lf 6862900443329807499280)) (node (node (lf 122606218043535) (lf 1157536165243994138) (lf 122606218043535) (lf 122606218043535)) (node (lf 44535388921869) (lf 909805195020877838) (lf 44535388921869) (lf 44535388921869)) (node (lf 567515133149560878) (lf 945866977925742642) (lf 567515133149560878) (lf 567515133149560878)) (lf 9371657643955939688476)) (node (node (lf 131403519221931) (lf 141303619682354) (lf 131403519221931) (lf 131403519221931)) (node (lf 133605361377491) (lf 1071967769371164692) (lf 133605361377491) (lf 133605361377491)) (lf 68177976049722) (lf 7896134291938117009438)) (node (node (lf 12416639157) (lf 93461844148232) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 945840589646364698) (lf 52232909840411) (lf 52232909840411)) (lf 3440961) (lf 9298122883533751631926))) (node (node (node (lf 1253401) (lf 1157533965415399438) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 693632409685622798) (lf 1548465) (lf 1548465)) (node (lf 16242262246) (lf 9002776811174164250662) (lf 16242262246) (lf 16242262246)) (lf 8043681215233716191248)) (node (node (lf 3557105701) (lf 141300800765988) (lf 3557105701) (lf 3557105701)) (node (lf 61028197556295) (lf 9003083042754686468110) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194321) (lf 9224444002425929318470) (lf 16175194321) (lf 16175194321)) (lf 7600869292068403839004)) (node (node (lf 8781505959783715618958) (lf 1098989370558283850) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416787) (lf 9224065673668950442006) (lf 16443416787) (lf 16443416787)) (lf 14020102025498824769596) (lf 7379535393577343860780)) (node (node (lf 32439015923739) (lf 1126008766681628680) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 9002776804577094483994) (lf 122610245001371) (lf 122610245001371)) (lf 3539291) (lf 9150566947541339553850))))) (node (node (node (node (node (lf 40134926016521) (lf 8855401038958056620110) (lf 40134926016521) (lf 40134926016521)) (node (lf 94905178124558541550600218) (lf 1126015363751493640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 1071941381091901466) (lf 138003407790235) (lf 138003407790235)) (lf 3490145)) (node (node (lf 84628054252200188107194376) (lf 1157555955648282638) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1450145) (lf 909805195020632078) (lf 1450145) (lf 1450145)) (node (lf 1892519) (lf 1098969576328544294) (lf 1892519) (lf 1892519)) (lf 9371927853336512643088)) (node (node (lf 3087335463) (lf 130849265975329) (lf 3087335463) (lf 3087335463)) (node (lf 61028197523471) (lf 945838390622994452) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315731) (lf 9003083075740035301450) (lf 16846315731) (lf 16846315731)) (lf 7896026204447548293148)) (node (node (lf 11879702701) (lf 1157559258746617938) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587207) (lf 909809593067274262) (lf 48934106587207) (lf 48934106587207)) (lf 9445872513900345000124) (lf 9371873825534146887724))) (node (node (node (lf 25290780835855) (lf 17247076360) (lf 25290780835855) (lf 25290780835855)) (node (lf 4094124061) (lf 84665750994956) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 9224443978236673507354) (lf 16980353243) (lf 16980353243)) (lf 3375485)) (node (node (lf 119857371906203) (lf 137449758998548) (lf 119857371906203) (lf 119857371906203)) (node (lf 127008023109831) (lf 8781343811501069385742) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958123) (lf 9224471006431507546150) (lf 1958123) (lf 1958123)) (lf 7527046284777389129752)) (node (node (lf 1400875) (lf 1157540564095877158) (lf 1400875) (lf 1400875)) (node (lf 131406606491791) (lf 130849265975316) (lf 131406606491791) (lf 131406606491791)) (lf 136905641074869) (lf 9371927859933582409756)) (node (node (lf 64324987412517) (lf 108856348934152) (lf 64324987412517) (lf 64324987412517)) (node (lf 972895731106496662) (lf 8781415873493153955862) (lf 972895731106496662) (lf 972895731106496662)) (lf 1056889) (lf 9150548926545760272430))) (node (node (node (lf 82209907429036952849055752) (lf 88520215609356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341815) (lf 945847186716147724) (lf 4228341815) (lf 4228341815)) (node (lf 14967070879) (lf 1125993373518610468) (lf 14967070879) (lf 14967070879)) (lf 8043465042451602014224)) (node (node (lf 17044242358287) (lf 1125988427595989014) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663051) (lf 8781397854696597929998) (lf 1663051) (lf 1663051)) (node (lf 138554573144236) (lf 8781596028473365381162) (lf 138554573144236) (lf 138554573144236)) (lf 6346391615862070296604)) (node (node (lf 103365905588394) (lf 1071950180607967274) (lf 103365905588394) (lf 103365905588394)) (node (lf 16174948557) (lf 111055640870932) (lf 16174948557) (lf 16174948557)) (lf 13872528070710125068344) (lf 7600878300367170224158)) (node (node (lf 101717107859607) (lf 3355738120) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384921) (lf 9224281846451064619030) (lf 14564384921) (lf 14564384921)) (lf 3490077) (lf 8043618185729653817398))) (node (node (node (lf 47832447049751) (lf 88520215658510) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 1071965570347876364) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 1071972167417741348) (lf 2105565) (lf 2105565)) (lf 6420241635954756255760)) (node (node (lf 1318945) (lf 1157562553523453978) (lf 1318945) (lf 1318945)) (node (lf 14027432139) (lf 7748524301755060109326) (lf 14027432139) (lf 14027432139)) (node (lf 140203773255855) (lf 1098993765584617522) (lf 140203773255855) (lf 140203773255855)) (lf 6641602571436743295004)) (node (node (lf 131403384971431) (lf 945864784204152902) (lf 131403384971431) (lf 131403384971431)) (node (lf 133055538446547) (lf 1126015363751493652) (lf 133055538446547) (lf 133055538446547)) (lf 139105067229371) (lf 9150566932148176764958)) (node (node (lf 12416622745) (lf 1098971775351734280) (lf 12416622745) (lf 12416622745)) (node (lf 67626072629275) (lf 747682203894595610) (lf 67626072629275) (lf 67626072629275)) (lf 3457353) (lf 9372062982216054931510)))) (node (node (node (node (lf 24740957921293) (lf 9371927887421373104206) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015911211163) (lf 78067741605900) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 7748524308352129875994) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424613)) (node (node (lf 118759605141657) (lf 88521021014036) (lf 118759605141657) (lf 118759605141657)) (node (lf 14295867593) (lf 1125977980355641358) (lf 14295867593) (lf 14295867593)) (node (lf 16712081639) (lf 8781541983078813581350) (lf 16712081639) (lf 16712081639)) (lf 6346382606463792283672)) (node (node (lf 1035927981531660455) (lf 141303619682340) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912858300559) (lf 765696601867108372) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867093) (lf 9224471030620763357266) (lf 68727597867093) (lf 68727597867093)) (lf 8043618171436002656284)) (node (node (lf 11879653521) (lf 1126034058066739316) (lf 11879653521) (lf 11879653521)) (node (lf 6376054807) (lf 6272640665065582018582) (lf 6376054807) (lf 6376054807)) (lf 69827243663423) (lf 9150404811357684154414))) (node (node (node (lf 113811198828687) (lf 91270269943816) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 1125984577425457164) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 891803990382395428) (lf 14832803997) (lf 14832803997)) (lf 3506557)) (node (node (lf 1286173) (lf 1157516373765963798) (lf 1286173) (lf 1286173)) (node (lf 126458200178887) (lf 765690004797423630) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846282987) (lf 1071950177184923690) (lf 16846282987) (lf 16846282987)) (lf 6862999526919656341528)) (node (node (lf 3892690987) (lf 1125991174495322145) (lf 3892690987) (lf 3892690987)) (node (lf 8781650092566125297806) (lf 909818389160312852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1117027414004367540) (lf 6420241643651337650206)) (node (node (lf 12617973941) (lf 134148203380744) (lf 12617973941) (lf 12617973941)) (node (lf 5973401673) (lf 945838390623223830) (lf 5973401673) (lf 5973401673)) (lf 2105593) (lf 9372080992216517935150))) (node (node (node (lf 114361021759633) (lf 88521021014028) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228309023) (lf 891806189405683724) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 130849266090020) (lf 17114587343) (lf 17114587343)) (lf 6641530507245635469328)) (node (node (lf 86441664369572614550798358) (lf 1157516374034399258) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 120410416455883) (lf 7305676343195658960910) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 9224443987032766529578) (lf 1957999) (lf 1957999)) (lf 7526983236581629083676)) (node (node (lf 61026049810471) (lf 141300532297778) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 137447141163028) (lf 1728595) (lf 1728595)) (lf 2056315) (lf 8043618172535514284062)) (node (node (lf 101167352037526) (lf 130849265975304) (lf 101167352037526) (lf 101167352037526)) (node (lf 16711884953) (lf 9224443976037650251798) (lf 16711884953) (lf 16711884953)) (lf 3457325) (lf 7896134305132256542774))) (node (node (node (lf 118208171548823) (lf 747686058359308302) (lf 118208171548823) (lf 118208171548823)) (node (lf 96718788214909369626001440) (lf 1098989367538040844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 1126030756914511908) (lf 1777825) (lf 1777825)) (lf 7379481334988652527632)) (node (node (lf 270353) (lf 93469293232164) (lf 270353) (lf 270353)) (node (lf 1712333) (lf 7748542316153569624078) (lf 1712333) (lf 1712333)) (node (lf 9372026984762365821102) (lf 1126034055449444402) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7895981168451274506268)) (node (node (lf 105015105872015) (lf 1098987171535028294) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158293) (lf 693636808403271702) (lf 64327135158293) (lf 64327135158293)) (lf 9372081034555501134010) (lf 7379481348182792060968)) (node (node (lf 16711622809) (lf 115454224252936) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 8781397861293667696666) (lf 138003542139083) (lf 138003542139083)) (lf 3391829) (lf 8043708259921224646714)))) (node (node (node (node (lf 24191134990349) (lf 9372081013107238862932) (lf 24191134990349) (lf 24191134990349)) (node (lf 855787295844155546) (lf 1098956382188716044) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869901) (lf 7748542322750639390746) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 50031738724379) (lf 93461307203604) (lf 50031738724379) (lf 50031738724379)) (node (lf 14228750536) (lf 7748308128972945932302) (lf 14228750536) (lf 14228750536)) (node (lf 16712081609) (lf 8781559997477323096102) (lf 16712081609) (lf 16712081609)) (lf 8043483061248158040088)) (node (node (lf 1384489) (lf 1157518573862993958) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 1098962979258581012) (lf 131405532717255) (lf 131405532717255)) (lf 8389566517) (lf 9371783744745506291740)) (node (node (lf 3892740147) (lf 115454223941640) (lf 3892740147) (lf 3892740147)) (node (lf 119311441649815) (lf 7748380190965030502422) (lf 119311441649815) (lf 119311441649815)) (lf 1153061709118554334) (lf 8855274920576303972398))) (node (node (node (lf 927837191354318991) (lf 108862456250376) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 108856349065228) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 1098969576328445988) (lf 6376087631) (lf 6376087631)) (lf 5756068777307456864272)) (node (node (lf 33537051025421) (lf 141297310908438) (lf 33537051025421) (lf 33537051025421)) (node (lf 1477229061658452038) (lf 945833992576598030) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16846250155) (lf 7748524317148222898218) (lf 16846250155) (lf 16846250155)) (lf 7896026202248525037592)) (node (node (lf 128655344107691) (lf 93469293297706) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436448841) (lf 1125991174495322132) (lf 5436448841) (lf 5436448841)) (lf 8523817015) (lf 7600833264370896437278)) (node (node (lf 134153036562613) (lf 765696601867108360) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901717) (lf 7453376400973216923670) (lf 8120901717) (lf 8120901717)) (lf 3482023) (lf 8043618184630142189620))) (node (node (node (lf 46732801187861) (lf 10804936716) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 1125993373518610444) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 945864778902454308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7895909104260166680592)) (node (node (lf 105014032031887) (lf 141297579343898) (lf 105014032031887) (lf 105014032031887)) (node (lf 128657491853515) (lf 9002776797980024717326) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826438094895) (lf 1071965570347876402) (lf 69826438094895) (lf 69826438094895)) (lf 8855148809891132719132)) (node (node (lf 91277957943850287122169870) (lf 141301337702450) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6040502355) (lf 1098987168514752532) (lf 6040502355) (lf 6040502355)) (lf 69827243499579) (lf 9371783745845017919518)) (node (node (lf 8120639541) (lf 909818389160312840) (lf 8120639541) (lf 8120639541)) (node (lf 51133398212635) (lf 84665751076890) (lf 51133398212635) (lf 51133398212635)) (lf 3506491) (lf 9371900852629469298742))) (node (node (node (lf 117658348617879) (lf 88520215904270) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564833) (lf 1126015363751493644) (lf 1564833) (lf 1564833)) (node (lf 1925351) (lf 7453250308979743342630) (lf 1925351) (lf 1925351)) (lf 9371756716550672252944)) (node (node (lf 1319057) (lf 108862456250404) (lf 1319057) (lf 1319057)) (node (lf 44535523139599) (lf 8781596013080202592270) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161132323012656) (lf 9002956972751445442630) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8855220867485170778140)) (node (node (lf 8781505959783715651750) (lf 945866983227408458) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564368595) (lf 7453178242589612261398) (lf 14564368595) (lf 14564368595)) (lf 2072701) (lf 7600842279266732589100)) (node (node (lf 67624059232283) (lf 909835981346619400) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356819) (lf 7305676349792728727578) (lf 138003676356819) (lf 138003676356819)) (lf 3539285) (lf 9371900854828492554298)))) (node (node (node (node (lf 25840603766799) (lf 9372063014101892137072) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126003273486385306) (lf 82466727706636) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389369933) (lf 8781596019677272358938) (lf 8389369933) (lf 8389369933)) (lf 3424633)) (node (node (lf 49481915793435) (lf 115459526115348) (lf 49481915793435) (lf 49481915793435)) (node (lf 5235081287) (lf 693632411296284686) (lf 5235081287) (lf 5235081287)) (node (lf 136355549855912) (lf 9002956955159259398182) (lf 136355549855912) (lf 136355549855912)) (lf 7895918115857467949080)) (node (node (lf 31338833174537) (lf 1157533967026012198) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 3355738132) (lf 131405532717199) (lf 131405532717199)) (lf 139104664576213) (lf 8043744272225569259548)) (node (node (lf 31339638579221) (lf 84664140333064) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 765694403380854806) (lf 122609976533143) (lf 122609976533143)) (lf 1153061708313116862) (lf 7896134300734210031662))) (node (node (node (lf 26939175854093) (lf 115457378631688) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091061) (lf 137447141048332) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 909820588183601188) (lf 8523603999) (lf 8523603999)) (lf 7526956208386795044880)) (node (node (lf 103364831715482) (lf 1157540563022135318) (lf 103364831715482) (lf 103364831715482)) (node (lf 14027399367) (lf 747675606824828942) (lf 14027399367) (lf 14027399367)) (node (lf 16980517037) (lf 7748542331546732412970) (lf 16980517037) (lf 16980517037)) (lf 8043744270026546003992)) (node (node (lf 24741897609229) (lf 1157533967294447658) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 1071950177184858132) (lf 14027448521) (lf 14027448521)) (lf 8456699958) (lf 6862999530218191224862)) (node (node (lf 30239992635415) (lf 1098962979258581000) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 9224263832052555104278) (lf 8120901657) (lf 8120901657)) (lf 3408153) (lf 9372026952319524274228))) (node (node (node (lf 1237015) (lf 141300800765964) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 130849266089996) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 945866977925742628) (lf 2105567) (lf 2105567)) (lf 7526983229984559317008)) (node (node (lf 8191075032088930599054) (lf 1071945232335880218) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 51132458688525) (lf 945833992576712718) (lf 51132458688525) (lf 51132458688525)) (node (lf 69276682272814) (lf 1071967769371164722) (lf 69276682272814) (lf 69276682272814)) (lf 6346436651858344083484)) (node (node (lf 97318524477583) (lf 137449758998578) (lf 97318524477583) (lf 97318524477583)) (node (lf 1089990970954121427) (lf 1098989367538040852) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 69277487677498) (lf 8043708244528061857822)) (node (node (lf 12416639145) (lf 891806189405683720) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195803) (lf 1071941381091786778) (lf 67626341195803) (lf 67626341195803)) (lf 3473729) (lf 9371909859828724056118))) (node (node (node (lf 13745439023113) (lf 1157536164438687758) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548449) (lf 78067741655054) (lf 1548449) (lf 1548449)) (node (lf 958501) (lf 891803990382493734) (lf 958501) (lf 958501)) (lf 7600977371862391160848)) (node (node (lf 3557138469) (lf 115454224138273) (lf 3557138469) (lf 3557138469)) (node (lf 43435743043599) (lf 9224443971639603740686) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974481) (lf 9224471024023693590598) (lf 1974481) (lf 1974481)) (lf 7822230220953321111580)) (node (node (lf 8781505959233624260750) (lf 1157559258209747018) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449557) (lf 747680004066017302) (lf 16443449557) (lf 16443449557)) (lf 16980599029) (lf 8043618180232095678508)) (node (node (lf 67623924949035) (lf 1071967769371164680) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356763) (lf 9224137733462011756570) (lf 138003676356763) (lf 138003676356763)) (lf 3375457) (lf 9298140900131284402234))))) (node (node (node (node (node (lf 40134926082057) (lf 9150548944137946316878) (lf 40134926082057) (lf 40134926082057)) (node (lf 103916399583387) (lf 1126030756914511880) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1098962979258777626) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 118757994471574) (lf 1098966829294845966) (lf 118757994471574) (lf 118757994471574)) (node (lf 2105521) (lf 945833992576466958) (lf 2105521) (lf 2105521)) (node (lf 16040911047) (lf 1125991174495420454) (lf 16040911047) (lf 16040911047)) (lf 9372026932528314974224)) (node (node (lf 3624206375) (lf 130850541649956) (lf 3624206375) (lf 3624206375)) (node (lf 100949364644900102929465358) (lf 1071939182068416532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 137455330025682) (lf 9224444004624952574026) (lf 137455330025682) (lf 137455330025682)) (lf 9371765730346996776988)) (node (node (lf 11879702673) (lf 1099009161767583854) (lf 11879702673) (lf 11879702673)) (node (lf 5839151175) (lf 945838390623109142) (lf 5839151175) (lf 5839151175)) (lf 2089087) (lf 6863008546213539004462))) (node (node (node (lf 42882966880271) (lf 88520215609352) (lf 42882966880271) (lf 42882966880271)) (node (lf 8389107771) (lf 891797393312530444) (lf 8389107771) (lf 8389107771)) (node (lf 14832853149) (lf 9224470999834437779482) (lf 14832853149) (lf 14832853149)) (lf 3391869)) (node (node (lf 981886983952629915) (lf 725164212468531222) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 117661570236615) (lf 9002704740385986658318) (lf 117661570236615) (lf 117661570236615)) (node (lf 2056427) (lf 891806189405749290) (lf 2056427) (lf 2056427)) (lf 8043555118842196099096)) (node (node (lf 32438747504683) (lf 1071947981584711718) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 137447141048340) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664330421) (lf 9372026939125384740892)) (node (node (lf 64324987412501) (lf 111055640625160) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917878962077846) (lf 9002776802378071228438) (lf 999917878962077846) (lf 999917878962077846)) (lf 1056881) (lf 9371909855430677545006))) (node (node (node (lf 114359947894926) (lf 10804690956) (lf 114359947894926) (lf 114359947894926)) (node (lf 4228341791) (lf 1098969576328445964) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 108856349179940) (lf 14967038159) (lf 14967038159)) (lf 5829873768000938803216)) (node (node (lf 52228882915351) (lf 1157562553255018518) (lf 52228882915351) (lf 52228882915351)) (node (lf 5235114059) (lf 9002758783581515202574) (lf 5235114059) (lf 5235114059)) (node (lf 131957100478636) (lf 9002956957358282653738) (lf 131957100478636) (lf 131957100478636)) (lf 6641539521041959993372)) (node (node (lf 1433647) (lf 1157555957527330858) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 115454224252948) (lf 14027432081) (lf 14027432081)) (lf 16712114393) (lf 7896026205547059920926)) (node (node (lf 105015642742935) (lf 108856349065224) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 9002956946363166375958) (lf 14564368585) (lf 14564368585)) (lf 3408159) (lf 8855274924974350483510))) (node (node (node (lf 47281013456919) (lf 725162012908371982) (lf 47281013456919) (lf 47281013456919)) (node (lf 17114325167) (lf 1098987168514752524) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 1098993765584617508) (lf 1810593) (lf 1810593)) (lf 7600833256674315042832)) (node (node (lf 270367) (lf 91262015537185) (lf 270367) (lf 270367)) (node (lf 14832738507) (lf 8781541969884674048014) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762366017742) (lf 1126015363751493682) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6862963500321660567580)) (node (node (lf 105015105904783) (lf 1157540566243360838) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 1099009158747635732) (lf 1744981) (lf 1744981)) (lf 140204578857147) (lf 9298140884738121613342)) (node (node (lf 16711622837) (lf 1125993373518610440) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 7305658335394219212826) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391821) (lf 9372080996614564446262)))) (node (node (node (node (lf 42333143965709) (lf 9298239990318203011150) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001528610987) (lf 78068681129996) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224362949183415074970) (lf 8781541976481743814682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375473)) (node (node (lf 1269787) (lf 10804822036) (lf 1269787) (lf 1269787)) (node (lf 1679561) (lf 6124994650483552600078) (lf 1679561) (lf 1679561)) (node (lf 16175128777) (lf 9002902911963730853926) (lf 16175128777) (lf 16175128777)) (lf 6715317487938654404632)) (node (node (lf 126455515512999) (lf 137449758998564) (lf 126455515512999) (lf 126455515512999)) (node (lf 131405666967751) (lf 891797393312530452) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867061) (lf 9224471046013926146158) (lf 68727597867061) (lf 68727597867061)) (lf 8855274910680699322396)) (node (node (lf 16174686353) (lf 1126034055919255668) (lf 16174686353) (lf 16174686353)) (node (lf 5839052823) (lf 747680004871340054) (lf 5839052823) (lf 5839052823)) (lf 8523735135) (lf 9371765740242601426990))) (node (node (node (lf 95668115996815) (lf 93461307203592) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107757) (lf 91262015537164) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 909818389160312868) (lf 14832738461) (lf 14832738461)) (lf 3359103)) (node (node (lf 15944730714125) (lf 765700457405693974) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 78068681310222) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1098971775351799850) (lf 16040943819) (lf 16040943819)) (lf 7896017195049270280216)) (node (node (lf 102816082665643) (lf 1125991177113255974) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125265038) (lf 945847186716147732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135041812513849524) (lf 6862963501421172195358)) (node (node (lf 134153036562613) (lf 137447140917256) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901719) (lf 1071939182068645910) (lf 8120901719) (lf 8120901719)) (lf 2105585) (lf 7896026217641687826484))) (node (node (node (lf 29139004497941) (lf 91270269943820) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341879) (lf 909820588183601164) (lf 8523341879) (lf 8523341879)) (node (lf 14966972575) (lf 134148203626532) (lf 14966972575) (lf 14966972575)) (lf 6862891436130552741904)) (node (node (lf 86441664369572614550798350) (lf 765700457674129434) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1053962173398221003) (lf 7453250295785603809294) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574799) (lf 9224471008630530801706) (lf 69826572574799) (lf 69826572574799)) (lf 7600770212876601507868)) (node (node (lf 34637770743823) (lf 111061479538738) (lf 34637770743823) (lf 34637770743823)) (node (lf 49483795300435) (lf 909835981346619412) (lf 49483795300435) (lf 49483795300435)) (lf 69827377979483) (lf 8855274911780210950174)) (node (node (lf 855785096552431766) (lf 134148203511816) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1794139) (lf 9224470997635414523926) (lf 1794139) (lf 1794139)) (lf 3457327) (lf 8855364996966898057270))) (node (node (node (lf 118209782161559) (lf 1157516373229092878) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 1126010965704917004) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 1126034055449444388) (lf 2105553) (lf 2105553)) (lf 7527055287578597376016)) (node (node (lf 1319071) (lf 3355738145) (lf 1319071) (lf 1319071)) (node (lf 1810637) (lf 8781559984283183562766) (lf 1810637) (lf 1810637)) (node (lf 9372026984762097385646) (lf 7748542346939895201862) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 8043555121041219354652)) (node (node (lf 131404458746023) (lf 1157559257941311558) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262711230546) (lf 6272586621870053474326) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 9372081034554964132026) (lf 7822230227550390878248)) (node (node (lf 1531963) (lf 130849266089992) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 9002758790178584969242) (lf 121510733373595) (lf 121510733373595)) (lf 3424597) (lf 9298086856935755857978)))) (node (node (node (node (lf 41783321034765) (lf 9371927891819419615318) (lf 41783321034765) (lf 41783321034765)) (node (lf 1126004373065261226) (lf 108856348934156) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8389369947) (lf 8781559990880253329434) (lf 8389369947) (lf 8389369947)) (lf 3506545)) (node (node (lf 50031738740763) (lf 10804936724) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 9002686725987477143566) (lf 1630279) (lf 1630279)) (node (lf 16712081577) (lf 9002920926362240368678) (lf 16712081577) (lf 16712081577)) (lf 6641539518842936737816)) (node (node (lf 31338833174565) (lf 91270270042150) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 1125984577425457172) (lf 113813078204559) (lf 113813078204559)) (lf 68727329169461) (lf 7600977378459460927516)) (node (node (lf 3892756531) (lf 891790796242665480) (lf 3892756531) (lf 3892756531)) (node (lf 122609976631495) (lf 8781397859094644441110) (lf 122609976631495) (lf 122609976631495)) (lf 1153061709118554302) (lf 9150422825756193669166))) (node (node (node (lf 113261375897743) (lf 111061479538696) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107357) (lf 111055640756236) (lf 12685107357) (lf 12685107357)) (node (lf 8523604059) (lf 1125991174495322148) (lf 8523604059) (lf 8523604059)) (lf 6346364587667236257808)) (node (node (lf 51129237069837) (lf 891801246972297238) (lf 51129237069837) (lf 51129237069837)) (node (lf 14027399367) (lf 1071934784022020110) (lf 14027399367) (lf 14027399367)) (node (lf 15772246187) (lf 8781541985277836836906) (lf 15772246187) (lf 15772246187)) (lf 9371765728147973521432)) (node (node (lf 128655344124075) (lf 141298653085738) (lf 128655344124075) (lf 128655344124075)) (node (lf 5436448785) (lf 891806189405683732) (lf 5436448785) (lf 5436448785)) (lf 8120885303) (lf 8043555122140730982430)) (node (node (lf 1499191) (lf 84665750994952) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 7748524306153106620438) (lf 5973385241) (lf 5973385241)) (lf 3514795) (lf 9371873829932193398836))) (node (node (node (lf 28589181566997) (lf 108862456250380) (lf 28589181566997) (lf 28589181566997)) (node (lf 12819325111) (lf 108856349179916) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 1071965570347876388) (lf 1827037) (lf 1827037)) (lf 8043483056850111528976)) (node (node (lf 122606218076303) (lf 891801247240732698) (lf 122606218076303) (lf 122606218076303)) (node (lf 128657491869899) (lf 9224137726864941989902) (lf 128657491869899) (lf 128657491869899)) (node (lf 69276749652046) (lf 1098987168514752562) (lf 69276749652046) (lf 69276749652046)) (lf 9150296715071022415900)) (node (node (lf 97318524510375) (lf 141303216980018) (lf 97318524510375) (lf 97318524510375)) (node (lf 120410953392339) (lf 1126008766681628692) (lf 120410953392339) (lf 120410953392339)) (lf 69277555056730) (lf 7600977379558972555294)) (node (node (lf 3825541145) (lf 945847186716147720) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978075) (lf 891797393312612378) (lf 67626206978075) (lf 67626206978075)) (lf 3375425) (lf 8043744286519220420662))) (node (node (node (lf 117659959230615) (lf 141296774037518) (lf 117659959230615) (lf 117659959230615)) (node (lf 2105535) (lf 1099009158747635724) (lf 2105535) (lf 2105535)) (node (lf 1990887) (lf 7748398214159633039398) (lf 1990887) (lf 1990887)) (lf 7896026197850478526480)) (node (node (lf 29140078370853) (lf 141300532297764) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535523106831) (lf 9002956941965119864846) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657395039200477232) (lf 9224317901636362715206) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 9371729701549977747484)) (node (node (lf 8781442908838841073806) (lf 1071967772794011722) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832804051) (lf 7748326147769501958166) (lf 14832804051) (lf 14832804051)) (lf 14020102025499227619420) (lf 8855220876281263800364)) (node (node (lf 34638576115755) (lf 1071965570347876360) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066907) (lf 7453250302382673575962) (lf 122610245066907) (lf 122610245066907)) (lf 3359067) (lf 8043744288718243676218)))) (node (node (node (node (lf 43432789811215) (lf 9372081028500401651824) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004372998013082) (lf 891795194289242124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369885) (lf 9002956948562189631514) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 49481915809819) (lf 115457378631700) (lf 49481915809819) (lf 49481915809819)) (node (lf 5771952199) (lf 7305604285601620901902) (lf 5771952199) (lf 5771952199)) (node (lf 131956832010408) (lf 9224317884044176670758) (lf 131956832010408) (lf 131956832010408)) (lf 8043492068447412797464)) (node (node (lf 11879653543) (lf 909818394999078950) (lf 11879653543) (lf 11879653543)) (node (lf 131406606491847) (lf 108856349065236) (lf 131406606491847) (lf 131406606491847)) (lf 139104664576181) (lf 8855419025868775440412)) (node (node (lf 33538661834789) (lf 2416082952) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917878962176198) (lf 7305676347593705472022) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105473) (lf 8043708253324154880046))) (node (node (node (lf 26939175854089) (lf 141301337702408) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 91262820859916) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 945849385739436068) (lf 14967070935) (lf 14967070935)) (lf 7600743184681767469072)) (node (node (lf 990895282853224602) (lf 1071945232067444758) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14564270279) (lf 7305658328797149446158) (lf 14564270279) (lf 14564270279)) (node (lf 16174915757) (lf 8781559999676346351658) (lf 16174915757) (lf 16174915757)) (lf 9372026936926361485336)) (node (node (lf 11068316686594672508940) (lf 1157536166317735978) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16174948559) (lf 1098971775351734292) (lf 16174948559) (lf 16174948559)) (lf 8053768246) (lf 7822230222052832739358)) (node (node (lf 3691405351) (lf 1125984577425457160) (lf 3691405351) (lf 3691405351)) (node (lf 14564384981) (lf 7748542320551616135190) (lf 14564384981) (lf 14564384981)) (lf 3490073) (lf 9372080995515052818484))) (node (node (node (lf 30238650343447) (lf 115459526115340) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 134148203626508) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 1071967769371164708) (lf 1826977) (lf 1826977)) (lf 7600770206279531741200)) (node (node (lf 8191210140627843104918) (lf 1157555956453589018) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12249052440094493458444) (lf 1071934784022134798) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507192090831) (lf 1098989367538040882) (lf 132507192090831) (lf 132507192090831)) (lf 6641584557038233780252)) (node (node (lf 131403519221927) (lf 141304022384690) (lf 131403519221927) (lf 131403519221927)) (node (lf 119861130461395) (lf 1126010965704917012) (lf 119861130461395) (lf 119861130461395)) (lf 140204713140467) (lf 9371873817837565493278)) (node (node (lf 12416639129) (lf 909820588183601160) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 1098962979258662938) (lf 67626072694859) (lf 67626072694859)) (lf 3506497) (lf 9150666024534118629430))) (node (node (node (lf 31337759301653) (lf 945844441963970574) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105533) (lf 765690004797292558) (lf 2105533) (lf 2105533)) (node (lf 23891705892) (lf 909818389160411174) (lf 23891705892) (lf 23891705892)) (lf 7896125277042280857616)) (node (node (lf 28590255439909) (lf 115459526115364) (lf 28590255439909) (lf 28590255439909)) (node (lf 52232104534031) (lf 9224470993237368012814) (lf 52232104534031) (lf 52232104534031)) (node (lf 1974449) (lf 8781596046065551425610) (lf 1974449) (lf 1974449)) (lf 8043591149838238384156)) (node (node (lf 3288719377) (lf 1157562556744679498) (lf 3288719377) (lf 3288719377)) (node (lf 16443482325) (lf 765694402843934742) (lf 16443482325) (lf 16443482325)) (lf 16980599005) (lf 7600977387255553949740)) (node (node (lf 67623924949019) (lf 1098989367538040840) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855819) (lf 891797393312727066) (lf 138003407855819) (lf 138003407855819)) (lf 3408225) (lf 9371927876426256826426))))))
set_option maxRecDepth 524288 in
private def p25573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9438a80970db50e361c6875501261ffa287c48308f5114e229850f03fe080449b450f929207ec4af44f78b72172a229c8d111ca07f446a43af8c1e13da1c6c09501221da2135c48305760aa2115c3e5101907562548d2c811716a404586f681a30804095408b8b5616a43d687a90f621e6a044c09511c900f62d785a908ca0a2413f803d01821c9a037c4a70add00f62d485ad0b5e207413f82830b56207c037803d0a1e06d43de403d8b5216b42d7881d050e09dc13f8283007a01746ac86bf03b20ef42d5881f0b3e1f2a037c46f0b5216b42d7881d050e09dc13f8283007a01746ac86bf077a0a2402686870b56207c118841f01d2167c235845d0a12348c2bd86270b6217fc1d1881907160e34430883f00821152036c4a91ad501262d985ef06e500f601e85b10c4e16ac2d485af103e08c420f85ad103a167c141827f045615ec6c787bc807b16a42d785ad103a186c01e87bd00921afc1de81d90b3e0a0c13f81b50a121512024c46b05120a0c046403d8bb2171c2de85ab0b5216bc40f823101d216b440e859f08de0a2414381d51b221afc3f38453075e2064044806d00de1dac1da824d04da034400d80490d0e20942d785a908d60a0c135803d01a21dac036808a904b16a42d785ad103a1f9c1d7881908a616f46c886bf03aa17642e385ab103e08c4074859f109601b4037876b076a093413680d1007e20923f3c5a90b5e16b440e81d50b56207c28787e69b23075407483bd009e020a691c5ad0b56348a2edc5db04d9363e28481ae9b1b129427345f3894a13a22dbc5b70be5362e0a8892881130a24141846b0111170e07480930872170c05d45bf8c0e16fa6c4c91d127a05344b5422b8a1e08aa6c3c5af0b5a16ac294847909891c1e2d785ad0e0d361623a849a8bf716e42fd4d83890213a2495c3df06a9243622a85451ac6180230ec26d0bb616cc30e85448fcf167c30d85448fcb0a0c13b848512561f860e487d5837e0ed22dac5b50c251c1e24d85af0b5611d426245e58c2a1792277c5ad0b560a0c13f81ad0a610ed648685a90b5a1f942d785ab09860ed427746b783060ce427b422b845615ea277c4ef0b521194144827f0faa1c1c2d485ad0fca16ac3f3859f08d60a2414187cb03b2023435b47d58b5216b43f285ab0fce11ac23285090a1a1f823e5c231083e15142bd861b077318a431343b5876a0ee43ea828d0f9513be2d585ad09de348e281837b0a51256e1e7838306c9124e249847a8b8316e42e0490d88f2348c27747b1812a154c47244ef8b5216b43f285ab0fce0a0c13f81b50f62143c486895b114513b6277847509d91c1e060870692b7068c4ad4d8184fe09dc3e982189af714146bd4d7f92e60bec4c54d7d81a602926bdc5ab0b5215ac20187d29af30e6c1564d7787be0d4a378c5af0b5612ac26146e78312048a117c22f044e088c378422f8dce08bc3894d7581e208dc12b828a9adb35b42044d738a0211ea6b8c5d904d935be0e081929ad30cf46b484729adb0d7c1b08505081935ae17482d49ad30ae41944d6783fa065a6b2c5b90c11358e2d9861c8b8711542e186290bfd02fe078842f017d17b631485ec8c0b16dc30284549ac31164194462f8c6218ba6afcc6907c2318a2e8c6290ba1357625384c89ab7129c263490f921e24441454d5981e6022c235828a9aaf12642944d55896a11ea6a9c4a71a8d3546245847a9a9f129c23d4d4d85fa0a72449c89111260a2a6a5c937126a0a2a6a4c913122a0a2a6a3c48508f5022e079808a9a8b12dc23d4d43896e0b5a2e9c6310ba5183e13686130c2a17722f5c60f0c6217aa409c14b0251203e2d785ab0b52204c268880e9a8305340a988729a4b052c096481b8186027a3f1c39b00f11f4e3e984ad0b5e16a4692881b0fa612b42d585a90fc615bc69fc1ef1a79259e157829c8fc70bc440d810104ee0a0c0e487d3079e34fc1ff83150fc606fc2d785ad020e0a7408a82af09451f8e3e984ad12ce06fc69e85ab0b5207bc2b685010fc625ba69fc7d3095a119422e8d3f0811206e3e984ad1036255469fc505130b120423d481b8fa634fc40d834d08ca11744c284089a7f12b42d785a91a4b1204273498585e20c544a68903870e0a8240dc7d3095a16bc2d585a904fe09dc2b7856b042a11dc69a84e88fa716ac2d484a71a4a15bc2b584770a0214143e9898508fa240a3e9c7d3037e16b42d48d2d1a820d5429b853910351f4e0f78d3f04ee040414181c90fa60d5469681971a8325441f088d48fa734b43e947e187021f523e9c27f04ee08542d785ab0b5235043ef85330fc21f4c2698d350f1d35061c1846f08ba34ec1934d3f92ae34f60df81969a770aec1554d2588ca11746928409094e34b269cc0af01391f3e26a84d10f9d34de1c383549a6b04bc2624d33859a130a3efc5af0b5a16a43f287df099e1f42698c2bb093534be0a681288fc716b42d581930fc60d4a696c5af0b560ba42614d2b82a60422694c0af00b53496253850507fe34923f1c5130a2e1f8a692c3cf1a49349e24183269a4b349447d8d2312fb11f44be4d258b5e16ac16482d90985348e2d685ab050609fc0d6852a9a4306940ca4d1f8b5e16ac26147ab8a721eaa408c537102134760fd81969a3711e468cc39b06c9345e17d82a09a2b05340964d13829a0422688c2fb0595) (q (ReplayFast.packedGroup 6 0x262c49489570e2a1f6c2a88d3c84571d540a3829104ee0a0c0e4828908d61dd4115878b09ea023403b429184ee0a0c0e4896b12e6247429b894c84570e0c3aa81470eea1e543cc827f04ee086423b85ad0b5616a41158933123223342c481ff052220043f882fb1242350c1ab85290fea14343f2422b88ea16a40df895f11aa16243ce82d712a20bec115479d88ea119422e840d05d20b4a3ccc2f105411e5613b8793850607243c5c3b50b121e1e08489328eeb262c494895711be1da60ff8d3c8eab09dc14181c908ee11d4237846b08ba09fc09b821902920e9c1838365064e1c9e05080368e2b0e3c460459f8b5e16a43b4879c81172224240859e811302240458873090a120c2d4847708ea16ac1438277050609fc6a487d30ad6101424087a88deb04f4095408b890a022a36dc7cd0a6a201a2f5c387071e22f22ddc3890541022e044808b090611d42d484770b5615b42b583cf090216ec143827702ea16bc237845d050609fc0e48215080a0c9c3b584f5076a1f3c3d245bb850609dc49487d31af626040e4835507060e2c26988c089eb1eb445681c11231022e2d4847708ea16ac044856b079e0a1c141827702e621bc3e98d7b080a220443e808b0db6072443b8885037e0d540a687270a661f7a044c481011212144a389490b121eaa183c47708020d920a4c0d30f4d0226183848101120a242378287050609dc0a4848b02ea072427a859f062e0134019459f84ee0a0c0e4888510de21dc29bc5890fa913d6245847508d611744448795062e1a1c16b876b08020e8a0a4c4850291134e069807882930224240830704fe09dc10b828702ea14dc27a828303920524235845d0b121a1c2dd86f4829309dc14181c9050e12040ba827f042e0c1c04482c5029a1624437891909a60ed40fe81c1029222b4166858b81a602aa29bc8890f2a11ac22e828304ee0724343839f08021d5227ac88513160a0c13b81c90f1611ac22e83a70ee90cce1c782a0860f12141438277090205d413f821b01120b142d685a90506072422984830e2a052417883331b120c1c494858910020ed429b82a089a711d468f433388ea16bc2d585a90f361e642a78d330f250c1e13b8283039211d42d785ab029a255c0df8d3309a5052613b8283039216a418381491252162401e87f0860f16b42d4879b0f2e14d43c3414984ee0a0c0e485af0b3e05340a48957037e0ed43e387c10b160ccc27a85eb060d1c5638a89328f5b06fc0e188b48e2b34f44af408981121c544398481090a120c3d447ab850e09dc141827f1a921f846a547a9850e09dc0ba828304fe35244a3893f08de11ac22e893d064e0bec3b588b1074e073c0e1838f0f991e9e144846b05060234039478b81a61e2a38ac0890e2a21f4242848112f224840a6828704ee05d424187a588de11ac22e828304ee0c9c3b583a7039e1a1a3cac98b029a24ca38ac4850e291e362c484dc8eef35fc3bb895e8f17119413f80c101451dde4b9846b08ba0e9c463838f03821f32343c5ad0b521a1a3bac96b1182255c1c781fd03821f0a3b4c80909a2201238ac08909021c542d685a908de11ac22e8287050609dc0ba876909060c9c3b583a7039e1dd4343c6870eee14d4299878a8eef16a42d68687076a14dc3d34775850609dc14381750ed6073c22e846b074e36242d4827f04ee085c3ba814d007a162448c81fd0fe11dd64948957118206fc0fe838f0f851dae06980368ed316b42d4846f08ba262c499814d09060c9c6bf87a10f4614d40844715850e09dc444808b110a05e42c487150e4f16a439387a28eab11dc235845d06ca02ac06983a68aa70e0c15044d38b560ed43e2854f0f9102fe2aa855305210226232845d050e09fc13b821b081a022405f8949127e23441f28481128e1d5424584d28eab251c49f85ab0b5211bc22e893d064e0bec39cc729101a154440544d382ea162437a40bf88ea16bc2d584c5027204a2044c46508ba103413f8277043602244a4893f11a20f942408947007a134c05f87ec89a711bc22e8d26817f00f42d4880f0aa22032044c14704fe09dc10d84750b5e16ac24084d309860b6405f808889a7119422e840d12fe236c4bc8201029a00f449084d30e5316ac2d487ed0fe2153c3f746f58b520a443d485530f35133e3bb84cf0ee9134e237845d0912122c193408b88de117436d832c81130b14232845d081a0b241638729011200f626a84d3007902262d7808b099e1e5437a855501111ca646f83e513151c9e17d848310f51c566a0848510dd1c1e2c4838c8def1b9c338c661004619c2373c01f00421ce236dc47508de117436d848706511b6e2d785a9050e09dc27684e7091205ca360c51d08f51afe11f80c08d13110c2ce46878f1a1eac3d2404b8696063c02546278686108c239460f8b4e13d2060c0f1018117ee22882690b3917be1e08447067a11ca2ecc4a509e1172e06683e70bf6172a289c1a503522d0a148c4ef0b5616a42d68821051211bc2358465050e0a0c13f80c1009a06d404687290d121efc360804f114620a42898003102a0a4440145c782c604da2e2c4831a6116f615d85af0b5a120c24d45bb88020e7a2dcc6070b75010e0c18339008513be2dc829109dd16e62d682830b5e128c24d84850dce1c1a2d9c39b00e916c630385c48adf120c156438d871a) (ReplayFast.packedGroup 6 0x16bc2d485f2918312a416944e589ca167245ec46108b20f241e28d6c916b099407048b183d20232456c50508060d8a451c2af093d222601b8885806222060c3804c90fb150c29f478b828e1e2a43dc1b7022121de256898490e70e0c437c4030fb121860e081969097037c01b483f847206141454829890e0aa2412c1bf032520860d38192903f0e3c408481d80e60f141cf48199ac6151240bc387053d205619f82a89023070c3cb480f87162012406c1c900e5202e2a1852890130e3c3cb480786f60d8a402c1c10f2d200e24182bb0c51200624182a88feb0bec19947f1838234723f7c14702591fb62b8856d04c6178a3f3c1e10a95074618787be839b074413881cc8fcb07ec69e47e1812e00aa073c43901cd1f7e1e783830fb11f6e1bd83608fb314141b247d58242043a3e9c4850242071408847d185f60b1a3e7c2af05291f2e2c385408f9312b46b947c786ce0d423e1c11f021d1f06242811100ee048404647bf856e0aa23dec2bb05291ec61a083268f5b054409447ab890634ea3c9c1c302111e463c982a08bab0bc43c845c98b9217523d4c14b02111e9e08e85d28f4b0f0c2a547a383de162a3d0c3b90c211e760f780a28f3706940c94615879e0b22127c53f0a76168412786150b211e6608a81108f2f01f4034479581a600ba218c113021e0354108c1dd0395082e10582110515090e218824301811e4e17885410f23161c278478b836e044a3c4c3e105521e1e17882ca8eef034c3b5803102ba013235bc171021d1a261b683508c67051c0944631828e044a314c2f10551187e01d80188c2b181431945cf8b9e1772306c3e10595182e2c3853a8c130f841aa460185fa0a822e5c60f0b6a1802073c0e70b95181e2d187ca8b8710642e140bf8a9a02fa2fdc5a90bf515162d28544817703a405d45918b4216422bcc5a30af101160768044810b03ac042408381d6020a2bdc5a30af515de2d185768b93181c2e445e98c2a17a22e7c6150b9d173630a85cc8c07187c301447f8c5211fa2f3c6290bcd17de31885f688ff182c23f46038c1a11fa22ac60908a9180630184548bff180422a45fd8bfe11522efc5fd08a909b62ef826c8bbb177413640cd81ce0332067c0e7019d178e2d48688808703b402145e18b4e1ada026c0f50099011e07a8046817b03c405e40e381de038a06fc0ef01bd0236079808c810f03cc043459d8b5216722a5c5ad0a95037607780dc81c303bc070459b8b52166a2ccc5a90b31165e2d485968b2b16a42ca45858b561612025c0f50095175e378893c8ba709b422a8d650bc1080e13682030ba6175a232c26d0bc61782198c0d300610cae2438323055905f6198845b065505de0bb827302f902fe232845d04fe09dc2068219017d1bc604485af0b5a126c14786f08eeb051c09b475f8a0611ea3aac3cf06a91ce6157829e8e5306dc0cb46138672115430186150c261ada393c163006d1c5639382d68db712d429bc50508f50ed61da85ad0b5214da341c3050541167e0b1876a8a6b058c089450d828e1daa05fc729017e16ac2d4873889eb00ec01444538156030c0154291837e0422144c3e306a50a0e1f183548113120c24280890a6a114a044c2890112006c23a846f08ba0a1c13b8481065e05ec09b828309ea143436d8d80850711d4044801b04ee0a1c240817b026e1174237832f0b3e084c1488277050607241da82a08b3f09dc23a808900360a1c240817b026e36042cf45eb8e8e007c33b45338ebe007434143b58b5a16a42998811076914ce29985390fa114d6144847708ea16ac2d4827f04ee15b42b584030429114e04484810e2a1174237801b065e0a1c13b8173051211d414184530db613d42f5445384fe09dc10b808909021c5422e846f00360cbc14381730b5a16a422987910f2e1e6c29a80890e2a042428645eb839217aa36dc40105ad1a1e47b847d12dd17ae3c485ad0b521e8c29a87a08b3f11dc23a85ab0b5209fc13b82190ad6167c1e782cb1241167e144847708ea16ac2d483ff0ad50a262418485051114de36d88088513022400d846b08ba0a1c1418277073e0724240817b05121c5434342898112006c13b8287090205ec22e8283039211ac1cf85370522167c14485eb02a61a1a29bc4750112006c13b8287090205ec09b82130a6e3604286459f803609dc143817b08ba11bc197846b073e0a4414483050b3d14de1098d810a6e2472286c91d060a24a227ac50d09ea25aa38ac7150296054c4a347159b1624522f5c91d070e249229bc90312491436180830512c513d617e8978811312142418088811707fc2c483e30ffd0226044808b0b5211dc23a85ab0ada084c3e9891d0ad60f3c24084f507fe34dc49244f5925224746888920860f0f7c16542938b121572115c29306c505261f282ca8117022c04485af08d611741418277039212041488149073e08ac14484d309ea17ac1da87d90b1213443c3428984ee0a0c0e485ab131624a44ab8981037e0e1c1da87db0a9e0d52115c46b08ba0e7c14885a908ca102c3ba822b060e06fc499892505122332183c45d08ca102c2d4895f11aa2554144c589070e0f8c40b422b88ea09fc13b8219026e051c3c94149852209dc14181c908de11ac22e822b02920e9c27a8307076a0c9c14485890eee25fa144c2770506072427a83b50b56))) (q (ReplayFast.packedGroup 6 0x126c27c84bd0b3a01ba467c4a71ad51396272806e8abf129c27c89851b06157c26140c781de03c405380c71b0e35ec47040c781de03c405380c71b4a232a063c0ef01e2029c06388cf09561dd407780f1014e031c46784ab0b8e117c13a859911c605946c148e381de03c40538869018e233c47188dd0f1a0bc41808d4311b1369607780f1014e03d46d2886912fe03bc07880a7018e233c25588e31b2623746b48136900f140c4034da581de03c4053845f04ea16646d2829111a536960a381531b0623723cfc4ab1ad51d7607a80ef0eba1a0400e879e9b3716646c1c4a509f2360a6bdc47d11911f9e18e8d7a8ecb117c13a85988b970a1413a8173091205e2063c0ef01e2029c06388d28b7f060c19c85ca819712944c240c98b121502063c0ef01e2029c47181fd025603bc07880a7109a03bc07880a7027a2322059c301058d020e2428d548087031c19c81830ba609b405980b70b7216fc02180c50105031e0c180cb0192031c13685b90b7e1d923e2c0ef0e9a03c412a824d071a1f14236845f04ea366c3f347518a121512388c0ef01e21d44049871089df03bc07884ee8d3303bc07880f30d22024c34c4765808602bc04147218e4202443b247678122107c3b3469f81de03c4079869f01221a523a9c0ef01e215542a8810a8a9f03bc078854f09df13bc3a9478985761e226d1c3870d1136861e3821e9b3f058c0874d9d82a213626cdc5990de21672225c0710896037a6ccc4b705a5365e0c5804c9b2b0df41bf821e9b2712c40b581369b230aac19e82ac9b1f08e40d64d8b848206140a24d8985aa0cec16b4d87894e14042be85709b0b016c04a819488a311442cc415982ce056410e4d81827235fe0f781348e6f0cec28286270a0a1f6439b83629af712bc16b45c9879a110416a44e38a0212d42be85710ada355413384e30bc5081612382050b92033a6bac4830576127a6b4c1470f1935960db879901fd358e14080ef04ea03cc4064d5983de06526a5c48902ca13aa6a0c0f501de00c269dc38b06a934ce07780f30d36018c3ad4d2d87121a22693c38906a9348e15781150941262e4c589649a3f03d4077816b063a00d24c8c0f501de0c5c018498b8802235a4c4c1a3032926064158119115116ce07780f30b6525fe178803092fb01441a8497983be044211ec479047208f4264497381a6162c1d4c0a3084e03021d2c3a908b20e924b7c3c1073d17fe19b841b0bfd25ae29385251b0a130a1e3c3c7077e0aaa4b1c48b081e103422083970559257e22b84630659255e18b82d289db0ab427584ed095a1b7a35bc4890d6d2556257831d05a525460e38112929b0e241a8494988820cba49ec93d128f251c180830519a1251e66e82fd19a924fe1a0804c927b2b7c56c82fb15b524de25b826704ba04da499c4b704be095c09b4263889a098a494c25d0b31249625b82d31a860aa415685bd887e16f2490c44b116924762588132923310bc0604915891205c4089491186760cb2272c44d09c924260f4807291f7122c08941dd82c612c424481dd0b8d23de1ff87d891cb04dc11a813291bf12c424484f08b7b0f042de48db86020b2a2f9c4b502ca17ca104c143041204d246ac2e70572087a468c4b7119b122c09b81dd821e04cc12b81dd0311231e09b81890265230613080710896038a448c4b102ca1224448876f04b6038c0998113021e07140c4476f89621dba448c44f08a213c242ec4b7026906260c48235043920fe46580af11211ee607a80ef0d77058c017469d842e028a321c0f501de03cc35d8643003e1a723bbc48b05511dbe0b281368e6f0efc397c447043d1c4e1c1807b036e01da050c25b088a028406f4701837a041a0c3c04d030e04ca378c4ad090235ca36fc44904c7098c2cc43cd85d223020f6c3cd03da02320c7c18f00991b261e083cb00ed1a8e351876f00a21b7a358c3ff05a91a3e27c84810d0e099c2734687890213e42754627884610a41b145ef89f2131a01ec03d107d082e01e820a8b7b00f43134473807a17ba145c03d1ae909e601e8d68843f00f4239421d807a0a2a0d9c21d04de087a0d8c1b304f206c20a0c141026516be01e8133021e044c0a081dd051516b629c84dc8b570f3c17882d68217042c3b3453b8f721ac4028870089df024c38944d1862e0b5a267c6c900c21a3a237c3830d1111ae20180a488bb1b1439b80950e5d0ed600f82c6850f12d4109813484ff070c0834277837a064a0eac4b50be5042e3fe80910e4502fe20082d48113162429d403d8b5e16ac143827f0de200f40a284c4807b13bc0ea84d10b7a1294277803d0d0e0bec2678908807b16b404485af093a00f414385bd0de209dc2528175021621740ea846f08ba0c9c0bc83b508de11ac22e83a70eee02fa42ec4a709de264423e891090b3129423d478582a604123c0c4ab08f51de61dc85fc807b16f401e45f3842604da2ebc2cd080d13464be88fa807b17cc01e89090b5a16bc044849b0de20a1c13f81450b5e16ac265828d1b0e133e23e8988807b16bc04485ad09360abc0ea846f0be6117419386f1050e09fc2678145007a13442d4c2fb053913462eb88f7027a2162267c6f1050e09fc0a281d511f61bc449f846f0be61174193803d027a217201ec5af0b5200f42678778807b00f42d785a90f0213443c245f38112) (q (ReplayFast.packedGroup 6 0x10439080f30d7207641de80f50cf2169428480e500861df40c0861c8087011405a80e5018e03bc3a680f50cf2021407986b900821c842d281d901e2142c6c38765071a09541de80430ff210f428484bd097e042c3f5841f0af60cdc3bc40b5810a010402287210a161424063869f077a076405a8607021502d6063804501ca01043908085044a1a7c0ec80f501de024433080f10a16361c3b2838d049202d405b85a5097612f43ac845d001e060443185dd0402173409f40b58b4a02560c18339075d021602080450e4216942858d870a12031c07a80ef01ca03c4079870d0cae1a5436983bd03b21d941c6843d010a088c11382210dde1c8c37f84c10a4e1c6438d88190bfd021604a80ef01e2011436980c70a16361c3b2838d087a1c3412380410e4203cc34a81d9077a03d432b85a50a12039405a81810306021437780b7021612fc2bc871907720cdc20e85fc816b1694072861c812b03bc07880c70a16361c0228765071a1c34369824700821c84079869503b20ef42d2850901ca07d43a9861d010b03c407a86570e1a031c0c081830dde12f405b40458a16361c063845f01de03c413a8045010a15543834085818e011404a80ef01e603c404b868b00821b5c0ec83bd0b4a03d4323850b1b0e142422f80e504ea02143668337082a151431086230b6a18142f084370daa0e3427c859a810b03bc07980f10d161b5c0ec83bd0a12151407880f501de191c30d8621077216d40d586d90976178436a40458082142c28480c701ea03c434c8711077a0764022864f010a02d438485450c3618841dc85b50bc21c3c25d84ef0357105c2bb40b581de03c4365843901ea193c34c81d9077a16940728337082a2432042c0ef01e20114365843901ea193c063869900821c440ec83bd0b4a142c28480e507ae021438483371219021606383d701de03c402286cb087203d4327869900821c441de85a50a16142407280850c36188c1dc860506721c3c25d84bf09de08bc2bd4085818e1a64020871103b20ef43a8850a808b031c34c80410e2207641de85a501ea03bc07280930832196c02284ef010a0f941ee80b50e9212ec309874e816b0cdc00785fd0bce0b7a042c0ef01ea196c2858d870a12031c07885450c4216d42f0874f097612f43a4845d0022218a022c0c70d32010438881d9077a142c28486068083142c6c380c701de03c402280b50d3202140498765071a01042a781ab0e96014445241ab81de149439e804f1149010607780f1018e361c05a808501261d941c684370b4203d432d84190d32142407285210a461d2c39e83b700a2074c0204085818e02d434c8d870a1203d407780e501e2193c365876508720e342d081ab0a42148c38586f908260edc0e98053008322941f183710bea17b442385c10bfa010404241ab81de03c43658255087203d4327869909de153c20b85770c4a18ac31785b50b2213342f0870f092e15cc37040b59b0e142406380f501de03c40798095012e191c3458765071a155421b8249016a1b6411385790c4a18ac31785b50b2213342f086d5092e15cc36140b581de03cc078868b0a42148c36886c700a62292022c50b1b0e031c22f80f501de03c413a80450d3e02d405b85a70b320e3412484650cae060c2f081ab0c3218441dc83bb044e08840eb872288cb169c063869f0a1203d407780e50122089433081830bc2186430884650772074c3a1852302161d9c2bd43bb8a120394078857908ca1c8c0e981d78a461bfa0d5c0ef01e2031c6c38765071a1b4c123869f0a1203940fa875303fe1484291871b0dfe074c0298d710ba206aa05ac0450a16361c05a40b781de03c438f80910ec502d607780f1018e117c13a8599071a1a7c07a84f9092e125405a85110002001c33d40b581de03c437180910e5501162858d87018e03bc0788765071a011430787f8808b03bc3a680f1018e142c6c38765071a10f42d087c501ea19e407986b90e1a03940c183390bc2185c30c85b9016a1dc424c87e900060eec02280b70c0902d600081d7008a02d4232460f81ea19e407986b909f2125c3b885738002144642185891081142e13e84670a2216142b9860f0216142c38e8721818e1c843fd471d850211b42a5410b818e03bc078810a8c1f15cc13e84670a221614063846d050203bc078860f012a025c36c850b0a961b5a307c57304fa119c2888585018e11b414084ef0a16152c38845738a22263413e84670b0a031c22f80ef01e209d44ac81ff0ae6133427c860f0a9e1c1e2cc838c8c1f03d4078870d0cf21ff43fc8231083e15ec0c183390f42183a2b9c98d018e117c07780f104ea166c38389868a23144422f8275094e14142b989850b39144628884a7018e260c6d288e10e3a0f846b5897a91c30aec470471d9306031c236845f01de03c44b6839f070e1c743fb80910ec136962888983050211b42a584a7018e369424084f90936131c15d82e912da25ec6d3c3870c1136962888983094e031c22f82750b3a261c2b984771ad625ec3c4896d1af70bec4814511850211b42a5827d035e031c07780f11af6369404a80970d8e144436b4da581de03c439085110e86024437f472181de03c43904d7b818e35ec3fd85110f6935ee07780f10e22144439e80930df1238e07780f300e92386140846d1b0e152c22f82750906) (ReplayFast.packedGroup 6 0x2154424884d03f6027a6ddc04104fa09d410b4db98a06152a6dbc45f01ea03bc238802f006205c41934db5879e07bc0204db3917e02cc4334db1888e0e8a6d7c30509b91fb625387ec9b5b06340264dab890a044a6d4cac1158a0bec55f4da5840207f45ea46e388c6118419686e3065d0376130807701b930366d28cf707ca30326d2c3e107be304a24fc4f90902127a6d0c4750985238612f825711c135c6216838086f30de446f449983b612626b5c14d020911462be84a71b0e15b422184210811112e0fd857901fb03f40ca416f82de25420b4c44b08a104360af811f0219056e0b4815a9abf35745f08bdb07be2f626aecd5f07ca0f8c62e4d4b98da2f741f28c5e9a4b368419746c78d8e327c5f583e519251b1e36383e307be2fa2363c6c717e1344e21182cd0819263625b8132930f108c2064909921202122dcc5b90145243617883cc9213102c2118d9891c312ac09b48df8a060d8a46ac07d00b123461ca808d00e5233627c842b898e130c120842b0b0922c623b847505aa0d8c1b28429077e1172451c421077e10fc10f455787be155a0f0c1db03c214aa40ac44706590af615e881509351ee60a5815319591a7e34f81088b4f120c35843378b4e0cda04ac5a701291ae624186b88a4b12242924437896210da118c4a90461105e241841683bb1ee40ee489182d60892431c02b079e210e0f780c3015521061e780aa9033052c315480b829a2bea108c5351b3e171c12b821082b7056c10e47fd8a02129c6a8465b8f72196a343c1470d0d1fee11a82148ad715f42b54699837a1bbc34c81088ff31fa462c47f383f634923f5c4a90bcd09260b187b9095609223f4c4850fb712cc6b94189896a12140c443b7876e21823e2c1470f6b0bc411247af8956171a358c3170d611ea618b82a88f4f046c3d347a18e321c7a3bec57d1ab91de60df87a88ee313e424d4767859a131a3b1c3e10bc11d6623e8cae8ea715f4262471f853a1c7c08241898f72058c2e38d9f0266083c09081888e1b140438646138966184a2c8c4b30b2116962d2890c8ea314bc0cc81928a7f14fc157854309411d3e0a684dc8e9b12ac63a474b895612a4659474985f616ea1a5c461069518be0ca862f0ab51d0e0e0838b00d51d061c382828e7b16242ab473b87161c82397c4ab0286081c09a472b9a2a30ba391c4490b291b8e25486e28e43070c064471f822a228a38ec5011aa917761c581c10bba0d5238dc38b06a11c6627984d884d313e41344711894e35ca387c2d90272131a386c57d0a5d1c2e0df8d2a8e13051c11247078812010237fc1bd1a251bbe0de81968dc70c24189821f05d61b861f782d48db30e0c1aa46d783fa34f236ac1fd1a491b4e0a685d0875f09d4233827d04320eba368c2eb07de06aa365c3df11b51b1e1f08c988a6f12b429b406b818a01aa361cccd0a02332a35fccc30a02330235cc2bf0a8e126a358c2a906e20ab204fc0c5013d1abe0a8812c8d570594258824886e3264418b837112ad1a7e0cb8699828e07bc05c468f953a1a2e0e18d2a8d0f12d409b467b84ba1672134c32302e209a448a46798aea202a32dc163049118be2ba862e8caf07ec0ff8c448c9f12cc29b462f833214ba315c1bd021118960d38c588c4707bc0cb4621828e18760db88fa8c3707ec096461986420c4410f4617827218ca309c40505a918460fd8d148bcf26442f3460f862e2644492406380b2018c1a8460783fe32ea302c1ef10c117fe16687770b7a060a2fac1c10191179e4ab83170eee0dc40c145e386da0d4a2f0c2fd059517760358097032d17460fe812c8b9b03a407580568b9307bc6c945c185e2154a2dfc1a91a5102f605e82370b7308fc09a45b5834a068c59f4465834e11922d7c1b7122916ae1c781c100d5164620282d68af307ec0954573834e01622aacd8506a5153e1f083528a8b115c231832681bf099406f434f87c20d3a292c1650225148e1c181828a170e6c15544ef85a6110420544ed847208cc42e44bd8bc615b224cc2570439125e0898211021d11960fd819488bb0b5c6c4872e838b0714484811088a31ebc39d80610d55112e225874100be1aba225c06500c61a5a21ec2fb029110e613280e28833106454581a315c110de0b288e4883f04e40f7885c883306940d48a80882f0afc1ca82aa8823108421482d4881f069441243dd854216ac1aa43d78b0e15721ddc3bb032d0ef60fd8d20877704241dbc1ef0ee90ebe2058040871b07fc0ca43718b7a0b5a1a5c45908150ce625585ae812b03b404a433781da16fa16fc257039509a624384ec84ab0adc46a4249919a23ea058c4810161091e28187da84630ba42e441879b2e061a117c8d111f508a62588d4a844b129434341dd83ba2452104c4a50d1d07d625a820883b303bc44841d789661ac20e9c16511bd074624381d0835712dc16a418f84c2112a0c1c48b055904fe13484508217122c15540c78696063a05cc4b7026d02de1e588b0816b10b435f40b189f21272042c41108ae103a024c38f053d01162128584808713841964041818e03d407780e501e203cc28585091b0e010402287210b4a021405a874d0d7219e43b283bd071a10f4021822d045202e405882310efa1ed43fe852709821fcc3f580490bfd010e02280ef016a1d3407880c70a16361c3b2838d04aa)))) (q (q (ReplayFast.packedGroup 6 0x22bc43881fb114d1a8604986a08dbb024c36e88b31ab203bc39f80f10dfa024c3d980918122028c45346dd8126190444546b580762122350c1ef116619ce0d381948ca710040524641834e22ca027c0f501e203cc3398653009e190233bc0931166024c44581a706da0d4c1e78d590081163e18a817a8927024c14080ef04fa03cc0da88b312b223c444b81a902d10ede2828d4e840b0814110c483012611b422f87ab0db60e8a102c493076e03d407786bb012611b422f83a70d4208140e181c1122d081635084b50a9a03d407786bb050209d404981cf00360494078867703de04dc6c981470212245c493838f0a82064c3a387050b1e088404882048cef0a0413a8093039e03d4079838f10c219dc35a89170002041a350c0f501de1aec25a809311561a840848147026e34fc45946a181ea03bc35d868181263522324c093070e0e3c45d43b7812622dc07a80ef0d76246c4a584b5076e1e4a249c093105603bc24980f50d7620b441981bd0c920f3c1ff88370d021e1c01a468181ea03bc35d882d028e0422324c093105603d407786bb0c9220b2249c093105603d407786bb105a124c324c04103de1bbc4194493892610146df4493879e20ec049882b08be119c20489911a4e20d2246c4b11309024e471846d091a117c1cf8493012612dc14080ef04ea03cc4358d47101916ce1b38352891b12342d9895301e603bc03a83830926024c1aa83cf0f3d024e24688550926123407a80ef012621d435d8d628127024c1e7848d129e124c34088d30c9236fa340c093091a253c22f8467011e10241e786dc812712344a780ef01e6221c46980750706024c2d9860912a5024e077848d0d02245c07a84930d7621d444388d3129e117c238809312951a060808d6281270ca417e8093007620ca049c0f501de03c4328865f01261a0233fc45f01ea03bc2388d41005e05ac193466391ae2264057885680071db433180030d4119a63ae89448927124c02080ef01e209f413a80a50429195632a8669002619fa374c3cf05920b2c178864a8927124c43884930d3a123449a88f10de62154372c1ef0de91a7620084050d391b7624686498b6636f2249c48d10aa1cc422f8467081624d4249813d11e1124e24688f1091a215438384b304fa09d410a8285028a1234469828101ea03c413e80f3112e06b405786e50c921a340d489590a0220cc00180010dd2124c36e473184ea123449a83cf050203bc07985b312962154398894f0bc221d40398db703911cc624688d307fe257410088d3079e34e444b46e981de03c43bd873101221ba23e5c27d04ea0ffc44680408a67068c694448d891a223c2d980ef01e6358c0398075036e23240db83830f96235c43888d700360d3422f80f501de11c413a88871316100c19489710b32074c4b489770b1214cc3c647cb832e347449c801b08be11c40f781ff008225c41e783ff12c20ca46e487cb03a5232607a80ef10f21aec49c88711a3a235a435c0ef01e209f413a850506b621ac02048a58346064a098c13108f522364388214910f03bc07880a490d7029410c448d891a0abc07780f3053e0e0c03a448d891a358c44785b301de03cc0398075036e0e0c4358193032e07bc02083ff110e068c45281ff1119221e140827d050a09d448781ff119121ae6db81930dbe21ac0d1860111f121ae300889a8dbf21940d1886a891b223c14080ef04fa09d407988710dbe140c1bd8295035a14b4297807309721e042468db903911b7e447887101de03c4052840108d616cc22f828101ea11c413a80f311c601cc1c186df03921aec19481d3110e25dc150490b87061ce2351c28101e20a1407981010232048c35148ed8b6a23b247fc1190209223e447829711fd223e44788ff88da117c07780f3073e01d2447c88f11fe03bc0798d6300ea0e0c24588a101de03c43aa80a4914337341d7488f9216228423e888e9217242c07780f300e606dc0c94983879e0d4a485c1a70346242a47fc0ef01e6259447f81b700e523fe6b180ef01e223fc3fe83af0c46028a34ec3af01de03c413e82750d3923fe4c1847d11fd37366b9871d09661c1a1d7c45f075d1bce22f80ef01e2119c02080a30811192e07a80ef0de6373432580130cb2008c332464b81ea03bc078864b0046191a6e6c0ef01e2004400f800f0d891bce333800f0de5199e07a80f10cce004c328497b929e226c0d3897a9b970c040a8878c8f9b20dc03e889a8c87117c238832901de25dc32187cd00be1d6a6d9cdb31171370e4338dc3104d372643c88db12d1370e3cb8864928b052c4a2497792ee25846e1896892ef0bf418289769b8f018415046399b8221c46e24005800e001431c46f381de03c4379801d0d9d371622f827d08ce09d410b840700811c1e22f827d08ce09d4383487181de03c413e827508d61a72436c87110da21d430888689a9322ac0df88b28ebb0a0413e828504ea1d72699c27d050a0512443c88710d51d760a881531a911d160778d330e891bde07a80ef0dee1d726e1c2fb060221e26e0c45f08ce10346dd4dbf88be03bc0788467014a028c10984068e0f08543834db988da0a04242847b1b72126a6dec5e11295221e23e88869aa312143c0492381ea03bc35d845f08e21e046a88489065d213620c886a8e8721b445588cb122e1d0c491409f90a6) (q (ReplayFast.packedGroup 6 0x3bc078827501e6215c10d8663040a34cc49c835d075e073c48d81c3099d0ebe0488db686bb0244236809308be0e9c07886ed027a23d21a7c17906ce0244027835d12ca235c4b0838b069d0d76027838f08be119c204804103de0d741a880f501de0a84178860110fe081401a87ef12810d761a8897482f30244236809308be0e9c027828104fa11c413a83af00820d74288847708f2159c0e58215040a0ca410d838f02f2190c2788165028e1e4c3a14511875e010413e8275042a013c236809308be02441d383af06ba0a0407a80ef04ea08146aa81cb04360e3c15081790bd619f430081c30912247a1aec50506b90ebe048846d0126117c1d384671ad9086e04888d70cc6193443c4091812611b422f827d04ea086c10a80410122120c3d583a306b6353a048c27d04ea086c10a8041079e37040488221862a09aa10dc27508be09f42338221075e0864020840d096e02e41e68527124621ac3d54179809e21d443485dd10fd024622f82750b32264407a80930502072c027828502f223ec340821b0cd2070c335878f012200ec288421b84ea09f410d804f050203c414280f3109e224c416883f0a3e01f4348468d85d212a4261468787be0b22340c86d110519f64bb845f08e20cb402780f30e8a190c03280610d6519de0d3816880af01f402b466f85b20b1a332c13d0c3d18de31e8635001e004e00986368c6b03d407880f30c7a1a3400886348c9b1934027465d83de1a1a323c0ef01e211ac6df46398c8e18e231ec0f101e618f4349465983de04b231ec0f501e61a94006863c8c9b031404c8db50135191e07a80ef01e2191c366800d0cb9191e07a80ef01e2004c00886468c930f7c69d463981ea03bc07887330d8a003c32c4023804604b22cdc0f501e219f43bf800d0e2d163e07880f30d1a003c3524527850a09d44c8858e8137031404d451f9226232c100892e876b0b2407780f1013f0f3c05240918126027c422405189521322027c0930502192443383b51152222c424882b0076013c4598d8f03460142027c0930c92219c0488849105600ec44583b50502363c0274091876a18e4049864910ce0244461859b1172117c238846706f622ec6df88a708120f84020812f0dee0ca4196848711410ed631c80930c92219c04888c30b3622e41da82d90efa12ac46284c90a3e0dec36088bb0d2e0c1a28fc51f01262124454864910ce222c415803b009e01440d188b28a3f024c1da82d90122230c31c84ab0992131c293851f052a123c3c046398b36024c04888c3076a0b64699877d0c7119262cd8649040a03d407786bb09561d9404988ab118a0244461859b1172117c1408471050a19dc4c081230906120445b8327117e0bec2c487728c93024c04888c3076a0b6422f80f501de11c4699877d1b8a0dec123829500620a8c19385030195166e0498849076a0b64140827d04ea22cc324864103ae222c4538219115206b405781a30b35192632480930122230c45d864d076a0b6423a866506ce0d4c1e782d48ccb024c459828104fa22a444581ad105612140d186a31155194e1b387ce8c9b351432688a08c93024c04888c301de03c423b8503114202941e780931176117c23683a306aa19243d588b6876b024c1da88b90952024c32988bf10920ed445c86b50cca04e409e88af05d224746cc84e1098d1996049866510ce212430f882a8ca7024c33288670cde054432988ae8cdf1334049866510ce21241da88b901ea0a1413a82e9105600ec014866f05e236640bc4129827a04a2332c09301ea03bc33286bb115e0ed445c802f02e222fc01882f1028e1364096812909e607bc09c87670081199604983b51172264445b8093115603d4077866505e200d40a386808ccb024c04888c305420e0c12386488ca7024c1da88b901ea03bc3298867040a00bc0188d1f118a051c178878d117d194e049882b012619943298093109200ec1da88b9096e187c09c8133028e00a41828481117d1996049884900760ed445c84b70cca22dc30f81390266051c0148305117e059445586818d020422332c0931116024c424803b076a22e425b80ef01e2199445d861f027204cc00b8147015e00a445382f1014a0ab41e786d88ccb024c1da88b90122230c2818d448ca7120c45b43b58dba1ab435082c5012602444618db3095a0ed42448d72876b024c43386531a6622bc07a80ef050a09d44558173029619941da872c8dbb03d4077897f058d1ad604988a88d5b024c4248653115e04f445446a18ca609f413a8615042e010233bc47b0a0636fc1d746538126194c462867705911a76206821900811a5e04982fd060222dc24388be8cef024c1e783e5110e229a329c093040a219c32980b3117d194e049809111861404246464d81de03c434e80a481230244284828104fa06ba320c0ef01e2194a31dc0ef01e2028a2cdc09301e2010437c83ff116607fc462455187fe233a048c093111619040498091116514ee200806c812302441b380931116212404980ef01e234a40ca879d114d0246049888b0dba22cc04881a710ce20ac35a805181ea03c4079863b00a21932048c6dd012619dc45d888b0a1203bc07880f31166069c350853b00a21a5c04886ac8a77024c22f80f104fa119c13a80f30df21bcc1028d93118a16142cd853b0aa21c0a379c0931166) (ReplayFast.packedGroup 6 0x22922c7cd311aea07ac3d287aa846b12942c082348ab70f0403045278886101a28fc54700c1033627b80cc84b7023403081df088e01e2071c25b01c5145e1a38d968a2306541a985170ab5095e0b284b1026e122429282570125139627c8d8c899f0c7c2b744998b220754202821309c9124e1a08dac88e70e1c341447181b2034c016813711ca0862236c20b1b120e6c110831706260d7c20881ae88d70c140a9802888cf15740968587028e176222fcbc3170a06945d5445d83fe07ec4f3440997220e1c5ca43b587861dc2187c30f00c1037606e80e08763069c63043af964e069c63743a397be069c58543a187da0b521aecb150346301a11ac4f90985085611a821504e6051219cc2a514c207ec51642a5840207f4512429b876217f2142c4410add0a0624581831b221104030409b815e026a007c07500f20f24007427d81a601d213cc0a5046e085a13ac2070b7109b61008d1484ab09544f881a9134509560d281a3135908be0db8d66845b066407f421f877e0e7a10ecc2103fa300a0adc4b30d610036006815a8437003422e420b801a22c2102c00d1145073e00686e2836b003424c41af801a34920c0c00d0d5505ce00685fe82d3003430c4159801a365207ac00d02b103ce00685bc81e3003439b40ef801a231a072c00d04a902ee0068924813f00341174093801a0ce201ec00d00790246006820a81030034239407f801a09e2030c00d043d017e006821c809f0b8c169404185d21ef2010c3170799007e06b88888027034c269801180ea003e0ef808c801b003416c8011009e05cc0f7800f039d0046174800c801f0ed4048400d801e0044009800c803b0454004401381220b146df400d8122013c00982130c2601044ba83cf1a4e0032009c091009e03bc0788013001a0f3c05381ab03de073a009c09101de03c404f8013035e3662009c04f12ea0e2402f4011812203bc0788641110e028c1e781ef0026004400e801f113606540d188f8803f024444383cf0bc2003200ec00d0bc2253a009c091110e0f3c0068641052e19fa008c09101de03c405181ef10ea1b7c0ca400f82d206d410d8169009e003c42b801f0026217c1c480110c02216a009c85710a6208c048804f08be03d407780f108e203cc320832910b6211c17e8021079e029c16381ef025a04ac00e863f0ca2004c040822d066a170a00fc21b001e215c429882302d20244047804f08be03d407780e501e211c4079801f0c8234cc194885b108e0bf43ab87350042197c3678181045a105405d802b0d3616c40a7807f04d9007e10d800f10ae05a4027809308da117c077847110be0e841c480110652216c17e875a8023086c42b804f07121d54102400f843605a4048809308da117c13e8285001e190410283a1079e05140084013809e018414d4011801a013c31c8013003e371c008400f812611b422f84711a660ca431c800f003e0e9c009c04f0c72004c03080f501e21952009c0f501e618f40098634843703bc0788297001a0f3c0528090836b21140da8826840b02443098dba836b013c07a80f31a66219403e863682d3024407780f102d20292008c63d0022163a007c0f10b36199c008800f0dd506be1788333009d05ce31d809082d30f3c027800d1a8204c61788332801b0034011894b001a008c1c1813112ca0e2c02741319132013c049828101de09f413a80f3048e25b40d781cb0ced008e1c187aa80430b2c42d400d81220034320804f036a008c010813100fa05a2098c069009d008e1aa895280430704027400d812200343238130801b04c404880f501de03c4006846b00620bc41aa82cb12e90036098800d02d2024402784030082181444b400d8262013c049800d1b86070443a400d809e0034418880512690036699800d03de05ca006c09101ea03bc1028403001a008c165812d00421982006c04f0f9a0032102c04f036a01f4033802306aa25d2011c023059505ce0278d3301220a1413a8041080606d403e8797036e0d544ba885f0dd200ec2e581730f3200220dac355107504c622f8471026206d44b08971065221e416582c912ee0814699893910ae192c0a385d1129508164b88091009e18ec4a581ef0aba1bbc2c381d3123506d602780910c7607bc0da81cf90c2253a0dac8030595003607a80f101e61a5432286a7001a216a098c04f01ea03bc09887cd0f0e00c2098c04f026236dc48d8069037a252a098c05f0f560244438809101ea03bc0188887054a0d6c01781310c75017e22f8467080e017a0b4c3551139017e027809308da117c14080ef04ea03cc1d186bd0ec2017c0e587d68123117c13e846704ea05a434e81b502d211b4049845f01220e9c233806d048e102a0dac091039e25b423e88f482d305a402781b5012205a410d82050f96013c4b2838b12ca0d541a7c3cf00d9086e0b4821b039f013c0dac38f121a0a820bcc2fd058d05a6048804f01ea03bc1a7850502d2235c46c838f05420bc417e82fb10d22374102835d02e200d20b4c1cf009e0e3c1d782050122024c1a7817906f611b422f83a7050203bc13e827501e606d40e5816912f6180442643af8122024c1a7828108da05e41bd845f074e09d40e5828104fa06d402780ef01e6124c0b487f111d90d7602780f501de0a1413a833305e200d443b8174839f0a040498091009e))) (q (q (ReplayFast.packedGroup 6 0x23213cc27901551e1e27c832e8eff0ea4055477b872205a23b9c44d0b291dc61ef83e518051db623e8c0681bb037403a476781ba003a399c4890e651d9613582f1060d1d8609e88128ccf0e6c0084309811a021c0ef87e2856f0adc1848666810302041af46dd86161b7239bc33f07991b8e1bd82470103020414a404589521a340368045098d1a06160829484830c343714045848201121a1c34302a6054463a4343958205345674079868601e2333c2d308ea0aa2168c401017e0b4468d8666808f011c1a083cc89d70fa427082d0885311dc23c84ea86870dd4167c2b9052901e603c804f059e0fcc189873680f30a8c23c836100f20adc3ad836480f311d41554011802201e2146c42906860a3415c868106bd10a6211842906bd01360c6834700991d6e1ba83f28c0f1d6c653860717e91d6e3b0875b040233623b0cbff03fa304a3aec37506bd1d6e0ff81fb19750a8e3ad839707220bac18482a308720a523adc39707220bac16784750f7e0e5c1c882eb07e60b42167c04f07e60b3a333c3170ccd1d5e21780e28eab1094294437188c611a41c0821b856e0a5419d87be806312cc02784d1062e255c1b8843f080a086c0184747857603da018c031009a2204139884a8e8b120c6b946939b321a4c0d5474389060eda355c0b50d551cfe2548041009e0814036473789c2018239ac295067a0b4a399c50310b11cc6442876a8e5b255c21184d08d9b09ac20b816884370c5c10d82e3054e0e54030466186f6079a11ecd19073611dc1564145828a125411e43f387e61b32175c2eb0cc11c5e0e1806a857f0afc030470d85d217ba383c2bb062911ae01d846a8e0b0f2403b40db92aa1f9c18e84230ed600dc06d840a8d3f06fc34f47038a12069c33146fd889a166237cc38305551bde0a0805e8a1b0bc428646f385fa240a376c4b707bb0e1c1ee464b8c96201a21dc3cf1a71033e21d80ce8bdf12942f746eb82960412293c13f014602ac21385268dd30c1414e46e386360182001c13100051b7e15c839105551b7618c806083d307a44bc46cf8d52339c1f28cda8d530f841f18ce08cdb054430d461d87c2178a031c61d1acd00160318192800712dc6a187270142171a000c003000a19b400086a88b87170c09a46cd87d20182362c4870f910ce64688078854b0ce41528a4b03fe2952140c421078e0a02228c45103cd1b0624587888cd712c4335401f88b6007a0e7c457039d10de25288cc84af10dc12b43b589020ed22d0c5a103b9176628285d88d7b12043b846b98882344a086c48502190c56191882883bb108c18a416f891205ba0ecc1dd03b1055e0ab8140893b121409085490939146623d85190985001e14f8069000e041a35ac1470ba11ace24382aa84b315f412c44e7888e1124273469d834e1a72356c33f06591aae12184c88d4f06fc0e08b968d4b11f465c46a388fa33c2350c47d192d144e2b88cd70a26311a34ec1a318d51a6e18e85908d2b04646b5440988120e2c1c78c8a8cf706fc5d84625837e2eb22d1c36703cd15de5fa838717f115c62b881a3034a2d522b8c625163d096613382590ad9110e224867a83cf1a542be85010a521c340f38d8e883b15c4221856c8773168c19a841d0bfa0ee42bb4697884610fc03046958efa129c2be84c5068a1404294870d03ce1a54211869700c2110c2b6823303591a5e2be85010a8e14a234ac1e70ad6361c12e823309fe017a349c44107da0c2403046918ca21a061fb80608cff10fc1d38461081919f61f088da8c1f0c043f088da8173183c254804f00da08c41e68041017210840d74677879e236a335c16b0266145c01946698916043a333c401017e0b4423c831306120d8c1b280e3077e10b403045db837e041a06fc4830d72163a018c03101be00ca2ebcc67034e312a2d0c45908c2175a129c5a104a6176a331cb2316c606945a343b587820ed2330c2e300c1197e23e89e4888b11042228036847b160c294823d0a6115ae28084a70ad5139624084e4809f0c2402746558462056418683cc8ca30d941b18439872e0ddc030431f867a0d24018430f855636c41544237889e00b421c40f786f6140c115829481d735f42c58237018103a618f830e80132254475885101d603a407680150b9a03dc004882e8c9b0e1c1a8464b879e1782323c16d12a117063b585c109a5191628288768c8711a46b04641888a19042058085005a108c1694641888a22d231fc03b004d18f6061838300f118ee1b082ad1b22110421083c700c105062558140853703ac14d41b5846606d218ac4410676018210dc39d06260a9a105c0ab014a08dc48c41db8802082c173822b051e0aac23c8391043502e62438315017500f60ed80b910ba24cc01e4639890e0aa415682b9073a018231bc2e912a918d645a80788c3300bc2498036838f25440e3826500e5038e05280e3015117fe4398c628bd722b42018287042602d405445dd8426364a2ecc3ff06c50e8625983a08b970aec13587ab082e111c184815900c20b9c14a45c3843206cc12c81328b7b099c2cc44e98346069c5ef42a594460a9451644e186ee0a541af846308ae0a8c1b1847708f2141416a8545065213a40b584e10b73130c6c584c689d3118c15184570a8a0ca42dc80c7009a13a413985988b7300bc09f8d828b6311f466b459b837e) (ReplayFast.packedGroup 6 0x1ce61a6867f031e0e8c2bb8043023e2f5c54c82fd16160ccc3008b6d07061f4c4188823036e13a20c7c3a301e61eac13584470302063c19680ef0436212c15e4577874603cc0218577023e19fc5ea8bff153a1bcc601864b0ed91a165eb8a990de62f6a33fc3a30f8603ca2bbc11f0f5609ac22381810e4630244db8a25180a16240c780ef12be0cb454e86b912c60d0401d87710d09063e6cf8535062236b40c786ba8087071c02180f3074615dc08f84b51ae6062423e8c1f18221bcc55345778db603ca0e3c0f3096a35cc1d1865b01df163c3d5826b067e111c0c0832c808703cc25a8d7317be1b6c5ed804316da0e2c4064043823e03cc36d8bdb0746062454c80430de62f5a021c7d3031212d46b984170b1e1eac15d826b011a152c19f839d0942010c0e380ee85df0f7c68840f381e60bbc08f8577069a021433f8739074a20ac0d9884d070e1d440fe83df0fed1ce617780f30aee047c39c87ab0eca0e0c3a8cb7b162e20144df47398eca302233fcbfd0c922dba2bbc78b05de03cc2bb87510e721e9433f847d10132de40e088088f4b30844148b768cff140c1bd867e8e73300c5ff8b71071e1db439c80f68f170bbc07985770ea20e8c3d582bb04d6111c3d2878b0d721b7c2c7833f0872209c030478b984208743c547a598061ae43b6475197aa2f846d2886116d915de0798bd317e62dbc4298b0c81e70e8c17780f30aee215423e8c07109e309a2bbc83f17a503ce17787a50746047c07985771056213c305cc130ea20e1c15782a105e20bec3058c2490570d3460487711a6e2ffa3a8c817182515de1a6857712562ff2079c2ef07461d441d182ef0f4a215c41583a30fa60bbc281824706f603dc46f82c10ab603cc21285290a5e216e24a8d8f0995215e61087fb18251d465fc8bf30a06091c1bd80f7100e0b042ad84250ea2355c43d483197b61fee123890b01ed1e9608f82ef1062215c3fd82ef0f49215e08f83a305de20c442b885b0eca2c5c60481a30a3e0454516813d01fd217e163835105b20d9c14a485b8eca2ff242bc2ef07462f4c42acbd517c236943c5483185de0e8c418885710aa20ba42bcbdb10ab0e6c3d548318d722fe4610882b843a1e2c60141a983522352404cc11137a2de44048b148ff709ac178847d060e309a3d2c34d1abe2f7c2f18b0a85df0e8c08f883105de1c443d2876d08fa304458a83870c0213a41508aa7036e0bec48a8c228f4b2f5c388882b17bd0bbe418811f05de0d3415d826b061e0bc41e3857f8cde0a52177c3a30ffa20c41a68371094e1ff43d584170fa60aec1ce87a5011a1af403081c70afe0bbc2ce84c9052a1fec210806e90630edc4188bda90a7068c6b747c3895608420aec15d0f85148e165852306a921462f786170abd213e0fe878b9ace1e2c09647df85421f7c1654211842212ac0b1895111ca024a426cb730c0e218233fc3630cfe0d82424c2f1055e182a24ec49d0a49211e0fe862e87af07bc1eb483f88fa2fea3d0cd2f01f235aa2d4c14d05f61e821d1c3a3023e16a45f5883f17e21b1c37c8d3717cd1be615d86f9125520fe5e8847d0e222fba2d4c3a317a20edc41f8be7023e11f45f7850301ee216415785a917d920fe1d18bd1076e1ae43f7c47d17dd16ce2d9829487471fbc1d1883f023e211c41dc8491075212e28d8780909321145ff859b161d211e3b2883a908b0e1c495483f874620dc3e78503107e26dc2cd899c907f04643c080cb0bb630146b58bf281ef0dec07b8247052a10fc4c3483b9812166c58b47cf98061d1e2cd8b128d730aec1bd874704d61ae414a43a38fde0e8c5f0811f07be1f3c15d86f906a91f3e69b8bd687471fbc5ea81bf17b62f843e783a289d313a40c947cf97aa140c3c087cf17a51fbe3f78711106f11f441acc07137a20ce08c85da90631c44417c47d183d20b61e78d108fdf2f5438887ee90570e1c406c68916151fbe0df83a38746064a3f1c0fb03250c8e19188908f9f36940cb47cb8a061e022a1c109020e14f60a381151b0602c42c385430a791dee43e87e28c771dec15545af869a140469f84508acf0e6c31d8d188acb13e425385670aca34d46c1449d82ca098e6c1826304490826039892100ed04c61c580c8823f2f643e5882b18161f3c4dc84850fde0e1c6008711183628a44068c1709f21274416811f0b5e017c0b7820902622dd22d7c4a50f9e160c26184c505b204e40a1861f17ee2a842d78d66905b1ce424f480d8fde0e1c3e78a2917b220340db8dab028e0a84094830517ee058c550482b8f9e09ac15d87ab09161ff460d8c011056305c25284f90d7a0ed428c82ef01d120ae3e7826b0f56111c1c182bb0fde122c266835106ce086c14a832d05de09243668bf716ea20a60fe88608a3f09ac3d584470576122c6ba84a1067e147c0ac882785de0a52291c2f10a4520461c588108fdf2f643f787ca904701dc04688bd0eb91fbe3f7824718291fbe5ec8c010fde20364528b108fdf06dc6008c1517b21f3c2428dab022204843f781c116e91fbe0a38399072602345148073025222d429a8bf68f9f1f3c5f447e3853e348c08347cf97b22c442cd8c008f9b0bb434b477b8ef60aa23e5c47d1831182e35e84e50a86182a3dec2f10b751ece1c182468f3f0e1c3e3479983461e3e0fe81948ab710fc2ad478988b2)) (q (ReplayFast.packedGroup 6 0x1e6c68585010cd6054c67181bf1a7a1e6c0f784511a1519ae47f8109037e27b22d6c15305fa18042d68d2a8a87336c0df870b0f3633fc3788d0087ff0f241ff804f1b4e0e1c1a8836703ce2bc46d18a8487ff013c1e4876309fa11cc1ff85430a9f337c299cda3168912ce23e8cc0892311f468043bb837e0eea1e4c3c909222b9404b875489230f24248804f012e120c2c784f309f212cc2998ce310662802299c15306021362259ccdb0e1633fa248ca6319a60e8c0f383670a662d421e4c04f079212440118097093311f457844918792023c0278ad907f2140422881ef13122a0a1fcc47d15d10f2602783c907f2008e0118608881f11f466f43f9894e120c3a2858f09f20fe427483ff99ba103c68243f993d6103c4ff43c98792153c1b381e708fa0fb666b883313f10f260478cd1081e34f467883a183de0b5e28084508283079c1b3854e81e313a466e409789061c42027c551009e03c404b813b854e2f6a04bc13b0fca025a09dc0f1009e312a04bc04f01e230fc078804f04ce2f6c34f809681e30a9c2a883a1009e1d1c0a0804f0276164430984050d3603c4671826719560534166c12914b5050615383a102820b5c1668a0a85af0e840a082cd05ad0936174807882830e84027813b0aa21a7c5fc413b8742013c2a88c02822f053440983ff0dd634ac09d824d022e367404a8028809f2024027814107920fb40188bd70c261a6c20282e718ae311c075814d0c562e0a1f6c2a7009e050454c8bd717aa08843858bdc87930a9c0a0804f17a61a7c5ea404f8b66013a16bc14b11fe264a166c13d0ec234bc55286f108fa2a9a133c4050c26084c0ea828709821264133806e809f20240a0804f054e0f2416682d71432282c40c80b914450b5e166822105ae04f43b08d2f15490b5e16680b905ad0f2616683ed14160f2407c8a2287db0b341f6876108fa172c55343ed859a0b5c1e4c41709210b5e166847d0cd50b365138a9f0d3e1d845fa404f809e0a9e1748612809f013c153822102822dc43478c04854f05045ff404f82822ffc259804f05ae0b54189841705d5013e259804f07da0fe4030839505720a9c166829507921d9a335c4b30e8a2fea1ffc14b005507d618e866b12a9050640483fe81eb07d402f80f502810ffe1a680970fca0ffc04b83a10966169c34f8c3a87ff1dc404b83a107fe0e84308869f04e10ffe32e869f0fe60ffa32ecab104422ada1ffcc3b04423102138c70b1559025e1d08c4b0ee2025c1d084b30b4e311a04bc3a118961dc41d080970172311a04bc3a104e2025c62542718442311a04bc3a10966311c3a28c39155e28cc58e8c4d189e27143dc86af0bc600ec04b802481c309c407043a187fe1a7c32e83a10fb519762a883a107fe1a7c5a3806d079e27b469c865d11fd0ffe3f783a107fe15443f28a5a904711f453943ff94a20ffc403847d14a520360fd898890130f343fbc2f112051fbe3f7813d074215443968d2f0fca338a3f7c3a10fde15442cd8caa8fdf154459d47db8aa2296a3e7cce30de216ba3cfccab0f1720cc4f043a187421dc625983dc8e5b12cc3e7469388fa331a2a1c1bf0a8512463c5869287430e8424880b9890602e2349c2eb0d2512461d0849102b61cb411084b31ae61e843b88afb077a2b7a3b8c4b31ae6052c23e812914ed1cb61d0849102b608843ed847d13ca2b542748cca8923120c1d04031896613441fc872d062e255c01880e5054d0e861d08491096635cc23e879e8923124425987710f9f0ba43e3c4f90b72157a1d0c4910742120434f8cd4874312442408a65090232dc09e87c7079a0ba41d0824108fa0b0c67c865505291f1e2408cb710262b9a3cfc69f19ad12463cf85b309211ede32a81e68b670f34174806d07420f3c12082c30b651e9623e89f88f3f1e7c34f87848f3f1e8456684e913b903e640980f90dd51e1656c84e913d1124624884830f091e2e18983f91a851e162a88cd30aa21f9434f8cb48ee333543f28cb68c1711f467c4491896612446b9864f0746056c2598d730c161c2c3aac47d15ed182e56e84e913d916be23e8ce489d304643c24491896635cc3278491044211f46854491896635cc1d1c47d19e90d760b5891c831f010c08f84850902120c1ae860b023e010c240848306ba063c1d1848310761f3a1d1c4830746120408f847d0922307460285af1845124617d89030f9d0e8e5ff84771a7e11f42288c1086bb010c1ae83a309221214274467f82a61e32248c3a306ba010c24888368b8713042e143a380862c2c2428bd106ba2f540df849110422f7a1aec043090a047c33f835d07451d466bf819486bb047c021835d0cfd1ce641688068d0b06fc410467f8902120c5eb8bdd0c630bec3ef460b97da2f9c6bd8bea8aef1f1c0f344fd8f3e079a274c7ef092311dc1bd80f7100e091c16084910eaa156a1d1c47d0cc22fba1aec47d0cc220d20c7cbdb17ae35ec5ee40f389fa3682021c577008603cc1d1811f031e19fc1ae8685093a13a439c860b05fa1bcc60e8b130346064c0db86310f19182e3058c208e732a946bd8aa289d3303c60688db153d0d7639c818f0aee03cc1ae847d0f9620221aec043074603cc24e818f0cfe05f4021811f07461f4c2bb873901e611f43e58c2718222a9c61182fd0b1206c458a835d09d21edc0db87231045) (ReplayFast.packedGroup 6 0x15342b386b9069213e4335c439077e32522b3c439099a0efc63f866d18e9150e21c87430a863262221cd07178a1a2c64c43cb844210e45d58c49088631fa1cdc829187908f61cd85671b22142c6bc8479062608f420083cb07e5199e0ff88608cbf068c1c6458f95661c2c617453d98922acc61e8c6309d707f435744e19582025c55944cf834e30d20d2cb19034a2cca043c28d07fd01fe24384ce80eb0e6c6c88d7900fe1b7c4af844f010e01d2267c39b099e01fa26fc4f906910a362818483051911b61a4850f0576137c400428d8d721b7c1464309830a2aba070c1c30f2614f413f407f9af2142c1cd86df00fe037418480e101190f2e1e580dc80d7070403544398e86197a1c5c2a3071501161748044847b11b411e408189c202021a4c4830b1d0b8e171873485cf0d240c342d186ea10e2142c43f050901461748050856f0b9c275428189160a020edc1db05a1096e17182b6810f096c043465f858a173c3d5838b89060e2a1ffc48307fd1946356826a8c2305240c745cf89f2037e24180df0b1e1ae4281828d83a20a3215ec4830579157e4018148851b1a441f5865080c7051c031407f87361b7c1468667089e01fa2a7c84f1575150e24586b9077e13e42c743bf89160efa25fc3eb0eae1382233c3cf05950de61f5837880ff01fc1f584e0885b0bc423343ff8f5609ac1bd839704360cb21dfc7ab071709ac1cb895f12220cb419f86e30b1d06a60e882bb0f5609ac1cb843901d20a541f5875682ab0c443df4053871606f413b806900a60d4207ac5cf02a9035e6c985650919025e04b80f503aa035c0a3829081e3120c15d81410b1e0c3c25f83c70529035e07a809703aa051c07882131b26096423e88ff13e1025e07a809710de22b41df8367080603c42168743100e19141f881a907fe068c02d80ad01ae0e9a1ffc3ff023235ac3808b0687ff266c37f89aa8353013c07a83ff115a0d9c2a1854f0abe04646b58ce903522eba2afc63113dd153e4d186951691150e45683670a86144c4f488d517510ffe207854f114a06f41ff454f88fa2d722a1c743168510b607a8097115a100c07888070eb2197c08c83f10e0211f45d343f19afa10b407543ed8b3626a204bc747012d050615d80d30d9a0fc41058d7d085a0a5204bc141012e11f44f68ce502321bc46b58ce2812f03c407a847d012e0fb408c88ff1ad6041c0a381b70b82150c3788b4b10222ec21f6c4fd13e1025e1f681191ad6025c38386f119ad025e66a809719d10fb64f4809713e105063b380f501e2276c08c88ff020e051c0db85c10cd5040e08c813d02060504095420f81a61cc20c8c2d90abd035e1fe80d7014905060c88106820704f40c98129020603fa07ac20f01ea1d0c0a084b50c8a0fb431883bb0d1d0fb602783ed0a5712d41dd43ed88fa198466f414188fa19841f640f581e2083c0a0804f096a0eec25a89ed023223fc23e814701ea3392107c04f031e083c295854f0c221914318844b0d1f11f43308ce88c23013c2a786450c621a3c656454f8c8a153c308844b19b918460a686110252296230bc47d16cd153e23e8661198114ae10786450e86153c295814d0cc223fc3d245ad88fa299a2a7c747194d14ae330860a88a311f45aa420f8282013c0c7879f041e112c3e7422d8e0e338a107cd6b0c2204644f641418e8e050207ac13301ea04e411640f58a0215f4228852b041e152407a4141809e063c0a085ad1b4e1e842a78cdc8b5b050402780f1031e16b430b84810f92008c2d8461787c21e84165880319a916b666882bb062a1e8466e459d844a185c2f7456d9a762ea2221c27f023227aa0a0c04f031e110c1f080231a6e11f40a08cd68887013c65484b508fa337c3a284fd19a103c63a380f08793030c42041eb88fa27c208bc4a70e321d4a078c0f1009e0f240c7811703d6110a2b5c2fd09f212040a5871e83d712040f587c90309110e02783c9031e03c408b84f90902110c362858e888712043e485b0822f045c56f847d0f422b8412c8aca830b11f45704117822e1bcc2d68ce3080621bc0c2826484b315f428084a70426075420e856d04b216720c2cd87088615aa0bdc21309c6075208bc17b030a045c132c47d19d1045e1808116830b129c280850f127a045c66a417b82021d9c10981d5050e1cbc0c2817b04ca1dfa12cc4a70a0209623b3c4a7194e1d143ac459388fa2b522a7c6f10a9d0cee6c182250abe164c19d83288a970a5c49e890281e3013c56d804f01e23374378840e81e3013c26680f087931d9c2a583c90f0a18c43228a890b362b7a3c2c54b009e2a142cd8ada8ecf0f242a587670e86046423e8ae90de2041c0df87548ecf152c1e48743132d1a6e00783608cd709fc5ce454b8792013c34d87670a961914335476787921a6c2a583c90c8a1d9a078c0f113d51d9e02780f1009e27aa34dc3c90ece1d0c385869a8cd71c2c335476787921d0c1e486450eab1e1466a4747837e1f8c2ed469b837e064c0d1864516a51a3e2cd8b3c8cd7166c5ad45ab8b362ce22a5c2fd0fbd150e13f8bae818b03142d543ff88fa2f0a1e4c08f009e0ffc1e48add1a7a06fc3cd81ef05ae2bda24fc2af1a990f261e4804f07fe150c33581eb9a9a0abc17e80cb0a02120414b849f0d7a13e40f5854b0e3e190c384466b811e19ac0a98ce3037e))))) (q (q (q (ReplayFast.packedGroup 6 0x186c096818f03fa15d42018c62869f1dac01b811f018607ec057809885b7133c61f834f1862075c16d89ca85bb1c2c55a42db829a317417d88fd12020b1c16582a1053a04b40828a3905ba0b6c21983ad03ee07c43d344cf899e0d3c6bd81d70b9e30ba2fdc6ff1709173e0a68290869f0d3c61f84cf83ae35ec61e434f83ae133c4e585cf069e2e1c0e0838f0f2e2c8a1a7cc5d05f617ec55a834f09e61eb409c866f1ab517ee2538c5d05f60b1c14e82cb16460b6415783cf090a35cc14a83f118ce11940c745cf899e075c63481fd18ba0bec14b86af02920ccc55a818f170e16f616585b5879e15d2267cd7b099d15fe0a38daa8aef0b2c30683cf031e15d607584630a8a083a29ac5011a8d14461ef8510899f075c29a84cf164115be2808d528a6b150c631452387e20a521a7c2fb1b39075e265853505d20d3c29181d707e50d3e1a784cb8aa20fce15b82e900da011439b83f30eb610ee1618294869f132c174834f0c26202451c8bdb00da07ec21d8b228acf07ec69c434f90120d3c634455f8b120f3c2ae434f83fa0d3c149454383fa04b40a3822f1b5512fe0ff84be8a83034c008854106360e7a2a0c013003e0e7a29ac80918c9148e4048c4a8a3f07f433945198802201a007c00f0529142e1a78d3889f70c1433f446d8b12135c39e84f30aea1a3215bc2e9056e11b226dc3cf100d133e1c38da30aee3182265c809187d003600686f6897f0f8c69c446d8dc60f3222fc4a90482110e17582d28873162455d442f8b6a1f245a043ed87da1eaa1ffc4770c5d04c60e0813087db09ac1e4c38305e2217a1dfc071072f1eac135838305e20aec42f439184b20b5a168c62103250a8e255832d1222194428c82bc80df02a405582430bf601ba0c8c13d0252187c0a3819080f3162c03c419d82a204a2038c069039e01c40ce81bf05462ad419187ab18ca0e0c1dd84b5019231a2151c1bf1a560eec2588c6480e301a40e78c3104d61eac51c82f1033a060463282c501de31a424589cb0292063c1518ab51b3e058c29a80e300e21862151c2f1058a006c46d863f051a257c1e780c30183081c06080a4849b12ac1dd41cf839e20cc03483ec839f120c0ce80690576073c1918181158618a412641cf833a01a415181cf15860b440348c9f0906055413582f10f560aec1628149031e0e4414a83c7040a0fc4187439185e219ba168c069096a1d14156c47d1939073e241819d058a1f0c3d5826b088e0aec2418069039d03be24184b503121d1407742a380d20a8c64d8301049b093415d82c500d20b2c1e782c705b20a545978367148a068c31f805b1a52030c05680a5031d0a8e00d82bb0906067416280690f561ddc22381ce84a7101c21380a2849b120c0ce82c500d2275c3e1823d80d206043d5826b088e0aec24181cf9222194419682950b8a212c1b841a1896a196a0cec069047a272c47e81cf09060aec1558b23070606fc41285db033a06842a081091042046c3018252839f01a411e8c3104d60bc415d848b187e01ac42782c718d20b6414a83c70ffa0c3c1c08349028213e40e7423d849a08f4156883300d21b5c15142ad80d2291409e847d193a120c3888c9f03fa04aa126c069047a1e2c63b423d872e0b44035847d04d60bc43d5844707060aec245806907920efc09e82ad034604ac0fe824d072234340a0880504790ab6245806916c60ab454343bf891601a41df43c987920f2e372828c8793122c034847d077f213c53987fd14e90ebe46d830102a2218c357439785a201a44d481a3132a04f423e8a030723147c1c5c11501fd0b4603489e1091601ac3d5826b16760bc422381a314a211f466382d115a20d666ac828c85a30aec156c15502b215fa146c63f07920b2a035c2c500d2063c035828d18621f9461f42a393ae025c502428d80d20b140c7806b089631dc04b8769199101ae1468069187e0b14035818e851b0b140c7844b058a063c034848b08fa331c388855f199109360348af70e222be211ec06917921ff45e3406b83f601aa0efc3df0a45058602f816112a1076e0e086251729072e1d78824839309f426981df11c207220d4c4950995015e0578056834b0f941008d3881c7058c29a87d511c2072a03fc2250b7a1392034c069090601fa06fc1a50346133a03fc155057601fc3d540878e461dcc156407f8c760b44413407983960354055407589521ac2035c61b028e1ca447d4069849a01a421c8ab300fe1262034c24d00f201ac21c848300ea27245c28b21038601f43d5838300d101fe3a1808680f309340358097020210e4241807500f2037c14687ab09f60e0c1c8839700c209ac25f818f07961c5c22f882480f310e4241807500d6025c080838b07fe15bc1a482f109e6110c1ac858902a6136a035c0e300d6076c1518079047a039447b8c2b186e2f443338b7c80d7038c21c8c49185e122c36f8075170a0efc3d581a9070601ac0c7407580fe01d2071c24d01c508f6151825b047a11dc68c875b06c10396085818306260392071c0e3085e17ac23685cf0cd511b621c84cd077e0ffc350442f81c610e424187430d7203bc350435999ba2d6c4298bc081c7150c2b384830e860aec335828d0a1611b43d580df07220e5c1ad835909f6038c030842f0529159e21c84cd0e860efc63f8c9909d631d22a1c18f0a86) (q (ReplayFast.packedGroup 6 0xf3c3e8835f05b20ddc39786ab0b0a02a4264820d025e024a1d8c2fb058a0fdc2da4211858a000c03383b1031e11b410882fb058a15dc16583e5077630da236c2fb08f20a841fbc95b05950ec617d82c50006019c23683f703ae0ec417d833307762df20ebc29703ad0fde108806687630ccc5c0422b872608aa1d2c00300ce0fa46248c630b120ec41d28ab306661c2c5c28c2f0c06063c0ff86e9055e0e342ac80f70a2a31821d8cc490c5231240018a3716420fdc0c781ff1a720f3c1c6880707610fde0018c4900ce0a5c31e81d687d3000c14b83e9056e038a1f4c00306eb01b411882e907d2117c1ba843a83af15d40e484db07ee0fac1c980610582075a31ec067052e1114314cb850c130e3c2fa46038e5e167a227c459088e113c00845d78956084216dc38300ed000e0018c6505b627345c48c4d101e2c9216dc0030bae317c6328c4d14762c9416d8bdd07c212fc30e8d3918da0e8463545d780ce12dc00183dd18c9000e0018c4b101235ec624459f82ae05863e9848502c111b6255806687531ef41e641cd880e03aa071c3cd0462003e0228737065d001e4e88abb147a30dc0a984f48007019c007800301c607341c481c10b760bec31489c9000e30ba1d2c2fb060a2aca071c0e3039b1fd462e40e3852e01741d283890382038c0e683a91abe02143eb43a980ba07341c483a903820a5c02e83a50b1221843ee81ef0a4d038e02e846d0b3e038c23a86050b8d11b6182833287531d246314003801e019c1d4804f04ce202402e8c3117b6000c0628ab48753003c0e0880918d20e3c0644291896e08462428210801f019c00784b508da175c148818f07520eec61843a9870e182416ec3bb185d0a46033846d096a084c1488b87186209d416e429180ce07540a38213096a0a4413a847312060bec270429185222df213ac0d30b1609d41d445d780ce003c2368603031e18f462e82fb00ce12d414b8b23147202f40578189090a05f46b981b10bae1bea31ec46d0c530e1c314463b85f61832314c1890b69180e23684b5042607542e381470c0631744e58ab505f613d451c4603870e16d634182a105f62aca236c04f08da1bb4618446d88da1dc44e58a39164602bc0c48ab5060a00ec27a80150aa7051c09c898c88db12d413383dd17b5003e007846d0aa631a421e8c5c8aa7357469b446d801e019c25b83dd18d228e459181ff0a15003e236818f0b6a003c2a945b58c062e1a2a9c0670b6a30c462e870b05f62ad42a981c88c4b10fc2038461073d003e03382970c4a2e1c4e58c5d05f628e42228ab505420b2c14e863f07060f3c15780c30416003a312c5b50c0735ec5c2459f9af62aca222c1630aea167c069802f088a1ec22dac297070e35ec23983550b6a2aca236c60318d20f3403682f1079e11b2301c6ed00cd17fe24283b68bf708042ae45bd87e20d8a2d4c1fd09d634f455544f78c261014105431f828e00e217cc0d3103a134a115c061063e075e14a81bb868e07741984067845631040eb8c4d03762e2403387f1031d019e1158067189a06ec5c489cd18822c9403e82f918d61a742b9819506ce07f44568c6c85f30dec2818807115a0f3c4238c6c837708ac62680671882075c0dd818f03f628ec5928d3908ca352c3308c6a837708ac626822b03ae310403389cd1476317c59281bb156e0bf4179c64b051a1a746ac41bb98be0a5c14c84db05e222b43b586b518d9033e17e814b09e9019e1158c4d0456319462081d718be019c5ee81fb14760f8469c8b2480cf08ac63281d718be16a46328b89139a16ec1c4808f120a241c17e82f905e62c944a68d2700fa1e5c1b4841300ce06ec22a84f7019d16a611581d705b7317c14b83870de60d542da8ab6845708ac16d8c38869f0e3c39042db869e08ac0eb82db031e15de62482fb059618c41f28c5089b70dd42ba835700250b6e16d822b03ae271417d8333170228cc2bb84db155d15de17d852382a213d226dc2fb052e16f21a7c22b18960b6c0eb822b069e1d245c0434f85f60a5c306818f0aee0ebc55742db83ae3124115c22b03ae0b6c1a78b7f0fea30f21a7cc3d069e30a439c836598861a1458d434f987a0bec39c8b1b1886069c16582a103260f3c1c181b70eba1f02115c34f04560b6c26d836516021bfc58c43658e720bec16582a1079e0e0c1af836506ce11dc2d489c116fa037c46a44db85f60b2c1508631079e0e0c1b28477109e10e61998b8a869f08ac16d81d709b6075c16d822b0a460d3c17d8631075e10e43a78aaa8a47148c2fd84da88cf119c40345fb85f60b2c1508631079e0e0c1b28477109e0ebc55d4523869e136e0c782fb05960a7431883e5055e03dc593846518dd0d3e17d8299858e0b2c14e82d9079e0abc291422b85b6075c1158c2f0bf6075c14b82db045630bc1a78ab3053219b408f44cf8daa318a14ccab3060a0a621a7c14d099d08ae1a7822b0c050a6627585ff054108ae1828ab3139208ac5c2422f845e044a115ca37164208ac08f81fb08ca34e426d8c6084572c8403e8039028e04b40f781fd18c6141420188ad094e02a411586aa80730bc401b8033018600e4033829900150d3e1a786028c4306dc31e460396420a841c18543048e318c630886f08ca047a1a7c29705e20c141a78ab28b9f06dc6d5434f946e2c841a78147099f) (ReplayFast.packedGroup 6 0x26c43fe89cf06da1c6a072c0010136122c0ad81f3072e122c0ad8b21101e05045c2409b8002001c6238c55138e026c55880f5185a013c0a980e481eb001c4e38ab1163e03d45eb867d0cda314c61d812f079e075a097c5e30ff103d607a81d5028e084c0978c530602236c1e78452825f10140eb40f59876054415380e598a60c0427a8a348137001c62380010136036625a8189077630b204dc007188e315461d809b185a053430d86ff17ae04b45c181ef0212162c0db83cf0db2134a04dc007188e000404d800717ae311c06c8c5481bb14d42b840d9987628d40fd8b1f01b2314c1f08d3881b328d40fd850b163d026e0038c55138e2c7c04d880f1705026e04d80d309ee129c2ba85691a8d026e06984f7014602ac4b9824307fa08fc2538039898a13240638345064e0cc2000c007000201a46238039185a316c0038069037e209406487b30ae100e60008069000e271c01c8ab10136316c62380d917ae07fc1c6857106f6140c31783cf07ca075c62940d9800201a400389c700722ac404d8c4701b2314c46d8301079e201c289819503de0a3451a40d980d210040eb40398136058c003800100d2311c62d803917ae07fc1488c5307ca0524178881b006d00e60348007188e00e45c186050f5d026e003800100d2311c62d8c3b025e026c5eb83f318a602861f281490bf6135430d409b80d230ec6238c5b0a76314c04d83cf03fa03644308b82813701a461d8c4718b607f4403851303290006050800101ba03946258b1d18a203d45578bd518920f8c2f18c4f1466026c2e58b8081cb0374050800101ca063c0f98183031e08dc53e84bf141908de33e80551641060e55d867d18c501560ff83e300aa0a22072c1f901410376050800101ba03946258183035f1d94624418398962f541f18317035e30e46d28d1518561b640c141f380e231720d7c4b7062e1344142890881cb000406e80a10042357c0c781ff052502763958c3c80ab015404e40dd8142000406e8c6917c2094c0118c6281bb3144634800117c202840038c450cae345461b86c101ba318a02ac055071902860038c47163e316c62a800117ae0f8c0ff8d391469000607280a1000206bc62880f518960f7c1248c2b06aa0e0c0e4873b170106be05083bf01cb02840008007188e31540038c5b01ca093461640e587be236c558803902622e0a050c0a10002039405c8c4881cb07cc050800101ca07e42c740e581ca27245598a3704d60bc44af863f018603040b9c441080d030606080aa81cb122c12d809f01760c4c072823704e20fbc0b98061035e0b3a138c20b0355039624580bb0626096c07281ab07de018415c839502150396072839505d508660a382f109e907ce050800103e6094c62441f3814200040f9825318b907ce0f980a1000208641298c2f037e04c45c280d3039209c41ce83cf080e109c3ce829284e3188c2c54253896e169a10cc02118c507ce0508249000102860038c530002001c4e38c5501422ac40eb83fb000e2ac40eb83cf096e0d4c1b382e3065e0f320ebc1ab1a860b641788a350c3e154c27a40a1800e311c0508c2d03ae1a645c141d7896e34fc13a40a1896e058c2e38715061a061c35d80d3014201b207acc4b18a21b2c557400181ea00041df8c4b0eca314206cc1fd01b105de129807881eb00040038b1f188e316c61d80f5000e315462d8d7706da31640fe83df06ce0ffc42740d985961434096400181b214f400381d7043205dc0f98c39138a30ac557814d0dd604546ba84830576012c25081ed000107ce0f98271185107ce2d481f28433311c62d8c3b185a1b5455841d7800e075c108c73f00da0a0402041f98e7e1eaa0f9cc451576274451e8151121a13d20ebcc4718b630ec097c4eb156103763f58c5a81b3037406c8c3d1892318c3698c2e81b3001c06c802101eb311c61d86d31859037600380dd18a630f46248c6300c707f4031812c81bb001c06e84790bce316c23c85e7188e30ec0fe8c55163e271c4078b830a8211842af80ea81bb001c07a80d900da0fbc1fd80dd188e30ec289878e81eb001c06c806d079e0fbc1fd80dd188e30ec0fe86550c5d037618b825b09160afc15440d98042316a003c007189a019c00d84b501b20eec61940d980ce000c00d80838a0a020a01cc0d3025d006e062800718be006c55b80391a96178201cc007000627340628c5f00362adc17e8c4d164a0bcc51d401b800e313463680c50006006c5ee8d4b03fe0e34592869d06f6140c317401b800e019c4e6801b189a31b44828907024a00e461980d9171218ac377870103e607e408d811d01e90366062800303ae019a01cc00700ce2734062829702c611145928b8900fa00e419940c5800615441f4409981b20862003c007000618c403380030bd615440c785051892026455980c50b6a2e141c187d9048e0d841fa8c6106ce2c8406e807b0ae5026603380030aa212d42f5818f146e2c8405783bb185e171c09781ef01860262003c007074904be0b187270d7618641a0810f08ea061a003c2fb058a000c0338211000e063c09785e10c020ec41e783e50706140c1af8c51164e31bc1b381a71a5228f2097c1491575001e09784ab05f60b1439c85b505960e0c1e787d106be0b64003842b09e6162426b412f89560bec1628739076216d416584770706))) (q (q (ReplayFast.packedGroup 6 0x51c23e8659094e01bc1e783fd0ac6349c01c8d7b179500e60698973014608fc01c4121805a02462be8501094e12140a681e1022604440b68121012212f46c341e18afa14040f080910fd9075e0e2804d03ae00b4253854d1a8e11f435f41d7809a07140eb81f38896063a0ebc1c5009a00b4253848508fa35cc0358a6d028e04a20d9c0d30366162a0c1c48902e2060a0e2c00302ef05c43fb8224809b00b40268177011607143f485ae838b05dc0e2802d009a022c3f483a2838b05dc026808b005a01b417483cd0f6e101417881c5167629446638bf9053a194c2df41c5805a01b43db808b080a0f3c23e8b6314e6159c60f41b3838a02420c1c0d3086105de2d9802c82bb11f44048c1082ab0274632411b813a31b2087ccab00e232f2085cd0300e2339a078c1fd0de903ae0f98c4a8117000c62a407982e21224035c07901a601aa043c441003d01e6089849704c201aa03ac1130faa0b7c03c406b806e00bc249810e80a301c467f402d8bae03ac028848b005a021c5a3806b00e9021e075848b04d20144016808701e232ac035808a810f338c035808681e3027401680eb00a21fac0c780f100e2339c0978a5a81e3340c66d8201131101d603a8b58811701d465e408780ea33fa028c02d00a20214075811b0366063c134808b010e008c65440878d52122c043802319ba33842c482010ffd022e2458269010e06cc0c783bf089632fc0458cc2805b014407582bb01d6122c3bb832101e20c3c23083c7080e0a54016820a81e31ddc085848b02aa034c32380f1038a09ec19c81090b42081414a411b81d609a404e8c6d09161fac37c8c5e81d705740758c5519ee32d466981fd025604f453140eb82ba046c65d8051166e30ec65380eb02c7197c0c740eb823605746538b3713ba03ac4078b9e8237057408d8051031e058c0eb81768237046c028815d02ee060c5a98b43169e16240fe83df0ab9060e0bb805102ba058c0c1818f03af04bc2258a56830701440ae816302ee1e6466883df01d615b20bbc15d16ae058c66c8a6913f604f44078579177a03ac609416398b6000448a81b71ace311a0aec15d00a2058c0c78177197a332421e8145198905de028815d02c6063c0bb8183028a075c21e812f14e1075e53a813d0af2339a0c1cd0301a204f4535417782ee31a20b1c05102ba058c0c78da719861d0408f416380a205740b181831b4e063a0c1c11f089605ce3548d3682c705740288d5f1a6d057608d815d00a203ac0b18cc5199232ac3048ba282c7058c1c481730306071e1ef8d2683071d246664173997e330c2fa8ca882c72e846bd8ba482bb05140b1411b891205c43ea891500a203ac24b815d0235058e075818300a2058c0e38173028e174416641c796ca2f245028a7500fb01f4094831f066503ae06980510027036400980ea830701440b981630306051c24281d7109e071c0948d7b14f1075e0948a5914ba1d2450e41c7825229ba0c1c14d0fa6034c0c182f90f1201ca0b9c14d090a36ac3ea818302360b7c2a2817300f1060e06980d9002604220bbc0030912213c6254163828a000a0aec2df064a09840bb414582e2098c48a412f827a0342028c12f029a12a4036823105d2351c2058507084a10843468051028a0a52000c00118ad01261c7853f00910536242815c809b122418e8171009a2552097c485095211ec28380d589520ba406a8655087504761be829481ab035418d824105d61b8206ac01f088500b606a802d092d046e2188036809b00cc026810e821302ac14580a481e3085c3bf40e58816116c18d88888027189420384590025036622b8461073e004204ec4cd0001026e180828c8063144c4124001800e00c40348c470002026c55885ff0e1630b204dc03100d2001c62380010136036461d409b80d2311c2ff8c2d029a186c37f8bd7025a2e0c20187a2806300c40728aaf1896026c000809d0172312433e88db06022f541e7821303aa051c229409d955e271461c8151013a0c0427a8a32813b3124027809d1855039604d83bf01ca00c404d800101de02e42c740ef817203ba072c0e5077e026a072c0310136000404e80e501e2013c61e83430c36063a078cc29155619b45e840e58b1e013c2c88c29155627041788523145d027615d877705e2084455989c9187a148c51b4031813602740188001096a196c615804f1892039462540318002026c04e8031096a196c08e80e5858a12d424187450046071c0788286806312d432d811d00622c8425a80310e8a1eac2378c60813b026c00080e5021202746258b1d17aa30ac0278c490c3a120c3888c4e813b0424072809b0002047404e8bd31852013c08d411d83e6013c618409d8212039404d80010062063c0f981fb00460272084c0e5013600040848c4b0916056c0e3802318910426000809b0916056c07281c703e6042408dc0231879042604d80010916056c07281c70916056c0f986c116421ff42328c6081cb00042a6808f01ca04bc47988ef138a30e4615814d025a35ac0848d2f023604741228223040504be072809b000204bc4e189c102821bfc4d8412f81ca026c000803109060aec3d5826b02820c3c1c182f1078e0a5416c82c7164230bc0df879717090396072809b0002312c245815b01eb0e5c62440e581360004245815b03e60394000899f0282) (ReplayFast.packedGroup 6 0x298413582f10596183437a863f079e210c0c740bb817627ca04fc079013e001407ac1f915b601a456e876515c5027e03c8069013e07e407a8ca903be32aa07ac1f9047902ee3b289ea8123122c048409f80f20014658809f19c201a41cb8ce6813f122c04f80bb13e6051c17884f514c103a627c85b880f301e400281f90a8601a4085848b05761eac135838305e20d441b3829505b20b1c5af8a6f01bb04f40904079800a03740fc807901d203d408b8765159d045e1df818115dd03d656b818115f901e603c83bf159d03a6034807115d901e62668079099a122c3d5826b088e0a8a06ec1f904d60bc411e83bf13be2ce452781a305a213d2048c09f043202ea002c0dd000a311c03dc069189607e407a405981d218e2002c05900f6024406e800501de314c5588c57021f0c040a8811702721eb2002c07b01ba00142ff8c54800b01ec06e8c59163e15c41b680050d1215cc4108713170503762b7807b07f215bc06e40ef89121f2206ec07b00b211f453389f9033a064467c409180f602440d48ab08123016403d809101ba0a9c5eb40dd824a19b43968c5681231fa402c807b0122049439640918122182c0ce82a7144d024633683bd19f101ee0fc807b09161f2426f407b8ffa01e624580690f5609ac1b8881480b3016403c8ca7096a01ec29a8cd680f711f4623407980b203bc03d848b0f9201e203dc05901de07e46548069159632ac656830105761eac1c1885e80b3024406e8c3b00d230fc24589c3013a2c6c62087c918861a2441081a706da0e0c0db805911aa01ec03b8b7e81bb03bc06e808318a903760778b1f000212240b287c903aa144c62c81b317ad028604e8b2481230374050809100d2043c23e839700df1534253806e814303740fc80a081bb03bc06e81a103531fa41fc41a183421fa42b841a183421fa42d641a184ce06843f487a5007611f46088195015e107c00a40dd81ba121425a8d730b59037604184b501ba12146b983f881bb12d406e84b5034214d425a8d470352063c0ea814702ca11f44fc8cf909ea0c0467841a9835233bc67881b386da15520d4c47d19ea19f467c85650edd068625a84851ae611420a6c1d502ca09620a2c4850f9502863f486a480fb33ac0978a5c80eb051c0d185cf032501ae593884f1635006e01685ff003500e60d18d84803701f41628039005a01a400d8c4700d211f40d08cd680370514035807500fa0b14016801b007211f405082c5087a063a03ac06b003600e403e802d029a0b1423e80a105f6121416583cf1ad201d20a6c02d003600e403e82c508fa0a6417d80a1834233a2035c01b005a00e403e82c508fa068467640398bae051403e8039058a00b40a6806b00d211f40d08cb880d701f40a68039058a00b423e806b031e0b1403481a119f2028467e406b88fa12141628069034201ac35a8cfc829b053403e8039058a00b423e81b305f606a40c781a10292333a0d9c1a1199506a601c847d00fa00b417d82c503420ccc14c8ba6829b01f401c82c503e600e423e807d029a150c68782fb06660a645e7414d8a8600b403e82c50e722da40a68247140e2f341c18804831b0bec3c64039828a00e20bbc01b18ad01f601685ff005a06340bb8c4900fa175c654407d80d2334423e8cdf029a2d144f58bab00fa29620bbc145005a01a40c6817708fa00b40c681a11a1200b4034817714da12143e180f1198106860348503100e0dec123843f029a0e9c1e083c3052a14a425c8d46829b0dec2818485029a1f4c323805f0b0614bc2948239046608ec0d080f7051e06a20d0c0d30145063601685ff07e600b20c4c5031a8d03160628c4682ef001c629415b800e05062448536807300b4034801b000100b601680390916056c0a080eb0ffa124403885ae828305041cb8038828305dc01680390916056c3fe81a1096600e42458177005a056c3fe840f005a00e4245815b02ee1ff40a0847d16ba27fc4078bc2828300b401c848b02ee1ff40ad847d14da050409e85790085060e04e8c4082ef00e41cb8039005a122c0ad82690115042604e8c4c8117027462f4039805a062401c40798eb230e2037c6bf1a8d000e0018c3a809b129c28081e70afa10740ac4039807201bc0268c4b005a12243e485ae809b01bc01c804d187e122401687c90d250136037804d122a06dc03c8d1d031d01be01c808b00de00b42b785ae80df00e4037808b02121a4a0b8c839107a177a037c04d0072022c084806f031e05b60fd847d0dea29ca037c48500d6051c0948822807300e4037816d02e205dc2d8417189121f24016416d80de00e40bb8c4680df00e4037816d021216c20b6c03900de05b40848d7b04c905b601c806f009a103c084c56f005901be0018c46807301340378039031e04240b8816d0f6a18320b6c489005a314c3e486a2821300b40268039031e01bc000844b012315bc3524039805a0424016806f000200e404886a4807300b4037804d00020244253847d16aa299c4fc86f5101e12140a68d4f03de2eec0d9856307fa00e2090c1a31aca2292037c04d038a075c0378177005a063c225812080df00b4037810982e2122448a86b703061f54017818d0212129c6c184f90ac2131428b84c280df075c0e2806f005a0486253854d1a8e11f46bd86c280df075c0e2804d005a04842428d4f00d6)) (q (ReplayFast.packedGroup 6 0x24a053c489095e11ea052c7b30d05024e23e8485167e193c32f8cce81231224257875e8087001400e80430122024c04f8bf90a861fa4610409f90120012049c043012220bc0218091052e0572048c09f012202942258092814b112c05281a3167a12243a0842e814b00242848193071a240c1c38d37102e06e418182f707a60acc2d2824e813f20240b68692812319b4048847301272cec32f87e91991024633684730d25010e0218091136a26744dd81a308fa06544de81fd01de26fa048c093012203bc22e8195034626a43a089ae812726ac40689e2812309540ca81fb13c226846d189e48087010c4da81510252264a021c3050cda0a841c389e0807312d429a401d808600e400e8005052e024453d81ff1a422a2c0cb81b70a4a2a2421e8a85096e042a048c257000a010c00e82970122063c25b847d02162c52048c485000a00e404a81ff032e06dc1c6819f0336010c00e8113028e024c0488b5a812b0bf40a44093800a0e340cf819b052e12dc048810b0c2d024618284d909ba00a42c680948087010c01c408d87ca34e2021c65f090a02440214039800a007401c8a8d093a2da4341838308fa2dac123847316c900e601c8525036e229201cc01d000a02345548afd090a024457982fb0fa20a7416582d9055e0a541b38038811b0074002848503460234048804308fa064c0ca81b70226051c04982fd0fc21782049cd030f963422048c1a3032606540db81ef0222217408a813901fd02360d18121032a04e40f7885d031e1d8c2398d06803b007404684890a4a06dc0c9871d0831023600e8005011a2a240488a870aa218c45424091800a00740468a8914f618ec54287710009023624281a3096a06540f78090803b095c00e808d090a12d4049408d811a12140d18193036e018a046c4850119024e23e86db1ae62d8a046c01d011a068c36d871d0cc5023623e86db0e3a064c0e08bc6803b001400e8485011a07bc25a87710ec602442398b5a8123048409c8134811b065469081a3090a1c742398b6680c7044c10481e9011a11641e28634803b12140c784b5052e35cc0ae400b84c6044a002c00b003a311c0028c5b00c630ec558806583fa13ac0968177028e12241174063803a002c12b8000803b002c034801d1896001462881af001600741108108803b0efc00e404b815a029a00ec00b000a00741108c630302018c61e401d813a31b462f8ab7139a28ec04885431881002e005801d00ca295c025809308fa1ccc66b4093994e2b640ce8cd480cb00740058ad900ca0014025809f04ae334466a894714ae27a446d863f09ea0a341e780c3028e083410380a5041612ac04986ab08ee0d8a04fc25719b233445ff83e5022d012e002801d0016012c04f8ca713d22b6452b803b033a04a437a813d19aa051c0f78015015a02ea04fc01d001600146698ad919b2019404f8cd0822f236c66a409f87be1b2c1658cd505e212c40b281d307ae04da032c01d0016001425b847d0216335a025c01d00162d0c0028cd917fe012c653812f14ad012e5ff8cd319b20194668808507c62b64365860d19aa0bc40ec816504521b9c025867080cb334c5ff89e9096e33641f18ad914ae00ec0578d391b020052005c01d000a002c575809f00160074032848508fa1f2c5744065803a00140058aeb00ca027e566809b83fa1bd45084065803a002c002806515ca2bac541865f031e1cbc2cf849d152204c45734065803a002c00284b708fa042c574400b8016027c00e800500ca068423e809b02c62cdc65c8733100e19dc0d3409b834232ec67e873319f60ebc65d86070d5e348467d873319f90196005809f003a001423e8117035611f40d4812500ca197c4c4818f03de1dbc0a28cf90136299a0d5c14516a906a60a289f8822f051467e406599e21d2c0c4400b803a027c0028065022e06840d48b5108fa26941ef82cb06aa0bd417f8d7705920eac20d83730be217b42f285e9056a0b8401d80f1001624ec14d41a9800a007404f8065022e2d5a0d0ccf31966058e0fe80fd81fa04aa08bc11702c6068436581a709120f7c09084a509f21c3c16441a78f3232da0d0c7991969058e65d8485024204f4534411799e61e64659406580ca027c00e800516ae11f45a7811716a20f7c4958d7705960b241d582f10836074c1b985870b6e155c2ae862d044e15ea08bcb510d962d4a032c117013e007400281630e5e01942cf8853176d019625581a3034226240c981ef0ede04dc0a381a707be1b2c1aa8a650076167c01280651771069e2cf880f176906864fa83df093a236c4fb41918a0e351a08bc09f003a001453489fb19e6068c0ca81ef0ede12ac67d83010eea13d204fc09f0a8600740028191149a12dc08b4191803a0b143a5819113ba2cdc45281b71b5608641e64191803a001408bc0f50217121423d849d04620f3419782e305821cdc28d849a81eb011411883cd0e6e1e1a04fc01d000a29a44fd803b013e32ec09e87ad002a33ec05686f5025207bc30381470177360c09f80a2813f12dc23e8cfd031233dc24e807985d212a46cc81ab04620f3c197835306ce0b8a00ec00500f203d403c81f9013e0014034801d19b6339c4f68a5b04d60bc437a81ef04020a3410e401d8176042c0ef8a59027a00ec09487ab002a051c5a2838312fa0074334410b99c2) (ReplayFast.packedGroup 6 0x1984242837b100e2bcc3c083cf108e2b3a00bc0150072001400b8027090a1c440b18af2804f1fa4404802595f207f437a8a12802f005401c8005002e2b444048ace802f00240a6801715da2bcc397859f093a2a4c0988aee802f010c00240158072001400a864b007200540048005002e1464123837b070622b407e868303fa1ccc68340178072005400480050a0614640158807079e0dec45682470706009c14f86830c5e0abc05981ef052a00ec16c8017015a028c06188c10afe0092015cd51149d009e66182570d06341a00ac009000a009c01586f305fa023c16382cb01fa353430083cf082a07bc0fe83ad066a10cc1f385f90bee17a40b882e1027a00ec31f80150186012a015c005004e00e401580fd03fa15bc2428a7501ba2d92015c47301fa07f42b7803f1012341a013c0050012009c01582fd0de6278459d8a5103460d62015c0270056278465e83cd14a20bc459d807509e900ae002803f005501f61e682e900da08c418583ef00c2016e161811c8057009c002880908e632fa013c0050072002402d807d05fa353430082cb055e0eb421983cf058e0cd420a82fd058e0b6414a837f0182030c013802b01da05fc0a384ab026e07bc0ca81970336067c0d1824b113e174a03ec05b00720014004814d093a05340218cff0e5e0c142cf8333177d016e00286f3000a002401c814d093a010c03e860300b501f61c48d6f0d06068c5ad405b88e62f02021c4b7052e042a01fc3871206212440b40398012001403e803908fa17fc57f803f02c62b5201fc5ff15fe1cbc2cf849d152e182457d4039801201f4047800500720bf402187df007e11f407e81fd16d500fe23e82fd069a068c6a680fd05960b1c3008193075a0cd40fe81f703e210cc20a81c1037217340498a09131e00fc2e9404388fa010c17e8b3f0e5e167c1998b0880870bf40d182cb0c020f3c1c1819506be07bc1b3805b015a02a201cc005001201f401c847d0bfe342402181631981010e2ff872f0b3e12745e18043066501f601c8009000a01f424c847d15ee285404a8ad50252051c1c38d7b05421ed457d40958e5e167c54b874904ae2bea049c029004e053c073407d88fa01f4002803900120a5c04982fd058e0b2c16c83cf1a9a03f430082af075a07bc0fe8433052a02a405580b5048635c40618643004e00ac076812707721e0a049c1251a0227fc536847301e219946828d0905b2044203ec47d0012001401c807d012612ac0c84093998e3304667808385fa0c1a03ec07d0106331c3798cc0810707540a38165008613d453686f314e501f64ff86f31405010e18282fd1a0900e60028009052e007615380f4801300740048039000a063c3b68a9d0fd201f42818043014e301203eca9d0fd2300c0218c0500df12bc1ee4043824a1abc0ce82a4807300240028043007201bc56d8da715ba140c07f808280df002401c8043003a1fa457182010dea283a01cc0430012001401c806f052e02943fd80ef128e119c66e406f80720014021801d0012140c05280a70fd201f201cc005008600740048039012603bc0378cdd0ec6338a037c3a10d5d00e6021801d001200143f48039099a12bc037820101a21bd409c810880df0f746734039807211cc3a08cea807300e4671404380120614021806f0175010e037801d0012001402180938d9e17840b98cda8087010c09280950126044416c866514b21d8c52d40938126338a088c4a70f8d02560a886af033a183c52c406f80de007400484850c9e11f404a41098e1a297204aca5f025e33b2037c009013e16ba01cc19d14b50076004801d17e6063c25b803900de0624601406f801200745f980050dda063a01cc0090eda00760048005003a2b2c01c806f15b6369c56e825701071ce456f406f8072001400482b7096e0f7456e40398012061200ec009000a007403780391952020c0528cad012a03bc65840838ec632aa01cc03904ae029466e8095010500e6084809500721d8c6734109852e336c084894701de05ca084c90319b501be00e806f0177002400280bb08fa0422041c08319d5042666f8ce9012a191467640bb800a11f466f80950c6233b2037c0090b5e0014004806f0de614ca049c6f319b901be3b18cde808727ac37989ec803b0014004801d008620246558503014e0294656404380121d6400ec01d000a12dc14b87e90215007626584b7000a0a5c11883cd04ae0cbc231846907020b8a004c01d0012010c0c78a9b08fa2a9c3f48aa903fa1bd4505404380120074002804308962b3c23e8ad500de2b440498a7f0cbe2b5a049c0ef0c622b4a037cda7159d010e02182b700120074002844b10122b42021c01d0012112c2c94009803a0014021818f01260024225806e81671ccc4fe406f8cc201bc24f80f68013001400e8043031e024c225818f001201bc04a8763199101be661865f16710026037800901de1d8c66240098012142437486830c76236c05983ad066a250c1ed83d50bfa2cec2f681a306de34a4528406f8a1201ba049c0050086063c00e8093089602ea07fc48910b102ee23e8cc1012a333c28288770c62332a049c0050086063c00e844b08fa33043b18cc68087010c15b80bb0126010c07f814108fa309c0788a2a81ff11f461184eb0aa2309a05dc043056e024c00e883e8127112c021801d056e)))) (q (q (ReplayFast.packedGroup 6 0x1e5a037c34f1755007e00f807e80cb12a403282d280d7083c1a3833080cb0b941074035827e031c01a403793da296c56e846b19c500be01b802f0682061a031c1c30cf500b60a5880a804f08942268d82803b17542ae401b88d206ea00bc0091861005600d8004801300b40024001802e00040048ab50a0601a400a8ab0802f000455c800515562abc3428a7c801300040048ab1002e13f40008009004e2ac200bc00100122ac400b88091565005e0008abb001221145584009800200145558009009e0e5c270400980022aec14b809d156e197424386f9156500060048001002e31540aa822101d5000600b8005000230b404e8c3304420e5c6174001802e018c00e80650de20002032c065005700040158c4680cb316c0358c3a803b019400e804f013a01ba00ec065003a027462680758d3e01be1cb8c5e803b019404e811b003a3132032c221072e0194258806e80cb018c3788397044230f463186d51891018e00b8065188e018c295801700ca311c3bc8c3a80cb0e5c031804f0116018c1cb804f095a019461e806f87763122032c04f0ef23122031c063072e018c00b8c5918b60f7c2f18b1e80c7005c0318c5309be022a031c1f9002e012c000401d813a1b5462040178012001400b801d00ca30c46258c69000e1b540158c3e803b1bcc0028063003a30ba031c6f300c6005c032c50100c9018e031801d1891018e037880900c501be0378c49000e12c41ee406f800e00ae25883ba802f002400b8c67001200146188c4b0e06209200bc005002e0e1c4048601185d005e015804f0de6005a015c06f000e0024002802b186230fc025856b18b900ae037802b000a01d403e8c29186e30d461781fd0a2101f603e8c4518c628f406789d080fb1bcc36a8c3c80eb012c003406f8012001c02fc507091900ae003804b0056002600280690012017c00086f100d230b4037850300d2000462d86d5091a30ea037c069188d01ae36a8c4680bf00240348005185a01a4018c031188d00260048551000e002402ec2b7009713e4022400980860014003805d009612c416e80070c96012c034800880bb012c00386451892001c17e84b118a228cc30889c500760174012c147026e08940128d8280bb0bf4014404b800a017402f80430095019643b80068097012c031c4cf1879012e325804b06c9017e0038c29185e017c0fe8645186d017e0ca864b01bd01760028c2b189230e4025c56b000d010e2828014807308946c18319126e1662004c2c5096213e40bc82d90bde130c0a18008802b032c003400b800e0002004c58508ae118c194807e800b002400a800b000a2abc01c8c49008630e417e82cb058e0f3c16c815b000e201c2ce84370101010e0038645093a001a01cc00500120054557800b005731243798c4a801700240158039000a001c174800a80730014004802b0e5a001a00ac009002a010c55a8005000e12240158aad0072153a021c009002a0014003848900562ab44278abb01de009e55c8da314f9002e25280e9001500560258043002a0014004805f00c6023c013400b8912002a013c007093a1ccc02e834d09120a5c01382fd059605e420a806b00de019451e89d10076024a037c9c31462310c31f82a10c422082031c0090086012c002800700be1274244818f0cae1ca4031405f8096010c0028009000e095c02f82fd00de0a5c032843880df0ccc5bf405f98c60e6c5c2404b802a010c0028009000e024414b80f48087005401cc0050012056a013c03918c500560048015004e010c4e58a39000a0bf40048007091213d40a3800a80871bcc0024027800a005417e82c50012001c14b8027139628e427a81470675009e002801500120bf401382c705b204440034027800a002400382c50be61d8c0c74015800a002414b8015004e318c015803980ca30f2015c0050012095c003402780120014003829704ae027c6348065187d00760378006802b0014004800701de005462e80179642368c63040158012001400380ef04ae027c61f8c671646119409d40098012007400a80170e660612004c015002e2b7400e8009000a009c4228ae2804f03bc0c2401d803a002400a801715be001439c8184803b005400b8add00120014162854a8013005400b8adb003a00240028297004e01f407a4027854e2b6a00ec015002e001423e802b15c1005e00280150012005c013864b05fa00e407784a50de60ccc5d6816f09f200743e9805f0b06130c16c8178807315bc01c86f319c632ac6e58ce680730bf439786f30666167c5d64027802e001400a8009052e009c123851907061ccc4a382a0804f00140048015002e009c03e803f19b5009e013802b852e12a411883cd065e0b8c39b868d0a3a351a013ccdb08e63372012c20d0df9005e00b8015000a00240f5802505fa11f465783cb14bd00960ab872f02c20bf423e83331761005e00b8005002a0a5c2ff80f5081d00760af82630219005e00a85af000a1bcc00a8009000a0a5c23e801d19bd005600b801500720024002802506f622b439984850f961ce457e854315a5009600b801500120014013802b008600fc0124043804a35ec021402b80561274568884515ad00ae0158ad11af62b4a015c72f0b3e00ac021caf5108a2bf2015c2fb1af60ccc54a40278ade00e200bc0150072002400b85030a32) (q (ReplayFast.packedGroup 6 0x1dea05bc043108a3112021c097016e001c0608043187e12041c387c916361a246214043812e010c05b40c1812e001c06b8000816f14ac2a680b7012e060c04b8072804f009c6cd40bf857602fc0608483018a010406383bf00d2030c67340c78b363382020c25b0081031615d80bf135e04642ed8b4c818303040fc8d09057601a41f68d0c81870aac1e482a881830aec23e80bf82360c5400040bb8dae01ea05bcc3b012e32ea05acb91016a2e3405d8a8f016e2e4c1108b97143606745be40bb84d60c5c5c980b7877e2e3a05ac069172a02e41cb8b92814f0b544a482d2814b13bc16a408980d201c46494047802a011c0448c7f014a01a464080a7171e192405a40a7802a022402380a5190631fc05380b5990e12d423e87451909029e0348c810d962af423e80b31909029600a8047011231fc6418c7d002a35ec23e8c810e723212051c50301461e02044c047002a04940448069077e324c4ea8c9508fa325c3a6874509060aec64c813117260aac154839d014a029c36640a585e2290c5968c9919262b044af80550c7e101c052811e811311f40238015011212ac6468b2b034602dc64580bb157e02fc05a8b91081217d205acb2b095602d205fcc8f192209646ac82d6816b068c4c4838d03de02d205dcc8f191a32241808307192201e412c83670aaa063a05bcc8f0ebe028c6b78b908147140c1bd8361100e0e4c3e682950582123c2ad85811b410226023801501122cc40d180a30d4e064a051c4ab034611f46508c950146326c1c38601158a06540f7813704ea138c5f6865f1945028e2558c9506f6140c3308247100e192c6518383079e2b1414f862f055e07bc13a80f6811311f40238015024a028c5968c970e9a068c0448d6f1725022659681a30112324c1c3819503de1a0c5608275023e0b5c32f8c9881130dec2818661048e201c64c8383079e022433c873c81470054023847d014602ec05b8409017e064c0cb80c9034607bc1c88b34817f0bec48181da816f11f405b80bb8fea2e6205bc50306f6091c403843f074e0f0c1e0811d0a5a14a4255819909821d42051c2fb002a011c23e80b70146240c64e40a38176028c17d80bf04b2063c4818b2f148a068c0f383671a5102fe17d80130d8e0b2a05dcd7b165e068c25586010326065429c81ef0eea36ba05bc01508fa1ce406f8195095607bc09b8631028e063465240b584ea063a051cd7b158501e664781e71921011e05c8047002a31f400788091901011e05c8079002a003c64580471935003e1e682310aa20adc1ba800e808f12dc00a8079014611f417483cd0462291464e89d7016e02d41978ac3008e165464f8737067a0b8c01d858912d619d205bc2e9079a0bc411884b70f6e195414a8333058625bc5ca84710021028e0d180df056e2cba03cc0b900f2005405188091919028e00a80b70f6e202405140b7869a0ba41e68231096e00544048c91014604c432a8b91052a11c4161896f002102d62a88267148a2cbc5f581a308fa34a42d18c9c814711f4647404184620564020407b814601ec05a8097003603e457184830f421be456f822115b5028e00d8021016a01ec04b801b052e1e8405187070eca33aa05ac01b00d2296c00d806913da01ec00d806902321d846b5822d15b902ce36682bb014f0dfc413407b80f6006a03fc00100d21c1c63240738e0e000200dc07f003601ca03fc01b15b201fc053880915b9029e00082b7030901fe00d800115b2025c5718adb00fe211456e407f8612140c00087a101962b7a039c0f90001012623e80008037006c059804919a601cc4f4811905d225546b58cd480e7025c66c8cd113d2046418382f10f4204143848cd48093012431b880900e5012602480730f42337404b87a1108a33aa039c7a119c5012604b804900e601fc6708a59027a04a40688147023e098c2e0407f809201cc04b801300fe30241c386cf06a901fe03f830680e701cc0708baa80e7025c0538119108a09fc5d94049812e339c058804914b604f4097807309a6300a024c481175a070c13f8115009102ce00d8125188e019c01f8c4a816313e425284810161027e18382f1013e1672058c3b509ce0e7a043c08104f901ce31982628027034c009401b80e60adc4038247087e0dec28180870016025c00d840d01ee189c056c4250a5214bc2a4885a80370dec2818379003602a61618547023a14a42968583097606b40f184a2810f091c1c1837b010e063c054809701ee0abc14f8a57025e3362054cb1d146631240d281e718a1021e4038247087e140c04383b5074d006e21f8061074e006c340407380e602b4027847d09520ba4676804b017e02a41368c06815b013c02580c480e702c40568097024a11f46768a5f19ae2d2c4f8881f02322ec40978d6b031e33a40408072816302b4065847d19d21a544f840ad801619146248c4700162c740928c51138a207c0558b8114660204039818f1b4a0232043c5bd01a6021c1f5869b06ae08aa055c0cb001502a6132800a814f27cc4f681c71365029606180c0814733743838cd0812712bc04987e712aa036c211864101c9027e16c868680ff0bc4272807f027e112422c8010812b0e0c68b4093863a25543f3801b041d02460fe83df085a0c1a039c0d304fa01cc1ad826304be09e2040c1ed0d7a02dc058407d837a) (ReplayFast.packedGroup 6 0x275a02ac809008e015400a8b2b01ee064c42981b701ba02d202ac04704ae12045f38b2b00aa11f400f871d0031007e0838c9f021200340858c91019a011400f8b9b021a004c5f8410b8216042608484cb1012327a085c10b0019032600480c8801f01a4007411580220b5a089c7e500f5044600a81c88207040c03d410f80d60062086c60d05e209ac6d38c90819b041c64f801f05fa24b4498860d059618046a68a4913b20f441ec83850c7e13d4158845504a20332083c06b020e006200fc38906aa0f3c1a6806d001a1b1c1c385bb0e9218041788ca3003e0112085c3bf190d04260fc8c90820f11f461b40eb8646031a074c0091859039e00087e70015032e00081ef03fa364c61f40c199b6068c5ac40b7987a02dc61c40ab975a01a45d4407180d201c4640403d836a00f2051c06b0041021e0108c2c80a71bc40314011810e11f40438015054e014c00680ab077e0044051807d1916011c6398079165502ae043801500a600442538c7d0e8a0082051c08700a600543788020810f014c0088015185a028c0634053802201f415380970156014c005839702a9014e04b80e70bba03ac37880970022014c26f8b1e80a701f400886f1012e039c02984df18b1014e04e807f00a61a241c1832b010e2e0a03fc07f18a902ae04b8c530116028e37884de802300440738297012e002c2ee807d0146120405580ad870e0302055c6f1012e2c8c3428c6681470a5c00dc01b1871004600a80ab0032079c1b3864d002a02ac00c817b03ce0df403e86f101460a9c00682971902326c5978c770346043c6b78045172a034c1f8801107fa087a055c47d0147005403e82970002005c02586f10162006458c80811a5a09f45be407d802a01ac034864501d2002a035c06b056e028c00a807d015231fa03ec0ad05b21854403406b815a0b6415b82470706028c281837b002a02ac03580cb059200345d08b3900fa277a065c3cf06c501ae0558015015a0b6415b82470146032c2a6850307320e4c403862703ba0f3c206806b00020b242d5800c8157032c0fe80fd0a0601a405540ad848e0dec14a88070a060b04056855a815301ec65440a3814602a207fc58919a902a6281837b00d2201c1b0843f01520e9a07ac4ab0b06170a065c01501ea032c15b800c819703d433080691922140c39c80cb194503de59581a318f903d603480f5012e191400540f580d203d466c806901ea316c2cd8b5681eb0dec07a824712160a5207ac37b0a0602a41b182ed0d2e091a044cc81008e088404440f381ae0062077c07b18f903ae03d8c3881d3025c01040d788fa012a03cc989003207bc0fe8c9100f2361c1b38982804311f400ccc35004232840748c7b003219146428163194900660108ca1193a03a463d80d7008a18dc00680eb191e13e404f8ca510a2321405882d9166606c406f83870c9a0b24523836906d61eec1ec813d066e0062075c0210e0e328206bc0211942035c00682211012323a06bc021194213e41a480ee8043291c0798c8f01ae00340748c7b186a0674010804481af03cc64780d701d6008c64e40f381ae03ac64e863b01db202400640eb986a291c0348c8f01d2132c00682fb18f6035c09787df1949035e06b8b9917de03ac153800d0fea323c1df8c8481d7329406b8b9901d632740768c8f090607e437c800c81db1d241d4800c81d701a42658c8f0fea003206bc0d7186a03a463d8045033a291a06bcbef186a13340748c7b148e1bd40f7897304de09ec0ba80d681d303ac61a8c8501e632740348c8f01d2003407680451666037c42981930c022e640db808105b503ce0768045190a03a400683bf01df1bcc64740ed990a2ccc61a89890b92011a075c047186903a661a804701d2327432283f281d30f340fc82f11206323a053c47d002d0036617800d1926029c28186a0814f30bc05380e90d41029e6178c750f021204023400d985e1a84053800d023d029e5218c2f01d231d40538c9918fe12fc596400d985e03a463a8047001a00fc644400d8e5e13e42e28d750a92048c139800c81d331fc521813d025607bc0788c99009b0134388857d05da03ca062c48d0a361af2053c6f10189018e02380c68097001c61640458096018c0758ac3008a2b2437884a70e8a2afc6d48902808b01140318ac101d62b0c4228abe808b018c0228ac080c703ac561806310122afa031c049008200b2025c049005901161df8abc805b00040028ac7008a012c5748999023223fc083814700c608940168ad509560eec5704063836e0b14178817d0542020416d8062809701140008005158e025c57f806909061be457b404595e2029c57b84a901d2012c02240a7814e2bfc0738005158d029e2a6834d01da03bc56a84b7008b07e417483cd008a0cfc05340ef80122b1c000807b03fa1bd450a40ed8a9a012a075c00101d611f415b8ac681d703ac0248ac681d7140c5608069157e201c1e78d1101962b12074c5ff01ce012456386f1158a01a455f837b0e72176456040e7812e0002072cc93012e317206ec3cd05d201b418583ef0dba1b2414a82050e09036e06b818b0f29035e3b5893f0f2903463a08cda819f13b40d640279b06097401340c9808e30ca063c09d186503160238c2e8187002461440b7963602dc61f80c30706091c3428c428187001c24080c1837e))) (q (q (ReplayFast.packedGroup 6 0x3c451040398066112c32f8b28804700840198c7117ca04bc51f4021803e008c00680390041008e01982c5031e01346388023005d013601983bf005600bc23e80190de235ec63c404b804e083c231845b03990116404802a8073013c0198044805f00ac01780ed007101161748613009a08543be402f805e00e6013803199022cbc23e81a3131200643c78030805f0114017844b01fa00e45104045947e00be015802f027a0b1437a8579031e00e60fe8070805f11f400c802f0dea00c6018801e805f0bbc04f8c828057009c01c8009005600bc63985090096322c595807901dd00e60138009005e021a018c1ef009900be017803918b600c4378800a806300bc0184039804e00bc0158c3b0072315403d800b0902024201cc02f0072314a017c051005e040c04b804480a3009c0158a4d0012290403d8a35012e29a40fe8989142d012e01380e8807300bc01c804b0c6e002a025c039009e01ec015804b03fa181c027847d01aa33f2025c02700f6014408c870108fa1bd4225803914ce289c50f80d300ca012c06c824080a3013c022c0bb13f500e6000804f00f603e404d8aea805f00ac0808c3b166e166c01c402b80a200cc01580350b36009c015803300a200d40078097008a336466a8cd107be12ac07f873b11b62ea456c8a57005e004c0b3818f010a02f42cb80af0e490146019802b00aa014404b8cd9008a014c66889e902320c1c3e2810480ab00cc3a3802a80a7012c1e682e9046a1b72028c027006600ac04b805e805700ac0194045804e00cc62a8b510b36334a01ec02713da00f44f589e9108a271404b89f2807b009c022807b005a00f440489e0808b00544e9403d93ba00b60fa800e800b00140224027802a00f401680270e8e01ea013c02d00d6009c3a38758807b028c016c01500fa132c028806900d600f462d802d163e147c62c405180d601f4013806900a202dc00d86d703950146035807d003e30ac01680df0f1d012600087e700cd010603d8c2a807b009c034803981de329a016c02700d230a405b8c3a804f00cc01387470081009e029806b007a33a452f803900a200b417e84ab13e200ec0148147004e04da01ec0330082025c029806b19da00b427d8050805b00f4029806b005900f6255803c805f04cc09b88e501b60264017403d807a0eec019403d80720b1402a818f00a60144024803d00d62ec467480950221015602080530066014404b8039007a01ac676843d19d1014e23e804080a300cc020874700d601a42d88040809300cc020803900d2012413b805108fa01ac66b87f519d101460708032809300cc02080fb04fd01060008041007a001a020c069188e00040058b1f1b2607bc035867318b100e601c8033009e0174007803980d600e420780330e8e00e601c8007000200f66c9816b004d00e603484cb18a611f40358cf0806f01a40288ce2801f12dc00780390001003e01b82530082003c01e85b108fa2024672403d806e00f4024804b85d2016a024c6d10482117c1fd8d42807b003c024803d0d19012625b8033009e160407a80a4807b003c27f8049006a00dc1298041079a08c4174865505e20e7c14a82af092a14c40cc80cf007a079403b829d14ae2ffc4f4805717510126019804f001e0d2c03640478e8e00ca020c69f006500de0fc8035006e01042cd803280831d540194037808200cc0078809006d01060208035096e068c1e6823105d20cbc39b82e3067a130c263852102720e2c25140418066013c07140398b4e002a01ac039006a20240508041168626944198032808307e401cc033014200e44d38833168900d601c803516b200cc34f8b46807300d4050803916c20104019809716ca2d4417d8333160a0b145a3870b02922a1c0098b128083073c5a340398066028423e80390082011c1268032808f0f7c5a58d7b0e76236c5a18b0301662a02020c033012e02fc6bd8b56807300e45a983bf169100e601980a1012e2da41628035052e1bcc5448da70c92063c0098b06806b028423e8033014201ac4d68833169500ce019800900d2095c023800a806701240198053003d00ce0258035007200340208083008a0f7c16582ef06a60bc41b3868705b20a5406484b102d60b9c019404b806a3204020829700c6005c59781a3032606dc0ed8081016201da024c019009200d405340498092010414b80f280930124010800117a2364c0f78039001a0f845178d39163101260108039001a010414b804b000217740b5835d003e036c1ef8d2716f90106024803900aa063c006802300810156020805501d6000202ac05500e3004400f4055807200340208049008e120437c4049808200e4038800c808300e40068035191601045f383e1165629040438d3903de045400f84bf18f901065958039001a00d46458011185a007c63e804707be0b2c178898903de149c272402789020edc0134035808212c4044805508ee01240b580c7085200d427840c7811201046c9816b064a02d64948d8281131914020404980aa140c024801880ab1234020c10f00d2035a01cc041002a132c6408041002a132c00b8047011207d4022803905590106020834d0011010605a805508fa0064020880918f9015605a804703ea01141108054816b00040fa80c680ab11f400c8039802a011c378806b00aa0f3401c8a450432) (ReplayFast.packedGroup 5 0x1aa456d84e906aa0aec66e83830d65003e013800d0012000c0198097005a003c670828307061eac068802a801f0034004860d05e2000c0198097005a1aa4007826b0055003e69b8009804e003400180330012312c5a38a5b012e003c36784ab13da34e40f78137028e23fa007c0270012000c625800f08fa014c6724009804e000c019800d011e002402784b7017200ac17483cd014a0bc42088967104d0026013800d000600cc00d852b00122c8c0aa8a3918d2032c046401b804e000c019800d020231740728d0301820e3200cc765017d003601380190036300c013800d0006312c23e8ce5003e00ac0108cdb00a6003a010c02713da2b7452d802705fa000c0198c4b012e11ac01d8ce3005212c4012401f804e000c0198c4b13da04640068add012e0a5c05c801f14b600ec255826b05e2113c014814702a604dc05a8036803f000c019827f0155003601380030066312c01689ed023211f4672801f052e0c8c13583210622056413f800d0155007e01380030066312c4f6802d012e2d1c015881f00262eb200dc009004e000c01981bf003200040aa86231b25006600c80030172011200cc027000600cc00c801b012e007c01a80210056063c011801d007a20440098d7b175d008e013800300560e1c0198ce119ba1a0c56d801300dd008600f80190036120c011847d000600d401989eb19be12ac28782bb090620445d5800d082e0aa4155837f0a36111c15e8060803f006400d80030066120400f8023168a27ac23e881119be2eac15d841703a20082011c0030066025c37c8003017e00ca010c0c5104e016200fc03f005500761c380030066025c300892b15c5006e0018001013a2f540168c4d1892120425885dd0646364c0b58c51005607bc1ef801d1205006600180090066027400c8075001500660198001037e12c4240832302d600ac1c387908013011c001c0270006002461f4003804e002400c80c3004e00ac004801b016e0004001804301ce0f3c0498d2716fd006600480190012027200cc07318810026013801f0012001400c80210056008c24186f91672166c0544023804e002400280210056025c05f4021804e00240028019003e025c3a38387196224ac054401f8062006601380090f3e0012006c2bb0906105c13588270436113c0b4832c800b11f400c802f0042004400f80230072001402580d50019012e01982c507be1d940158d27171a0c1c178804a80730084008801f004600c400687650de600aa018c1f9008900be0108011003e00bc01880230eca0032018c1f9005d008e01380228043009c0108023806600c463b402180660084011803917c6)) (q (ReplayFast.packedGroup 3 0xa5c007800b1646207c0898011170d002e003800b001a12040564011831e0044009400f800218dc003400d802a27040138017070e005447388e906aa0d4414f82a1082610d41d982b1163217f46d1847e8017000c00a804080130494001c00300660064000800f0012002c69f8d928013000c0198019013a00040078009001a0c8c295811b006a12fc51d4019800600cc3a3800f80120034001800f000200b404e8c49189a0c8c6d3802a801f00240018033012e003c00d8019003a00aa00cc00900060064019401b803600ac0048809001a002400d802b000600cc04b81728037000c019800f012e003400480b913d6) (ReplayFast.packedGroup 2 0x100061d1c0024003800a01ec0014005802a0014000c027000e00ac000809d09061c1c15d87ab04d601fc3d4838305e2217c0454007804e0024003800b1396267c1c38689139e1bc44e8892b06aa27241e780488017000c013800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25573 : (runProg 6 (evenMask 217) (s25573,get4 s25573 0) p25573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h59 h66 h74 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s25573 := ⟨⟨⟨⟨⟨⟨Z158,Z5751,Z158,Z158⟩,⟨Z1486,(R Z6865 u68 68),Z1486,Z1486⟩,⟨Z2339,(R Z7436 u89 89),Z2339,Z2339⟩,Z3760⟩,⟨⟨Z569,Z6144,Z569,Z569⟩,⟨(R u96 Z1653 96),(R (R Z7042 u74 74) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7581 u89 89),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z4878⟩,⟨⟨Z936,(R Z6375 u82 82),Z936,Z936⟩,⟨Z1993,(R (R Z7174 u74 74) u82 82),Z1993,Z1993⟩,⟨(R u113 Z2924 113),Z7800,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z5125⟩,⟨⟨(R u32 Z1215 32),Z6640,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2185 u74 74),(R (R Z7309 u82 82) u89 89),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u118 Z3201 118),Z5484⟩⟩,⟨⟨⟨Z310,Z5872,Z310,Z310⟩,⟨(R u32 Z1520 32),(R Z6933 u70 70),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2375 112),Z7473,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3862⟩,⟨⟨Z660,(R Z6222 u74 74),Z660,Z660⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7074,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7627,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z4938⟩,⟨⟨(R u116 Z1024 116),Z6420,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2021,(R (R Z7207 u74 74) u82 82),Z2021,Z2021⟩,Z2984,Z5184⟩,⟨⟨Z1313,(R (R Z6752 u68 68) u74 74),Z1313,Z1313⟩,⟨Z2237,Z7335,Z2237,Z2237⟩,(R u48 (R u32 Z3274 32) 48),Z5563⟩⟩,⟨⟨⟨Z366,(R Z6014 u68 68),Z366,Z366⟩,⟨(R u96 Z1560 96),(R Z6962 u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R Z7508 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4744⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z6280,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7099,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u118 Z2780 118),Z7664,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z5056⟩,⟨⟨(R u118 Z1125 118),Z6466,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u112 Z2065 112),(R Z7237 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R u59 (R (R Z3025 u51 51) u57 57) 59) u187 187),Z5241⟩,⟨⟨(R u59 Z1376 59),(R (R Z6793 u68 68) u82 82),(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R u112 Z2273 112),Z7373,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3439,Z5655⟩⟩,⟨⟨⟨Z519,(R Z6076 u70 70),Z519,Z519⟩,⟨(R u96 Z1604 96),(R (R Z6991 u70 70) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R Z7543 u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4779⟩,⟨⟨Z774,Z6338,Z774,Z774⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7125 u89 89),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2823,(R Z7711 u89 89),Z2823,Z2823⟩,Z5077⟩,⟨⟨Z1185,Z6570,Z1185,Z1185⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7274 u74 74),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3134,Z5298⟩,⟨⟨(R u96 Z1446 96),(R Z6822 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2313,(R Z7410 u82 82),Z2313,Z2313⟩,Z3619,Z5704⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5827,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1501,(R Z6882 u68 68),Z1501,Z1501⟩,⟨Z2343,(R Z7443 u89 89),Z2343,Z2343⟩,Z3764⟩,⟨⟨(R Z614 u74 74),Z6168,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1657 96),(R Z7049 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2614 113),Z7597,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4903⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6388 u82 82),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2004,(R Z7185 u74 74),Z2004,Z2004⟩,⟨Z2946,Z7816,Z2946,Z2946⟩,Z5139⟩,⟨⟨(R u96 Z1238 96),Z6692,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R Z7316 u82 82),Z2204,Z2204⟩,(R u59 Z3222 59),Z5524⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R Z5964 u68 68) u74 74),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1531 32),(R Z6938 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),(R Z7489 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3875⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6238 u82 82),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1814 u67 67) u97 97),Z7081,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7635 u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4969⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6436,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2025,(R Z7215 u74 74),Z2025,Z2025⟩,(R Z2993 u114 114),Z5192⟩,⟨⟨Z1327,(R (R Z6757 u68 68) u74 74),Z1327,Z1327⟩,⟨(R Z2241 u123 123),(R Z7344 u89 89),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u112 (R u96 Z3300 96) 112),Z5580⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z6038 u70 70),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1576 32),(R Z6970 u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2433 112),(R (R Z7514 u82 82) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4753⟩,⟨⟨Z739,(R Z6294 u82 82),Z739,Z739⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7106,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7672,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z5061⟩,⟨⟨Z1149,Z6492,Z1149,Z1149⟩,⟨(R u112 Z2074 112),(R (R Z7244 u74 74) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u116 Z3093 116),Z5259⟩,⟨⟨(R (R Z1408 u89 89) u123 123),(R (R Z6798 u68 68) u82 82),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2281 112),Z7382,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3465,Z5661⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z6110,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1608 96),(R Z7008 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R Z7551 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4807⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6351 u82 82),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z7142,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2835,(R Z7727 u89 89),Z2835,Z2835⟩,Z5092⟩,⟨⟨Z1189,Z6586,Z1189,Z1189⟩,⟨Z2140,(R Z7289 u74 74),Z2140,Z2140⟩,Z3150,Z5306⟩,⟨⟨(R u96 Z1456 96),(R (R Z6830 u68 68) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2326,Z7415,Z2326,Z2326⟩,Z3675,Z5712⟩⟩⟩,⟨⟨⟨⟨Z263,Z5836,Z263,Z263⟩,⟨Z1508,(R Z6892 u70 70),Z1508,Z1508⟩,⟨Z2347,Z7458,Z2347,Z2347⟩,Z3827⟩,⟨⟨Z621,(R Z6182 u74 74),Z621,Z621⟩,⟨(R u98 (R u66 Z1753 66) 98),Z7059,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u116 Z2662 116),Z7604,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z4910⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6400 u82 82),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2010,(R Z7194 u74 74),Z2010,Z2010⟩,(R u50 Z2961 50),Z5145⟩,⟨⟨Z1255,Z6708,Z1255,Z1255⟩,⟨Z2217,Z7323,Z2217,Z2217⟩,Z3235,Z5534⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z5982 u68 68),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z6947 u70 70) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2390 112),(R Z7494 u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3881⟩,⟨⟨Z677,Z6248,Z677,Z677⟩,⟨Z1825,(R Z7086 u82 82),Z1825,Z1825⟩,⟨(R u113 Z2720 113),(R Z7642 u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4989⟩,⟨⟨Z1083,Z6447,Z1083,Z1083⟩,⟨Z2029,(R Z7223 u74 74),Z2029,Z2029⟩,(R Z2998 u114 114),Z5212⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6765 u68 68) u82 82),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2249 48),(R Z7350 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3331,Z5597⟩⟩,⟨⟨⟨Z472,(R Z6053 u70 70),Z472,Z472⟩,⟨(R u32 Z1580 32),(R Z6975 u70 70),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2437 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4760⟩,⟨⟨Z749,Z6304,Z749,Z749⟩,⟨(R (R Z1919 u69 69) u97 97),Z7111,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2796,(R Z7697 u89 89),Z2796,Z2796⟩,Z5066⟩,⟨⟨Z1164,(R Z6504 u89 89),Z1164,Z1164⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7258 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3109,Z5265⟩,⟨⟨(R (R Z1412 u89 89) u123 123),(R (R Z6805 u68 68) u82 82),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2300,(R Z7398 u82 82),Z2300,Z2300⟩,Z3564,Z5684⟩⟩,⟨⟨⟨Z557,Z6122,Z557,Z557⟩,⟨(R u96 Z1644 96),(R Z7018 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z7567 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4821⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6358 u82 82) u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1977,Z7149,Z1977,Z1977⟩,⟨Z2839,Z7773,Z2839,Z2839⟩,Z5100⟩,⟨⟨Z1193,Z6598,Z1193,Z1193⟩,⟨Z2159,(R Z7296 u89 89),Z2159,Z2159⟩,Z3156,Z5368⟩,⟨⟨Z1471,(R (R Z6836 u68 68) u89 89),Z1471,Z1471⟩,⟨Z2331,Z7422,Z2331,Z2331⟩,Z3712,Z5731⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5859,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R Z1515 u89 89),(R Z6917 u70 70),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2352 48),Z7465,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3832⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R Z6198 u74 74),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1770,(R Z7068 u82 82),Z1770,Z1770⟩,⟨(R u116 Z2674 116),Z7611,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4926⟩,⟨⟨Z992,(R Z6408 u89 89),Z992,Z992⟩,⟨Z2017,(R (R Z7202 u74 74) u82 82),Z2017,Z2017⟩,Z2973,Z5160⟩,⟨⟨Z1307,(R Z6745 u68 68),Z1307,Z1307⟩,⟨Z2228,Z7329,Z2228,Z2228⟩,(R Z3260 u123 123),Z5540⟩⟩,⟨⟨⟨Z353,(R Z6001 u68 68),Z353,Z353⟩,⟨(R u96 Z1556 96),(R (R Z6952 u70 70) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R (R Z7501 u82 82) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4737⟩,⟨⟨Z681,Z6262,Z681,Z681⟩,⟨(R u98 Z1846 98),(R Z7092 u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 Z2768 118),Z7657,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z5007⟩,⟨⟨Z1095,Z6458,Z1095,Z1095⟩,⟨(R u48 Z2050 48),(R Z7230 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u59 Z3018 59),Z5230⟩,⟨⟨(R u59 Z1364 59),(R Z6785 u68 68),(R u59 Z1364 59),(R u59 Z1364 59)⟩,⟨(R u48 Z2259 48),Z7366,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3339,Z5636⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6068 u70 70),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1600 96),(R (R Z6984 u70 70) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z7536 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4769⟩,⟨⟨Z767,Z6318,Z767,Z767⟩,⟨Z1924,(R Z7119 u89 89),Z1924,Z1924⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7704 u89 89),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5071⟩,⟨⟨Z1177,(R Z6522 u89 89),Z1177,Z1177⟩,⟨Z2112,(R Z7265 u74 74),Z2112,Z2112⟩,(R (R (R Z3127 u53 53) u57 57) u189 189),Z5280⟩,⟨⟨(R u32 Z1432 32),(R Z6817 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2306,(R Z7403 u82 82),Z2306,Z2306⟩,Z3615,Z5694⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z6134,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R Z7033 u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),Z7574,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4854⟩,⟨⟨(R u50 Z896 50),(R Z6370 u82 82),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1988,Z7157,Z1988,Z1988⟩,⟨(R u118 (R u116 Z2867 116) 118),Z7791,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z5116⟩,⟨⟨Z1198,Z6616,Z1198,Z1198⟩,⟨Z2168,Z7304,Z2168,Z2168⟩,(R Z3180 u54 54),Z5430⟩,⟨⟨Z1479,(R Z6853 u68 68),Z1479,Z1479⟩,⟨Z2335,Z7427,Z2335,Z2335⟩,Z3738,Z5743⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5788,Z159,Z159⟩,⟨Z1489,(R Z6866 u68 68),Z1489,Z1489⟩,⟨Z2340,(R Z7437 u89 89),Z2340,Z2340⟩,Z3761⟩,⟨⟨Z588,Z6154,Z588,Z588⟩,⟨(R u96 Z1654 96),(R Z7044 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7584 u89 89),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z4882⟩,⟨⟨Z941,(R Z6376 u82 82),Z941,Z941⟩,⟨Z1995,(R (R Z7177 u74 74) u89 89),Z1995,Z1995⟩,⟨(R u113 Z2927 113),Z7802,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5126⟩,⟨⟨(R u32 Z1221 32),Z6642,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7311 u82 82),Z2189,Z2189⟩,(R u118 Z3202 118),Z5486⟩⟩,⟨⟨⟨Z320,(R Z5879 u70 70),Z320,Z320⟩,⟨(R u32 Z1521 32),(R Z6934 u70 70),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2376 112),Z7483,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3863⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6224 u74 74),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1796,Z7075,Z1796,Z1796⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7629,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4939⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z6422,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2022,(R (R Z7208 u74 74) u82 82),Z2022,Z2022⟩,Z2985,Z5185⟩,⟨⟨Z1315,(R (R (R Z6753 u68 68) u74 74) u89 89),Z1315,Z1315⟩,⟨(R Z2238 u123 123),Z7336,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u48 (R u32 Z3280 32) 48),Z5565⟩⟩,⟨⟨⟨Z377,(R Z6026 u68 68),Z377,Z377⟩,⟨(R u96 Z1561 96),(R Z6963 u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),(R Z7509 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4745⟩,⟨⟨Z724,Z6282,Z724,Z724⟩,⟨(R u116 (R u98 Z1858 98) 116),Z7100,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7666,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z5057⟩,⟨⟨(R u118 Z1130 118),Z6467,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u112 Z2067 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3052,Z5242⟩,⟨⟨(R u59 Z1380 59),(R (R Z6794 u68 68) u82 82),(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u112 Z2274 112),Z7374,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3452,Z5657⟩⟩,⟨⟨⟨Z522,(R Z6098 u70 70),Z522,Z522⟩,⟨(R u96 Z1605 96),(R Z7002 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),(R Z7545 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4785⟩,⟨⟨Z775,Z6346,Z775,Z775⟩,⟨(R u98 Z1951 98),(R Z7127 u89 89),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2831,(R Z7714 u89 89),Z2831,Z2831⟩,Z5083⟩,⟨⟨Z1186,Z6572,Z1186,Z1186⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7275 u74 74),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3137,Z5303⟩,⟨⟨(R u96 Z1450 96),(R Z6825 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,Z7411,Z2314,Z2314⟩,Z3620,Z5705⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5830,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1502,(R Z6886 u70 70),Z1502,Z1502⟩,⟨Z2344,Z7453,Z2344,Z2344⟩,Z3776⟩,⟨⟨(R Z616 u68 68),(R Z6170 u74 74),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1658 96),(R Z7050 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),Z7598,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4904⟩,⟨⟨Z967,(R Z6390 u82 82),Z967,Z967⟩,⟨Z2006,(R (R Z7188 u74 74) u82 82),Z2006,Z2006⟩,⟨(R u50 Z2957 50),Z7827,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z5141⟩,⟨⟨(R u96 Z1241 96),Z6700,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u59 Z2205 59),(R Z7319 u82 82),(R u59 Z2205 59),(R u59 Z2205 59)⟩,(R u59 Z3223 59),Z5526⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R Z5966 u68 68),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1532 32),(R Z6943 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),(R (R Z7490 u82 82) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3877⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6242,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7082 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7636 u89 89),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4979⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6440,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2026,(R Z7218 u74 74),Z2026,Z2026⟩,(R Z2994 u114 114),Z5203⟩,⟨⟨Z1330,(R (R Z6760 u68 68) u74 74),Z1330,Z1330⟩,⟨(R u48 Z2243 48),(R Z7345 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5585⟩⟩,⟨⟨⟨(R Z404 u68 68),(R Z6040 u70 70),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1577 32),(R (R Z6971 u70 70) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2434 112),(R (R Z7515 u82 82) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4754⟩,⟨⟨Z740,Z6298,Z740,Z740⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7107 u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7682,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z5062⟩,⟨⟨Z1160,(R Z6498 u89 89),Z1160,Z1160⟩,⟨(R u112 Z2076 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3101 u123 123),Z5261⟩,⟨⟨(R (R Z1409 u89 89) u123 123),(R (R Z6799 u68 68) u82 82),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2286 112),Z7392,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3467,Z5671⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z6114 u82 82),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1629 32),(R Z7009 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),(R Z7561 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4814⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6353 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u118 Z1958 118),Z7144,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2836,(R Z7729 u89 89),Z2836,Z2836⟩,Z5094⟩,⟨⟨Z1190,Z6588,Z1190,Z1190⟩,⟨Z2143,(R Z7291 u74 74),Z2143,Z2143⟩,Z3152,Z5309⟩,⟨⟨(R u96 Z1457 96),(R (R Z6831 u68 68) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2328,Z7416,Z2328,Z2328⟩,Z3680,Z5720⟩⟩⟩,⟨⟨⟨⟨Z267,Z5837,Z267,Z267⟩,⟨Z1512,(R Z6894 u70 70),Z1512,Z1512⟩,⟨(R u48 Z2349 48),Z7460,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3829⟩,⟨⟨Z622,(R Z6184 u74 74),Z622,Z622⟩,⟨(R u98 (R u66 Z1756 66) 98),Z7060,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u116 Z2664 116),Z7605,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z4912⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6402,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2014,(R Z7195 u74 74),Z2014,Z2014⟩,Z2962,Z5146⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z6716 u68 68) u70 70),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2219,Z7324,Z2219,Z2219⟩,Z3251,Z5537⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z5986 u68 68) u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2402 48),(R Z7497 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3885⟩,⟨⟨Z678,(R Z6250 u89 89),Z678,Z678⟩,⟨Z1827,(R Z7087 u82 82),Z1827,Z1827⟩,⟨(R u113 Z2724 113),Z7652,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4994⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6448,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u48 Z2038 48),(R Z7224 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u59 Z3005 59),Z5213⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z6768 u68 68) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2253 48),(R Z7352 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3333,Z5601⟩⟩,⟨⟨⟨Z475,(R Z6054 u70 70),Z475,Z475⟩,⟨(R u32 Z1581 32),(R Z6979 u70 70),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2457 48),(R Z7531 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4761⟩,⟨⟨Z761,(R Z6306 u89 89),Z761,Z761⟩,⟨(R (R Z1920 u69 69) u97 97),Z7114,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2797,(R Z7698 u89 89),Z2797,Z2797⟩,Z5068⟩,⟨⟨Z1167,(R Z6506 u89 89),Z1167,Z1167⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7261 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3115,Z5266⟩,⟨⟨(R u32 Z1425 32),(R (R Z6807 u68 68) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2302,(R Z7399 u82 82),Z2302,Z2302⟩,Z3589,Z5686⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z6124,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),(R Z7019 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),Z7569,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4831⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6359 u82 82) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1978,Z7151,Z1978,Z1978⟩,⟨Z2840,Z7775,Z2840,Z2840⟩,Z5107⟩,⟨⟨Z1195,Z6600,Z1195,Z1195⟩,⟨(R Z2162 u34 34),Z7298,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3157,Z5396⟩,⟨⟨Z1473,(R (R Z6838 u68 68) u89 89),Z1473,Z1473⟩,⟨Z2332,(R Z7423 u89 89),Z2332,Z2332⟩,Z3713,Z5733⟩⟩⟩,⟨⟨⟨⟨Z300,Z5867,Z300,Z300⟩,⟨Z1516,(R Z6919 u70 70),Z1516,Z1516⟩,⟨(R u48 Z2359 48),Z7467,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3859⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6202 u74 74),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z7070,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7614,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z4929⟩,⟨⟨Z995,Z6414,Z995,Z995⟩,⟨Z2018,(R (R Z7203 u74 74) u82 82),Z2018,Z2018⟩,Z2975,Z5173⟩,⟨⟨Z1309,(R (R Z6748 u68 68) u74 74),Z1309,Z1309⟩,⟨Z2230,Z7331,Z2230,Z2230⟩,Z3261,Z5541⟩⟩,⟨⟨⟨Z354,(R Z6002 u68 68),Z354,Z354⟩,⟨(R u96 Z1557 96),(R (R Z6955 u70 70) u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R Z7503 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4738⟩,⟨⟨Z695,Z6266,Z695,Z695⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z7094 u82 82),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u118 Z2774 118),Z7659,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z5030⟩,⟨⟨Z1100,Z6459,Z1100,Z1100⟩,⟨(R u112 Z2058 112),(R Z7231 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R u59 (R (R Z3020 u51 51) u57 57) 59) u187 187),Z5235⟩,⟨⟨Z1372,(R Z6789 u68 68),Z1372,Z1372⟩,⟨(R u48 Z2260 48),Z7367,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3397,Z5639⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6070 u70 70),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1601 96),(R (R Z6985 u70 70) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R Z7538 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4773⟩,⟨⟨Z768,Z6320,Z768,Z768⟩,⟨Z1928,(R Z7120 u89 89),Z1928,Z1928⟩,⟨(R (R Z2811 u53 53) u183 183),(R Z7705 u89 89),(R (R Z2811 u53 53) u183 183),(R (R Z2811 u53 53) u183 183)⟩,Z5072⟩,⟨⟨Z1178,(R Z6524 u89 89),Z1178,Z1178⟩,⟨Z2121,(R Z7268 u74 74),Z2121,Z2121⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5286⟩,⟨⟨(R u96 Z1440 96),(R (R Z6818 u68 68) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2310,(R Z7404 u82 82),Z2310,Z2310⟩,Z3616,Z5696⟩⟩,⟨⟨⟨Z565,Z6136,Z565,Z565⟩,⟨(R u96 Z1649 96),(R Z7038 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7575,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z4863⟩,⟨⟨(R u50 Z898 50),(R Z6372 u82 82),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1989,Z7167,Z1989,Z1989⟩,⟨(R u116 Z2872 116),Z7793,(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z5119⟩,⟨⟨Z1199,Z6618,Z1199,Z1199⟩,⟨(R u98 Z2170 98),Z7306,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3184 u54 54),Z5454⟩,⟨⟨Z1483,(R Z6855 u68 68),Z1483,Z1483⟩,⟨Z2336,Z7431,Z2336,Z2336⟩,Z3741,Z5744⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5824,Z160,Z160⟩,⟨Z1490,(R Z6868 u68 68),Z1490,Z1490⟩,⟨Z2341,(R Z7440 u89 89),Z2341,Z2341⟩,Z3762⟩,⟨⟨Z591,Z6156,Z591,Z591⟩,⟨(R u96 Z1655 96),(R Z7045 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7585 u89 89),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z4897⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6385 u82 82),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1996,(R Z7181 u74 74),Z1996,Z1996⟩,⟨(R u113 Z2936 113),Z7812,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z5132⟩,⟨⟨(R u96 Z1229 96),Z6644,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2191,(R Z7312 u82 82),Z2191,Z2191⟩,Z3207,Z5487⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R (R Z5956 u68 68) u70 70),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1522 32),(R (R Z6935 u70 70) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2377 112),Z7485,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3873⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6230 u74 74),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1808,Z7078,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7631,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z4957⟩,⟨⟨Z1042,Z6424,Z1042,Z1042⟩,⟨Z2023,(R (R Z7211 u74 74) u82 82),Z2023,Z2023⟩,Z2988,Z5186⟩,⟨⟨Z1316,(R (R Z6755 u68 68) u74 74),Z1316,Z1316⟩,⟨(R Z2239 u123 123),Z7339,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u48 (R u32 Z3283 32) 48),Z5574⟩⟩,⟨⟨⟨Z379,(R Z6030 u70 70),Z379,Z379⟩,⟨(R u32 Z1573 32),(R Z6964 u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2431 112),(R Z7511 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4746⟩,⟨⟨Z735,Z6290,Z735,Z735⟩,⟨Z1871,Z7103,Z1871,Z1871⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7669,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z5058⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z6478,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u112 Z2070 112),(R (R Z7240 u74 74) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3078 u52 52),Z5250⟩,⟨⟨Z1394,(R (R (R Z6795 u68 68) u82 82) u89 89),Z1394,Z1394⟩,⟨(R u112 Z2275 112),Z7376,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3456,Z5658⟩⟩,⟨⟨⟨Z531,(R Z6102 u74 74),Z531,Z531⟩,⟨(R u96 Z1606 96),(R Z7005 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R Z7548 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4799⟩,⟨⟨Z777,Z6348,Z777,Z777⟩,⟨(R u118 Z1953 118),Z7138,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2833,(R Z7715 u89 89),Z2833,Z2833⟩,Z5089⟩,⟨⟨Z1187,Z6574,Z1187,Z1187⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7277 u74 74),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3138,Z5304⟩,⟨⟨(R u96 Z1451 96),(R Z6826 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2315,(R Z7412 u89 89),Z2315,Z2315⟩,Z3656,Z5706⟩⟩⟩,⟨⟨⟨⟨Z261,Z5831,Z261,Z261⟩,⟨Z1506,(R (R Z6887 u70 70) u82 82),Z1506,Z1506⟩,⟨Z2345,Z7454,Z2345,Z2345⟩,Z3778⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z6174 u74 74),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u98 Z1749 98),(R Z7052 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 Z2659 116),Z7601,(R u116 Z2659 116),(R u116 Z2659 116)⟩,Z4906⟩,⟨⟨(R Z984 u81 81),(R Z6392 u82 82),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2007,(R Z7190 u74 74),Z2007,Z2007⟩,⟨Z2958,Z7831,Z2958,Z2958⟩,Z5143⟩,⟨⟨(R u96 Z1244 96),Z6706,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u59 Z2208 59),Z7320,(R u59 Z2208 59),(R u59 Z2208 59)⟩,Z3226,Z5529⟩⟩,⟨⟨⟨Z346,(R Z5978 u68 68),Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z6945 u70 70),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R Z7492 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3878⟩,⟨⟨Z671,Z6244,Z671,Z671⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7083 u82 82),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2718 113),(R Z7639 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4980⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6445,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2027,(R Z7219 u74 74),Z2027,Z2027⟩,(R Z2996 u114 114),Z5208⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6761 u68 68) u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2247 48),(R Z7346 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5586⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R Z6042 u70 70),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1578 32),(R Z6973 u70 70),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R (R Z7518 u82 82) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4755⟩,⟨⟨Z747,Z6300,Z747,Z747⟩,⟨Z1899,Z7109,Z1899,Z1899⟩,⟨Z2787,Z7684,Z2787,Z2787⟩,Z5064⟩,⟨⟨Z1161,(R Z6500 u89 89),Z1161,Z1161⟩,⟨Z2083,(R (R Z7247 u74 74) u89 89),Z2083,Z2083⟩,Z3105,Z5263⟩,⟨⟨(R (R Z1410 u89 89) u123 123),(R (R Z6802 u68 68) u82 82),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u112 Z2287 112),Z7394,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3531,Z5681⟩⟩,⟨⟨⟨Z545,Z6118,Z545,Z545⟩,⟨(R u32 Z1642 32),(R Z7013 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z7563 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4816⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6354 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z7145,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2837,(R Z7731 u89 89),Z2837,Z2837⟩,Z5096⟩,⟨⟨Z1191,Z6590,Z1191,Z1191⟩,⟨Z2146,(R Z7293 u82 82),Z2146,Z2146⟩,Z3153,Z5330⟩,⟨⟨(R u96 Z1458 96),(R (R Z6832 u68 68) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2329,Z7419,Z2329,Z2329⟩,Z3708,Z5727⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5852,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R Z1513 u89 89),(R Z6898 u70 70),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2350 48),Z7461,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3830⟩,⟨⟨Z628,(R Z6185 u74 74),Z628,Z628⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7061,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u116 Z2671 116),Z7608,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4916⟩,⟨⟨Z989,Z6404,Z989,Z989⟩,⟨Z2015,(R Z7199 u74 74),Z2015,Z2015⟩,(R u50 Z2964 50),Z5147⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6724 u68 68) u70 70),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2224,Z7325,Z2224,Z2224⟩,(R Z3258 u123 123),Z5538⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z5994 u68 68),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z6950 u70 70) u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2403 48),(R Z7498 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4733⟩,⟨⟨Z679,(R Z6252 u89 89),Z679,Z679⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z7088 u82 82),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2725 113),Z7653,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4996⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6450 u89 89),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u48 Z2041 48),(R Z7226 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u59 Z3006 59),Z5214⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6781 u68 68),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2254 48),Z7362,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3335,Z5603⟩⟩,⟨⟨⟨Z478,(R (R Z6058 u70 70) u89 89),Z478,Z478⟩,⟨(R u32 Z1582 32),(R Z6981 u70 70),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7532 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4762⟩,⟨⟨Z764,(R Z6308 u89 89),Z764,Z764⟩,⟨(R (R Z1922 u69 69) u97 97),Z7115,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2807,(R Z7701 u89 89),Z2807,Z2807⟩,Z5069⟩,⟨⟨Z1172,(R Z6508 u89 89),Z1172,Z1172⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7262 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3121,Z5267⟩,⟨⟨(R u32 Z1426 32),(R Z6810 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2304,(R (R Z7400 u82 82) u89 89),Z2304,Z2304⟩,Z3595,Z5692⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R Z6126 u89 89),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R Z7021 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2511 113),Z7570,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4837⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6366 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1981,Z7154,Z1981,Z1981⟩,⟨(R Z2865 u52 52),Z7779,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z5111⟩,⟨⟨Z1196,Z6602,Z1196,Z1196⟩,⟨(R u98 Z2164 98),Z7299,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3158,Z5423⟩,⟨⟨Z1476,(R Z6848 u68 68),Z1476,Z1476⟩,⟨Z2333,Z7425,Z2333,Z2333⟩,Z3715,Z5737⟩⟩⟩,⟨⟨⟨⟨Z308,Z5870,Z308,Z308⟩,⟨(R Z1517 u89 89),(R (R Z6921 u70 70) u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2362 48),Z7470,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3860⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6206 u74 74),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z7071 u89 89),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7615,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z4931⟩,⟨⟨Z997,Z6416,Z997,Z997⟩,⟨Z2019,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2019,Z2019⟩,Z2978,Z5178⟩,⟨⟨Z1310,(R (R Z6749 u68 68) u74 74),Z1310,Z1310⟩,⟨Z2233,(R Z7332 u89 89),Z2233,Z2233⟩,(R Z3262 u123 123),Z5560⟩⟩,⟨⟨⟨Z356,(R Z6003 u68 68),Z356,Z356⟩,⟨(R u96 Z1558 96),(R (R Z6958 u70 70) u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R Z7504 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4742⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z6268,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u116 Z1850 116),(R Z7096 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 Z2775 118),Z7660,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z5042⟩,⟨⟨Z1101,Z6460,Z1101,Z1101⟩,⟨(R u112 Z2061 112),(R Z7234 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R u59 (R (R Z3021 u51 51) u57 57) 59) u187 187),Z5236⟩,⟨⟨Z1374,(R Z6790 u68 68),Z1374,Z1374⟩,⟨(R u48 Z2261 48),Z7369,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3433,Z5649⟩⟩,⟨⟨⟨Z512,(R Z6072 u70 70),Z512,Z512⟩,⟨(R u96 Z1602 96),(R (R Z6988 u70 70) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R Z7539 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4775⟩,⟨⟨Z772,Z6334,Z772,Z772⟩,⟨Z1933,(R Z7121 u89 89),Z1933,Z1933⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7708 u89 89),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5073⟩,⟨⟨Z1180,(R Z6530 u89 89),Z1180,Z1180⟩,⟨(R Z2130 u97 97),(R Z7269 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5287⟩,⟨⟨(R u96 Z1444 96),(R Z6820 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2311,(R Z7407 u82 82),Z2311,Z2311⟩,Z3617,Z5697⟩⟩,⟨⟨⟨Z567,Z6140,Z567,Z567⟩,⟨(R u96 Z1650 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7579 u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4868⟩,⟨⟨(R u50 Z901 50),(R Z6373 u82 82),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1990,Z7169,Z1990,Z1990⟩,⟨(R u118 (R u116 Z2878 116) 118),Z7795,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z5120⟩,⟨⟨Z1200,Z6620,Z1200,Z1200⟩,⟨(R u98 Z2176 98),(R Z7307 u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u118 Z3189 118),Z5459⟩,⟨⟨Z1484,(R Z6859 u68 68),Z1484,Z1484⟩,⟨Z2337,Z7433,Z2337,Z2337⟩,Z3758,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5825,Z161,Z161⟩,⟨Z1500,(R Z6880 u68 68),Z1500,Z1500⟩,⟨Z2342,(R Z7441 u89 89),Z2342,Z2342⟩,Z3763⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z6158,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1656 96),(R Z7046 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2613 113),(R Z7587 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4900⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6387 u82 82),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z2001,(R Z7184 u74 74),Z2001,Z2001⟩,⟨(R (R Z2942 u89 89) u123 123),Z7814,(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,Z5137⟩,⟨⟨(R u96 Z1235 96),Z6690,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u59 Z2203 59),(R Z7313 u82 82),(R u59 Z2203 59),(R u59 Z2203 59)⟩,Z3211,Z5521⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z5958 u68 68),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1523 32),(R Z6937 u70 70),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2378 112),Z7487,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3874⟩,⟨⟨(R Z668 u69 69),Z6234,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1813 u67 67) u97 97),Z7079,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7634 u89 89),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z4961⟩,⟨⟨Z1044,Z6434,Z1044,Z1044⟩,⟨Z2024,(R (R Z7214 u74 74) u82 82),Z2024,Z2024⟩,Z2991,Z5189⟩,⟨⟨Z1317,(R (R Z6756 u68 68) u74 74),Z1317,Z1317⟩,⟨(R Z2240 u123 123),Z7340,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u48 (R u32 Z3284 32) 48),Z5576⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R (R Z6034 u70 70) u74 74),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1575 32),(R Z6968 u70 70),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4751⟩,⟨⟨Z737,Z6292,Z737,Z737⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7104,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7670,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z5060⟩,⟨⟨Z1148,Z6480,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u116 Z3092 116),Z5252⟩,⟨⟨Z1403,(R (R Z6797 u68 68) u82 82),Z1403,Z1403⟩,⟨(R u112 Z2279 112),Z7380,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3462,Z5659⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z6106,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1607 96),(R Z7006 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R Z7549 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4805⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6349 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 Z1955 98),Z7141,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2834,(R Z7717 u89 89),Z2834,Z2834⟩,Z5091⟩,⟨⟨Z1188,Z6576,Z1188,Z1188⟩,⟨Z2136,(R Z7287 u74 74),Z2136,Z2136⟩,Z3144,Z5305⟩,⟨⟨(R u96 Z1452 96),(R Z6828 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2318,Z7414,Z2318,Z2318⟩,Z3672,Z5707⟩⟩⟩,⟨⟨⟨⟨Z262,Z5833,Z262,Z262⟩,⟨Z1507,(R (R Z6890 u70 70) u89 89),Z1507,Z1507⟩,⟨Z2346,Z7457,Z2346,Z2346⟩,Z3826⟩,⟨⟨Z618,(R (R Z6178 u74 74) u82 82),Z618,Z618⟩,⟨(R u98 (R u66 Z1751 66) 98),Z7055,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u116 Z2660 116),Z7602,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z4909⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6398 u82 82),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2009,(R Z7193 u74 74),Z2009,Z2009⟩,⟨Z2959,Z7850,Z2959,Z2959⟩,Z5144⟩,⟨⟨(R u96 Z1247 96),Z6707,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u59 Z2209 59),(R Z7321 u89 89),(R u59 Z2209 59),(R u59 Z2209 59)⟩,(R u59 Z3228 59),Z5531⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5981 u68 68),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R (R Z6946 u70 70) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2389 112),(R Z7493 u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3880⟩,⟨⟨Z676,Z6246,Z676,Z676⟩,⟨Z1818,(R (R Z7084 u82 82) u89 89),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7640 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4985⟩,⟨⟨Z1070,Z6446,Z1070,Z1070⟩,⟨Z2028,(R Z7220 u74 74),Z2028,Z2028⟩,(R Z2997 u114 114),Z5211⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6763 u68 68) u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7349 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5592⟩⟩,⟨⟨⟨Z471,(R Z6050 u70 70),Z471,Z471⟩,⟨(R u32 Z1579 32),(R Z6974 u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2436 112),(R (R Z7519 u82 82) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4757⟩,⟨⟨Z748,Z6302,Z748,Z748⟩,⟨(R Z1918 u97 97),Z7110,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2795,Z7686,Z2795,Z2795⟩,Z5065⟩,⟨⟨Z1162,(R Z6502 u89 89),Z1162,Z1162⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7257 u74 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3108,Z5264⟩,⟨⟨(R Z1411 u123 123),(R (R Z6803 u68 68) u82 82),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2295,Z7396,Z2295,Z2295⟩,Z3540,Z5683⟩⟩,⟨⟨⟨Z548,Z6120,Z548,Z548⟩,⟨(R u96 Z1643 96),(R Z7015 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7565 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4817⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6357 u82 82) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7148,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2838,Z7769,Z2838,Z2838⟩,Z5097⟩,⟨⟨Z1192,Z6592,Z1192,Z1192⟩,⟨(R Z2157 u34 34),Z7295,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3155,Z5345⟩,⟨⟨Z1466,(R (R Z6835 u68 68) u89 89),Z1466,Z1466⟩,⟨Z2330,Z7420,Z2330,Z2330⟩,Z3710,Z5730⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5856,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1514 u89 89),(R (R Z6908 u70 70) u74 74),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2351 48),Z7464,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3831⟩,⟨⟨Z634,(R (R Z6190 u74 74) u89 89),Z634,Z634⟩,⟨Z1765,Z7065,Z1765,Z1765⟩,⟨(R u116 Z2672 116),Z7609,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4924⟩,⟨⟨Z991,(R Z6406 u89 89),Z991,Z991⟩,⟨Z2016,(R Z7201 u74 74),Z2016,Z2016⟩,Z2965,Z5157⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6739 u68 68),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2226,Z7328,Z2226,Z2226⟩,(R Z3259 u123 123),Z5539⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z5998 u68 68),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z6951 u70 70) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2404 48),(R Z7500 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4736⟩,⟨⟨Z680,Z6258,Z680,Z680⟩,⟨(R u98 Z1845 98),(R Z7091 u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2726 113),Z7656,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z5001⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6452 u89 89),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u48 Z2045 48),(R Z7229 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u59 Z3009 59),Z5217⟩,⟨⟨Z1360,(R (R Z6782 u68 68) u89 89),Z1360,Z1360⟩,⟨(R u48 Z2255 48),Z7363,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3337,Z5631⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R Z6066 u70 70),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1599 96),(R (R Z6983 u70 70) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R Z7535 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4763⟩,⟨⟨Z765,Z6314,Z765,Z765⟩,⟨(R (R Z1923 u69 69) u97 97),Z7117,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7702 u89 89),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5070⟩,⟨⟨Z1175,(R Z6520 u89 89),Z1175,Z1175⟩,⟨Z2110,(R Z7264 u74 74),Z2110,Z2110⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5277⟩,⟨⟨(R u32 Z1430 32),(R Z6811 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2305,(R Z7402 u82 82),Z2305,Z2305⟩,Z3614,Z5693⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R Z6128 u89 89),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1647 96),(R Z7031 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2512 113),Z7571,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4843⟩,⟨⟨Z894,(R Z6368 u82 82),Z894,Z894⟩,⟨Z1984,Z7155,Z1984,Z1984⟩,⟨(R (R Z2866 u52 52) u54 54),Z7781,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z5114⟩,⟨⟨Z1197,Z6614,Z1197,Z1197⟩,⟨(R u98 Z2167 98),Z7300,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3179 u54 54),Z5427⟩,⟨⟨Z1477,(R Z6852 u68 68),Z1477,Z1477⟩,⟨Z2334,Z7426,Z2334,Z2334⟩,Z3733,Z5738⟩⟩⟩,⟨⟨⟨⟨Z309,Z5871,Z309,Z309⟩,⟨(R Z1518 u89 89),(R Z6923 u70 70),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2364 48),Z7471,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3861⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6207 u74 74),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7073,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7617,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z4932⟩,⟨⟨(R u116 Z1022 116),Z6418,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2020,(R (R Z7206 u74 74) u82 82),Z2020,Z2020⟩,Z2979,Z5183⟩,⟨⟨Z1312,(R (R (R Z6750 u68 68) u74 74) u82 82),Z1312,Z1312⟩,⟨(R Z2236 u123 123),Z7334,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3264,Z5561⟩⟩,⟨⟨⟨Z359,(R Z6004 u68 68),Z359,Z359⟩,⟨(R u96 Z1559 96),(R (R Z6960 u70 70) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z7505 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4743⟩,⟨⟨(R Z721 u70 70),Z6278,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u116 Z1852 116),Z7098,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 Z2776 118),Z7663,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z5053⟩,⟨⟨(R Z1119 u54 54),Z6464,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u112 Z2064 112),(R Z7235 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R u59 (R (R Z3023 u51 51) u57 57) 59) u187 187),Z5240⟩,⟨⟨(R u59 Z1375 59),(R Z6792 u68 68),(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R u112 Z2269 112),Z7370,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3437,Z5652⟩⟩,⟨⟨⟨Z518,(R Z6074 u70 70),Z518,Z518⟩,⟨(R u96 Z1603 96),(R (R Z6989 u70 70) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R Z7542 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4776⟩,⟨⟨Z773,Z6336,Z773,Z773⟩,⟨(R Z1948 u54 54),(R Z7124 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2816,(R Z7709 u89 89),Z2816,Z2816⟩,Z5075⟩,⟨⟨Z1181,(R Z6532 u89 89),Z1181,Z1181⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7271 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3132,Z5291⟩,⟨⟨(R u96 Z1445 96),(R Z6821 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2312,(R Z7408 u82 82),Z2312,Z2312⟩,Z3618,Z5702⟩⟩,⟨⟨⟨Z568,Z6142,Z568,Z568⟩,⟨(R u96 Z1651 96),(R Z7041 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R Z7580 u89 89),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,Z4870⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z6374 u82 82),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1992,Z7171,Z1992,Z1992⟩,⟨(R u118 (R u116 Z2879 116) 118),Z7799,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z5122⟩,⟨⟨(R u32 Z1209 32),Z6628,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z2179 98),(R Z7308 u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u118 Z3192 118),Z5473⟩,⟨⟨Z1485,(R Z6860 u68 68),Z1485,Z1485⟩,⟨Z2338,(R Z7435 u89 89),Z2338,Z2338⟩,Z3759,Z5746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25573 ok25573)
