import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s17116 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1157536165243994138) (lf 1106053) (lf 1106053)) (node (lf 1531963) (lf 115454224400404) (lf 1531963) (lf 1531963)) (lf 66528037642281) (lf 8043492068447412797464)) (node (node (lf 1215997190170869775) (lf 17248600134) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 2105521) (lf 945840591928442906) (lf 2105521) (lf 2105521)) (lf 139654890217690) (lf 7822320294045380313118)) (node (node (lf 981886983818403978) (lf 9127657480) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5436465229) (lf 9224317901636362715206) (lf 5436465229) (lf 5436465229)) (lf 3326245) (lf 9298276008120105762874)) (node (node (lf 102816082649227) (lf 135249326424076) (lf 102816082649227) (lf 102816082649227)) (lf 67626072629275) (lf 3178869) (lf 88520081571852))) (node (node (node (lf 1122313) (lf 141300532297764) (lf 1122313) (lf 1122313)) (node (lf 8389107765) (lf 1126015363751493652) (lf 8389107765) (lf 8389107765)) (lf 1657395039200477232) (lf 6346391615862070296604)) (node (node (lf 44531361898505) (lf 1157560358258262098) (lf 44531361898505) (lf 44531361898505)) (node (lf 117661570228358) (lf 108856349327396) (lf 117661570228358) (lf 117661570228358)) (lf 9445881521099733975230) (lf 9371756729744811786280)) (node (node (lf 86441664369572614550798350) (lf 76972793430028) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 6107619411) (lf 14093811794) (lf 6107619411) (lf 6107619411)) (lf 3506487) (lf 8855419056655101018196)) (node (node (lf 97318524510351) (lf 84671925010446) (lf 97318524510351) (lf 97318524510351)) (lf 9224371956382669815962) (lf 3441021) (lf 1125988426924900364))) (node (node (node (lf 7379454317793767399556) (lf 141298385092646) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4228309039) (lf 1107970178647621658) (lf 4228309039) (lf 4228309039)) (lf 66528440377431) (lf 7379481341585722294300)) (node (node (lf 12282224793) (lf 9076428662987640897544) (lf 12282224793) (lf 12282224793)) (node (lf 1486246156383649867) (lf 11141021734) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 3482023) (lf 8855419032465845207080)) (node (node (lf 160532187676709) (lf 909804095509135372) (lf 160532187676709) (lf 160532187676709)) (lf 120960776315090) (lf 3293511) (lf 9372081028500401651824)) (node (node (lf 11879686289) (lf 9224317870850037137422) (lf 11879686289) (lf 11879686289)) (lf 6376054863) (lf 7526983229984559317008) (lf 88521021014036))) (node (node (node (lf 1207006484530069517) (lf 1157562554597195818) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 516145) (lf 765696606833295386) (lf 516145) (lf 516145)) (lf 66528306077753) (lf 6420223629252828135454)) (node (node (lf 1269787) (lf 693629116385280008) (lf 1269787) (lf 1269787)) (node (lf 14027432139) (lf 945864778902454340) (lf 14027432139) (lf 14027432139)) (lf 3473689) (lf 7600959373956556062766)) (node (node (lf 57727112241161) (lf 945832893065232396) (lf 57727112241161) (lf 57727112241161)) (lf 8120901719) (lf 3514795) (lf 891801246032773128)) (node (node (lf 1499303) (lf 1125984577425457172) (lf 1499303) (lf 1499303)) (lf 1827037) (lf 7895990169053459496976) (lf 2105364)))) (node (node (node (node (lf 9463472261) (lf 10805788698) (lf 9463472261) (lf 9463472261)) (node (lf 12685107371) (lf 137447141310484) (lf 12685107371) (lf 12685107371)) (lf 1621361843598065704) (lf 7895981166252251250712)) (node (node (lf 113811198713999) (lf 1157540566511796298) (lf 113811198713999) (lf 113811198713999)) (node (lf 178125984563269) (lf 84670180818970) (lf 178125984563269) (lf 178125984563269)) (lf 139654822838458) (lf 8043744273325080887326)) (node (node (lf 85837127537679366701088780) (lf 9224479997138087886856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7583965201) (lf 1126008766682005574) (lf 7583965201) (lf 7583965201)) (lf 3260711) (lf 9150539933640156676168)) (node (node (lf 102266259726474) (lf 78069889138702) (lf 102266259726474) (lf 102266259726474)) (lf 138003542139035) (lf 3162487) (lf 88520081833996))) (node (node (node (lf 40134926082057) (lf 10805379108) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685107373) (lf 16778215444) (lf 12685107373) (lf 12685107373)) (lf 7852679251) (lf 7600770212876601507868)) (node (node (lf 7674638256168252850316) (lf 17247928424) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 57729259986953) (lf 852004) (lf 57729259986953) (lf 57729259986953)) (lf 1056895) (lf 7822320299542938452008)) (node (node (lf 8191210140627843104910) (lf 1125976880844013580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 120410953392339) (lf 9224480037820018114642) (lf 120410953392339) (lf 120410953392339)) (lf 3473729) (lf 9298276022413756923988)) (node (node (lf 855780697969082534) (lf 7305676343195658960910) (lf 855780697969082534) (lf 855780697969082534)) (lf 6241820701) (lf 3441023) (lf 1157509776159227918))) (node (node (node (lf 13624254603) (lf 141298653233194) (lf 13624254603) (lf 13624254603)) (node (lf 8523341871) (lf 7305658335394219212826) (lf 8523341871) (lf 8523341871)) (lf 13798732086666477846582) (lf 7379508363183486566428)) (node (node (lf 14429905031) (lf 693629111150739464) (lf 14429905031) (lf 14429905031)) (node (lf 113813212455051) (lf 9224480013630762303526) (lf 113813212455051) (lf 113813212455051)) (lf 3178761) (lf 9372026945722454507560)) (node (node (lf 161631296618535) (lf 1107962482066227212) (lf 161631296618535) (lf 161631296618535)) (lf 65426781003847) (lf 3244363) (lf 725156514947497992)) (node (node (lf 1523894) (lf 1107963581578510350) (lf 1523894) (lf 1523894)) (lf 8523603999) (lf 6346436645261274316816) (lf 141298384551956))) (node (node (node (lf 112710479093893) (lf 141300800766020) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564857) (lf 84669375217690) (lf 1564857) (lf 1564857)) (lf 2056315) (lf 7527046288075924013086)) (node (node (lf 3959660571) (lf 747672311913824264) (lf 3959660571) (lf 3959660571)) (node (lf 1695823) (lf 13556596804) (lf 1695823) (lf 1695823)) (lf 3391773) (lf 9372080995515052818484)) (node (node (lf 96768366002312) (lf 7748524300655548481548) (lf 96768366002312) (lf 96768366002312)) (lf 14564384969) (lf 3260771) (lf 88519813693448)) (node (node (lf 3825655833) (lf 294932) (lf 3825655833) (lf 3825655833)) (lf 1810641) (lf 7600959357463881646096) (lf 141303753916436)))) (node (node (node (node (lf 11208302727) (lf 1125984577425514522) (lf 11208302727) (lf 11208302727)) (node (lf 12550758555) (lf 945866977925742612) (lf 12550758555) (lf 12550758555)) (lf 2072817) (lf 7379535382582227583000)) (node (node (lf 6420178585566483398790) (lf 111061479882826) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 47834058006599) (lf 135250265948186) (lf 47834058006599) (lf 47834058006599)) (lf 14020102025498824769596) (lf 9371927861033094037534)) (node (node (lf 121508719730843) (lf 693631310173995020) (lf 121508719730843) (lf 121508719730843)) (node (lf 14027448465) (lf 13556842570) (lf 14027448465) (lf 14027448465)) (lf 3195179) (lf 8855419050058031251528)) (node (node (lf 11879686315) (lf 9529622542) (lf 11879686315) (lf 11879686315)) (lf 120410684874907) (lf 3309943) (lf 909815644810723340))) (node (node (node (lf 92919001325701) (lf 765703206922960934) (lf 92919001325701) (lf 92919001325701)) (node (lf 12685058205) (lf 747682203089272858) (lf 12685058205) (lf 12685058205)) (lf 64329148440629) (lf 6420223628153316507676)) (node (node (lf 679963) (lf 17248993398) (lf 679963) (lf 679963)) (node (lf 114912455614601) (lf 93469628776486) (lf 114912455614601) (lf 114912455614601)) (lf 2105597) (lf 9150485872852442087464)) (node (node (lf 270361) (lf 7748326142271943819276) (lf 270361) (lf 270361)) (lf 1744981) (lf 3227973) (lf 9372026971011221946454)) (node (node (lf 855780147877691534) (lf 9530015758) (lf 855780147877691534) (lf 855780147877691534)) (lf 14832853197) (lf 5829873768000938803216) (lf 88520216051726))) (node (node (node (lf 11476885643) (lf 1157536166317735978) (lf 11476885643) (lf 11476885643)) (node (lf 12819325087) (lf 747682208323780634) (lf 12819325087) (lf 12819325087)) (lf 140204310192311) (lf 7822320292945868685340)) (node (node (lf 117659959230598) (lf 74771354255368) (lf 117659959230598) (lf 117659959230598)) (node (lf 981897982156300426) (lf 111062083518506) (lf 981897982156300426) (lf 981897982156300426)) (lf 3293453) (lf 6862972516317008347180)) (node (node (lf 95668787273862) (lf 7305658327697637818380) (lf 95668787273862) (lf 95668787273862)) (lf 14564384967) (lf 3457357) (lf 725164211529007112)) (node (node (lf 12617973941) (lf 747682203089190932) (lf 12617973941) (lf 12617973941)) (lf 14967070879) (lf 7527046280379342618640) (lf 108862456250388))) (node (node (node (lf 7527046286980976582794) (lf 2105412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1548473) (lf 891797395594592282) (lf 1548473) (lf 1548473)) (lf 69827377979451) (lf 8043564129339985739806)) (node (node (lf 6107160603) (lf 108860778528776) (lf 6107160603) (lf 6107160603)) (node (lf 122609439695047) (lf 7785480260) (lf 122609439695047) (lf 122609439695047)) (lf 3359007) (lf 9150539925943575281722)) (node (node (lf 1400875) (lf 111060070252556) (lf 1400875) (lf 1400875)) (lf 16711885013) (lf 3211625) (lf 88519813791752)) (node (node (lf 8120639513) (lf 11140382740) (lf 8120639513) (lf 8120639513)) (lf 2105561) (lf 7600977371862391160848) (lf 747686059164614682)))) (node (node (node (node (lf 13355835527) (lf 141298384551972) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150619963546) (lf 1126010965704917012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16174915757) (lf 9298059816646293913624)) (node (node (lf 7600842271574581174406) (lf 141301337882706) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 118211393167559) (lf 9224480007033692536858) (lf 118211393167559) (lf 118211393167559)) (lf 2089087) (lf 7379481348182792060968)) (node (node (lf 34636696870927) (lf 76970377510924) (lf 34636696870927) (lf 34636696870927)) (node (lf 63227757764691) (lf 9224480033421971603530) (lf 63227757764691) (lf 63227757764691)) (lf 3391789) (lf 9298276015816687157320)) (node (node (lf 12684992653) (lf 6125012664882062114830) (lf 12684992653) (lf 12684992653)) (lf 8191345281055680184474) (lf 3342715) (lf 17248124940))) (node (node (node (lf 7379382255801213173892) (lf 891803996489564198) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228341815) (lf 945840589646364698) (lf 4228341815) (lf 4228341815)) (lf 68727329169461) (lf 9371702679952213475356)) (node (node (lf 29139004497941) (lf 141304022384756) (lf 29139004497941) (lf 29139004497941)) (node (lf 118761216090248) (lf 111061815083046) (lf 118761216090248) (lf 118761216090248)) (lf 3252619) (lf 9150539916047970631720)) (node (node (lf 1319065) (lf 747674506507878412) (lf 1319065) (lf 1319065)) (lf 64327135158293) (lf 3162439) (lf 9298276025712291807322)) (node (node (lf 11879702701) (lf 9224263827654508593166) (lf 11879702701) (lf 11879702701)) (lf 16980353237) (lf 7600761199080276983824) (lf 88520216346638))) (node (node (node (lf 24740957921293) (lf 17248370730) (lf 24740957921293) (lf 24740957921293)) (node (lf 17114325175) (lf 7305676349792728727578) (lf 17114325175) (lf 17114325175)) (lf 2039929) (lf 9298140883638609985564)) (node (node (lf 10330573028833030774804) (lf 9126969352) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1679437) (lf 93466273841194) (lf 1679437) (lf 1679437)) (lf 3457297) (lf 7379508373079091216430)) (node (node (lf 22542605918217) (lf 91268860657676) (lf 22542605918217) (lf 22542605918217)) (lf 16577650899) (lf 3539285) (lf 1157516372826439688)) (node (node (lf 1515703) (lf 84669374873620) (lf 1515703) (lf 1515703)) (lf 778329) (lf 7379481334988652527632) (lf 141301337702420))) (node (node (node (lf 25840603766799) (lf 909835987185123398) (lf 25840603766799) (lf 25840603766799)) (node (lf 1515697) (lf 9224263834251578359834) (lf 1515697) (lf 1515697)) (lf 69827243499579) (lf 7600896314765679738910)) (node (node (lf 120409073901723) (lf 9224281838754483224584) (lf 120409073901723) (lf 120409073901723)) (node (lf 936862535504150670) (lf 137447141703748) (lf 936862535504150670) (lf 936862535504150670)) (lf 3178789) (lf 9298140900131284402234)) (node (node (lf 1342130966965354539) (lf 9076743917160580661260) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 1794139) (lf 3285391) (lf 725157614727577612)) (node (node (lf 12416622761) (lf 945849385739436052) (lf 12416622761) (lf 12416622761)) (lf 9445732885817342951584) (lf 6346382606463792283672) (lf 141297579491354))))) (node (node (node (node (node (lf 1138821) (lf 1157540563290570778) (lf 1138821) (lf 1138821)) (node (lf 34638576050203) (lf 6979878932) (lf 34638576050203) (lf 34638576050203)) (lf 62129453998121) (lf 6420223625954293252120)) (node (node (lf 1216014783430656015) (lf 1126008769299300422) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 2105505) (lf 9076743924857162055706) (lf 2105505) (lf 2105505)) (lf 139654890217658) (lf 8043681222930297585694)) (node (node (lf 981886983952621706) (lf 74774576168968) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5436448841) (lf 108859436630086) (lf 5436448841) (lf 5436448841)) (lf 3162407) (lf 9372062984415078187066)) (node (node (lf 102266259734699) (lf 1107962482066882572) (lf 102266259734699) (lf 102266259734699)) (lf 121510733439179) (lf 3277173) (lf 141296639705100))) (node (node (node (lf 22541666230281) (lf 111061479538724) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094009373) (lf 851988) (lf 4094009373) (lf 4094009373)) (lf 140753663295664) (lf 6420178592157042720796)) (node (node (lf 82209907429036952849072140) (lf 1157562557281550418) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1646665) (lf 557092) (lf 1646665) (lf 1646665)) (lf 1153061709118423230) (lf 7379535391378320605224)) (node (node (lf 10551960982613844549646) (lf 9395404812) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7718232147) (lf 137453047332946) (lf 7718232147) (lf 7718232147)) (lf 3350935) (lf 9150566961834990714964)) (node (node (lf 96218744414351) (lf 9224065669270903930894) (lf 96218744414351) (lf 96218744414351)) (lf 1810525) (lf 3506557) (lf 1157562552583929868))) (node (node (node (lf 9597722763) (lf 17248337958) (lf 9597722763) (lf 9597722763)) (node (lf 4228309023) (lf 1125984577425539098) (lf 4228309023) (lf 4228309023)) (lf 69827109511255) (lf 7527055294175667142684)) (node (node (lf 14429905049) (lf 639585915219591176) (lf 14429905049) (lf 14429905049)) (node (lf 1486246157188956235) (lf 137450094542886) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 3514795) (lf 9150566937645734903848)) (node (node (lf 1368103) (lf 76972793561100) (lf 1368103) (lf 1368103)) (lf 120960776315090) (lf 3342663) (lf 9372081032898448162936)) (node (node (lf 12550856885) (lf 78073111052302) (lf 12550856885) (lf 12550856885)) (lf 8523604055) (lf 7600770206279531741200) (lf 10804822036))) (node (node (node (lf 1207006484530167821) (lf 108862456250436) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 499769) (lf 9076563780872066908186) (lf 499769) (lf 499769)) (lf 140754200477912) (lf 7379454321087469649950)) (node (node (lf 2080612379) (lf 84671522357256) (lf 2080612379) (lf 2080612379)) (node (lf 14832738507) (lf 13288128580) (lf 14832738507) (lf 14832738507)) (lf 3490073) (lf 9150539919346505515054)) (node (node (lf 57727112224777) (lf 9395798028) (lf 57727112224777) (lf 57727112224777)) (lf 5973385241) (lf 3162467) (lf 1157533965012746248)) (node (node (lf 16577388711) (lf 91262015537172) (lf 16577388711) (lf 16577388711)) (lf 1827025) (lf 9297942718657935556624) (lf 10805477396)))) (node (node (node (node (lf 9396355205) (lf 17248239642) (lf 9396355205) (lf 9396355205)) (node (lf 16845873339) (lf 909835981346619412) (lf 16845873339) (lf 16845873339)) (lf 8255266891) (lf 7379481339386699038744)) (node (node (lf 113811198697611) (lf 141300801011786) (lf 113811198697611) (lf 113811198697611)) (node (lf 178126521434181) (lf 1107970178648178714) (lf 178126521434181) (lf 178126521434181)) (lf 2072701) (lf 8855419026968287068190)) (node (node (lf 85837127663781805736280076) (lf 78074720927756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14027448525) (lf 115462277578826) (lf 14027448525) (lf 14027448525)) (lf 3309863) (lf 9371900862525073948744)) (node (node (lf 1417261) (lf 909805195020632078) (lf 1417261) (lf 1417261)) (lf 122610245066955) (lf 3211639) (lf 141296639967244))) (node (node (node (lf 1188989885655154697) (lf 17247830052) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12685107357) (lf 135247850012692) (lf 12685107357) (lf 12685107357)) (lf 8255365235) (lf 8043492070646436053020)) (node (node (lf 7674638256168252850312) (lf 141303753916520) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 57729796874309) (lf 7785480228) (lf 57729796874309) (lf 57729796874309)) (lf 1056893) (lf 7896107275837910876200)) (node (node (lf 1318945) (lf 693631310845132812) (lf 1318945) (lf 1318945)) (node (lf 14363033811) (lf 16778215528) (lf 14363033811) (lf 14363033811)) (lf 3506497) (lf 9372062998708729348180)) (node (node (lf 792729753094504590) (lf 765690008958222350) (lf 792729753094504590) (lf 792729753094504590)) (lf 8389369933) (lf 6420151563962208682000) (lf 88520215789582))) (node (node (node (lf 10403045515) (lf 891806195512819754) (lf 10403045515) (lf 10403045515)) (node (lf 8523341855) (lf 7748380193164053757978) (lf 8523341855) (lf 8523341855)) (lf 13798705064518622036022) (lf 7600896313666168111132)) (node (node (lf 100066162573446) (lf 74769206771720) (lf 100066162573446) (lf 100066162573446)) (node (lf 120410282221707) (lf 11409063978) (lf 120410282221707) (lf 120410282221707)) (lf 3211529) (lf 9298275998224501112872)) (node (node (lf 161631833489447) (lf 1125976880844144652) (lf 161631833489447) (lf 161631833489447)) (lf 65427317907527) (lf 3293515) (lf 630578723279699976)) (node (node (lf 1482805) (lf 1125977980356427790) (lf 1482805) (lf 1482805)) (lf 14967070935) (lf 7379454313390888255504) (lf 93469293232148))) (node (node (node (lf 6346382602072256233604) (lf 141301337702468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1564849) (lf 10335322138) (lf 1564849) (lf 1564849)) (lf 69827377979507) (lf 8043555122140730982430)) (node (node (lf 6107144219) (lf 945830694041976840) (lf 6107144219) (lf 6107144219)) (node (lf 43435743043599) (lf 115455700910148) (lf 43435743043599) (lf 43435743043599)) (lf 3440925) (lf 7822320307239519846454)) (node (node (lf 101166412513416) (lf 108861046964236) (lf 101166412513416) (lf 101166412513416)) (lf 16711885015) (lf 3309923) (lf 141296371826696)) (node (node (lf 3825639449) (lf 765703198936973332) (lf 3825639449) (lf 3825639449)) (lf 2105565) (lf 7822320286348798918672) (lf 137449758998548)))) (node (node (node (node (lf 13355786375) (lf 1125988427864424474) (lf 13355786375) (lf 13355786375)) (node (lf 16845856939) (lf 111057654333460) (lf 16845856939) (lf 16845856939)) (lf 1974445) (lf 7600959361861928157208)) (node (node (lf 7600770206283894702214) (lf 141300801110090) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 179225630408775) (lf 137449289236506) (lf 179225630408775) (lf 179225630408775)) (lf 16980599005) (lf 9372026940224896368670)) (node (node (lf 990895282853224602) (lf 76968230027276) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14027432137) (lf 111058459885642) (lf 14027432137) (lf 14027432137)) (lf 3244331) (lf 9150566955237920948296)) (node (node (lf 12684992683) (lf 78073110364174) (lf 12684992683) (lf 12684992683)) (lf 138003407855771) (lf 3449251) (lf 945844441829752844))) (node (node (node (lf 110512261111941) (lf 1157518573862993958) (lf 110512261111941) (lf 110512261111941)) (node (lf 16980091061) (lf 765696601867190298) (lf 16980091061) (lf 16980091061)) (lf 68727597867093) (lf 6641584557038233780252)) (node (node (lf 1946361877) (lf 16778535034) (lf 1946361877) (lf 1946361877)) (node (lf 119310502125705) (lf 9076563787469136674854) (lf 119310502125705) (lf 119310502125705)) (lf 2105593) (lf 9298059825442386935848)) (node (node (lf 270353) (lf 693631315408535564) (lf 270353) (lf 270353)) (lf 48933972369477) (lf 3260741) (lf 9150666044325327929434)) (node (node (lf 7583703087) (lf 891790798524825614) (lf 7583703087) (lf 7583703087)) (lf 16980353243) (lf 6346382602065745772560) (lf 891801246435426318))) (node (node (node (lf 13624369291) (lf 945849391041364010) (lf 13624369291) (lf 13624369291)) (node (lf 17114325179) (lf 9076545766473557393434) (lf 17114325179) (lf 17114325179)) (lf 139654621749462) (lf 8043699236229295472668)) (node (node (lf 117659959279750) (lf 909801896485748744) (lf 117659959279750) (lf 117659959279750)) (node (lf 113263389532298) (lf 115460130095146) (lf 113263389532298) (lf 113263389532298)) (lf 3244303) (lf 7527055302971760164908)) (node (node (lf 100066833784966) (lf 7453232280287582666764) (lf 100066833784966) (lf 100066833784966)) (lf 14967038163) (lf 3277139) (lf 88519813136392)) (node (node (lf 1499191) (lf 765696601867108372) (lf 1499191) (lf 1499191)) (lf 14967038159) (lf 7600833256674315042832) (lf 111061479538708))) (node (node (node (lf 7527046286980775231620) (lf 10805477444) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1548465) (lf 108861986488346) (lf 1548465) (lf 1548465)) (lf 68727732002875) (lf 7379508364282998194206)) (node (node (lf 50031738740763) (lf 7748542312855034740744) (lf 50031738740763) (lf 50031738740763)) (node (lf 113813078204559) (lf 950340) (lf 113813078204559) (lf 113813078204559)) (lf 3408159) (lf 9298113878533520130106)) (node (node (lf 58827026571307) (lf 945832894541742092) (lf 58827026571307) (lf 58827026571307)) (lf 14564368537) (lf 3260777) (lf 141296371925000)) (node (node (lf 12416639157) (lf 1107976775717404692) (lf 12416639157) (lf 12416639157)) (lf 1777825) (lf 7896125277042280857616) (lf 1157516374034399258)))) (node (node (node (node (lf 1368199) (lf 93469293232164) (lf 1368199) (lf 1368199)) (node (lf 4094124061) (lf 115455700910100) (lf 4094124061) (lf 4094124061)) (lf 2072749) (lf 9371846792941266337816)) (node (node (lf 7600842271574514024582) (lf 14094180434) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 963883583378350214) (lf 91264028819492) (lf 963883583378350214) (lf 963883583378350214)) (lf 14093889002893577470046) (lf 7822203205952626606120)) (node (node (lf 10551816850933027127310) (lf 891789696731086860) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 5839167571) (lf 14093713490) (lf 5839167571) (lf 5839167571)) (lf 3506477) (lf 9372062992111659581512)) (node (node (lf 846773498580123788) (lf 693632412504244238) (lf 846773498580123788) (lf 846773498580123788)) (lf 9224371956933029675162) (lf 3375485) (lf 76973598842892))) (node (node (node (lf 7379454313395251101828) (lf 909818394999078950) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228341807) (lf 84669374955546) (lf 4228341807) (lf 4228341807)) (lf 13724936103172250681428) (lf 6420241642551826022428)) (node (node (lf 46731190542357) (lf 1157562559697469558) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663051) (lf 115459861659686) (lf 1663051) (lf 1663051)) (lf 3318163) (lf 9371900844932887904296)) (node (node (lf 1319057) (lf 765688905285795852) (lf 1319057) (lf 1319057)) (lf 64327135043605) (lf 3211591) (lf 9372063002007264231514)) (node (node (lf 11879702697) (lf 7748542316153569624078) (lf 11879702697) (lf 11879702697)) (lf 14832803997) (lf 7895909104260166680592) (lf 10805690382))) (node (node (node (lf 42333143965709) (lf 141298653626410) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819226783) (lf 7748398207562563272730) (lf 12819226783) (lf 12819226783)) (lf 66528440393833) (lf 9371927859933582409756)) (node (node (lf 10330573028833030774792) (lf 693629111821877256) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 42336231399437) (lf 11409457194) (lf 42336231399437) (lf 42336231399437)) (lf 3490065) (lf 7379517380278345973806)) (node (node (lf 57727112241189) (lf 747674511742386188) (lf 57727112241189) (lf 57727112241189)) (lf 16577650887) (lf 3318163) (lf 765700456466169864)) (node (node (lf 16577405111) (lf 10334978068) (lf 16577405111) (lf 16577405111)) (lf 761945) (lf 7527055287578597376016) (lf 10805379092))) (node (node (node (lf 43432789811215) (lf 945864784204152902) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515681) (lf 111061009776666) (lf 1515681) (lf 1515681)) (lf 114248139087094465260372026) (lf 8043618172535514284062)) (node (node (lf 837756402579759242) (lf 115457848393736) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 999913480378728590) (lf 1126035154961088580) (lf 999913480378728590) (lf 999913480378728590)) (lf 3195173) (lf 9371927876426256826426)) (node (node (lf 1342130966965370923) (lf 9224317869750525509644) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 52232909905995) (lf 3457393) (lf 88520081440780)) (node (node (lf 12416622745) (lf 93465468026900) (lf 12416622745) (lf 12416622745)) (lf 942187) (lf 7379400274593406222360) (lf 891801247240732698))))) (node (node (node (node (node (lf 1138823) (lf 88521021653018) (lf 1138823) (lf 1138823)) (node (lf 67624193450011) (lf 557076) (lf 67624193450011) (lf 67624193450011)) (lf 66527500509225) (lf 6641584554839210524696)) (node (node (lf 1216014783430770703) (lf 1157562556476244038) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9445588753034933305504) (lf 9224317877447106904090) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1144052860663316666) (lf 7600977379558972555294)) (node (node (lf 15944730714125) (lf 1107960283043627016) (lf 15944730714125) (lf 15944730714125)) (node (lf 7583965261) (lf 135253218738246) (lf 7583965261) (lf 7583965261)) (lf 3211559) (lf 7896161336625625464904)) (node (node (lf 95669055742090) (lf 1125976880844800012) (lf 95669055742090) (lf 95669055742090)) (lf 138003542139091) (lf 3309941) (lf 747686058225090572))) (node (node (node (lf 40133852274697) (lf 141300800765988) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107741) (lf 7785480212) (lf 8389107741) (lf 8389107741)) (lf 7986913395) (lf 6862900449926877265948)) (node (node (lf 82209907429036952849055752) (lf 2105448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 57729259987013) (lf 13288128548) (lf 57729259987013) (lf 57729259987013)) (lf 1153061708849987774) (lf 8043618178033072422952)) (node (node (lf 10671579279) (lf 76973598736396) (lf 10671579279) (lf 10671579279)) (node (lf 7718264915) (lf 1108000964973854802) (lf 7718264915) (lf 7718264915)) (lf 3375425) (lf 9298239993616737894484)) (node (node (lf 105015105904783) (lf 91268994875406) (lf 105015105904783) (lf 105015105904783)) (lf 6241869853) (lf 3359103) (lf 88520215658510))) (node (node (node (lf 10403029131) (lf 141298385190950) (lf 10403029131) (lf 10403029131)) (node (lf 8523341879) (lf 6272640667264605274138) (lf 8523341879) (lf 8523341879)) (lf 66528440148023) (lf 7600842270470639566876)) (node (node (lf 12282224775) (lf 5682236760618164142088) (lf 12282224775) (lf 12282224775)) (node (lf 1486246157188972619) (lf 1107976775718043686) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 3547567) (lf 9298140890235679752232)) (node (node (lf 30239724216359) (lf 9395535884) (lf 30239724216359) (lf 30239724216359)) (lf 14765719765) (lf 3162443) (lf 88520082333708)) (node (node (lf 1491124) (lf 9530408974) (lf 1491124) (lf 1491124)) (lf 6376054815) (lf 7895918111459421437968) (lf 17247272980))) (node (node (node (lf 95117487743109) (lf 141300532297796) (lf 95117487743109) (lf 95117487743109)) (node (lf 96718788214909369626001440) (lf 9224137733462011756570) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1153058410315055288) (lf 8043537107742221467678)) (node (node (lf 32437673631771) (lf 9224065665972369047560) (lf 32437673631771) (lf 32437673631771)) (node (lf 13758980237) (lf 1107994367903711300) (lf 13758980237) (lf 13758980237)) (lf 3522841) (lf 9150539922645040398388)) (node (node (lf 828759099802173576) (lf 76973599129612) (lf 828759099802173576) (lf 828759099802173576)) (lf 8120901657) (lf 3195235) (lf 909815644542287880)) (node (node (lf 2023607) (lf 115454224138260) (lf 2023607) (lf 2023607)) (lf 2105567) (lf 9371729694952907980816) (lf 17247928340)))) (node (node (node (node (lf 9597689991) (lf 88521021751322) (lf 9597689991) (lf 9597689991)) (node (lf 103916399583387) (lf 108858631045140) (lf 103916399583387) (lf 103916399583387)) (lf 8255266859) (lf 7379508360984463310872)) (node (node (lf 113810124955783) (lf 13557309514) (lf 113810124955783) (lf 113810124955783)) (node (lf 178126521466949) (lf 1125984577426096154) (lf 178126521466949) (lf 178126521466949)) (lf 114852675792889672658288700) (lf 9150566932148176764958)) (node (node (lf 85837127663781805736230924) (lf 639588120685297676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027448521) (lf 9076743951245441122378) (lf 14027448521) (lf 14027448521)) (lf 3326247) (lf 8855401035659521736776)) (node (node (lf 24741897609229) (lf 945833992576466958) (lf 24741897609229) (lf 24741897609229)) (lf 138003676356819) (lf 3252619) (lf 891801246301208588))) (node (node (node (lf 1188989886728896521) (lf 2105380) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16980091067) (lf 137447141703700) (lf 16980091067) (lf 16980091067)) (lf 7986896979) (lf 9371657643955939688476)) (node (node (lf 221205) (lf 141304022384744) (lf 221205) (lf 221205)) (node (lf 57730333745221) (lf 16509747236) (lf 57730333745221) (lf 57730333745221)) (lf 1056881) (lf 8043681228427855724584)) (node (node (lf 270367) (lf 6125012663782550487052) (lf 270367) (lf 270367)) (node (lf 14631469267) (lf 1126035154961088628) (lf 14631469267) (lf 14631469267)) (lf 3178821) (lf 9372081013107238862932)) (node (node (lf 855780697969082510) (lf 93468018163726) (lf 855780697969082510) (lf 855780697969082510)) (lf 8389369885) (lf 7379382255796850196496) (lf 747686058359308302))) (node (node (node (lf 11476787339) (lf 1157533967294447658) (lf 11476787339) (lf 11476787339)) (node (lf 12819325111) (lf 747682207518474266) (lf 12819325111) (lf 12819325111)) (lf 140204444672183) (lf 8043618171436002656284)) (node (node (lf 117658348617862) (lf 747672307484491784) (lf 117658348617862) (lf 117658348617862)) (node (lf 120410416439435) (lf 108863060230186) (lf 120410416439435) (lf 120410416439435)) (lf 3293449) (lf 9372062974519473537064)) (node (node (lf 161631833538599) (lf 6272640659568023879692) (lf 161631833538599) (lf 161631833538599)) (lf 119311441748167) (lf 3342667) (lf 725157614459142152)) (node (node (lf 64324987297813) (lf 9224480000436622770190) (lf 64324987297813) (lf 64324987297813)) (lf 14967070927) (lf 7527028265980833103888) (lf 141298653020180))) (node (node (node (lf 7526974222789667537028) (lf 10805379140) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564833) (lf 84670180524058) (lf 1564833) (lf 1564833)) (lf 69827377979499) (lf 7379481342685233922078)) (node (node (lf 50031738724379) (lf 9127362568) (lf 50031738724379) (lf 50031738724379)) (node (lf 114912858300615) (lf 14093533252) (lf 114912858300615) (lf 114912858300615)) (lf 3473693) (lf 9150485882748046737466)) (node (node (lf 828759099802173576) (lf 891789699818504204) (lf 828759099802173576) (lf 828759099802173576)) (lf 14564384921) (lf 3342691) (lf 10805641224)) (node (node (lf 8120639541) (lf 91264028819476) (lf 8120639541) (lf 8120639541)) (lf 1810593) (lf 8043681215233716191248) (lf 141304022384660)))) (node (node (node (node (lf 1171591) (lf 1125984577896005658) (lf 1171591) (lf 1171591)) (node (lf 16845856923) (lf 13556596756) (lf 16845856923) (lf 16845856923)) (lf 16980517069) (lf 7822320290746845429784)) (node (node (lf 7600842263877932630150) (lf 1157560357721391178) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 179226167279687) (lf 1107970178648277018) (lf 179226167279687) (lf 179226167279687)) (lf 16980598973) (lf 7527046293573482151976)) (node (node (lf 8117414157133615939724) (lf 747674506507747340) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027399313) (lf 135253487173706) (lf 14027399313) (lf 14027399313)) (lf 3309867) (lf 9298239987019668127816)) (node (node (lf 11611234445) (lf 1125977980355641358) (lf 11611234445) (lf 11611234445)) (lf 138003407790235) (lf 3187075) (lf 1157540562351046668))) (node (node (node (lf 110512261243017) (lf 91270270189606) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992669) (lf 84666959036442) (lf 12684992669) (lf 12684992669)) (lf 68727597867061) (lf 7379454319987958022172)) (node (node (lf 3557007381) (lf 17249026170) (lf 3557007381) (lf 3557007381)) (node (lf 118761216090310) (lf 11140628518) (lf 118761216090310) (lf 118761216090310)) (lf 2105585) (lf 9371846801737359360040)) (node (node (lf 1319071) (lf 84671790792716) (lf 1319071) (lf 1319071)) (lf 64327135158341) (lf 3293509) (lf 9298239996915272777818)) (node (node (lf 3288702993) (lf 108861181181966) (lf 3288702993) (lf 3288702993)) (lf 14832853149) (lf 6420169578360718196752) (lf 909815644944941070))) (node (node (node (lf 13624500363) (lf 141298653528106) (lf 13624500363) (lf 13624500363)) (node (lf 12819292335) (lf 9224119719063502241818) (lf 12819292335) (lf 12819292335)) (lf 139654621749430) (lf 8855419025868775440412)) (node (node (lf 1253401) (lf 945830694041583624) (lf 1253401) (lf 1253401)) (node (lf 119860459298954) (lf 9224317886243199926314) (lf 119860459298954) (lf 119860459298954)) (lf 3293455) (lf 7822203208151649861676)) (node (node (lf 100067236438150) (lf 7748380185467472363532) (lf 100067236438150) (lf 100067236438150)) (lf 135804116164807) (lf 3293523) (lf 141296371269640)) (node (node (lf 1396180759832100919) (lf 84666958954516) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 17114587351) (lf 7895981161854204739600) (lf 141300800765972))) (node (node (node (lf 7527046286980976582788) (lf 17247928388) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1548449) (lf 891797396399898650) (lf 1548449) (lf 1548449)) (lf 68727731871803) (lf 7379517371482252951582)) (node (node (lf 6107389979) (lf 111059801817096) (lf 6107389979) (lf 6107389979)) (node (lf 122609439694991) (lf 16778215492) (lf 122609439694991) (lf 122609439694991)) (lf 3440927) (lf 8855419042361449857082)) (node (node (lf 1342104577880981547) (lf 115458116829196) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 16711885001) (lf 3309929) (lf 1107974028146950152)) (node (node (lf 12416639145) (lf 93463052107796) (lf 12416639145) (lf 12416639145)) (lf 2105553) (lf 7896134284241535614992) (lf 765700457674129434)))) (node (node (node (node (lf 1630343) (lf 10805084196) (lf 1630343) (lf 1630343)) (node (lf 4094074925) (lf 14093533204) (lf 4094074925) (lf 4094074925)) (lf 1679533) (lf 9372026936926361485336)) (node (node (lf 9346855575561) (lf 17248698450) (lf 9346855575561) (lf 9346855575561)) (node (lf 113263121064070) (lf 93463052107812) (lf 113263121064070) (lf 113263121064070)) (lf 115457138711704186634616894) (lf 7379508369780556333096)) (node (node (lf 10551960966121102983182) (lf 909804095509004300) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 6107603027) (lf 115456506396754) (lf 6107603027) (lf 6107603027)) (lf 3506485) (lf 9372081006510169096264)) (node (node (lf 1433647) (lf 7748326143371455447054) (lf 1433647) (lf 1433647)) (lf 9224371956933029609626) (lf 3391869) (lf 141296640360460))) (node (node (node (lf 7379454317793297612932) (lf 945847192018108454) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228341791) (lf 10335059994) (lf 4228341791) (lf 4228341791)) (lf 13724918087124272185396) (lf 7527046286976412385308)) (node (node (lf 46732801155093) (lf 6124949611188743929864) (lf 46732801155093) (lf 46732801155093)) (node (lf 58829174317131) (lf 11140923430) (lf 58829174317131) (lf 58829174317131)) (lf 3350935) (lf 8855401018067335692328)) (node (node (lf 160531650773029) (lf 76970377641996) (lf 160531650773029) (lf 160531650773029)) (lf 102762974726248130400632852) (lf 3227975) (lf 9298276037806919712880)) (node (node (lf 11879702673) (lf 115458251046926) (lf 11879702673) (lf 11879702673)) (lf 14832738461) (lf 6346391609265000529936) (lf 17248141326))) (node (node (node (lf 42334217707533) (lf 1107978977626996778) (lf 42334217707533) (lf 42334217707533)) (node (lf 516157) (lf 765696606027989018) (lf 516157) (lf 516157)) (lf 66528440295513) (lf 9372026939125384740892)) (node (node (lf 14563877001) (lf 6125012661583527231496) (lf 14563877001) (lf 14563877001)) (node (lf 12249052440094493458444) (lf 135251339690026) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3408153) (lf 9297996778346138517550)) (node (node (lf 57727649128487) (lf 9076545758776975998988) (lf 57727649128487) (lf 57727649128487)) (lf 9076798002144061571270) (lf 3408225) (lf 88519813398536)) (node (node (lf 16577405111) (lf 84670180179988) (lf 16577405111) (lf 16577405111)) (lf 729169) (lf 7600842263873569800208) (lf 17247830036))) (node (node (node (lf 43433863553039) (lf 108862456528966) (lf 43433863553039) (lf 43433863553039)) (node (lf 2105529) (lf 945840591123136538) (lf 2105529) (lf 2105529)) (lf 139105067032763) (lf 9371783745845017919518)) (node (node (lf 981871590655615114) (lf 945830696323792904) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 999913480378695822) (lf 115462009143366) (lf 999913480378695822) (lf 999913480378695822)) (lf 3227941) (lf 9298239979323086733370)) (node (node (lf 102816082665643) (lf 9396092940) (lf 102816082665643) (lf 102816082665643)) (lf 67626072694859) (lf 3482023) (lf 725164211797442572)) (node (node (lf 16711622837) (lf 11408850964) (lf 16711622837) (lf 16711622837)) (lf 23757471850) (lf 8043483061248158040088) (lf 1157533966220705818))))) (node (node (node (node (node (lf 9262121092) (lf 141297579786266) (lf 9262121092) (lf 9262121092)) (node (lf 67623924883483) (lf 135247849619476) (lf 67623924883483) (lf 67623924883483)) (lf 1621357445551554600) (lf 6420241640352802766872)) (node (node (lf 113809185431687) (lf 945866983227408458) (lf 113809185431687) (lf 113809185431687)) (node (lf 46734412161093) (lf 10335617050) (lf 46734412161093) (lf 46734412161093)) (lf 138555311210682) (lf 8043699237328807100446)) (node (node (lf 85835946946058649289785356) (lf 1125974681821544456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5436448785) (lf 137452242026566) (lf 5436448785) (lf 5436448785)) (lf 3227943) (lf 8855392028460266979400)) (node (node (lf 102266125508746) (lf 9224479999337111142412) (lf 102266125508746) (lf 102266125508746)) (lf 121510733373595) (lf 3342709) (lf 765700456734605324))) (node (node (node (lf 40134926016521) (lf 115459526115364) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685107381) (lf 950292) (lf 12685107381) (lf 12685107381)) (lf 8255348851) (lf 7379409283991684235292)) (node (node (lf 79724190736521) (lf 10805477480) (lf 79724190736521) (lf 79724190736521)) (node (lf 40136939708425) (lf 14093533220) (lf 40136939708425) (lf 40136939708425)) (lf 2105473) (lf 9297996775047603634216)) (node (node (lf 14966579355) (lf 1107962482066096140) (lf 14966579355) (lf 14966579355)) (node (lf 12470512453668972429395) (lf 1126015363751772242) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 3408193) (lf 9372026969911710318676)) (node (node (lf 7010555477762724118670) (lf 765690006542303246) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6241820749) (lf 3383707) (lf 725164211931660302))) (node (node (node (lf 11476770955) (lf 93469293445162) (lf 11476770955) (lf 11476770955)) (node (lf 4228243487) (lf 747682205102555162) (lf 4228243487) (lf 4228243487)) (lf 65428660084791) (lf 7895990175650529263644)) (node (node (lf 14429905055) (lf 78074452492296) (lf 14429905055) (lf 14429905055)) (node (lf 120410416455883) (lf 1125991174495961126) (lf 120410416455883) (lf 120410416455883)) (lf 3383707) (lf 9298239969427482083368)) (node (node (lf 1324087980348211239) (lf 76973598867468) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 1761367) (lf 3195211) (lf 10805583892)) (node (node (lf 1523892) (lf 137448483930126) (lf 1523892) (lf 1523892)) (lf 6375989279) (lf 8043492064049366286352) (lf 91270269943828))) (node (node (node (lf 95118293049477) (lf 111061479538756) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564861) (lf 891797393312874522) (lf 1564861) (lf 1564861)) (lf 140754200232120) (lf 6862963501421172195358)) (node (node (lf 50029859676187) (lf 6272640657369000624136) (lf 50029859676187) (lf 50029859676187)) (node (lf 990906280989769868) (lf 1126008766681628740) (lf 990906280989769868) (lf 990906280989769868)) (lf 3375389) (lf 9372026952319524274228)) (node (node (lf 101166882300070) (lf 1107962482066489356) (lf 101166882300070) (lf 101166882300070)) (lf 14564384981) (lf 3228003) (lf 945844441561317384)) (node (node (lf 16577388711) (lf 6979616788) (lf 16577388711) (lf 16577388711)) (lf 1826977) (lf 7379517363785671557136) (lf 135250735710228)))) (node (node (node (node (lf 1122439) (lf 1107974029354909722) (lf 1122439) (lf 1122439)) (node (lf 12819325099) (lf 13288128532) (lf 12819325099) (lf 12819325099)) (lf 7181262891) (lf 7822230218754297856024)) (node (node (lf 113811198828687) (lf 17248632906) (lf 113811198828687) (lf 113811198828687)) (node (lf 1630279) (lf 10335715354) (lf 1630279) (lf 1630279)) (lf 14020102025499227422780) (lf 9298140884738121613342)) (node (node (lf 121506572230797) (lf 9224011624975863758860) (lf 121506572230797) (lf 121506572230797)) (node (lf 16174948559) (lf 9224317903835385970762) (lf 16174948559) (lf 16174948559)) (lf 3162411) (lf 9150548940839411433544)) (node (node (lf 11068316686594672508940) (lf 78072305057806) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 138003407855819) (lf 3277175) (lf 1157533965281181708))) (node (node (node (lf 1188989886728962057) (lf 17247928356) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12685058221) (lf 1126035154961088532) (lf 12685058221) (lf 12685058221)) (lf 8255332435) (lf 6346436651858344083484)) (node (node (lf 679957) (lf 2105460) (lf 679957) (lf 679957)) (node (lf 57729259970569) (lf 16778215460) (lf 57729259970569) (lf 57729259970569)) (lf 2105599) (lf 8855337967672552390696)) (node (node (lf 270365) (lf 693631312992616460) (lf 270365) (lf 270365)) (lf 14631485651) (lf 3195205) (lf 9150666042126304673878)) (node (node (lf 855780697969049742) (lf 78072305451022) (lf 855780697969049742) (lf 855780697969049742)) (lf 14832853205) (lf 7600743184681767469072) (lf 765700456868823054))) (node (node (node (lf 13624270987) (lf 909820594022334506) (lf 13624270987) (lf 13624270987)) (node (lf 12819325103) (lf 91269800181786) (lf 12819325103) (lf 12819325103)) (lf 136905775308983) (lf 9371783744745506291740)) (node (node (lf 117659959279768) (lf 765686706262409224) (lf 117659959279768) (lf 117659959279768)) (node (lf 119860593524939) (lf 7748542331546732412970) (lf 119860593524939) (lf 119860593524939)) (lf 3326217) (lf 9372080988917983051816)) (node (node (lf 100617059377319) (lf 747674508521160716) (lf 100617059377319) (lf 100617059377319)) (lf 14564384979) (lf 3391821) (lf 88519813005320)) (node (node (lf 11363716799950966136852) (lf 84664811470868) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 17114587355) (lf 6420241635954756255760) (lf 10805084180))) (node (node (node (lf 7527046280383705464964) (lf 17247830084) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2105535) (lf 7748524308352129875994) (lf 2105535) (lf 2105535)) (lf 69827377979483) (lf 7895990176750040891422)) (node (node (lf 3959676955) (lf 1125974681821151240) (lf 3959676955) (lf 3959676955)) (node (lf 114912858300559) (lf 1126015363751493700) (lf 114912858300559) (lf 114912858300559)) (lf 3490077) (lf 8043699252721969889338)) (node (node (lf 101166882300040) (lf 7748542315054057996300) (lf 101166882300040) (lf 101166882300040)) (lf 14564368585) (lf 3178857) (lf 17248092168)) (node (node (lf 3825541145) (lf 91266444738580) (lf 3825541145) (lf 3825541145)) (lf 1777873) (lf 9371846788543219826704) (lf 88521021095962)))) (node (node (node (node (lf 11208351879) (lf 91270269943844) (lf 11208351879) (lf 11208351879)) (node (lf 138001260044443) (lf 1107996566926999572) (lf 138001260044443) (lf 138001260044443)) (lf 16980517037) (lf 8043681219631762702360)) (node (node (lf 7600842271574581174410) (lf 1157562556744679498) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 179226167328839) (lf 1125984577426194458) (lf 179226167328839) (lf 179226167328839)) (lf 1153060609606779068) (lf 8043555127638289121320)) (node (node (lf 990895282853224588) (lf 765688905285664780) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1728595) (lf 137452510462026) (lf 1728595) (lf 1728595)) (lf 3326251) (lf 9372026963314640552008)) (node (node (lf 11879686285) (lf 693632410356760590) (lf 11879686285) (lf 11879686285)) (lf 9224371956933029675210) (lf 3219847) (lf 141296640262156))) (node (node (node (lf 6198790635083801870468) (lf 141298384797734) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16980091037) (lf 891797393312612378) (lf 16980091037) (lf 16980091037)) (lf 66528305913909) (lf 9150341751067296202780)) (node (node (lf 5704491029) (lf 141303753916532) (lf 5704491029) (lf 5704491029)) (node (lf 972891882211819656) (lf 108862791794726) (lf 972891882211819656) (lf 972891882211819656)) (lf 3187075) (lf 9150503887250951602216)) (node (node (lf 1319069) (lf 9224065668171392303116) (lf 1319069) (lf 1319069)) (lf 46734814781461) (lf 3342661) (lf 9372026973210245202010)) (node (node (lf 7583703057) (lf 9076689875064563744782) (lf 7583703057) (lf 7583703057)) (lf 14832804045) (lf 7379400270195359711248) (lf 945844441963970574))) (node (node (node (lf 1155085) (lf 11409825834) (lf 1155085) (lf 1155085)) (node (lf 12819292319) (lf 765696603612069914) (lf 12819292319) (lf 12819292319)) (lf 136356019486902) (lf 9150566931048665137180)) (node (node (lf 48932092846089) (lf 74773770174472) (lf 48932092846089) (lf 48932092846089)) (node (lf 119860593516682) (lf 11409358890) (lf 119860593516682) (lf 119860593516682)) (lf 3408145) (lf 7895990184446622285868)) (node (node (lf 1384489) (lf 747674510937079820) (lf 1384489) (lf 1384489)) (lf 14430134471) (lf 3424597) (lf 747686057956655112)) (node (node (lf 11437512784544570728486) (lf 891797393312530452) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 17114587343) (lf 6862972500923845558288) (lf 115459526115348))) (node (node (node (lf 1171471) (lf 141304022384708) (lf 1171471) (lf 1171471)) (node (lf 2105533) (lf 9076689881661633511450) (lf 2105533) (lf 2105533)) (lf 69827243630651) (lf 8043600158137004769310)) (node (node (lf 120409073885339) (lf 9076707886164538376200) (lf 120409073885339) (lf 120409073885339)) (node (lf 8191291231262545068174) (lf 135247850012740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3490079) (lf 9150566947541339553850)) (node (node (lf 1342130966160048171) (lf 945832895347048460) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 16711884953) (lf 3342697) (lf 1125988426656464904)) (node (node (lf 12416639129) (lf 891806189405683732) (lf 12416639129) (lf 12416639129)) (lf 1712289) (lf 9372026932528314974224) (lf 88521021358106)))) (node (node (node (node (lf 13356032135) (lf 17247535140) (lf 13356032135) (lf 13356032135)) (node (lf 4094074909) (lf 115456506216468) (lf 4094074909) (lf 4094074909)) (lf 138554572898476) (lf 9372080980121890029592)) (node (node (lf 44531361898509) (lf 141301337981010) (lf 44531361898509) (lf 44531361898509)) (node (lf 117661167575174) (lf 11408850980) (lf 117661167575174) (lf 117661167575174)) (lf 14093889002893577273406) (lf 7822230227550390878248)) (node (node (lf 10551960982613844549658) (lf 945832893064839180) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 7718215763) (lf 1126015363751673938) (lf 7718215763) (lf 7718215763)) (lf 3424567) (lf 9372026966613175435342)) (node (node (lf 25841409253391) (lf 693632414920163342) (lf 25841409253391) (lf 25841409253391)) (lf 9224362949183415074970) (lf 3416479) (lf 1157560353560641548))) (node (node (node (lf 7379454317793767399558) (lf 1157540564095877158) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8523341883) (lf 84670180261914) (lf 8523341883) (lf 8523341883)) (lf 2023543) (lf 6862972507520915324956)) (node (node (lf 46732801187861) (lf 630578722407284744) (lf 46732801187861) (lf 46732801187861)) (node (lf 1486237360290627659) (lf 91267250585638) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 3416479) (lf 9150548923247225389096)) (node (node (lf 160532187643941) (lf 891789696731217932) (lf 160532187643941) (lf 160532187643941)) (lf 120960776315090) (lf 3260743) (lf 9372063014101892137072)) (node (node (lf 16174686383) (lf 945833994858676238) (lf 16174686383) (lf 16174686383)) (lf 16980353181) (lf 7379409277394614468624) (lf 1107974028549603342))) (node (node (node (lf 42334217805837) (lf 1157560355573907498) (lf 42334217805837) (lf 42334217805837)) (node (lf 516153) (lf 93468823470106) (lf 516153) (lf 516153)) (lf 66528440295481) (lf 6346436652957855711262)) (node (node (lf 972878685320454280) (lf 693629113969360904) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12249052440094493409292) (lf 137450362978346) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 3424537) (lf 9371783754641110941742)) (node (node (lf 57728185999399) (lf 9224119711366920847372) (lf 57728185999399) (lf 57728185999399)) (lf 5973401685) (lf 3473761) (lf 141296371531784)) (node (node (lf 1564855) (lf 1107970178647539732) (lf 1564855) (lf 1564855)) (lf 106390194915959185433296928) (lf 7822203192758487072784) (lf 1318932))) (node (node (node (lf 43433863667727) (lf 141300532576326) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450145) (lf 115459056353306) (lf 1450145) (lf 1450145)) (lf 140204578660539) (lf 7600959365160463040542)) (node (node (lf 981886983952629915) (lf 9224317867551502254088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 999912930287337614) (lf 945864781184254022) (lf 999912930287337614) (lf 999912930287337614)) (lf 3309861) (lf 9372026955618059157562)) (node (node (lf 96218878664843) (lf 76973599424524) (lf 96218878664843) (lf 96218878664843)) (lf 67626072694811) (lf 3506545) (lf 76968230133772)) (node (node (lf 16711622809) (lf 111055641018388) (lf 16711622809) (lf 16711622809)) (lf 66528037642313) (lf 7379409281792660979736) (lf 909815645750247450))))))
set_option maxRecDepth 524288 in
private def p17116 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf3c252431386260ec41fc4315862a02a20d9c1b3084113c61dc849689df04dc08b44e5844a123a26fc0150121088e097822300b2043226ec04905a1136e286814a898f2f0c14544bf83361246173841e806b131c25884af09661d0c04f83f107d60a0413e827703a2124437484010d9e05bc0b38035097e0d1430f80bd0e59131e25884af09661d0c04f871d07fe1246454882b096212bc13e8277092112fe25884af09661d0c21984c2894f0fd41f882b489231f740e881cd0dd110d62bf83c58ac2136a1b0c1b70612028a06dc13101b508f65b9800683db0d5c066411d8ac213ba079c11d0cb6193c079862c823b047433e80e70df5047607680e50d21027e25a84af07d60a0c13b823d013e045c32e40c186520d0204fc4b1095e12d43a083ad09661cfc253827d04ee027c25f859d09220744373409f895e12d404f87630dcd027e25784b509661cfc04f83610e6213740f680c10c39027e25784b509661cfc2588741086a08f43ce84af096a12cc39f84dd03da18742638105013e1cc4060c0c309c9027e2ae84f3096212bc25a8741075a04bc11e84a707ea0a0c14084e501821a4c1e283df023a01dc04f80a90bed131e25784b3096a1cfc2588741086a1f920f6c1ed025e0d9405c80d889871fa43f24433896612bc38b43438b26137a11ec4af096a08f430e84b1095e12d43a084b30e7e0fc41f5827d04ee0d140e8872716da1b9a11ecba310ca015c25a84af07d60f941418007008e010c02280490ebe2cd432e8693068613940618731078a08f40738737073a200c0f08842847b12c425784b50e8208941d6812f094e09dc137810b09ce13bc26384c309e2168c08f848d047a11a410c86fe868712bc25a8283166a1a4c258874109661cfc1f883eb07ca10cc21a87270dce0d0c38f80d3065e07840e1839d0dfe200c07287f28e3f12bc25a8283166a1a4c1fa83e506520d5c39b82f701ce1c7c3d4880105d61ff2432c3f1050609f400480de8ebf0fac1418277178d138e2b084e28e2f079c22a46c9844a0432248c43509211ad65e9875f10ca0aa443744d9896a12bc26c83ff0d91136625a84af0d6a1c5a260c4c109b1169e2d384f097af0154003458b8b2e162a229c4b3095e0d6c2294bd38ebe0abc5e94bd58092001a364c4050d911ad620086b497a70a9c43f4b6d886a2db25e8c289179f2ebc09f4bcd84fa05bc0b38011179700240034bc996820ff25a4c1a9035a005c5a44bc7808a044a5c7c4b1095e2e3a5e2c28917872ebc09e44e989d2167c26e457b898215ea5e0c087000d1d8e13e827703a11d7e3b1875f054a1daa5dfc28104fa059a5dec053000d2eee14a8bb985162ede5aa8538892308842484bb58b3e16725d9cbb3051912de25b84f902812ece29b850102812ec65bf814a975f13fc29ac55b0a69139613e827703a20712262c4c509c92eb619b87e49757012c5a647e98fd2116c3ee4ba9851214b61fe852d174f16542b14ba5842207225d1c3f1050609f400780de974308540e44b9f8096040a5cec21501f52e6e09280fc973301140034b7387ea0fc400482b8899316542644b5f896212bc5af84808a1b14345b98294972f0a04137801f0032069a5cac35705412e4e0258006972307340a04b8f8426120a5c5cb8b02192cd613783e502511f163c4878b05091b863e287c30509149e29382648cff0ff459a81768cdb19fc03e807b0cd919fe33f80790dc114962928264971b01140354b8b87be13a42cf855c906720cc08345198b3e1462292c5250b4b169c2d24783903e207414247818f061e04142483389de0994261852a8f931f1c3e48284906320c441982848f9b1f2c3e6828496cb0b042c6cb6502f114161fe85050291134e2c684d29713084c0c44b878b3e13a22a0c143096212bc140827d02b6059c35a846d0d65144e2ad8540897312e42894b85833e05ea5c1c149170304fc5bfcb6b0a052df625983f107d60d1419d87088e5f12d4259872e897b12f428b4b7b881e0b145b2817a96f312f42864b778a1a0a5c5b9c4bd0a851cbe20184050e5d2d1e5a383fc8a9316342a44803896212bc40184808a0312f4280480396be2dcc40180ad0fb12dd60a0850f96d6143a5b9c0b110152dc600780068aab156c2aa45538af2154a379c3fd0a0b14142cb85648de312cc25886f1086a1bca5b7c15b027d2d7e25884af09060e3c1098b5e96db02f43f24b6b8b2a13e25b4c4bb05850256053800d008602525a3c56b0a960b122b3c567168d2d9e2a28549096e12e427c852d0ace04fc146843107f92d9628a854b8ab6152a25dc54b07fa12ec2b54b63905e056c4544b5f86f2050c25a84b1050209f442c888f081e22bc4168167114a056c5af8b53116210941fe85630ace12dc25c84f90a9204f41618b6183160b6420f4b5f914a21c425984b1095e0fd41f88881056a0a9435886b308b610d4458869d038611525a8cb5103912d760218019000d2d6e162829716b32cfc2a34b5785860a342a28b558b2a14b25a9c4b3095e0d542294b5183a605325a7c0ad0fc12d3600a80069697010c00680069693010c0034b47884a0ff25a2cb3302f52d0e1fe82971683159459fc5970a75144e2898178967b0ff459a817a967716342894b398ace0ff259bc357065d2cd6289858d0acd2cce2888b318b2e1412597c2990569) (q (ReplayFast.packedGroup 6 0xc140328bc0860b015c1f883f5056a01dc18286b5001a0eae004803a86c30a045e64305896a12c435786b30b960c141d5836105ba153c26b423d915212d425882d9083e0a0413b815716c6058c4228773003e054411e87270116068c5e5819a8e4f007c0a884b509620b6420f828104fa09dc13781ad02fa1c9a11ec15716c6211400f8151096a12c416c841f050209bc14e823d1772224c5d3879d032a06b25dcc4b50962107c140826f05a605fc0d6423d85b208f4449804f05a508f65d3879d008608f25d3c2db10e92e8e00f8154973f096c094486f866221ba5cac0ad13212e2e0568a0e96db0d1c5b2c33106552d6e1c9832e96a30ba414b422f845e06e414247958f2a1e4c1424b4f815e248a5a1c45b08112d060568a1c8ebf1d7c14b452586920a52099c52502652cd60578a0493b302bc4f849cf85460d1c14f47d58faa153203ac075000601c2455c48709060964286487f86ae0caa437c379065921361518157178912e625c84fc8ec7067c3b18b84906706740a6482596720ff42a4853505860de419683310519201e1ab829e8af30a8c2bc4117868e045a400c3d5065d1ff61c2838d07f11c3e59c83fd0a9214d4387431d863a0a323f9c51305291fa607e8137021e0fe23f2c0af11a11f7626a85148fab12f40bb47a982b204f23b1c20116a11d7e174809a8e870de4162474185d22d6a39fc19f02991cf65e482948e6f2ce40cf8b3b02ed1c7e15282948e3b02bc4e7470f851a0c7416146f5833e05da374c2a905291b2605789da8d7b074c0ab81528d5b116c21e4693827204d4066459f815e2762030c09d00c1165e05789e88b2b0a9c14a45798af20a722c9c50f0279160e22d865d0b16112a2c0c0af13a115f60e98ba08af30ba41604571842a071a2b7c1790402071c0e581408ac30bac14b412f825e2e2a2adc12f1065148e018871c89cb014c38741b3895a06ca24fc4ab09c9127609786c8821704bc0854107825e041a084c12f02110436097810c893712a424e41338952127a098c4a90935029609980a4814704cc05140d982620362246c4ab0919123e255848e884312b421044f78ac213da267c523099d13462ad84d0899b156c26645518afa15422abc5930aad147e2c9851e8a9f167c2a7456b8af2160a2afc5970ae1132e2cb84ca8abb16542c0452b8b2a15ba1fec56b07f90f7e2af83de8a5315741ef42658a560992096c52904c9047e096811e824304b4090411b825a046a091c12d02451436257850c89e312c4278431582760c521b0c13306c119f600e8b94815704ec0554113826e044a054c13b0151045609b8114884712d42114565881e0b0a06fc13901bd119e2598466894b12bc252446589661192231c4b308c504a609a8128894712bc25144a1895e128224bc4b1092d110e023844287c7015416b42ff8062213217cc043014e01ba135c15b0295026e025809a83630bfc1f182f8835706ac13581b08ac72cfc27d4541896212bc240453b89f204f225dc56307f911ee028821103110a0e25d82c506f20a0c1974443832a061a141c3471685045e1bc832e8063045c421847b05060fc41f2827d04de084400d81e10886054c0aa8129030200c2253cb590589110e0d1801702a9045e08b8b8f1169045e44084b3095e1c7c4528117068e129c458842b08860ff42b285970a760a541528870888720b443882a50a81045e0a18bbf022e0cac253867d09b212cc45884430d260a4437a86b08d270cc443882a5073b2ee41494117873a01540a183f107ca0a04137835d0d26084408b469387e20f941ae84a70d7a1a4c35646c1976e0a22356c143050209f40b3867c873b09f413b839d0e4d17c6205888e873b11a40a18211094e22941f583e5073a12cc44785f1177e1ab436084010dd11cd60e981c48e6712cc257871e822f06240d78125002a03ec0668117000d1cc60928b9e8e5f0a94396c33505151c9e0e881c689ab156c26a471f83ca1152018c0cb0062001a38ec84d10aa0a944244713896612c438c846f0e251c5e10b84828e2b116c225471182c2052a387c39105ad1c3625884af071e12022c7c5790b1d1bfe1ca88028d271a4c45845c580fa01fc2e246fb90fe22ac1a488988d5b12cc35646f582b620b2356c6c10d860ffc35646ab9086067c42c467d896619f4355469391020d2444e467d89661a4c397867c8d571a4c38784010d5513e61fe8ba709f11ba620187128dcf12d4258809f0e6a11c437a46cf84220e72366c52d0519045e432828307d609dc08b46c1896a12cc3888733080a1b022ccc0150b3100c601880de8d2712d434946bd913202c4403464f896a12cc258864e8d271af4397870c89b312cc257809f09b21a4c201871a8b330494069451783ca072223dc1e1039111de28b847b0a461662239cb4f101500d62398477006915a62b483fc8d8f1bcc0a546bf84020722349c4b3095e1364366409b802a049404d469196ee053233ec3ff0d7d15b62b683fc8cbb15941fe465b868e0a5a327c73d0d8e101438a447588f211d401a462d80122dc230fc2d9058518762078b648bef0a9414445f190160e0445a45c18bb617c403f85c08bd302b43e6459d87fa2d04149457f8cda17a2020c3eb07e20d1413e827703a212cc3ea888b112a21a44128893039a0cec22d86e4807f0104000803e8a1b) (ReplayFast.packedGroup 6 0x12c439c84710ded05ce25984af0e7611d4381413182e6109c01a8011096a12cc25884af03ae04c4434889510a2116c38c871b08e211b437683fd02fa14d4229841e826321c40eb8173050209f413b826f048a217c22d8130848b102c0b9842708d200d425984b1095e0fac1f2824508b61c6438d84710e261b3c3764245896a12c41fe853505120b6416d841f032a1e7a0ebc1d702e508f601a836082e705cc01a8893116e102c215882f0ada12ec2808b5510ea12d4258828905b208f42c9841e83af109c01a888f081a0ff42b6854b097a075a0b9c03102e622c4215885b081a00d41fe856d0a9612f444981d7881a00440ce84b5096205dc0bd818b08ea187c20f41739162109c008819d096612c4257845b0e321c6c23684710ada12f40bd8031050209f413b826f109204c65be87cc806b12cc25884af07ea0fc4457803500620ad41d5813108d20a64182840d10aa217c22d871908da1c6a098c3ab02e60fc41fa8035056a0fac1f28433026222b4386833f06ba1bec3598704826304c438688b4826310cc1d58011006a00c417f814307e20fd415a88af096a12cc25783eb07ca0cfc1ae84730e0a1c2c38487070786116c230840102621aa42d4814f0a3e1bac12281d688e71abc0b94433806a05cc45282a511010eae0088035006210cc17f43058a46103425f42ff850209bc0d44299915e109c0b980350022067425a84b10532107c16c82e505fe12ec5aa82890756135c0c6830485ff148c5d44299915e109c234803500620044140827703360544174829905fe148c29d42998316067433f4173806a00c44578011033a12d4258828104ee2124239841f0316066c02482d502e60a6443b84270cfd05ce0188849081a05cc43b4473903e00d40188849115e00440ce82d905ca1e2c0c68473053221da239c0311092109c206830486ff0b940cd4035806a21c214cc54102e70e541c787f9016221aa01ac011003e22bc33e8055053200d414e82a105a60f8c151834705b20de414485330aa61d6444e403587d60fc44578299067e19f40b980550022007c1bf818b083a05f400b82d506f200d41fe876b113900d644e83350ed613fc4168b9102821bc401a87ec86ff0a04137801105e606bc1f583f1115e0a6419f867d00aa12d425984b1083e061c16385410866084444e8335114a22c445a880b08b60dfc39142998022007c14c847282e710940b94299900e0a64371c3f107d61b061a2832a88e71394239467d915e004400f828104de06b402782f3053a0a8416982d705460d1c16c8379051214cc2a987590cfa22722e5c5130525164e0c5813c88ef11dc0bd401f850209bc00c801f035d114e16c8288802f004425a84b1095e107c0be8482802322bc00b801108a622c20b9c4b1095e10a421385cb09020e3c37f88a1086620fa008c871084a20b43608593002e12d42588859114a004422d81730ada140409e818b031a107c172879882e712cc25884af07e20fac20688b509020e3c1bc86ff113a0cfc4218335003e1b8c3b5817309fe04f238ac4250e291dae2aa8535066a1d644e7828a8eb310a419a83268d83164c02a8017030a107416a8379031621c441688a5115e004409e84ff0a6a1554360889d08520cd4145832705460abc1a3876f00260a7a360c39108e5164e25a84b107ea0fac2c986ab05ce107c0c58799111e21c441688af05b6004409e84ff0a6a0a3419d87e08d57065402381848be322e42e5c425085222ec5a988a28b27172c25884af111e216445a8871090612041008379105a103c00885f10316164c0bc45f1896a12c420f82d9115e2d9c16145cb8be2223c42c88710b960ba441680110d82062c35587e08d8304f427f86c109f9004600888a48d5712d4258841f05b20b042a28b55051a0cec45745cb8d56172c00b46ab8eb2005c1fa83f10d561ef400c829d06c2025415c475990b2223c2f8801708a622c42158759096a12c41fe856d0a9612f42b28b6102ed1d66458842b08ea2cf2296c52d05151d564e784088e4f11242c785688d83152c59d82c508ea05e2359c899066a22a2357c6af175a227a357c33506761f622e5c1e1174516765d8813c8a9f19742af84088a77218442d84270b3912fe4428877054a22b200bc8a5105a21c444082a50062216400b888f081e12d425888af097e0b6420f818b0a760a2c1988335113a0cac1a387f309fe0ff421881408a7712c425785310a6a2cec1fe8179084e080424188b4897f103c25884af051214c429a854907fa15942138379090222d21b0c4b509620fd41f5828104ee12fa00bc031096a12c41408277002e05440cd841f05b2229441683610023056c0b18157108600443b744d7850209f413b826f10561e0c152882087570a0413e827704de1e5c3c782a50f890d86018885910e22204452882d0f3206341528bc482a3012417282d2802300440a8430580622ce41fe8b3b0a6a05dc424852305110aee0c6853a802f005c174887111022294032c2a500c9021e5db829280cb1b04149401787ca0fd417e804f006212d425883f1050209dc16c841f03360ad40328361010e0aec00b800d06090aee0a8882d07560aea043c0a7010e0544182c2bb0eaa20640b0882a85770aec3b5815b0eb10aee0ac81631081019601884b509620b6420f828104ee0aec027819b06c2))) (q (q (ReplayFast.packedGroup 6 0x16a428f8634817309ec09d8135026e09fc09c87530046032c05c86270c6a05940a780910a76190205cc139026a1d4c065802304f604ec13f80b90a461a743398165029e024436c853b80f21eaa291c139026a032c13d813704fe10040e1816501f61a8c33180e50fdd05b613d813b026a04dc13a827f04da1e242a0816d0b7e189c302853b0ef51486056877c82db1dec2a0813b026e05b405985b682db1dec2a0878904f609d413f826d0b2618140b687850a46074c0a385030c3e1e020b6c5410c0a1dec3c4827b027609d413f826d027205b43a4803f0f0216a4290814f0a4505b63bd816d0a811186230810c82db02cc0b6461f96aa2dac14580bd027d181609d813902ae008c01f87488a8304e409b85fb0a82000420045f18496186a2d4c0bb01720e022c9c001000604ec09a85a881830fcc1f680c08a83150409d8139007e002a2a0c785000204d409c877b0a82074c065454182ae0004001813b026a04e42a085ad0bfe164c2d4c19d00f202443bc45938f1209ec13a827f04da1e040a3850b0a0614d45b5828b017e04fa2a0c1570f1209ec13a827f04da14ee05d80b907021e020b6c02104f604ec09b827f027216dc2fd80230c6a14840b68523827204d400080ca8a4304dc09a8627027616dc00080030122190403c87788a3f10040b24519855e0a943b040a9862202a2274c1f903e6054a04cc2af08b60a2c2748408812f025c0028098876b012c0928731048f03ec1da84ee824701e4123812289ef07d40dd816d829e05b2128c00f01a5031e06381c904a204a41a984f6818f095c063812909ef0f44197436f86de0d9c14f425984b20f5422884a489e308cc27844e98a6a15d226cc04f05e60b4a1b5c36b08c5135e15c829e815306f404480a8879f0f3c23f84a0849b09541268030898712c41f1829d054203de1e580f6897f01440c344b9833a061225bc3bd09dd12d6157828889670d6c06844b180aa0b4a1ebc3d7094512be153828887a70f341e9832e86270e3c1974229831208a40c240f786d20c4a038c195088601c411580f70225124619d828a820b1fc408287c6880304d409c8400861f04d409b821101f506fe18781bf0845123e0078b9889070d9c23ac3d307f111ce1c782d4888b2cc459f8295088a052a237c3590655042e1d68bb5170e1464247810b040e063a020c161081201040a5446b801213ba083c25f04ba041c230c4e901b10dde1bb846688a7181434f80bb0c65112e1c7832c845f011c0c2824f030d07061d883b7065901ce039806d038202aa008c011045d10ce00887e8880700443fe431380220c4a1fcc01107f10a16008828487ff06440c243f585b20ba416943f189ee1482137c26f0d1d0fae25c814087cb0a3429a85848757072c25b4381979e0a2a1b0c2e905250c16329868701ca1bba11ec23d0c7903b6310866b01da199a17cc55f0b16102435e844a85030df45b4427d840e05ea137c6f901ca196211ec0e70cd1068e0a780ca82ff002417c41738a6a0a2a04fc05307220b5201ac17b0fba0212019c055030d00c602a8188803f02bc3e440178aba12ea008c011006a005c44b888b006612cc25884af07e20fac4348893003e222419f83350062027c1ff872908de1caa04fc4b50962027c23787248063004401a88691126007c444833507d60fc419f801707ca0e5c4458033096a12cc39183ff0e41007e00f83050061005e5c7801e80230fd411e826f006a0f9417d8011003e068c00b840b116a210c5af8172802f08f400f83f504de00d41f282fb0022068c452882d00660a0413e816707560a8c26c82e902fe0d8400b8b390ff220dc2a48803058a0e0443b436188d62e3c2f8417f847a007c01982a3050209f41fa826f006a0f9417d80110346059c45284d9075605fc0ce80170ada20dc5bc808a82ff12c4257846b0e2e17c200bc011047a007c1fa826f006a0f9417d81a3114a00cc140827d02ce0eac15184d905d212d42588b390a920b0416282d905b611bc20f8017032a1e8a045c15b0291007e11e8011003e09bc1fa803507ca0bec0458007047a004400f817f04de0fd401a83e505f6023c1b088650803078406543ab854612cc258864f08060ffc365426f80660a8c008801f053908f60198011050209bc01886b5047a00245a442ff839a04fa14cc18d172100ce01988a484ef10941fe40338e6600ca10bc2e90d2104c6207813083af056c09e81ad96fe0522020cb790aed00ce01988b5035a010425784b109060804008819d171e21642078b3c835b22c421288ae808300d4020418183a6072c0e24173806a0fd41f583e5002e15041738399042e110a098c7d5058100ce019813102e20fc41fa82b5002205cc5cb8035050209bc00381ad00860d820bfc2ff002105ce01a8b7306c100ce0988469006a00441fa83f107d60f9442c80310302110c14c817f04ee0ae4019817303ae0e5c182c3570dc505ce234803507e20fac1f28173072e0d1443f4277803e001a0b9c09f02e6100425783f507e20fac13e82770572004c003803303a20d1427784c30c721a8405f86ba853300d425a84b107ea0fac2484181806200d400884b509620fd41f883eb030205f420f82b905ce09160098bca83af12d425984b103ae11d423786fd0e02100435341d789621b9c0eb84010d8a11c435241d78966) (ReplayFast.packedGroup 6 0x7940e240db8372069a052c0ff014a03d405280ff01d603fc0528135026e03c431240a5826e029432680ff026a0e92052c0ff026a113418580e5021604ac079825f040a08fc1998365014a09bc186849f0b420d0c06d80ff089a039409a813b0b8e0c2c085812b01e608ec338823903d219da052c0ff089a0c2c072810b025603cc09a8137047619c411c8677040604ec2e3821b082210e4052841b01d902961848059031e146c1e280a503d3008401184f70cc904ae09d813501fe113407285c7026e12b425584390d1e105420b868700ea016c3a2410b827604d407f844d01ca171c0db8439026e06d420980ec81e704d407f844d01ca0c2c09b810b03d207c433b8333075203cc095826f061a0af424f859b0b4a0c141e18689089e0f22182c49b087e0f22095c27507da122424b410b889a086c095812d0a4e15ec08580ff089a0fdc13f8421084610e2085c13b026a03fc22680e50b8e086c09b830706120c1421c8415083209bc07680590215113607f813501c619ea21cc135026e1954072868a866703fc19986f684df03fc09a813704dd0cce09a813706650fee09a81390002033217cc45b05f10fae1ac832e87bb09fc13681a887b706dc21040ff826a04dc07f880887b3012417282d487af067409d813505d2025c03e87a6879f138c06c423f826a04dc11c823f0cee0ea407943c987e609ec23243a987ce09b422684a4874b03bc31543338cae0394346430d81ca0eb4347430b826a04dc09c860101ca17f215ec135026e11e4238826e84cb02b405889e484c7063409e426193f602b452e425d83da135a125c2a50e79088e0fd837301bd087e0fe846683db0a7c18682a083cf0fec1f541ad85aa0c2c16b41a585c2027a0d1c55f09f506860018b9a82fb0844019416d866a1ab20a7c391065d051e0d281a10509048e0e3812183e6072208ec30b03820cbc241832c82370a2415e8292823300245a5410d83a6033a084c0cb019e00741ae40c1818221ea083c13b026a0064179809281af1edc1c887a681830e443fd40bf82b206b43d440b984f609d413f826d0f2a0e443be40b78ff60a9c3a840b3826a04e40f640a18aca103c2c6407787e604ec09b83ed027201dc2db85ad014202ec1a285ea814304ec09a80770b7e04e42d681370b6e0004001826d0d26028406085eb07520d8c06580b3017202fc08f87c1079203ec05b85ee817f04ec09a85bf026e038c2db40b989e613d45c38343021a098c06c40b788a20f3a059c25d04be1182050c13b026a16fc09b85b701fa17b407387c080ef05b40048001000609ec13a827f04da02cc3a787470f9e1b8403b8023016e02e41ed83a507520e0426381eb043e06d405080e3020e156a050c13502721a0c05086808173000c000816d001202cc03b80b7017202fc09a83f307da0d8c1a286808173000c000816d001202cc03b80b70e9e008c3e7827504f609fc13686e10e8e04d40958137027202e41ec83dd06c6035c1458381098e14bc10f81b5044603340658b3109ce13b408e81d30b4e130413281230146092c08c81470f821f2407e80fb03ce03041e7870a8173000c000816d001202cc03b80b70e9e008c05c40b78e9e008c13d8135026e09fc09c863502ca068c09b81350c4e04ec04880b70c8102fe0b6800901661d3c03b802304f609fc00081350172147c33140b984ea09ec13f826d0dc209ec09a827504fe09b409c80e30212041c27384eb0196169c1a181d30236036403c81eb027e13ec598814708021f2203bc135026e04e42fd85ff01c601da05bc0790f4901de09c81370bf602cc0008003026a1f0407e80b7075201da05bc139026a1854050c0c1019901de09a8137000602cc3e080fd01420e4c13d827507da04e403b81d1092e183421c861880ef0cc40598139026e17ec08484ed098213ac2ab84e70b4e028418b87c1026a17fc001833d07b20f741958077024209840514077826a04dc07e8391027217fc1f383f700ee01ec309835705ed02860018137026a05b405987c101f603f409c85ff0bf61f3c1f983e702760fb43eb83410c2a0ea419a8109023a168c05c8397016e028403c807b0f96182c309817d058e01d205cc46908fa1864112848c814302cc09c81370bf605b41f983ed068218541d48109170e1f5c3e78333000604d43e080fb040203f41bc85ff0e8e00243a7812b072a1fac206842f016e01e40508477079214a205bc135026e000c05987c101fa0e5407d81390bfe00041f3813b04da1e9404980b9094617c2059c16d016602da05cc139026a17fc13684e70b4e04841e4861b08fe0f5a05bc139026a17fc09b85fb0012000400180b9017e03ec30880e50ea21fbc00080b5016e0e0420081590fe102fe0008139026a04dc2fd80b50c1a070c06540b98172053c09c81370bf604d406680cb0182185405f81c30c19053e09c81350bfe04dc2fd80fb0c2203943fb40b9827204d42ff81370bf603f430b80e70fed02ce0b68009000204d409c80b30eba008c06680cb03a610041a383f304f604dc1f6827f106a059426d863510c602ec1ab83410d5102ce0598003000205b400480b90046053c1f98135026e0fb409c80cd068e14ec0e18649017a194414583410a5e0d5c59f82950ec114ee09a813701f6148e0568750829f04d409c80ca817302e413d813704fe)) (q (ReplayFast.packedGroup 6 0x129c28f807f08361d8215ac3f307ee0ad2036c13b026e0f4c20e806c86ab04ec09c835489e709ec13a827f04da1f3427987d28a530bac2b08b59057d149e13f826d035e129c3dd4039827604e401b803902ae0a8c26d450d826a04e428644058e9e02bc3b3407f827604d402e809d0b81017609d8135080a0174293805f0b7a01fc2e74527827604d409b85b500fe16c202ec135026e017403d805b0c411016293805b0809149e09d81370ba6017c2dc451f84f609d413f826d0e921e3415387c48a37012c07e44f3881e106a255c4f30956218a28cc40f02ed007e00f883c8a1b079406544fd8f9213de05687f089eb1f4405687fa89e712ac43682a90eb913ae0cf885689cf0bac44644d78dea131e599873e842f067410b410d826a04e459f8b31052e05341a3810c895f1e9c229c0ad0f49101609a81370c8a01e43144355801e00e217bc7d3015a1ffa0b7c4af0f95036e3ed882907e609ec09b827507da04e41a281d105ee229a03bc4d7083a09fc13a819b00ae0fcc13d813b026e0fdc1f6813908ce036c036800902de0ae41a281d100ee0bcc41488a70ed21f6c17bc1cd0676183c014845285e709ec13a81d1026e04e415787530ee21d3c17981cd0dca101422940db84fe09d40cd827b04da011406d82038bd21fd206dc27f04ea066c02280db100a02b43ed40db831609fc13a819b09ae000c002804509c60fcc13d813b07ee04e406d833103a20bdc15182b9056a00dc0ab8167027a13ec27e8b3b098e0cec19a87d706560d1c1aa82030fcd131e448840f06870d0c0bc42f784f609d40e883f308ce04ec13f8139007205bc179880d015a1f8a179c33b0e9e058c157869d086e1ac20ebc19f03ad036e0c5827f04ea066c26b8003000a011402184e307e60f9c09d813507ee04e4066834705e602cc1ac82b505ee00e425584c70516058c06d852f0ee2080c3ba42f3826a04e406581d308020bcc3f880b11079138e3f780ad0f85135e20e827f04ea066c0c584d7008a1fdc05687ce89af04ec09b806d00021f3c09a813709ae03f405687f689af1f3c4338847081e0f9c09d8135026e0fb41bc80ad0fee03ec100817909ae14541cb854b058a0ba4059809310c60bac3d844d7826a04dc5ce44c18f9e1d7440e83f304f604dc13a83ed04fe04e4439834503a205bc43681cd02c6114a1bfc27504fe0dfa25cc7a5096702bc3db40db84da036c25387ad0f7205843a644a7827604d425344af815a1fd2255c5190ed20a9c43e44a78cda129c2ec807f0b7d129e09d81350afd0fbe09d8139001e0fba252c01d0965128e1528bba83770b6c5ab415382a606ec0aa449f894a1434400449d86da0dcc195436986d22cba24dc36707720fe212ac255049e072212bc25701a1125e00a80d0891f003c06543a58af606ca089c1f302260e945c4448d82b22e0a241c3c906590c36186848284a301540c2422388de0d640f280e504a2088c067423580a208d407d43bf83b207ec0654115877e0452244c4c902b2118e30f802e86eb0dd4231448386ce0e82161c2db05850236046810288eb01a425b42ed80a60bb20b6c42502d909f6206827c8847014c211441780a6105a20ac05108e9100600d840080770024053800d00750bce0ad859c81ef013c179801901ed0b0615282c10a2614d420a447f854a056c26d42c189fe142c160447d960e1034566447996f20b0223bc40b152511d60c9820d030d11ce569840d164511a62348acf08162b52234c40d081e2c3a1c3c40b14290bb617682f107f20b8c1c382d481430b6c0c680a088c32a64216844c820f0f5425140f7853a0a8408382f301ee1362228cb0f08562c32227c25309491136541842b150910e61ad8456886b14d42a58579051110ce1ca83d888470e5416a42c182b60b02210c255034d106e17584a70ac10f7e2a883de86c30d8404a441985d2196a131c15b04c50c5620c84ba846b08d40c3403d806e0c5401e441996aa17da20bc39505ad021e1538086882b0a4c1fa85f6858304f4160808a8827072c09f4087810e12ba11dc16304751046153829287df00e4426803687c30a9c24843bd8a020bfa089c213030d01be153839c80d701ac03783bd0225028e05184068313083c0e4825503110f6e16b82d307960ec41cd4381855e058c1c043d3826e04ec03543c986ce0d121e2c99f015a263a1e1c0470c5904860e8821302410eb61a38456875307945d043a584aa0042116c47d04590d361a6836f065508b6116849687430b5c0d68474873f0fa41f78344815706f4055437786b2115a0ccc3d305ed065e0cc819705090d965b58b550aba04fc145840508790d0e10081c686670a9c145430f815e2642186c3af076e0b52185c40f05890c260ce8148860b084c0e342f982b21ea40a482c1831612e208ec38f08e6047416b42bd875e0fe2137c211038d097e00e829e847f144c29a811a847704fc21b84088473084c221421f854a14b210dc2a702b20e0207bc0f705ad08161c783d88407109417c41ff808a10ca038c04700e106de21286ac814706dc051416b8012123a0b4c16b04f205a20f8c40f058107a61d6849c831f0dc410f40b3803a02ca083c04f020d04ae028830e821707fc1bb40ff888a102207ac05505a903ce104814681db0e9c16e40a38612028c21a83da81d70e841f0839e81cb) (ReplayFast.packedGroup 6 0x144c59d8295116609f405b87f6807301cc02f801f0802009c18b80b3071e0e441368275043207240e9805904fe069c01c8009033601d405c80ad0ef501d61368275043201d43fa88130fde10340c684d680eb09ec13a827f04da02b43e687eb0f86067c103818d0da101ce00f8401004e0e4415a405f8802009c00f813504460e4409c834707f60334002800f004a0ad202cc84b01821ecc441820700bd00961c8826d04ea0e3c10c81c7065613c41f384a104fe069c0b7839104da09d41c782190392074c18b80250053114c06b4025872209b413a838f043204ec09b819f0e7e141c59d80250052016403987771026027407485b480e704ec1038751013a178c23885e480b30e3c18b80b904fa1e82014c19f027604dc36f86dd0bae18fc5c2817508da01643d0401f827204d400f8347019a007406781e5004e226c039802910ba0d2442540738f7e0d243d94029827204d41a380cd003a001406781e503a6100409b8029072a03ec100805f069202bc3f3405f910610342634029827204d41a380cd003a033c0f28029069202c43fd4025826e0fdc1728072803f09fc1368401034e009c1f9827b026a04dc13a83ed0272009400080cb03a6007c00483410336024c02f88530f6e1e543eb8827033e063436a8607017618ea02fc00304f609d413f826d015e017c3e6401f826a04e401280010196074c1f98027080209ec13a83ed04fe09b41a0801f04fe09ec0b2800304da069c202885700be1f5c413815900ea067c3db4075826e04e434d8603017618c202fc135026e017407d820100bd01b604e818d0b9d017e05787a500ba067c1ca873f0fd610345a2402588020094049402b831a079a012c139026a00940e9848f0eda1004013813907e60f9c09a802503a6042424780cf06b6032c13f826d034e001402f84b902760fdc015884b0f1a067c04e84ab056e1762015c13907e60f9c09a802503a6042424780cf06b612e401584ab052900ae0e9813907e60f9c09a8109004e09fc1368401034e033c1ad848f0196001402f843f00da12ac015406d8f2602bc3bd402b8a7a134c29c84c9027604dc04e802b005a07bc0a28081010616d41e3824301c6047c1f881d4804b100409a8139004a0794252848f09720fcc1fb82b704fe09b40d384ab027604d42f386db00f219d202fc13707ee01cc1bf83d2804b009c012804900d90096012827504fe066a02ec0af01621f02012c13907e60f9c09a810904fe09b420081a7004e04ec09b80250f5a1e1402e82c7059a001c5b880c90eae02742dd85d500be17ca02ec401027604d402282cb000e2dc4064875700ea02742e285f4804b04e41f983e7026a042413f826d0802069c0138025177a001c16582cd00ba06663db80b10f4d0176022879301621df2022c13b026a04dc02e85c1008a1b4c02c8642808b01e403e8684804b09fc1368401034e009c09d8135026e007400780c9004a1ebc3c3875b00ea02742e285bb0baa17d402f82c70be5009609d80450f661de43a6802503321752012c13903321824012802309b506660c687aa80eb04ec09b86470bc2016436b4045827604d409b819f0c8e19bc2f086d700f60164348878c805302c4407402788020f9c09a813707da01dc0138399072e2e745d0804b008a074c0148075012720f405787c680eb09fc13681a700ea12cc04980af10a5024e1bc840f0e7e142c2a58565058a0ba402e807f815e1e4a03ac37904f609d413f826d0f4a1f343bd873f081e142c2a58565058a0ba402e4029910e02bc3e94027880204d409c80b3004e21e441d8029002a0334065834703a6024c02582f6805304d420080b3004e21e441d884f00ee0fdc13f826d027206640d387b5033e00a41a380750196074c273869080eb01dc059802707ee066413f826d0802069c41d884f0f6a067c0148329068e21e41bc813b026e04e40028001001e0f4c3b2879109e602742d585b50176177a014c7b510f204ec09a813907f60334002800f07a61d943c8809d09ce1772013c0b300ee10041bc827b027604d413a83f704fe09b409c807f109620c410b8199034e1ebc1758075057e14a42a38347167e2cc406780cd0526074c007814b0eb6009c01485ae80eb04ec09b82d900ba01d43c3421784da09ec13a840104fe20c4059884b026a04e400a80cd01960d1c0e98093009605ba03fc07f080204ec09a827f04da085c1eec1a909bd085e059821700fe012c27a4217826a04e403f8015019a0d1c207840106f204ec1ee8741012d024e00a813b026a137c10b8092856b13dc3e3407f881e02cc09a807708020de409d813707ee09fc13681390332069c03f82b5083a20e43f882eb08360d1c1fd80cd000a003c1e987570f0a02742dc80e30b85107620780b306f204ec09b819f083a14ec2b282d900ba01d43c6453b8a8e1534598851f897a1d8a20ec37905d60b140868546856b12bc03fc07704fe09b420081a70f7604d41fb80b30332103c2008379027604dc1f68139056a03ec100841d07f6033c5c68b7103a6131c1758b7b033e1d5c3c282e700fd131e41c84a7898e2e1220ec40f016604d409b83f702720d1c20d8839170a067c2888515166205342a581d30aca032c24782d900ba0004039878c856b04d41fb80b30332103c1bc83ed0272000c0028045019a0d1c17382b506aa)))) (q (q (ReplayFast.packedGroup 6 0xaf648a80ad12590666152815b081e0662150c2a1118d0ade0578926856b165c55342b380e60cba150c159134903ce379826a81930f5422740bb817603cc064428587620f2c0364283804a0246048830482130144108847b0212061a140c00916b909fe1c782ce84f714dc280852f166209d60a5826d830204fa12bc3e1175e0bfa079c15902c627ba05ec0bd03d60cf407985588177235c05d88ca817302e40664133895204ca129c23108e9078600d81e101b507360e681b702b60ef42c3424f854a1242121c15b028d08f621784ba81b7036c0e2410d8716043211ac335177508ae1c78b36820f115c22a8253020d088e0278080842f0d5c00e8045808a0caa00bc425002e06da09cc2a502721c7a106c34f01ba0342103c0e70776080e0738731045613ba050c40b014107fe20582eb01410226188808883eb07140e3820103a6129a0f7c40f049507b604d84190b31079e0ee8b2708562c920eec42f085a2cb20eac0ad13f1070e05689f481d70f440e1839b01d6013c04783b105a5070e1e88b9e835311b421d41a784ce09cc0d3419b85d60a4a07ec2130023071c00881c88157040c07e822b096d022604480aa8333109422d854e832f063428c401183e600c4019824d002105ce0e188aa82df0d64189416780aa02020b2c2a50275055609d83fc82a70bac1414147976204fa09dc5130a6a0a5409cc34716ca0a2a032c2eb00c904de153815917a104d61a882b304bd04ae157816317a104a6289853505260fd414441238e220104285843702e5047e2bd84e0812f0e4404b832e823b2db438a405b86ae016a04bc39100a6025a089c14900fa00b202dc05b065d04361978097812e0cb205bc0b7018e088a084c1c702460042082c0511742024413740f983ea0172079c4c501b1039e0d08baa81bf0f3c28e40db82aa054c27481c9044e093c02e40d7885e0a02050c42f0141034e2168bc90a4903264f1816113cd03062a882de8177056c46640b984ae04a2022c0cd01a60dcc02240b784460d6428b80f9065d02ce1068234814b1184217844c81430df45a3401f803e126a04bc01f0619024e00f83a08123007c0894083803e0bb2040c01f023901fe00f819680f3007c0794077803e051a03ac01f0985004600f801080e7007c201406d803e0fe202ec01f0509016e00e801f05420f340f6832b069a0af202cc3710216119c0ee80d0808b07dc06f403786f200da021c501082500e617585ca806f0b6c2b2402996ea1bd2013c20103cd009610981c8803f007c05687de803f007c09588088047056409f401f804a007c1f983e7026a0fdc01181ff05ee008c1fb83e7003e0fcc09a81ff080209ec13a827f04da13f40128023004e010c1fb83e7003e0fcc09a81ff014a04e400280cb03a610041008037016600e40b78029095d00de0b7840f094e0662011c40100461e143bd80370f1a02cc03f4037804600943c88787003e029410080290ef2016429040278802008c0128077003e02941008139004e079428684a5000200541e987790f1a1e143c880290f0d009e2008023004a01dc00f80a50402009c01b83d30f1a1e143c8878700522d343bc4037804e007c1f983e707f60d7419683f307da0d12013c135026e007c07e8026804704ec09a827f04da011420083dd008a10040118139002a09ec09d827f000600da02cc135026e146a011c27f04da06a409a8025008a005403b801f02760244025816f027604d404b82e904fe09ec0b284e3031a016402e813b026e04e40ac81050b66008c2fc4059814a080409d8135026e1a5c32f862f0b92016c073861d0ffd011602b802500ee007c052820102760fdc1f6827f04da0b9c20081a700b201cc02282e900f201d4427883b0eca01b4411407585b601d203cc13b108e20d43ae881d00db067c036407584fe09ec0b2813b00ea205c3a9881b033e02742ed407584f604ec13a827f04da01d4418875b02b202742e64075831a1872039c27f04f605941f683f700ae0b9c03b874d0f561eb43d787b50f6206340ac82db0d29016613f826d0802069c1f683f7004a015c1738077003e0294100813b026a04dc02c87ab0f5e1ed43d8818d01420b6c1f785d10da608f430e800301fa0f5a02cc02504fe09b420081a707da0fdc02b82e700ee0f9c17d80448073212c43c87b3081e131a014c40f05d6067c5c2810d0a21009600f83e707ee00940148005003a0bf416b40298802009400f813502721434066805900520b3c1f9827b08ca09fc0b2826d034e0fdc1f6834506d2130419684b9012613ac3b683f307da0d1401c869905e6036a014c01f0052016416781350272000c06683f307ee2cbc1aa405f8a7e163c38a4059805204e4001840104f604ec13f8059006f059c01b405d8a461d3a02cc02900b20a8c164829d0955016601482c9004a10041f983f70572149a01cc15902c220a2014c01f026a04dc07e82d7004a0f9c1fb82fd004f02cc02e889a804b04ec09a827f04da013c26f84010351007e09d813504fe09b42008027003e013c1ee401f804e100409a827504da007c1118391071e08640e4807300520014000800f01920092014c027003e0c5c014801f00e6017c2008027062e02cc1c7839104da09d410c81c903a6016401c839104da09d41c782190392074c13d827f0406067c39f850b0a0e) (q (ReplayFast.packedGroup 6 0x10940f34099884e10ac4c140438086251202fc04300be078449c405f8086017c4a48059816e11bc1ac811b002a016202fc043127a026402f81d301820cec48940c1808607140e5805b127e026449e8943036e161429a824f1225017e021805b127e026449e894300be0d1c5b28043128624f404c805b127e017c1a3845b084a03044a080d9059e1124207840b0b1224ec4a5855d060a072c21e40d9808624f44a1805b127e026402f8347018225041a5877f02ca109422d850b0b0a09dc0a5814d087610f4205815f02ba092411081328183026421280431286116c02d893f127a0c4c4a58913049e14bc29985350b1615ac13b81a90891017e02f871e8133251c021c043021606d2030c26d04d5010e030804302b609d405781e11229010e13a8061036a010c04c82b70852004c09a80d9066a030429a85550e5a02c405782a304be0a741a38327122204240418917123a103c1be82bf0afa24a206cc1e1129e246419c81cc818313fc2ba8591027e06040b0409984ea02bc492404380c202644b28983117e0abc0f0895b0086117c22e80c103a607140e5813f0256052427d84cb1662157c016802f0116101c18380d9023e06ca060c2af0e2216740a3850b0a0608742668489039e037c017409980c202644b38275041606d40f08169129e048c0604043808210240e9857700860712091c3391231030600e845b04ba07341b583510d720cfc1d183e9076e0eec1dc82b90d6e18dc36586b103d20c0c06084ec813309d41058061036a0cd40f0801d02d2048c22d809903ca1d2c0e6825d06d60d4435c833f07460fa41db83af07760ee415c86b70d8618dc36586b103d2089415582ad09da04bc2a8837b05b9097614f825d06ea0dbc35c41238246257213ac20b00c225844bb897903c2255448f833b039908ee2958b6b055e058c11d8098823b116c08e840884b312ec2b68b6b16f209d2129c42b081615b20f2c94f117a058c04c412392ce260c46082af02460e02085c1e5021509060ad819f0a090186030820b80b606d2104c2c70ac61ba20dac1e101db03b44ac411d8aea15cc29a858f023a0a2a08dc1e506ed03b64be811b02b603b44b681b5029507be104804d07fe01720dac15b0a062dac17f891a81db25f408d826b0a16144c29a80ed027225f408d826b0a062dac0ad896505fe2462076c97d023603b44b0897d0236090c0e581ef069206d20f7c26b0486072c4b285090b1e1c540dac0e512cd03b613585030a562dac285853516f2056c152847f027e0a2c2038409095a10dc3cd897701da0c642b6418f829a0ba40da411b823625f2030c06112e5046e0e9811b12a2256c4a7820b129a063c4af8427081a092c10f834706620cd41958954831f0a940e281cb174224b4058895503de10944ae846f0662063c1d68bba83df0904198832b08960d1c0f7895284830a941b2821f0a72103c14a8953068e0c4a105c1090579046e4b181d3038a056c0e5813f09f6046c4b541fb884e103425d411b8abe2cfc152871f08120d1c22c844508ae2602076c5370a860a9414982950bee046c14583c1060203b41d3835f07bd07ae0e9859c836b067404d410b894a042c21c412d855e058c282856d0cba0ff4267850116f2157c29a802d005e1ea43888407096a06d418381eb043a0e94120812c83e3056c152827b0515065e0ad82df04f6150c09c4149806a0b1c27d8b3f07020cc419b897706560d1c374805b12d904c60e4825909090406133820b093e1212043c003042a15c4211839504a60402030c0af124100d6030897f006a2b64023830d16062aac0f0862d157e0bdc481403585da0bec4e1819f061a2c0c098814d03a6021c48182d71626103c175806112fe0724100803516f603c40b58a8882630b5c589840f05f6270c1868b0305d6142c59885130a96197414b830b06460d1c1bc832f1639021e1868b0315560bd40ac8b790291018617d89c305ae2c4c5788aab05b604c40438ad9031a065c5818013120601842688328810f04c416b8b1315e20b6c17d89c305e62c0c175800f010e240a098c19716060c440f08abf05f6270c0cf8130832f0bec4e182d716262bc416d82eb032e07c40fd419785ae2c4c17d89c305d62bc42a38545167e2d5414b828d068e0cc4173413185ae2c4c57882db05f6270c555840f031a065c098851505d610d458142fb85da0bec481811912fe0c6c19481fb83f62b62194c51509fe0b5c5898aab081e0c760c6856e86370b5c589811912fe2bc416d85350a960a3419881fb15b215941bc831d065a2c720fdc10903f50c4656c82f385e602c40848a8885f313fc28582f885f70bec581830d944a02bc17942fb95560bde0ac82df05eb2bc415382d71626150c29b811b0b2a0a2c2b6834706620c641958b1c85e7016c58e400980122f52176c1e1157d0b9e195831b16390b5e16b81fb83f62a2216fcb790a0209d216bc097163a02bc51241fb815a2892084c051031204220fcc1f90389048e0e58735024507de0fb81fb03890b56379873e859f116c2128726859b06b416a82e300d90b2e17a806c8593140423c416188b61d5438a40ff855205842af80fe837b05640a3406b837206f403542c782c604fa15fc4250b0502f61b180bc81af102c06b420d801e08320eec42903b908b61d9822c845f06ac0de822f035d) (ReplayFast.packedGroup 6 0x1d6203fc145027d017e153848880872a4c2138a8e807b29e42138a74806f2a142138a8080071b2453f80590005009e0e9807e80470244012401783d6009a001ca6b002e046c00b85810006005c18b80a514f6008c01b80af13ae102c2b4855306fa0d240698327050e035a011c0230006005c18b80a514f6010c20580af047a2d540f488c9002600f4151872d13b900f601e829c808729ec23b8a8d0ada0ff4280801d008629940f488e5078624dc023c2db0869010e0ad813d03162dbc40a88110482098c21a89a3126e04b416c815e807b0ba40504037815e2782011c71d002f2a440018a7b002e008c5188a551496102c2158a4d04a6197425d84cf167e00dc52482a5062a066c16d8999125a046446e89d102c6118a01bc42b1462102c25d80ff125a2944023824504762372011c017004629fc0018a3d03a629ec02d803708162a340218a790a160a9411f403794f600f40e9865d166203fc02f88330d55008e00b800314f6008c51c8a7d006e2a12011c09514f6016c01e84770ada14040e281cb01fe2dbc01181b50786238204aca7b1476073402d8a36808709ac546403784a614040fd401794f6000c00b8a4f14fe074c02180371479005e00b8a4e812707140e48065844e086413481d0802f29ec00b80438816103c5324017947a29fc00b8037806e00f62158a92806f03fc0f48a5f05aa238c49a81191341005e0e281c90396080400b82531525005e23b8501097a04fc0a2817b14bd000e0018a47146a29a40ad801703a629b4135850316d608d2001c017000600dc5208a5315160244545815b03a629ec531840f152a10a436340378006005c53d803700ca010c5288a4d066a084c0e38443039600f44964043806e010c048c1d30426071c03fc1cb0485010e544833503a6084c0e384430396010c16d828d176614bc0c58b311066060a032ca7b0b02074c032815b085a057420786c680cb10b40e98a5d1512103c16a8335133e1b3416c82db1266077c0ec807f02fe083c470403783a628ec0d18037146628fc19a82130122071c02381cb125600f60b682db07c900de518842d081e0b5432e856907fa265c598856b0a961c4451f88db066a116c167828108761264495848b006e1202001c01703a6000c5208a5315062a2c0ad814b0a16144c29a813900b629da001c01714f60254049800314962934109809100b6110c0268a4901da266416d80648007005c53d80950126074c10981c70886072c13a82db0006090c53e40038426071c0e5801703a6016c1218213038e072c0e98a71026e051c47081570122013400280030426110c0e3812104e61254080803d070a127406186c081ff0b6c4124093812a074c07f8a4b14a229145268425081e12ec1fe82bf0476152c1a388dd065e0cac1bc83310616087c29682e914920a8c04940ff83a606cc07f811d081e06dc2128a8914ea0a94135813b0a15047652e8a6114b2056c152811c836f1974598826b150d06ce02d8a7d14b62a040ad840f084a1b1a0ccc15b04b103fe53e8a5b14de06645404095947228ec0e98a31012a28cc109828308860134495899705b6016c0328a36812b28fc0db840f05aa0afc2b3865d132e0d1c2a48b310e22236c08c832f006e24aa00bca91044a29ec04a8a47149a00940e28a450396103c52880170676274204aca7b01fe068c21681b314d2299c0ad8349004a07140e48a57039608042078b3d04820aec104865d033a266c49788df167e2d4404a41b3885a00940e281cb03660d24110840f0496167a0d9ca7114b22dbc20784f8834728d451d8a370692073a07fca7b034629a451a8a6d084a03fc0128a5681ff056c533840f0576090432e81b5133603fc0d941a394f606fc01281c50392072c1008221081e08cc5378a7d03462a02119c233084a29d454482a516de04ec27f42338ada2cf4280819f16de0504011899f031a238408c81b48443297452c8a610347056c15281a2837f28ec51b81b70442103c0df4027838a07240e58026844b29ec11282331482294c5458025038a298c0e5840f16de2dac25d8429152908ce53d8233149a291c2168025038a29140e5840f0ad215ac0b68a50846710b453d823314d228d40ad802514ae103c2b68a6d0a0208d617f89d4846729ec119842d004a07140e5823714bd08ce51d842d004a071451981cb081e15a42b5816d147d0896112805b150507ee0fd81c4844b089402d8a4a844b29ec1128233084a00940e281cb046a08de20784bb16d62dbc543423580b6296a119c05b1501089602d8a3884430094519421d8d7e2cf2107c1590d8d082e0e581bc83df01e410781ee83f7072c5b741e982b2197425d8b3116d607960a581810045068e5a181a3027d078e0268282839f0a9411a8a3e839b0a9451f8a43084e102c1fe8535039a1cb451c41cd854a102c51f842702a906fe51f8a3507fa0a940df813b147106fe1fe85350e5d06de5208425147d06ce08c88de83532dac0fd416596ee052a0b0ca4f01b702c455d401b83c6006c06d415f82fe23920aec0af13a5045611b8114829306fc20f413385de0b2a049c0130535020e029809300a6020c169409385c60b841428092825f0484012823302e504ae5bc851e82470b8c170806c823f02b446a411b815e277a06fc28d176614c40e58b3b06850366107805c8183))) (q (q (ReplayFast.packedGroup 6 0x57e1e68396818b009408480c4800b0164002817282ab0f640ca82e50d5608bc038406780aa2d34108806702f904fe02a826704e606bc1144139824e02aa012c2b50272009406240a18256021c2a180a082730ad409f8aaf00b22a8c556842b025e2aa2099c2a702a901a609c8069026505760b5800281cf0cbc073832c829f0a3414b82d905d20b420a4cb5105a101a61c88069034104ce1c8810f840e0cb2034c069021e053c26e834f0265051e0578aa6828b054435582e5032a052209fcaaf081a2a7a09dc22d029104e60278b4c825f0a94097824a826f05f423d81b9026309540d7412f96da14b2096c04f0266048c169412985b61c3a08bc18d02f1045609c8a688147028c515410388562be2080c42b11f103c605689ea81cf0f24249807a819f033c58b40e383c22692070c0ad13e5037e00e8bbc81bb00745eb40c5818a28f2067c40d15a1025604a89cd084e2722064caf7084e2bea03ec42500f902562128094818302b451440b3881e102c56f40a3884e28ba04ac42b139501f62158a2c80c3291c020c0ad13d900de05689f0804f009c562842b158d009e21384251591008e04a8036802f10fc0604001801e009c012800300fa02cc0cb8023015a005c4ff800f004a000c05980ad032e01640008919140e0464468810101460aa422384410081005e0cb815b002e103c4ff402380fa009c059800f004a000400181e3015a0184289802313e902ce0078025000602b451140a58612026a00bc18d002e02ea03ec02700b6009403e4027804e003c05280031742074c2b881cb04862c6a052c0271681019e09280b301f6019c1da4027814a003c01340a5801e00040588003014a24040258571042a04943988b9d071208c42358baa804f02c40018571004e2e8205dcb3909762cec5b5831c8173056c15d409d8cba2d1c59f8321052d021618f832516ad004e0098159026d01fe0e981c9038a08040e5807f167901f60078b8b000501ee24080c9090d01b606f886f081e0b0c2a2854d16d612f418e40018002003c00182150a2e003c0018ba10ae201ae0f980e302e500e60d7825b048e040a016c0af13f900965ad83930ae22e8410a813103e6038a011c1f116da1c7a000c0011729004e153813a800b045405c40018026045c0708143000202b405d802d05d602140118005055200e2002c261018e0a0c012800503a605941a380448047235c01188ce805b02b4070802d00d60384036406b804604a2016c06d141900060078117002603740a1816901c202b446980bb1426031c03082a90202144c2668293005e00b41a380d500f601f404e80cf019a1984073891d000a00040d3806b0841037607080ad141601b60638216802701b400940b981ba18a40748678807300e40304013802602e4175808501db02b44fe40b9801e04b2009c01300db045c1828059025d004e07880ad001e045c09680e100262cdc1ab8379070a0e3405c806d05620a6c17480ec825b02b450a40f1815a003c0788129941a27dc207808a81e302b450540ed810e27f2073c2391239021e076808680c3056c27f850b00c1038e24a81d081bb03bc071864a810b067c207804909aa152c04280f10589022e0cf815b03ea022c0e58b80810f103c024408183a6072c0a3400f81ba003c043808100a628f206ec00f018b02b44f44087801e04a406e80071471003e0628087018a088c007812914fd03160628205001e04a40038a7e818b001c0078129018a0a3c53f838f065e0cb41a9811b073e0bf2062c007001e04a407380c5071e2cdc53940c5818a267208dc31304fe0d3c1a98122818b031449840e7823603f41158a5a80d32eac03480e6811b05642ce4087872a105c0278087042a02345c940a58ae202945d04129800e02bc09489da800f014c003411b81fa2962062c11b150d001e1ca80871742085400380c5020504a618b80dc823f0a9c09440dd801e0992024c50b0a2a1d8a007c00f040a03740588049015a2802024c11f009204fa08fc009040a047a007c00f016204b209fc159054e04a409bc4ff0a160792096c2231681003e07e800f025a04dc0078963023604e60568a02826f003c0e1412d815a2622090c1cb091904760c681208227056420882a70225003e07e80b1025a04dc0b789bd033e003c4b9818d023904de06e80b1025a04dc1c7832f065a02b41a38331094604e40cf898e82730e3c1978353071e0cbc1a3832d0662128c1b38921031a04e4174812304fd04e6348829703a614e41d581c4826f02b44c6819f1436056c08d82a5011625e4281852b168625da096c0b101ba03840ea831308960d1c19884a304c104860cf811d81ca145c0e582010282143c0ba4117815a02c450e40dd8162045a05cc01306a2037405c400f92ea2b4c08d89bc8013003c0044117822e047407b805b024203f45694121937a056c0cf808b0a062dac59082ff1439047608b8afd044608140b389b512d62b3408dc18d03ad045e08b80ad1419045e02d8b1a8203056c15482090302136a076c54b0615028e20783fd0a2612ec29584c902c60aa401682bb0336028a06fc40f031a0b6c06f40d7825615b2069c2a701a5000e0f0800281a70a4c1ce853d066215243a1832c81870efc0e840a583a6082a050c1170ac102562178429152d02461be83fd0a6a15543968b470522) (ReplayFast.packedGroup 6 0x1260858b188057016c085802a80772cd401d4043821604b201dc00900b62bb200bc00100b6042c00b4025845600aa009c5970012016c5534009835e004c0048025000225ac05d8b06804b07a406b89b5023223c2009c0090026033c00081c303a9004e00480cf00020164582842b160d002600480c500260094021800f0076012406b89c70176242a01dc0d707fa00ec18789bc8087009406280090026010c0f4804b0232011408c88fa8097003c02580bb04462c8a025cb4f12e9010e1fe81330076010c1fe803b001e07ec49a80bb152501260f480d70091011605788d88087046400ac21711c5002601280c500260054021800f012a012c00781b3015e06d400480e5033e0484022404b801e02540078119008a056402f82570a06052c0e981c50396086c19b8b208093002446180ad1189010e02580490a16003c0ab800f02e20464034809303a6052c0ac80428097003c01d804b018e05c4007809303a6050c0d5806502ae067c0fa84a7039607cc24681d1046201f407480ef0c4501f600488e480cb05c404981d3084e10ac0eb814d0a0e2cec13e80b71529018e0568a88809705c404981d30a6a133418b8119008605641538333005e06f414483a7086202f2021c06503e100560628015002500ee29a851300a60e44197832d068e0cc40a7402b83ba0592014c51509fe0c7200ac00f005200ec0158513046e02b40218053002900ee27f851500920c74031402b8366025405781b5023a06fa014c00f0052003c11b8069015a010a014c17100f900561c8832f040e0d1c0e08148802700540628013005207a406b804b005602bc4c5803b11a5012e59c8b3b062e00040578a19123a05b40c6811702ee02c44c58201033a29ec0258125076a03ec398809b0222057a014c001085e05a2009c015004a03140098029097600045878a11017625bc02f88f301ae26ec015803a805304cc06b8085005202b453d816b11e90216000897101762c5a014c22d11a5004e00a80c5004a00a45858013000201640438085143210ac50b4085815a0732014c001010a1144014896e810b01640008084810f040447b4085962a10ac58b407f85b60212031c90d084e243a015c4bb16d601fa00ac025002a0312014c0e50a2e072c015401580020054043802900c6287404e89950122264a031c0af00af15b409589bc8053005404384bb16d600a403180570252040a031c00100c607a408c88d880c7249448f8091125100a600a808709762dac1fe84d1015e00a4045818d05b6018c05a81408053005404384bb00be02b40578b6b01e629f401481d3007623ea045c001018625ea043c001012a021c05781b5011606da04ac2250441021e0b8800100fb01940d94045830210bc2148906802b0284036807d0266096400a890b014605744c8401582e6197459883fd0a2602b4001808702320054014812503a601140a68347033a1d7a043c65d1662043c014837903a6063c5a3407d80da0284000805900fa025404c811903e2056415380d309120ba40568503014a000a014c3fd0a26060c0f64025804a00a406b89b08053009404389b1022a06bc000819f03ea072c246817d085e08cc014417d81162baa08ac1af012e022c08a417b816e0682079c15b04da03ca043c02515d206bc4d8808702f62b84043800115ce10bc1be81e5168d05ee0d789b1025600040438ae704a6077a043c0010142021c0be8aee810f02840438aec82db1cdc0ff816c810f0bac0434029835e00040d481f5039600a40c6817b12f506a610f89c082bb02b40ae4157816e025202ec1f700b900ee32e86c7167e2cc40ab814d007606741518360825b00040ee40c3964206a4081406581ca145c061806482072c8450e829912e9030e0728517002a049411380c2809f013c0968383059900960128001020604641074103804a000411d40c981920824081402582e200920fdc0ad124602ec5144099843a02620f8c1f103f5083e1078af50176258a11dc20f03d223b2012c025154108de5138427145108d61c38a2884670024477422f815e035c4c840f9849a03e2116c119131508ae08589688453084425f4225885210bc5164223815e28a2110ca21084e287a011c0ad0045087e0578994813302644c2421d884e10944c342198676109c3664217815a236210ac05b1715083e57a842715e5082e4c480ad1335082621280c8840f120c197403d815a00f20fdc907085624120f8c425084e24220efc05b03bd07ae2068a2883cf11dc53d41e585d62b8a0efc05915c9075e0cf89c48197049400a80ca83ab2c042138afe839f014423d8211033a061c0c580be839b05ac53d41c3885e10a458441bf92ee109c4bd41b9833a07b20dbcb1d084e2c7a0dac9bf084e2702048c40b0121028e0f082a080fb01f405141b383ba005a048c42f012106be0d182b4810f0df404341a78816054a0d1c05b019d028620782eb014106864db842b1371066e212815280570804015419582162c320c1c19d0439060647f842711f905fe206840f143105f60578a0882f702bc494417994d602c457640e7871e039a0bac9ad081a271a04ec2eb013905ce46c8119124505b60c6891c819f031455240bb881a02ea059c0b3019d05a60578a1882cf2b5c2068b2a802f005c0f38427165105964bc842b12f5058e57a840d1595)) (q (ReplayFast.packedGroup 6 0x5bc198837900a62ae2008c1e10006002c000801100a2039c55c401180022b040038425156601b40108ab880170784000804700c1000e005800103c2004402380410005002e00881e1000e002a008c1af03c2011c000800300b22b040088313157200540708001084a017c01b89a5015a0af408c88cc802b0004009c05b156d00460f0800100222ae410289588023011c0f0800100060d3c008805912b20d1c00081e11582016c009811901c210940188513156e16540224013868e00040f0805b002e0e7c196837900962ada008c05900e60acc0218353003e01ea001c003040a24b2007c007006e015c02888e7004a04644a6400b9536002454e4007800e002c033400d82320092005c109015a000a003c067000e002c02a8033001a043403b804e801b002c019827104f20054033801100aa003c0d9810900ba01340248501003a00340c58069027a056c01a400d802a003c033800b002206cc0a1801304a201bc03582d900ca003401180a9007e0a8c01581788047015400a800f07b6033200ec27104f203e40fc40118016005400780330022076c0e281fd020d002e00a800b00aa01c40078067003a008c01e8015005e065c02c80c8805f02b454484271519008e00a8049015a0b24543401d80e201e4033400b802a050c009802300de00745eb807500160bc409a812280470054007805b00e2050c09f8067031601f4017802303b606cc01d8b6b172204f40ad8062804700540c5800f00b601c403381c5039605042808023009101f60c88015028604c203cc0ad015e29fa032c015001e01e4057806480f31f944754077893a07641a7849680cf288c033801513d2000411b4067802a019c4f44071802a050c09b401583c20052034c06917210056084801480df03d42588055030a04ec0c3406b811e03ac1f1406591fe235403288fc80bb062402e406996d600ea002c00501e50026002800880cf00140cc4065800a086202fc0050335015e002815280a700140dd4051800a03fa026c00503d1012e002841a809300142b6403b800a12ea01cc9ef015a293201bc005026500c600283fc805700145d4402581c6001400b805b035e00944d9815b02f60962012c025035e00c44d7815b0056082c018c025021206bc0cb83c4804b0014004805b004a26a2015c1af174a02041374025800a06bc00489a7032e26aa010c16f01cd005e0f0801713490066002812e800f033c02d8146800b01240028019005500160038021004a02b4002402f80aa00c41ff80d8800b078402a800513e22814017811f141d008601080dc805f00bc002402583c201540028a4f004a00be17c80ce8043001401081e10026002a012c00514e6047c5354019801e006402d844b02360cc417481e1000a2ad40378ab68033001c00781e102c1005602b89f0800f00140108015000e108c1718053072a06b421984170406002c05580df024e0bf2003c1e1006e00e401b81af000a0784003818b02ea00943d484fb167e132c598801908fa044c0b14019800a078401281af02b2001c0c587a909f6132c00c81d3002a00740b3802f01aa03441a88082805f001401782af02c500de0d7801503c2001c0c58037004a00640e980cb0b3200ec1b6808308f900ee00281af000e062c3d484fb167e00640e981b9017d00de0338014803302340024015835e006400a80010165005600c8015035d00660f0803702122ac2003c2290096001c00c809700750066114804b000e025c00c404b845202cc023c57117420ea40354037881e2ae200cc01913f90096558840d158500560e78005802a011c00282151681001600a80ad004a06bc002803700aa28141608a22808f02c400a403783c200dc00ac047004a00540f081af007229ac4ed80af14fe016c5398197150d011e00a802503c200e45274005800a00940f080150072079c002804708160302023c015142a001401281e1008e00e6028847b042208a420a8443032200e200ac04900960054033802480970124025804c80af02b4527404d804a01240268a1d0162019c4ed404d809202bc01280ad00ce29fa024c049000a08d2024c025000a0122025c025009a0434019804f03b20832019c03303de064c03b80308067094403c803280930424023c0ad03cd001601280fd004a005c00281e1157100160f181e1020a000c002805b01b5001610981c7039208e408289a503622adc17580b11576031c0024045815a2332021c073065900960128017005702cc021805b005603b452f8053072213940d2809f07b201a409c82fc808711cc016802b805602ca01dc02b08d202bc0bf402b805602bc0f5402b83d610340568a93012e11ca012c1e1004a2ac2014c0f11489009601289d9157500962078ab9081a2b0c02d838f156e2ad4197832d068e0cc42518abc803302bc2394017800206ba009c6ab028a0b941ec8151076601c40aa80a70111002600980090032005c021822e802f0064004805b00ae004c00b80088033004c0048019004a010c0f4811900890096004801900260a0400b805b03d223ea00cc009002600ec00c8025015e248c05c8a22804b00040154019802600ec00c856d097a140418e800900b625d200cc00901ee002400c80130002016c14780250052011c587842b032900ae18f842f085a00ac014807f0a6a0a3402482d909b1) (ReplayFast.packedGroup 3 0x6078400040038012001c0168002800327640008aba80072b4c000c05900060004002800903c2009a001c003000a00240f08ab48007000c00c800b012e001400481e10071002e58880050012000c000805103c22b0c4ab8037034e00344744005800a000400581e1001e2b0a005c005000e002c558400f885600440028003000e003c55c8097005100460038aca8017006c56e40058016004401d8b6b000a068a008c001000e2b7c2138ada8017001c56b40038006002402d80071599000e0f08012800306bc005800100060784008846f07d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17116 : (runProg 6 (evenMask 217) (s17116,get4 s17116 0) p17116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h74 h75 h89 h114 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s17116 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z6320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1466,(R (R Z7250 u74 74) u98 98),Z1466,Z1466⟩,Z2646,Z4932⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R (R Z6588 u55 55) u119 119),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1656 96),(R Z7471 u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z3152 u117 117) u121 121),Z5270⟩,⟨⟨(R Z669 u73 73),(R (R (R Z6870 u55 55) u116 116) u119 119),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u48 Z2032 48),Z7781,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3496,Z5750⟩,⟨⟨Z1082,(R (R Z7032 u55 55) u119 119),Z1082,Z1082⟩,Z2315,Z3842,(R Z6046 u82 82)⟩⟩,⟨⟨⟨Z141,(R Z6368 u82 82),Z141,Z141⟩,⟨(R u32 Z1532 32),(R Z7277 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2864 u54 54) u55 55),Z5058⟩,⟨⟨Z360,Z6648,Z360,Z360⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7522 u82 82) u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3260,Z5351⟩,⟨⟨Z748,(R (R Z6911 u74 74) u116 116),Z748,Z748⟩,⟨(R u9 Z2096 9),(R (R (R Z7827 u55 55) u119 119) u122 122),(R u9 Z2096 9),(R u9 Z2096 9)⟩,Z3578,Z5843⟩,⟨⟨Z1177,(R (R Z7078 u55 55) u119 119),Z1177,Z1177⟩,Z2347,Z3876,Z6098⟩⟩,⟨⟨⟨Z193,(R Z6428 u116 116),Z193,Z193⟩,⟨(R u32 Z1577 32),(R Z7409 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z3002,Z5105⟩,⟨⟨(R u75 Z544 75),Z6729,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z7627 u55 55) u119 119) u122 122),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z3335,Z5408⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6951 u82 82),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R (R Z2184 u74 74) u98 98),Z3649,Z5871⟩,⟨⟨(R u96 Z1241 96),Z7157,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2406 48),Z4775,(R Z6174 u74 74)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6492,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1629 32),(R Z7431 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3067,Z5194⟩,⟨⟨Z618,(R Z6787 u116 116),Z618,Z618⟩,⟨(R u118 Z1953 118),(R Z7734 u98 98),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3436,Z5543⟩,⟨⟨Z999,(R Z6994 u98 98),Z999,Z999⟩,(R u48 Z2248 48),Z3763,Z5994⟩,⟨⟨(R u89 (R u75 Z1400 75) 89),(R Z7201 u74 74),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,(R u112 Z2472 112),Z4820,(R (R (R Z6220 u55 55) u74 74) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6334 u55 55) u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u89 Z1497 89),(R (R Z7256 u74 74) u98 98),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R (R Z2652 u50 50) u51 51),Z4960⟩,⟨⟨Z336,Z6604,Z336,Z336⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7476 u116 116) u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z3157 u117 117) u121 121),Z5298⟩,⟨⟨Z693,Z6883,Z693,Z693⟩,⟨(R u48 Z2050 48),(R Z7795 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3503,Z5771⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z7043 u74 74) u98 98),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z2331,Z3850,(R Z6062 u98 98)⟩⟩,⟨⟨⟨Z161,(R (R Z6378 u82 82) u116 116),Z161,Z161⟩,⟨(R u96 Z1547 96),(R (R (R Z7289 u55 55) u74 74) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u49 Z2901 49),Z5065⟩,⟨⟨Z403,(R (R Z6664 u116 116) u122 122),Z403,Z403⟩,⟨Z1828,(R (R (R (R Z7553 u55 55) u82 82) u116 116) u119 119),Z1828,Z1828⟩,(R u48 (R u32 Z3274 32) 48),Z5375⟩,⟨⟨Z774,(R Z6916 u74 74),Z774,Z774⟩,⟨Z2110,Z7832,Z2110,Z2110⟩,Z3617,Z5850⟩,⟨⟨(R Z1196 u119 119),Z7109,(R Z1196 u119 119),(R Z1196 u119 119)⟩,(R u48 Z2361 48),Z3883,Z6112⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6456 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1581 32),Z7414,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z3021 u51 51),Z5117⟩,⟨⟨(R u75 Z558 75),(R Z6749 u74 74),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1901,Z7632,Z1901,Z1901⟩,Z3351,Z5414⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6957 u82 82),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2203,Z3665,Z5954⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7170 u122 122),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2411 48),Z4784,(R Z6184 u74 74)⟩⟩,⟨⟨⟨Z291,(R Z6540 u98 98),Z291,Z291⟩,⟨(R u96 Z1644 96),(R (R Z7447 u98 98) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3105,Z5213⟩,⟨⟨(R u9 Z624 9),(R Z6812 u116 116),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1977,(R (R (R Z7744 u55 55) u98 98) u119 119),Z1977,Z1977⟩,Z3452,Z5652⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z7002,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u112 Z2273 112),Z3771,(R Z6006 u116 116)⟩,⟨⟨(R u32 Z1419 32),(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2478 112),Z4860,(R Z6228 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z6345,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u89 Z1509 89),(R Z7265 u74 74),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u118 (R u114 Z2771 114) 118),Z5002⟩,⟨⟨Z347,(R Z6618 u122 122),Z347,Z347⟩,⟨Z1770,(R (R Z7484 u55 55) u119 119),Z1770,Z1770⟩,(R Z3184 u54 54),Z5306⟩,⟨⟨Z707,(R Z6902 u74 74),Z707,Z707⟩,⟨(R u112 Z2065 112),(R (R (R Z7804 u55 55) u116 116) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3519,Z5779⟩,⟨⟨(R u118 Z1125 118),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2339,Z3856,Z6070⟩⟩,⟨⟨⟨Z181,Z6402,Z181,Z181⟩,⟨(R u96 Z1557 96),(R Z7398 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2956,Z5074⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z6696 u55 55) u119 119),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1851,(R (R Z7574 u55 55) u119 119),Z1851,Z1851⟩,(R u112 (R u96 Z3306 96) 112),Z5379⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6939,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2136,Z3635,Z5859⟩,⟨⟨(R Z1200 u119 119),(R (R (R Z7133 u55 55) u98 98) u119 119),(R Z1200 u119 119),(R Z1200 u119 119)⟩,(R u112 Z2376 112),Z4751,(R Z6130 u98 98)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6464,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1601 96),(R Z7420 u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3044,Z5150⟩,⟨⟨(R u75 (R Z562 u73 73) 75),(R (R Z6754 u74 74) u98 98),(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R Z1919 u97 97),(R (R Z7663 u55 55) u119 119),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3378,Z5420⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6962,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R u75 Z2224 75),Z3675,Z5970⟩,⟨⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z7189 u74 74),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,(R u112 Z2431 112),Z4804,(R Z6198 u74 74)⟩⟩,⟨⟨⟨Z297,(R (R (R Z6556 u55 55) u98 98) u119 119),Z297,Z297⟩,⟨(R u96 Z1648 96),(R Z7455 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3109,Z5230⟩,⟨⟨(R u9 Z631 9),(R (R Z6852 u55 55) u119 119),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z2014,(R (R (R Z7756 u98 98) u116 116) u122 122),Z2014,Z2014⟩,Z3460,Z5735⟩,⟨⟨Z1042,(R (R Z7012 u55 55) u119 119),Z1042,Z1042⟩,(R u112 Z2280 112),Z3794,(R Z6018 u122 122)⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7223 u55 55) u74 74) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2482 112),Z4868,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z6352 u82 82),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1516,(R Z7271 u74 74),Z1516,Z1516⟩,(R u118 Z2776 118),Z5019⟩,⟨⟨Z351,(R Z6632 u116 116),Z351,Z351⟩,⟨Z1796,Z7488,Z1796,Z1796⟩,Z3211,Z5330⟩,⟨⟨Z738,(R (R Z6907 u74 74) u98 98),Z738,Z738⟩,⟨Z2086,Z7817,Z2086,Z2086⟩,Z3528,Z5786⟩,⟨⟨(R u118 Z1141 118),Z7069,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2343,Z3872,(R (R Z6088 u55 55) u119 119)⟩⟩,⟨⟨⟨Z189,Z6414,Z189,Z189⟩,⟨(R u32 Z1573 32),(R Z7404 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2965,Z5087⟩,⟨⟨Z471,(R Z6708 u122 122),Z471,Z471⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7608 u55 55) u119 119),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3322,Z5400⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6946 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2146,Z3642,Z5866⟩,⟨⟨(R u96 Z1229 96),Z7144,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2386 112),Z4760,(R Z6146 u116 116)⟩⟩,⟨⟨⟨Z261,(R (R Z6480 u55 55) u119 119),Z261,Z261⟩,⟨(R u96 Z1605 96),Z7425,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z3052,Z5185⟩,⟨⟨(R Z588 u11 11),(R (R (R Z6760 u55 55) u74 74) u119 119),(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1924,(R (R Z7675 u116 116) u122 122),Z1924,Z1924⟩,Z3395,Z5511⟩,⟨⟨Z992,(R (R Z6967 u55 55) u119 119),Z992,Z992⟩,(R u75 Z2231 75),Z3715,Z5980⟩,⟨⟨(R u89 (R u75 Z1389 75) 89),(R (R Z7196 u74 74) u116 116),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,(R u48 Z2457 48),Z4816,(R Z6208 u74 74)⟩⟩,⟨⟨⟨Z308,Z6570,Z308,Z308⟩,⟨(R u96 Z1652 96),Z7460,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3121,Z5260⟩,⟨⟨Z660,Z6862,Z660,Z660⟩,⟨(R Z2026 u119 119),(R (R Z7767 u98 98) u122 122),(R Z2026 u119 119),(R Z2026 u119 119)⟩,Z3488,Z5745⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z7020,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2295,Z3823,Z6030⟩,⟨⟨(R u96 Z1450 96),(R Z7231 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2487 112),Z4906,(R Z6312 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6324,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1480,(R (R (R Z7251 u74 74) u98 98) u116 116),Z1480,Z1480⟩,Z2647,Z4938⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6598,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1657 96),Z7472,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3153 u117 117) u121 121),Z5272⟩,⟨⟨(R Z670 u73 73),(R (R Z6871 u116 116) u122 122),(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u48 Z2041 48),(R (R Z7784 u116 116) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3498,Z5751⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7034 u122 122),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z2326,Z3847,(R Z6048 u82 82)⟩⟩,⟨⟨⟨Z158,(R Z6370 u82 82),Z158,Z158⟩,⟨(R u32 Z1533 32),(R (R (R (R Z7279 u55 55) u74 74) u116 116) u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2891 u116 116) u119 119),Z5059⟩,⟨⟨Z377,Z6652,Z377,Z377⟩,⟨Z1818,(R (R (R (R Z7527 u55 55) u82 82) u98 98) u119 119),Z1818,Z1818⟩,(R Z3261 u119 119),Z5363⟩,⟨⟨(R Z749 u11 11),(R (R (R Z6913 u55 55) u74 74) u119 119),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u9 Z2099 9),(R (R Z7829 u55 55) u119 119),(R u9 Z2099 9),(R u9 Z2099 9)⟩,Z3613,Z5844⟩,⟨⟨Z1186,Z7081,Z1186,Z1186⟩,Z2348,Z3878,Z6100⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6436 u55 55) u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1578 32),(R Z7410 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3005,Z5106⟩,⟨⟨(R u75 Z548 75),(R Z6731 u74 74),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7629 u55 55) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z3337,Z5409⟩,⟨⟨Z936,(R (R Z6953 u82 82) u116 116),Z936,Z936⟩,(R (R Z2185 u74 74) u122 122),Z3651,Z5872⟩,⟨⟨(R u89 Z1281 89),(R (R Z7160 u116 116) u122 122),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2407 48),Z4776,(R (R Z6178 u74 74) u82 82)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6534 u98 98),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1632 32),Z7432,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R Z3099 u116 116) u122 122),Z5198⟩,⟨⟨(R u9 Z619 9),(R (R Z6789 u55 55) u119 119),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u118 Z1958 118),(R (R (R Z7737 u55 55) u98 98) u119 119),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3437,Z5569⟩,⟨⟨Z1005,(R (R (R Z6997 u55 55) u98 98) u119 119),Z1005,Z1005⟩,(R u48 Z2255 48),Z3765,Z5996⟩,⟨⟨(R u89 Z1401 89),(R (R Z7202 u74 74) u82 82),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2474 112),Z4824,(R (R Z6222 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R Z6336 u55 55) u119 119),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R u89 Z1499 89),(R Z7257 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u49 Z2698 49),Z4969⟩,⟨⟨Z342,(R Z6608 u116 116),Z342,Z342⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7477 u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z3158,Z5303⟩,⟨⟨Z695,(R (R Z6897 u55 55) u119 119),Z695,Z695⟩,⟨(R u112 Z2058 112),(R (R Z7799 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3505,Z5773⟩,⟨⟨Z1095,(R Z7045 u74 74),Z1095,Z1095⟩,Z2332,Z3852,(R Z6064 u98 98)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z6380 u82 82) u116 116),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1548 96),(R (R Z7290 u74 74) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u49 Z2904 49),Z5068⟩,⟨⟨Z404,(R Z6668 u116 116),Z404,Z404⟩,⟨Z1830,(R (R (R Z7554 u82 82) u116 116) u122 122),Z1830,Z1830⟩,(R u48 (R u32 Z3280 32) 48),Z5376⟩,⟨⟨Z777,(R Z6932 u82 82),Z777,Z777⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z7839 u55 55) u116 116) u119 119),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3618,Z5851⟩,⟨⟨(R Z1197 u119 119),(R Z7112 u116 116),(R Z1197 u119 119),(R Z1197 u119 119)⟩,(R u48 Z2362 48),Z4737,(R Z6114 u82 82)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6458,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1582 32),Z7416,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z3023 u51 51),Z5140⟩,⟨⟨(R u75 (R Z559 u73 73) 75),(R (R Z6750 u74 74) u82 82),(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1906,(R (R (R Z7648 u55 55) u98 98) u119 119),Z1906,Z1906⟩,Z3352,Z5415⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6958 u82 82),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2206,Z3668,Z5955⟩,⟨⟨Z1307,(R Z7171 u122 122),Z1307,Z1307⟩,(R u112 Z2428 112),Z4789,(R Z6186 u74 74)⟩⟩,⟨⟨⟨Z294,(R Z6544 u98 98),Z294,Z294⟩,⟨(R u96 Z1645 96),(R (R (R Z7449 u55 55) u98 98) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z3106,Z5217⟩,⟨⟨(R u9 Z625 9),(R Z6841 u98 98),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1990,(R (R Z7748 u98 98) u116 116),Z1990,Z1990⟩,Z3454,Z5665⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R Z7005 u55 55) u119 119),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u112 Z2274 112),Z3773,(R Z6008 u116 116)⟩,⟨⟨(R u32 Z1425 32),(R Z7215 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2479 112),Z4861,(R Z6230 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z6346,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u89 Z1510 89),(R (R Z7266 u74 74) u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u118 (R u114 Z2773 114) 118),Z5013⟩,⟨⟨Z348,(R Z6620 u122 122),Z348,Z348⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7485 u55 55) u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u118 Z3192 118),Z5309⟩,⟨⟨(R Z720 u74 74),(R (R Z6903 u74 74) u82 82),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u112 Z2067 112),(R (R Z7805 u116 116) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3521,Z5780⟩,⟨⟨(R u118 Z1130 118),(R (R Z7050 u74 74) u122 122),(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2340,Z3861,Z6074⟩⟩,⟨⟨⟨Z183,Z6404,Z183,Z183⟩,⟨(R u96 Z1558 96),(R Z7399 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2958,Z5075⟩,⟨⟨(R u9 Z460 9),(R (R Z6698 u55 55) u119 119),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1853,Z7576,Z1853,Z1853⟩,(R u112 (R u96 Z3309 96) 112),Z5380⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6940 u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2138,Z3637,Z5863⟩,⟨⟨(R u32 Z1210 32),(R Z7139 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2377 112),Z4753,Z6134⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6466,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1602 96),Z7421,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z3046 u115 115) u121 121),Z5160⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R Z6756 u74 74),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7669 u55 55) u119 119),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3385,Z5422⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6963,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R u75 Z2228 75),Z3703,(R Z5974 u82 82)⟩,⟨⟨Z1360,(R Z7190 u74 74),Z1360,Z1360⟩,(R u112 Z2432 112),Z4805,(R Z6202 u74 74)⟩⟩,⟨⟨⟨Z298,(R (R Z6558 u98 98) u122 122),Z298,Z298⟩,⟨(R u96 Z1649 96),(R (R Z7457 u55 55) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3114,Z5237⟩,⟨⟨Z634,Z6856,Z634,Z634⟩,⟨Z2016,(R (R (R (R Z7763 u55 55) u98 98) u119 119) u122 122),Z2016,Z2016⟩,Z3462,Z5736⟩,⟨⟨Z1046,(R Z7016 u116 116),Z1046,Z1046⟩,(R u112 Z2281 112),Z3797,(R Z6020 u122 122)⟩,⟨⟨(R u96 Z1440 96),(R Z7225 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2483 112),Z4870,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R Z6354 u82 82),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1522 32),(R (R Z7272 u74 74) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u118 (R u114 Z2778 114) 118),Z5020⟩,⟨⟨Z352,(R (R Z6638 u55 55) u119 119),Z352,Z352⟩,⟨(R Z1813 u97 97),(R (R Z7491 u82 82) u98 98),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R Z3232 u55 55),Z5333⟩,⟨⟨(R Z745 u11 11),(R Z6908 u74 74),(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u9 Z2087 9),(R (R (R Z7819 u55 55) u116 116) u119 119),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3533,Z5787⟩,⟨⟨(R Z1142 u82 82),(R Z7072 u98 98),(R Z1142 u82 82),(R Z1142 u82 82)⟩,Z2344,Z3873,(R Z6089 u122 122)⟩⟩,⟨⟨⟨Z190,Z6418,Z190,Z190⟩,⟨(R u32 Z1574 32),(R (R Z7405 u82 82) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2967 u50 50),Z5088⟩,⟨⟨Z472,Z6712,Z472,Z472⟩,⟨Z1871,(R (R Z7614 u55 55) u119 119),Z1871,Z1871⟩,Z3326,Z5402⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6947 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2156,Z3644,Z5867⟩,⟨⟨(R u96 Z1232 96),Z7145,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2387 112),Z4762,(R (R Z6154 u55 55) u119 119)⟩⟩,⟨⟨⟨Z262,(R Z6484 u122 122),Z262,Z262⟩,⟨(R u96 Z1606 96),Z7427,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z3054,Z5186⟩,⟨⟨(R Z590 u11 11),(R Z6779 u82 82),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1931,(R (R (R Z7682 u55 55) u119 119) u122 122),Z1931,Z1931⟩,Z3397,Z5522⟩,⟨⟨Z993,(R Z6968 u122 122),Z993,Z993⟩,(R u75 Z2235 75),Z3756,Z5982⟩,⟨⟨(R u89 Z1390 89),(R (R (R Z7198 u55 55) u74 74) u119 119),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u48 Z2461 48),Z4817,(R (R Z6210 u74 74) u116 116)⟩⟩,⟨⟨⟨Z309,Z6574,Z309,Z309⟩,⟨(R u96 Z1653 96),(R (R Z7464 u55 55) u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3131,Z5263⟩,⟨⟨(R Z665 u73 73),(R (R Z6865 u55 55) u119 119),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z2027 u119 119),(R Z7768 u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3489,Z5746⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7021,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z2306,Z3829,(R Z6034 u74 74)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7232 u74 74) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u49 Z2499 49),Z4911,Z6314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z6326 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1482,(R (R (R (R Z7253 u55 55) u74 74) u98 98) u119 119),Z1482,Z1482⟩,Z2648,Z4939⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z6600,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1658 96),Z7473,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z3154 u121 121),Z5277⟩,⟨⟨Z676,(R Z6881 u122 122),Z676,Z676⟩,⟨(R u48 Z2044 48),(R (R Z7792 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3500,Z5768⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7035 u122 122),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,Z2327,Z3848,Z6050⟩⟩,⟨⟨⟨Z159,(R Z6372 u82 82),Z159,Z159⟩,⟨(R u32 Z1535 32),(R (R (R Z7280 u74 74) u116 116) u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u49 Z2895 49),Z5062⟩,⟨⟨Z379,(R (R (R Z6660 u55 55) u116 116) u119 119),Z379,Z379⟩,⟨Z1821,(R (R (R Z7535 u55 55) u82 82) u119 119),Z1821,Z1821⟩,(R Z3262 u119 119),Z5368⟩,⟨⟨(R u75 Z761 75),(R (R Z6914 u74 74) u122 122),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u9 Z2102 9),(R Z7830 u122 122),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3614,Z5848⟩,⟨⟨Z1188,(R (R Z7103 u55 55) u119 119),Z1188,Z1188⟩,(R u48 Z2352 48),Z3880,(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6440 u122 122),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1579 32),Z7411,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3009,Z5107⟩,⟨⟨(R u75 Z555 75),Z6733,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7630 u122 122),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z3339,Z5410⟩,⟨⟨Z941,(R (R (R Z6955 u55 55) u82 82) u119 119),Z941,Z941⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3661,Z5879⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R (R Z7167 u55 55) u119 119) u122 122),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2408 48),Z4778,(R (R Z6180 u74 74) u82 82)⟩⟩,⟨⟨⟨Z285,(R Z6536 u98 98),Z285,Z285⟩,⟨(R u32 Z1642 32),Z7433,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z3101 u122 122),Z5203⟩,⟨⟨Z621,Z6792,Z621,Z621⟩,⟨(R u118 Z1960 118),(R Z7739 u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3439,Z5635⟩,⟨⟨(R Z1036 u82 82),(R (R Z6998 u98 98) u122 122),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u48 Z2261 48),Z3767,Z5998⟩,⟨⟨(R u89 (R u75 Z1402 75) 89),(R (R Z7208 u74 74) u82 82),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,(R u112 Z2475 112),Z4825,(R (R Z6224 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z6338 u122 122),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1500,(R (R Z7259 u74 74) u116 116),Z1500,Z1500⟩,(R u49 Z2699 49),Z4981⟩,⟨⟨Z344,(R (R Z6614 u55 55) u119 119),Z344,Z344⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7478 u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z3181,Z5304⟩,⟨⟨Z697,(R Z6898 u122 122),Z697,Z697⟩,⟨(R u112 Z2061 112),Z7801,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3506,Z5775⟩,⟨⟨Z1101,(R Z7046 u74 74),Z1101,Z1101⟩,Z2333,Z3854,Z6066⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z6388 u55 55) u82 82) u119 119),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1549 96),(R (R Z7291 u74 74) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u49 Z2907 49),Z5072⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6672 u116 116),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1832,(R (R (R Z7562 u55 55) u82 82) u119 119),Z1832,Z1832⟩,(R u48 (R u32 Z3284 32) 48),Z5377⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6933,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z7852 u122 122),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3632,Z5852⟩,⟨⟨(R Z1198 u119 119),(R (R Z7114 u55 55) u119 119),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R u48 Z2364 48),Z4741,Z6118⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6460,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1599 96),(R Z7417 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3032,Z5143⟩,⟨⟨(R u75 (R Z560 u73 73) 75),(R Z6751 u74 74),(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1912,(R (R Z7656 u55 55) u119 119),Z1912,Z1912⟩,Z3357,Z5416⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6959,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2217,Z3670,Z5958⟩,⟨⟨Z1327,Z7172,Z1327,Z1327⟩,(R u112 Z2429 112),Z4790,(R Z6188 u74 74)⟩⟩,⟨⟨⟨Z295,(R (R Z6546 u98 98) u116 116),Z295,Z295⟩,⟨(R u96 Z1646 96),(R (R Z7450 u98 98) u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3107,Z5225⟩,⟨⟨Z628,(R (R (R Z6844 u55 55) u98 98) u119 119),Z628,Z628⟩,⟨Z2004,(R (R (R Z7750 u55 55) u98 98) u119 119),Z2004,Z2004⟩,Z3455,Z5714⟩,⟨⟨(R Z1040 u116 116),(R Z7006 u122 122),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2275 112),Z3774,(R (R Z6014 u55 55) u119 119)⟩,⟨⟨(R u32 Z1426 32),(R (R Z7217 u74 74) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2480 112),Z4863,(R Z6232 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z6347,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u89 Z1511 89),(R (R (R Z7268 u55 55) u74 74) u119 119),(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u118 Z2774 118),Z5014⟩,⟨⟨Z349,Z6624,Z349,Z349⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7486 u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u118 Z3193 118),Z5318⟩,⟨⟨Z721,(R Z6904 u74 74),Z721,Z721⟩,⟨(R u112 Z2074 112),(R (R Z7813 u55 55) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3524,Z5784⟩,⟨⟨(R u118 Z1131 118),(R Z7052 u74 74),(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2341,Z3866,Z6076⟩⟩,⟨⟨⟨Z187,(R Z6410 u98 98),Z187,Z187⟩,⟨(R u96 Z1559 96),(R (R Z7401 u82 82) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2959,Z5078⟩,⟨⟨(R u9 Z465 9),(R (R Z6700 u55 55) u119 119),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R (R Z7593 u55 55) u98 98) u119 119),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u112 (R u96 Z3310 96) 112),Z5381⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6942 u55 55) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2144,Z3639,Z5864⟩,⟨⟨(R u32 Z1215 32),(R (R Z7141 u55 55) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2378 112),Z4754,Z6138⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6472 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1603 96),Z7422,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z3047 u115 115) u121 121),Z5183⟩,⟨⟨Z565,(R Z6757 u74 74),Z565,Z565⟩,⟨(R (R Z1922 u97 97) u117 117),Z7672,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3388,Z5424⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6964,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,Z2229,Z3704,(R Z5976 u82 82)⟩,⟨⟨(R (R Z1383 u11 11) u25 25),(R (R Z7192 u74 74) u98 98),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u112 Z2433 112),Z4807,(R Z6204 u74 74)⟩⟩,⟨⟨⟨Z299,(R (R Z6560 u98 98) u122 122),Z299,Z299⟩,⟨(R u96 Z1650 96),(R Z7458 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3115,Z5248⟩,⟨⟨(R u9 Z637 9),(R (R Z6859 u55 55) u119 119),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z2018,(R (R (R Z7765 u55 55) u98 98) u119 119),Z2018,Z2018⟩,Z3463,Z5743⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z7018 u55 55) u119 119),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,(R u112 Z2285 112),Z3799,Z6022⟩,⟨⟨(R u96 Z1444 96),(R (R Z7228 u74 74) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2484 112),Z4877,Z6302⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z6362 u82 82) u98 98),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1530 32),(R (R (R Z7274 u55 55) u74 74) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u118 (R u114 Z2779 114) 118),Z5053⟩,⟨⟨Z354,(R (R Z6640 u55 55) u119 119),Z354,Z354⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7502 u82 82) u98 98),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3234,Z5342⟩,⟨⟨(R Z746 u11 11),(R Z6909 u74 74),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u9 Z2090 9),(R (R Z7820 u116 116) u122 122),(R u9 Z2090 9),(R u9 Z2090 9)⟩,Z3569,Z5788⟩,⟨⟨Z1148,Z7075,Z1148,Z1148⟩,Z2345,Z3874,(R Z6092 u122 122)⟩⟩,⟨⟨⟨Z191,Z6422,Z191,Z191⟩,⟨(R u32 Z1575 32),(R (R (R Z7407 u55 55) u82 82) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2970 u50 50),Z5093⟩,⟨⟨Z475,Z6718,Z475,Z475⟩,⟨Z1874,(R (R (R Z7619 u55 55) u116 116) u119 119),Z1874,Z1874⟩,Z3328,Z5404⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6949 u82 82) u98 98),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2159,Z3645,Z5869⟩,⟨⟨(R u96 Z1235 96),(R (R Z7154 u55 55) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2389 112),Z4769,(R (R Z6156 u55 55) u119 119)⟩⟩,⟨⟨⟨Z263,Z6486,Z263,Z263⟩,⟨(R u32 Z1627 32),(R Z7428 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z3060,Z5189⟩,⟨⟨(R u75 Z600 75),Z6780,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R Z1948 u54 54),(R (R Z7683 u55 55) u119 119),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z3433,Z5540⟩,⟨⟨Z996,Z6969,Z996,Z996⟩,Z2236,Z3759,(R Z5990 u98 98)⟩,⟨⟨(R u75 Z1396 75),(R (R Z7199 u74 74) u122 122),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u48 Z2465 48),Z4818,(R (R Z6212 u74 74) u116 116)⟩⟩,⟨⟨⟨Z310,(R Z6578 u116 116),Z310,Z310⟩,⟨(R u96 Z1654 96),(R Z7468 u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3141,Z5267⟩,⟨⟨(R Z666 u73 73),(R Z6866 u122 122),(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z2028 u119 119),(R (R Z7778 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3491,Z5748⟩,⟨⟨Z1070,(R (R (R Z7023 u55 55) u116 116) u119 119),Z1070,Z1070⟩,Z2312,Z3830,Z6042⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7234 u55 55) u74 74) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4916,Z6316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z6328 u116 116),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1486,(R (R Z7255 u74 74) u98 98),Z1486,Z1486⟩,(R (R Z2651 u50 50) u51 51),Z4952⟩,⟨⟨Z333,Z6602,Z333,Z333⟩,⟨Z1723,(R (R (R Z7475 u55 55) u116 116) u119 119),Z1723,Z1723⟩,(R (R Z3156 u117 117) u121 121),Z5280⟩,⟨⟨Z692,(R Z6882 u122 122),Z692,Z692⟩,⟨(R u48 Z2045 48),(R (R Z7793 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3501,Z5770⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z7036,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z2330,Z3849,Z6054⟩⟩,⟨⟨⟨Z160,(R Z6374 u82 82),Z160,Z160⟩,⟨(R u96 Z1546 96),(R (R (R (R Z7287 u55 55) u74 74) u119 119) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u49 Z2898 49),Z5063⟩,⟨⟨Z380,(R (R Z6662 u116 116) u122 122),Z380,Z380⟩,⟨Z1822,(R (R (R Z7548 u55 55) u82 82) u119 119),Z1822,Z1822⟩,Z3264,Z5371⟩,⟨⟨(R u75 Z763 75),(R Z6915 u74 74),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z2104 u33 33),(R Z7831 u122 122),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3615,Z5849⟩,⟨⟨Z1195,(R Z7108 u98 98),Z1195,Z1195⟩,(R u48 Z2359 48),Z3881,Z6110⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6454 u98 98),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1580 32),(R Z7413 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z3015,Z5109⟩,⟨⟨(R u75 Z557 75),(R (R Z6744 u55 55) u119 119),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1899,(R Z7631 u122 122),Z1899,Z1899⟩,Z3341,Z5413⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6956 u82 82) u122 122),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z2189,Z3663,(R Z5887 u74 74)⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z7169 u55 55) u119 119),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u48 Z2410 48),Z4779,(R Z6182 u74 74)⟩⟩,⟨⟨⟨Z290,(R Z6538 u98 98),Z290,Z290⟩,⟨(R u96 Z1643 96),(R Z7444 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3104 u116 116) u122 122),Z5211⟩,⟨⟨Z622,Z6806,Z622,Z622⟩,⟨(R Z1972 u98 98),(R Z7740 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3451,Z5649⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6999 u98 98),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u112 Z2269 112),Z3769,Z6002⟩,⟨⟨(R u75 Z1406 75),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 Z2476 112),Z4839,(R Z6226 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z6342,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u89 Z1503 89),(R (R (R Z7261 u55 55) u74 74) u119 119),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u49 Z2700 49),Z4984⟩,⟨⟨Z346,(R (R Z6616 u55 55) u119 119),Z346,Z346⟩,⟨Z1765,(R (R (R Z7483 u55 55) u119 119) u122 122),Z1765,Z1765⟩,(R Z3182 u54 54),Z5305⟩,⟨⟨Z706,Z6900,Z706,Z706⟩,⟨(R u112 Z2064 112),Z7802,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3517,Z5776⟩,⟨⟨(R Z1119 u54 54),(R (R Z7047 u74 74) u116 116),(R Z1119 u54 54),(R Z1119 u54 54)⟩,Z2338,Z3855,Z6068⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6392 u82 82) u122 122),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1556 96),(R Z7292 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u49 Z2910 49),Z5073⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R (R (R Z6692 u55 55) u119 119) u122 122),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1834,(R (R (R Z7563 u55 55) u82 82) u119 119),Z1834,Z1834⟩,(R u112 (R u96 Z3300 96) 112),Z5378⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6936 u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3633,Z5857⟩,⟨⟨(R Z1199 u119 119),(R (R Z7131 u98 98) u116 116),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u112 Z2375 112),Z4743,Z6122⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6462,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1600 96),(R (R Z7419 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3035,Z5147⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6752 u74 74),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7660,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3359,Z5417⟩,⟨⟨Z967,(R Z6961 u98 98),Z967,Z967⟩,(R u75 Z2219 75),Z3672,(R Z5962 u74 74)⟩,⟨⟨(R Z1330 u25 25),(R (R Z7188 u74 74) u82 82),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u112 Z2430 112),Z4799,(R (R Z6194 u74 74) u98 98)⟩⟩,⟨⟨⟨Z296,(R (R Z6548 u98 98) u116 116),Z296,Z296⟩,⟨(R u96 Z1647 96),Z7454,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3108,Z5229⟩,⟨⟨(R u9 Z630 9),(R Z6847 u98 98),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z2007,(R Z7753 u98 98),Z2007,Z2007⟩,Z3456,Z5720⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z7009,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u112 Z2279 112),Z3793,(R (R Z6016 u55 55) u119 119)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7221 u74 74) u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2481 112),Z4867,(R Z6294 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6350 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1512,(R Z7270 u74 74),Z1512,Z1512⟩,(R u118 Z2775 118),Z5016⟩,⟨⟨Z350,Z6628,Z350,Z350⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7487 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z3207 u122 122),Z5322⟩,⟨⟨(R Z723 u74 74),(R Z6905 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z2083,(R (R Z7814 u55 55) u119 119),Z2083,Z2083⟩,Z3525,Z5785⟩,⟨⟨(R u118 Z1137 118),(R Z7068 u82 82),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2342,Z3868,(R Z6080 u116 116)⟩⟩,⟨⟨⟨Z188,(R Z6412 u98 98),Z188,Z188⟩,⟨(R u96 Z1561 96),(R Z7402 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2962,Z5085⟩,⟨⟨(R u9 Z466 9),(R Z6704 u122 122),(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R Z1866 u98 98),(R (R Z7601 u55 55) u119 119),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z3318,Z5387⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6945,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2145,Z3641,Z5865⟩,⟨⟨(R u32 Z1221 32),Z7143,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2385 112),Z4758,Z6142⟩⟩,⟨⟨⟨Z247,(R (R Z6478 u55 55) u119 119),Z247,Z247⟩,⟨(R u96 Z1604 96),(R Z7424 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z3049 u115 115) u121 121),Z5184⟩,⟨⟨Z585,(R (R Z6758 u74 74) u116 116),Z585,Z585⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7674 u55 55) u116 116) u119 119),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3393,Z5425⟩,⟨⟨Z989,(R Z6965 u116 116),Z989,Z989⟩,(R u75 Z2230 75),Z3710,Z5978⟩,⟨⟨(R Z1385 u11 11),(R Z7193 u74 74),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u112 Z2435 112),Z4815,(R Z6206 u74 74)⟩⟩,⟨⟨⟨Z300,(R Z6568 u98 98),Z300,Z300⟩,⟨(R u96 Z1651 96),Z7459,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3120,Z5253⟩,⟨⟨Z654,Z6861,Z654,Z654⟩,⟨Z2025,(R (R Z7766 u98 98) u122 122),Z2025,Z2025⟩,Z3465,Z5744⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7019 u122 122),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u112 Z2287 112),Z3800,Z6026⟩,⟨⟨(R u96 Z1445 96),(R Z7229 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2485 112),Z4900,(R Z6310 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z6364 u82 82) u98 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1531 32),(R (R Z7275 u74 74) u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u118 (R Z2784 u117 117) 118),Z5056⟩,⟨⟨Z357,(R Z6644 u122 122),Z357,Z357⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R (R Z7508 u55 55) u82 82) u119 119),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R Z3235 u55 55),Z5345⟩,⟨⟨(R Z747 u11 11),(R Z6910 u74 74),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u9 Z2093 9),(R Z7822 u116 116),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3575,Z5834⟩,⟨⟨Z1160,(R Z7076 u116 116),Z1160,Z1160⟩,Z2346,Z3875,Z6096⟩⟩,⟨⟨⟨Z192,Z6424,Z192,Z192⟩,⟨(R u32 Z1576 32),(R (R Z7408 u82 82) u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2999,Z5104⟩,⟨⟨Z478,(R Z6728 u122 122),Z478,Z478⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7620 u116 116) u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3331,Z5405⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6950 u82 82),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R Z2183 u98 98) u122 122),Z3647,Z5870⟩,⟨⟨(R u96 Z1236 96),(R Z7155 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2390 112),Z4774,Z6162⟩⟩,⟨⟨⟨Z267,Z6488,Z267,Z267⟩,⟨(R u32 Z1628 32),(R (R Z7430 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z3061,Z5193⟩,⟨⟨(R Z617 u74 74),(R Z6783 u98 98),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1950 u54 54),(R (R Z7684 u55 55) u119 119),(R Z1950 u54 54),(R Z1950 u54 54)⟩,Z3434,Z5541⟩,⟨⟨Z998,Z6970,Z998,Z998⟩,(R u48 Z2243 48),Z3761,(R Z5992 u98 98)⟩,⟨⟨(R u89 (R u75 Z1398 75) 89),(R Z7200 u74 74),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,(R u48 Z2471 48),Z4819,(R (R (R Z6218 u55 55) u74 74) u119 119)⟩⟩,⟨⟨⟨Z320,(R Z6580 u116 116),Z320,Z320⟩,⟨(R u96 Z1655 96),(R (R Z7470 u55 55) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3147,Z5269⟩,⟨⟨(R Z667 u73 73),Z6868,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R Z2029 u119 119),(R Z7779 u122 122),(R Z2029 u119 119),(R Z2029 u119 119)⟩,Z3495,Z5749⟩,⟨⟨Z1071,(R (R Z7024 u116 116) u122 122),Z1071,Z1071⟩,Z2314,Z3831,(R Z6045 u82 82)⟩,⟨⟨(R u96 Z1458 96),(R (R Z7249 u74 74) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2645,Z4927,Z6318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17116 ok17116)
