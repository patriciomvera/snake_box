import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29940 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 8855392017465150701620) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 6125057697579801018376) (lf 57729259986953) (lf 57729259986953)) (node (lf 128658297356482) (lf 7231889378995314442276) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 42334217707533) (lf 954870333855924252) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458745999) (lf 88519813005320) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 891789696731086860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407143362735) (lf 7748524314949199642662) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7674638256168252850312) (lf 7600977371862391160848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825541145) (lf 91270269943828) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 90169483231246) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445145505848) (lf 7748542345840383574084) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12819095695) (lf 9372026940224896368670) (lf 12819095695) (lf 12819095695)) (node (lf 516153) (lf 891820489163980868) (lf 516153) (lf 516153)) (node (lf 16846119123) (lf 137449959620628) (lf 16846119123) (lf 16846119123)) (node (lf 3391763) (lf 9076843034835289964626) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966160048171) (lf 9372026955618059157562) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128107132035209) (lf 1125991175434846216) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 9076680879959936892964) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 954876383787122766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 1157559253780561928) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 7748398199865981878284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731607728) (lf 16778575910) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12282224775) (lf 7600842268271616311320) (lf 12282224775) (lf 12282224775)) (node (lf 1548475) (lf 16778534932) (lf 1548475) (lf 1548475)) (node (lf 65426781003847) (lf 8781532962685419290638) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663447738) (lf 135253084520516) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 160532187676709) (lf 8855364989270316662824) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105529) (lf 137452242346054) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 1098971775351734292) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 135255903092846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454791) (lf 3211631) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292645) (lf 9372026965513663807564) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455051) (lf 1126008767621152776) (lf 113813212455051) (lf 113813212455051)) (node (lf 132506789159081) (lf 115459727441956) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113809185431687) (lf 7895909104260166680592) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 945844441829752844) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 9076743917160580661260) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 8560181056392919564330) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14563877001) (lf 6420241642551826022428) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 1157533967026012198) (lf 8389107765) (lf 8389107765)) (node (lf 16577716439) (lf 9002920913168100835342) (lf 16577716439) (lf 16577716439)) (node (lf 9445881521099197104318) (lf 127556637229126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1324087980348211239) (lf 9371864818334892130348) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840344261) (lf 1157560358258262098) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587351) (lf 13556596756) (lf 17114587351) (lf 17114587351)) (lf 3195179))) (node (node (node (lf 7379454317793297612932) (lf 3277175) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 9372026971011221946454) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793849541) (lf 16778330120) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 7231889380094826070054) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 7895981161854204739600) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639143) (lf 882794047180668942) (lf 12416639143) (lf 12416639143)) (node (lf 7718264915) (lf 765690004797292558) (lf 7718264915) (lf 7718264915)) (node (lf 13798732086666477846582) (lf 1126015366972719146) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10478164982626875768844) (lf 7379454321087469649950) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228341791) (lf 882798996258062378) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 9076870019049658892302) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 8781695125257353756746) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 9371846805035894243374) (lf 22542605918217) (lf 22542605918217)) (node (lf 179226167328839) (lf 639585915219591176) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 2048020) (lf 2105565) (lf 2105565)) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 9371846809433940754486) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 7748371176069194350600) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 93469494558756) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 954870334929666092) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651726) (lf 1157516372826439688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 1071933684510261260) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762365821102) (lf 8560199068592405823526) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1946361877) (lf 9150512881256066826256) (lf 1946361877) (lf 1946361877)) (node (lf 12416639145) (lf 107762944606228) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771141) (lf 91268994875406) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775456441) (lf 1126010970670972996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 8043555127638289121320) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 1157552660737228868) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 945847186716147732) (lf 8389369947) (lf 8389369947)) (node (lf 3490073) (lf 135254024044626) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 9298086864632337252424) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262142083443769480) (lf 8560054936911655288840) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 108862657576996) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 6198790635077291409424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 88520081440780) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 107761535320076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896979) (lf 1126035157913878566) (lf 7986896979) (lf 7986896979))) (node (node (lf 100066162573446) (lf 7822320290746845429784) (lf 100066162573446) (lf 100066162573446)) (node (lf 1564859) (lf 891802896977936420) (lf 1564859) (lf 1564859)) (node (lf 14564384979) (lf 7453376396575170412558) (lf 14564384979) (lf 14564384979)) (node (lf 14020102025498824769596) (lf 1126034060415500356) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125906229469349) (lf 9372062974519473537064) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445588753034933305504) (lf 945866981079924810) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 13153894420) (lf 6376087639) (lf 6376087639)) (node (lf 3326245) (lf 16779231350) (lf 3326245) (lf 3326245)))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 9371909873022863589454) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416439435) (lf 1126010966644441096) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150634525732254580904) (lf 1126015366570065956) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198697611) (lf 6420178585559972954128) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622757) (lf 17248124940) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 1126027459587538956) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982617780) (lf 1126008769902854186) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14698127499) (lf 7527055294175667142684) (lf 14698127499) (lf 14698127499)) (node (lf 12685107381) (lf 1044926383820439590) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 115458251046926) (lf 5973401673) (lf 5973401673)) (node (lf 1056889) (lf 135253218738246) (lf 1056889) (lf 1056889))) (node (node (lf 161631833538599) (lf 9372026947921477763116) (lf 161631833538599) (lf 161631833538599)) (node (lf 117111747289221) (lf 1157559260223012968) (lf 117111747289221) (lf 117111747289221)) (node (lf 778333) (lf 1044950569250865172) (lf 778333) (lf 778333)) (lf 3375405))) (node (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 131403519221931) (lf 9298276037806919712880) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793800333) (lf 1126034056388968456) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574767) (lf 93469628776486) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849072136) (lf 7379481334988652527632) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 909815644944941070) (lf 16577454263) (lf 16577454263)) (node (lf 117661972979906) (lf 945833992576466958) (lf 117661972979906) (lf 117661972979906)) (node (lf 136905775308983) (lf 134151828045866) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12684861581) (lf 7895990176750040891422) (lf 12684861581) (lf 12684861581)) (node (lf 12819325111) (lf 945849391041364010) (lf 12819325111) (lf 12819325111)) (node (lf 9150562459341049888920) (lf 1126035156303265806) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178761) (lf 134153975529546) (lf 3178761) (lf 3178761))) (node (node (lf 89462576903014139050622984) (lf 9298086850338686091310) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118210990497927) (lf 738665108095533064) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 137455328985108) (lf 1777825) (lf 1777825)) (lf 3293509)))) (node (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123428) (lf 9371873831031705026614) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 9076536749378697986056) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1125993376337182756) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720901) (lf 900827140340645946) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719401) (lf 891801246032773128) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717255) (lf 90169349013516) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209264) (lf 8560235097389424853030) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 115459526115348) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269854716114) (lf 7453250295785603809294) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9445854497302006923448) (lf 9002956971651933814852) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319065) (lf 9150368779262130241576) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 909835987185123398) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 1098969576328445972) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 1126034061355024466) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 9150666034429723279432) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 58829174317131) (lf 1125993374458134536) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068098088) (lf 1126008769500200996) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43432789811215) (lf 7379382255796850196496) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 747686058225090572) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 108861046964236) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 8560172049193664806954) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 117659959279750) (lf 9372026936926361485336) (lf 117659959279750) (lf 117659959279750)) (node (lf 16845856939) (lf 1044925284308811812) (lf 16845856939) (lf 16845856939)) (node (lf 122609976631495) (lf 8781541969884674048014) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609606779068) (lf 111063962566726) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125906229436549) (lf 7822203208151649861676) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 17248632906) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 945864778902454292) (lf 6376054815) (lf 6376054815)) (lf 3309863))) (node (node (node (lf 110512261111941) (lf 3506545) (lf 110512261111941) (lf 110512261111941)) (node (lf 846773498580123788) (lf 9372062995410194464846) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8634058124478159274122) (lf 9002956938666584981512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 130852890460196) (lf 7449960523) (lf 7449960523))) (node (node (lf 7600842263877932630150) (lf 6346436645261274316816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154597) (lf 137449759145996) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 16778362892) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511283) (lf 8781559999676346351658) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14698373259) (lf 9371765730346996776988) (lf 14698373259) (lf 14698373259)) (node (lf 12685058221) (lf 1071947981584711718) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 1126015365093670926) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 1126034060549718086) (lf 2105593) (lf 2105593))) (node (node (lf 127005875314855) (lf 7379517380278345973806) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 2105594) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 137453047005204) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391797))) (node (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 10805583892) (lf 96218744414351) (lf 96218744414351)) (node (lf 990906280989720716) (lf 7748272099076415275020) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584176538449985582) (lf 7453367402570055188518) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 114908697059469) (lf 9371729694952907980816) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292327) (lf 1157552657113350158) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 1098956382188765198) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371592886) (lf 1126030760135737386) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1288063580436160526) (lf 7600959365160463040542) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 12819292335) (lf 11408850977) (lf 12819292335) (lf 12819292335)) (node (lf 14832853203) (lf 891802890870751252) (lf 14832853203) (lf 14832853203)) (node (lf 3211535) (lf 9076870052035007725642) (lf 3211535) (lf 3211535))) (node (node (lf 101716168335525) (lf 9298239972726016966702) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 891787497707831304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942187) (lf 7305658340891777351716) (lf 942187) (lf 942187)) (lf 3227975)))) (node (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009301034107016) (lf 9372026953419035902006) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 7748380183268449107976) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 8560172045895129923620) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 1144024269602144328) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 1044923633363648520) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491847) (lf 9076545758776975998988) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074449) (lf 127554489745446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282224793) (lf 6420223625954293252120) (lf 12282224793) (lf 12282224793)) (node (lf 16711622809) (lf 2105364) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 1125993374860787726) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 8781695121958818873412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447624741) (lf 7600959370658021179432) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548449) (lf 17248600134) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 909820588183601172) (lf 14832853197) (lf 14832853197)) (node (lf 3408159) (lf 16779116648) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 9372081006510169096264) (lf 1417261) (lf 1417261)) (node (lf 1486246157188956235) (lf 1126007668109508616) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132506789388489) (lf 9002920925262728740900) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1216014783430656015) (lf 6198808649475800924176) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12483739828) (lf 1157532865769537548) (lf 12483739828) (lf 12483739828)) (node (lf 7583965257) (lf 111060070252556) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 9076680883258471776298) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028833030774804) (lf 7600770212876601507868) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124085) (lf 765703206922960934) (lf 4094124085) (lf 4094124085)) (node (lf 14430134471) (lf 7748542316153569624078) (lf 14430134471) (lf 14430134471)) (node (lf 140204578824383) (lf 8781596043866528170054) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1026919682362613892) (lf 7379508371979579588652) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178125984563269) (lf 14094180434) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 1107994367903711252) (lf 14967070927) (lf 14967070927)) (lf 3457321))) (node (node (node (lf 110512261243017) (lf 3309941) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770743847) (lf 9372026969911710318676) (lf 34637770743847) (lf 34637770743847)) (node (lf 42336231399437) (lf 8781695088973470040072) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1126030759733084196) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 6420241635954756255760) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 747686058359308302) (lf 1499191) (lf 1499191)) (node (lf 6107603027) (lf 1126034056657403916) (lf 6107603027) (lf 6107603027)) (node (lf 69826975260759) (lf 115460130095146) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119859250954378) (lf 9371900838335818137628) (lf 119859250954378) (lf 119859250954378)) (node (lf 16980091053) (lf 1107976778603741222) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 134149948997646) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 9002956974950468698186) (lf 3252619) (lf 3252619))) (node (node (lf 1035923583082487942) (lf 9371765740242601426990) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1468220762757857351) (lf 630578715964833800) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 137454523580436) (lf 2105567) (lf 2105567)) (lf 3408193))) (node (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 725156514947497992) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 1125977981563551756) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 9002893904764476096550) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 97316510998665) (lf 7527172381168909221904) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639543) (lf 1157555955648282638) (lf 8120639543) (lf 8120639543)) (node (lf 64327135043605) (lf 7231862345302922264590) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393833) (lf 108864805060676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1302671) (lf 7600977379558972555294) (lf 1302671) (lf 1302671)) (node (lf 17114325167) (lf 1157555957527330858) (lf 17114325167) (lf 17114325167)) (node (lf 14967070931) (lf 11006148628) (lf 14967070931) (lf 14967070931)) (node (lf 3440913) (lf 1126035160329797706) (lf 3440913) (lf 3440913))) (node (node (lf 128104984289447) (lf 9371765743541136310324) (lf 128104984289447) (lf 128104984289447)) (node (lf 48933166964805) (lf 9126969352) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 91270471270436) (lf 1876163) (lf 1876163)) (lf 3424585))))) (node (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 9298239976024551850036) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 7231862342004387381256) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7305676355290286866468) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 900827138461597726) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 141296371138568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 909804095509004300) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762366017742) (lf 108862791794726) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674638256168252833928) (lf 7896125277042280857616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639529) (lf 141298384551956) (lf 8120639529) (lf 8120639529)) (node (lf 121510330785989) (lf 1125990076325855246) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955257345633878072) (lf 111063828348996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1318945) (lf 9372080983420424912926) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 1157533969039278148) (lf 516145) (lf 516145)) (node (lf 16846119115) (lf 765703198936973332) (lf 16846119115) (lf 16846119115)) (node (lf 3408153) (lf 1126027464285159506) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965354539) (lf 9371864833728054919240) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128107668906121) (lf 7305676339897124077576) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 1126007669988556836) (lf 15503777959) (lf 15503777959))) (node (node (lf 7526974222789667537028) (lf 1117009268907638868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 137449759113224) (lf 11879702697) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 93467883945996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011328954544) (lf 1126030759867301926) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14429708423) (lf 7379508360984463310872) (lf 14429708423) (lf 14429708423)) (node (lf 16845873339) (lf 747687708901818404) (lf 16845873339) (lf 16845873339)) (node (lf 65427317907527) (lf 9002893891570336563214) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144052860663316666) (lf 16778821700) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99517413531813) (lf 9150512894450206359592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 141304023007302) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 1107978974740693012) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 16779165806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499207) (lf 3244399) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460059301) (lf 9372062994310682837068) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 7748542312855034740744) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052579048063176) (lf 8781596025174830497828) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938927759) (lf 9371648630159615164432) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 1157540562351046668) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948559) (lf 1126015364959453196) (lf 16174948559) (lf 16174948559)) (node (lf 134705544077493) (lf 108863060230186) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119309428007049) (lf 7379472334386467536924) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 909818394999078950) (lf 4094009373) (lf 4094009373)) (node (lf 16577650887) (lf 9076707889463073259534) (lf 16577650887) (lf 16577650887)) (node (lf 9445881518900173848766) (lf 8781695123058330501190) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1324087980348211239) (lf 8855364991469339918380) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 112713432342661) (lf 141304023105618) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 1071967769371164692) (lf 14967038111) (lf 14967038111)) (lf 3244331))) (node (node (node (lf 7379454317793767399558) (lf 3408249) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049777679) (lf 9372062999808240975958) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 9003083039456151584776) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764498567338) (lf 7305676356389798494246) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 82208726765350394861289480) (lf 9371720687753653223440) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802102669479) (lf 891801246435426318) (lf 135802102669479) (lf 135802102669479)) (node (lf 12470512453668972429395) (lf 882783596853755918) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798705064518622036022) (lf 127554758180906) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10478164998020239958036) (lf 6420241643651337650206) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228309023) (lf 891806195512819754) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 1126030758256689166) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 9076843030437243453514) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 7896125293534955274286) (lf 57727112241189) (lf 57727112241189)) (node (lf 118211393167559) (lf 7748272096877392019464) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 1099009158747635732) (lf 1810593) (lf 1810593)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 128104984289417) (lf 9371864823832450269238) (lf 128104984289417) (lf 128104984289417)) (node (lf 119310502125765) (lf 8560027915313891016712) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 8781415881189735350308) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 927848737299611694) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 765700456466169864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 137448348876812) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762097385646) (lf 111061815083046) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704458261) (lf 9371873810140984098832) (lf 5704458261) (lf 5704458261)) (node (lf 12416639129) (lf 141300398063636) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 9002758783581515202574) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238745) (lf 8560235113882099269700) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270353) (lf 7379481348182792060968) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 13154656324) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 1044926379994693652) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 16778936402) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 102815948431499) (lf 9371873840927309676616) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443753096) (lf 93467615510536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 8781541981979301953572) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980976582788) (lf 6346364587667236257808) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 141296639574028) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 8781532961585907662860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 7305793452179133595690) (lf 2007157) (lf 2007157))) (node (node (lf 117658348617862) (lf 9298059816646293913624) (lf 117658348617862) (lf 117658348617862)) (node (lf 16845889723) (lf 1157533966891794468) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 7748524301755060109326) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 1126035159927144516) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125905424130181) (lf 9372080988917983051816) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 1044946175029739594) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 1071964470836232212) (lf 6376087631) (lf 6376087631)) (node (lf 3162407) (lf 1126034063234072686) (lf 3162407) (lf 3162407)))) (node (node (node (lf 110510650499205) (lf 3441009) (lf 110510650499205) (lf 110510650499205)) (node (lf 6936768500368374268044) (lf 9150666037728258162766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8043708269824413548682) (lf 8560235080896750436360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052579047833768) (lf 127554355527716) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113811198828687) (lf 7379409277394614468624) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443187381) (lf 1071945231396356108) (lf 16443187381) (lf 16443187381)) (node (lf 14027432081) (lf 130851279847436) (lf 14027432081) (lf 14027432081)) (node (lf 1117027413064843444) (lf 7748542331546732412970) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12550660235) (lf 7600842270470639566876) (lf 12550660235) (lf 12550660235)) (node (lf 12685107373) (lf 1157552658723962918) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 8781596013080202592270) (lf 8120901719) (lf 8120901719)) (node (lf 1056881) (lf 16778838086) (lf 1056881) (lf 1056881))) (node (node (lf 100617059377319) (lf 9372080991117006307372) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 17248927854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778329) (lf 14093533204) (lf 778329) (lf 778329)) (lf 3391789))) (node (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9372063014101892137072) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769924) (lf 1126035155900612616) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856700463) (lf 9076563787469136674854) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849055752) (lf 7527055287578597376016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499303) (lf 909805198712061966) (lf 1499303) (lf 1499303)) (node (lf 119860996235458) (lf 1044913185855012878) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204310192311) (lf 135251339690026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345229) (lf 7379508364282998194206) (lf 14832345229) (lf 14832345229)) (node (lf 12819325103) (lf 945849388893880362) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 747687700647411732) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 135253487173706) (lf 3211529) (lf 3211529))) (node (node (lf 89464347826477860678582280) (lf 9150548926545760272430) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007486173319) (lf 747672307484491784) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105553) (lf 137455463219220) (lf 2105553) (lf 2105553)) (lf 3342661)))) (node (node (node (node (lf 13221568645) (lf 3195219) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 9371900852629469298742) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 1125990075923202056) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 7305793448880598712356) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 954870335869190202) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719377) (lf 1157533965012746248) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 7305658327697637818380) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 115459861659686) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46731190542357) (lf 7379409281792660979736) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 141301337702420) (lf 16711622837) (lf 16711622837)) (node (lf 1098997070630109380) (lf 7748398200965493506062) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854496202495295672) (lf 9076743947946906239044) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319057) (lf 7379508369780556333096) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 1157536168196784198) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 1107976775717404692) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 1126035160866668626) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981860438154) (lf 9298239987019668127816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12175328519692063703115) (lf 7453367386077380771848) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621357445551554600) (lf 7748542328248197529636) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863553039) (lf 7600743184681767469072) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 1157516373094875148) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1126008767889588236) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 107763548586026) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1253401) (lf 9372080980121890029592) (lf 1253401) (lf 1253401)) (node (lf 2056379) (lf 1157552658589745188) (lf 2056379) (lf 2056379)) (node (lf 135804653068499) (lf 9002902898769591320590) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153060609204125884) (lf 1126010970805190726) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 810742502202318980) (lf 7895990184446622285868) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 1071967772794011722) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1044943972181000212) (lf 6375989279) (lf 6375989279)) (lf 3326247))) (node (node (node (lf 92919001391241) (lf 3539313) (lf 92919001391241) (lf 92919001391241)) (node (lf 846771849111306380) (lf 9372081009808703979598) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 9076743914961557405704) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 134151425392676) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574581174410) (lf 6420223621556246741008) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134702591025317) (lf 88520215658510) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 9003083041655174840332) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 9076707904856236048426) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102265185861770) (lf 7527172387765978988572) (lf 102265185861770) (lf 102265185861770)) (node (lf 12685058205) (lf 1157555957258895398) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 127552879132686) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 1126035160061362246) (lf 2105585) (lf 2105585))) (node (node (lf 127004935774343) (lf 7600878309163263246382) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 1157560360137310318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 15570108436) (lf 1827037) (lf 1827037)) (lf 3424565))) (node (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 93469293944874) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 8559928838321111941132) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 7748515307749944885286) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015049) (lf 7379508356586416799760) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505322663) (lf 10805690382) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 1107963581577723918) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028512710705334) (lf 1126034058670669866) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1288081172622204942) (lf 7822320294045380313118) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 12819292319) (lf 11409825834) (lf 12819292319) (lf 12819292319)) (node (lf 16846135515) (lf 909817289648668692) (lf 16846135515) (lf 16846135515)) (node (lf 3244303) (lf 1126030762283221066) (lf 3244303) (lf 3244303))) (node (node (lf 92919941079177) (lf 9372026949020989390894) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 909801896485748744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 23757471850) (lf 7453232293481722200100) (lf 23757471850) (lf 23757471850)) (lf 3293511)))) (node (node (node (node (lf 882795696314450053) (lf 3424597) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1400875) (lf 9372062982216054931510) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 91268592222216) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 107763145932836) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 927853686511222860) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288670225) (lf 1157552656710696968) (lf 3288670225) (lf 3288670225)) (node (lf 122609439662223) (lf 1125991175703281676) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192074417) (lf 130853024677926) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429708441) (lf 7379454317788934766616) (lf 14429708441) (lf 14429708441)) (node (lf 1531963) (lf 141303619682324) (lf 1531963) (lf 1531963)) (node (lf 65426915254343) (lf 7748515294555805351950) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204578791611) (lf 9076843027138708570180) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1315079681447624741) (lf 7822320299542938452008) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105533) (lf 1071965573770756166) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 945849385739436052) (lf 16980353243) (lf 16980353243)) (node (lf 3440927) (lf 1126030764296487016) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1188989885655154697) (lf 3211625) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 24741897609229) (lf 9371900864724097204300) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246157188972619) (lf 7748524298456525225992) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136904835899593) (lf 9076707901557701165092) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014783430770703) (lf 6420169578360718196752) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1491124) (lf 891801246301208588) (lf 1491124) (lf 1491124)) (node (lf 5436416017) (lf 8560235083095773691916) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 1126007670391210026) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028833030774792) (lf 6346436651858344083484) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 1157518573862993958) (lf 4094124077) (lf 4094124077)) (node (lf 16577650899) (lf 8560199055398266290190) (lf 16577650899) (lf 16577650899)) (node (lf 140204310388959) (lf 9002956972751445442630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1026919682631049348) (lf 9371765739143089799212) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178126521434181) (lf 17248698450) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 137452241600532) (lf 17114587355) (lf 17114587355)) (lf 3506473))) (node (node (node (lf 6198790635083801870468) (lf 3342709) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841409253391) (lf 9372062998708729348180) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493409292) (lf 1126027459319103496) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16040943787) (lf 9076897052742051069988) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 7379472327789397770256) (lf 9346855575561) (lf 9346855575561)) (node (lf 1396180759832100919) (lf 1157516373229092878) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 7718215763) (lf 1126035156169048076) (lf 7718215763) (lf 7718215763)) (node (lf 69826975260727) (lf 8781596028473365381162) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 119859250970762) (lf 9372026939125384740892) (lf 119859250970762) (lf 119859250970762)) (node (lf 16980091037) (lf 1107976776456257574) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 135249460641806) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 9076743951245441122378) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981128999046) (lf 7600959373956556062766) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1468220762757857351) (lf 6272523563778688778248) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 15972810772) (lf 1826977) (lf 1826977)) (lf 3440961))) (node (node (node (lf 1155085) (lf 900827137522073616) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1157502079175065608) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330887) (lf 747674506507747340) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203773485263) (lf 9076680881059448520742) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697043081) (lf 7600959357463881646096) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639465) (lf 1157559254183215118) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 7453223274187839537166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943320) (lf 8781541999571487998020) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1564831) (lf 9371864810638310735902) (lf 1564831) (lf 1564831)) (node (lf 17114325151) (lf 1157559256062263338) (lf 17114325151) (lf 17114325151)) (node (lf 16846151899) (lf 1071946878649925652) (lf 16846151899) (lf 16846151899)) (node (lf 3457297) (lf 127557442535506) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335497) (lf 7822320306140008218676) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1071931485487005704) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 9002758795676143108132) (lf 1925351) (lf 1925351)) (lf 3457353))))) (node (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 9372026952319524274228) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877768) (lf 7305649318299359805448) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 7748398213060121411620) (lf 15638241477) (lf 15638241477))) (node (node (lf 1207006484530069517) (lf 927848736225869854) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8781505959783715651750) (lf 738678858701897736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967755) (lf 1044912086343385100) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762366017710) (lf 8781541983078813581350) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 679957) (lf 9371864802941729341456) (lf 679957) (lf 679957)) (node (lf 8120639513) (lf 93469293232148) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206611) (lf 7231871352502177021966) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554793) (lf 9002920942854914785348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270367) (lf 6420241649148895789096) (lf 270367) (lf 270367)) (node (lf 499769) (lf 1157540566109143108) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 882796790993436692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 130855977467986) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1171591) (lf 3440993) (lf 1171591) (lf 1171591)) (node (lf 1342130966965370923) (lf 8855365006862502707272) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8560262142083443769540) (lf 7453250292487068925960) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 7453376408669798318116) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046280383705464964) (lf 1144046259834699888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 725157614727577612) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 1125993374726569996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986913395) (lf 9076897053841562697766) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905055) (lf 9371765728147973521432) (lf 14429905055) (lf 14429905055)) (node (lf 16845873339) (lf 765702107411333156) (lf 16845873339) (lf 16845873339)) (node (lf 12618104422856315822162) (lf 9076680867865308987406) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1135045110511911098) (lf 1126030761880567876) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 125905692598437) (lf 9150666016837537234984) (lf 125905692598437) (lf 125905692598437)) (node (lf 2105521) (lf 945866977925742625) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 137450362322964) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 135256305746036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111943) (lf 3285391) (lf 110512261111943) (lf 110512261111943)) (node (lf 95119232770189) (lf 9372081008709192351820) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 8560199052099731406856) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052579048063144) (lf 9002956954059747770404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124972175) (lf 6198817656675055681552) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950966136868) (lf 1157552656979132428) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 127552744914956) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982748884) (lf 9002902914162754109482) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 972878685320454280) (lf 9371720694350722990108) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 945847192018108454) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1126010967047094286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105473) (lf 1126027463479853126) (lf 2105473) (lf 2105473))) (node (node (lf 161631296618535) (lf 9371873825534146887724) (lf 161631296618535) (lf 161631296618535)) (node (lf 117111478853765) (lf 17248878696) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587343) (lf 1098989367538040852) (lf 17114587343) (lf 17114587343)) (lf 3309867))) (node (node (node (lf 7379454317793767399556) (lf 3424633) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524510375) (lf 9372081014206750490710) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 9076870015751124008968) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7748398214159633039398) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 6715398548333900709904) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819292327) (lf 1157533965415399438) (lf 12819292327) (lf 12819292327)) (node (lf 120410953392339) (lf 891790796242714638) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798732086116386258998) (lf 1126027461600804906) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10478164998020239958028) (lf 6715398556030482104350) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228243487) (lf 1157533967294447658) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 9076897040647423164430) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 1126027463748288586) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 9371864819434403758126) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007486189767) (lf 78074452492296) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777873) (lf 137454926282772) (lf 1777873) (lf 1777873)) (lf 3227973)))) (node (node (node (node (lf 106661890015364) (lf 3490125) (lf 106661890015364) (lf 106661890015364)) (node (lf 128105521160329) (lf 7896134305132256542774) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 9002776810074652622884) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093899) (lf 954870335063883822) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 882794046778015752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 6125057699778824273932) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372022478413690945710) (lf 8781559997477323096102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704491029) (lf 9372026932528314974224) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 141300532297748) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 1125991175837499406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445854497302812360888) (lf 115461874925636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319071) (lf 7822203205952626606120) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 17248583748) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 11140382740) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 9003083080138081812562) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3162467) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 9371900862525073948744) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 8781415865796572561416) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 9002902910864219226148) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 6420151563962208682000) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 738678858970333196) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 1126007668377944076) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 7453367404769078444074) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117659959279768) (lf 9371864807339775852568) (lf 117659959279768) (lf 117659959279768)) (node (lf 16845889723) (lf 909817295487451172) (lf 16845889723) (lf 16845889723)) (node (lf 14564384967) (lf 8560181040999756775438) (lf 14564384967) (lf 14564384967)) (node (lf 1153060609606975676) (lf 7748542346939895201862) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99517413499013) (lf 7527055302971760164908) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1157552661139882058) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 137452107366420) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 1126035162745716846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3457393) (lf 92919001325701) (lf 92919001325701)) (node (lf 846773498580123812) (lf 9298239990318203011150) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634004080183119200394) (lf 115457848393736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052578913616040) (lf 8781695104366632828964) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 7526983229984559317008) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058213) (lf 1098966829160628236) (lf 12685058213) (lf 12685058213)) (node (lf 16174948553) (lf 134149814779916) (lf 16174948553) (lf 16174948553)) (node (lf 1135041811574325428) (lf 8560199070791429079082) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14698143883) (lf 7895990175650529263644) (lf 14698143883) (lf 14698143883)) (node (lf 12685107357) (lf 11141390374) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 9002956941965119864846) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 1126030762014785606) (lf 2105599) (lf 2105599))) (node (node (lf 96218610196615) (lf 7379508373079091216430) (lf 96218610196615) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 17248977012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 1071972167417741332) (lf 761945) (lf 761945)) (lf 3457325))) (node (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 9372081028500401651824) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 639588114242846732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 1125993376471400486) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 7600842263873569800208) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388711) (lf 1157536164438687758) (lf 16577388711) (lf 16577388711)) (node (lf 119861130453186) (lf 9529622542) (lf 119861130453186) (lf 119861130453186)) (node (lf 1144050661371723990) (lf 16778608682) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 990895282853224588) (lf 7379517371482252951582) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325087) (lf 1157540564364312618) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 765702099425329172) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 16778870858) (lf 3293449) (lf 3293449))) (node (node (lf 89464347826477860678565896) (lf 9371909855430677545006) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7896134315035445444742) (lf 765686706262409224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1712289) (lf 6272640672762163413028) (lf 1712289) (lf 1712289)) (lf 3162439)))) (node (node (node (node (lf 11074117765) (lf 3277139) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 9371909859828724056118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 7231871349203642138632) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 7453367401470543560740) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 927851487487967304) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703087) (lf 909815644542287880) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 7748380185467472363532) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991730552880) (lf 9002956955159259398182) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46732801155093) (lf 7895918115857467949080) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 141302814277652) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269653364932) (lf 93468018163726) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204713140459) (lf 1126015368717549636) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1351717) (lf 7600878305864728363048) (lf 1351717) (lf 1351717)) (node (lf 1548473) (lf 1044943976006484038) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 882798990016725012) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 130857453863016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578930204810) (lf 9372026963314640552008) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1486237360290627659) (lf 7748515291257270468616) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361843598065704) (lf 8560199067492894195748) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863667727) (lf 7895891089861657165840) (lf 43433863667727) (lf 43433863667727)) (node (lf 8855234388183685070992) (lf 765700456734605324) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 7748542315054057996300) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 8781532978078582079530) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759285257) (lf 6346391615862070296604) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856939) (lf 17248321572) (lf 16845856939) (lf 16845856939)) (node (lf 14967038163) (lf 9076689875064563744782) (lf 14967038163) (lf 14967038163)) (node (lf 2089087) (lf 8560235114981610897478) (lf 2089087) (lf 2089087))) (node (node (lf 1026919682631073957) (lf 8855220876281263800364) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 1157555959674814538) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 13288128532) (lf 8523603999) (lf 8523603999)) (lf 3408169))) (node (node (node (lf 110511187435657) (lf 3178869) (lf 110511187435657) (lf 110511187435657)) (node (lf 846773498580074636) (lf 9150666041026793046100) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 1126015364691017736) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 135250937036836) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842271574581174406) (lf 7527028265980833103888) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702859460773) (lf 141296773791758) (lf 134702859460773) (lf 134702859460773)) (node (lf 63227757764691) (lf 9076870017950147264524) (lf 63227757764691) (lf 63227757764691)) (node (lf 69827109511223) (lf 1126010968926142506) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119857371906186) (lf 7822320292945868685340) (lf 119857371906186) (lf 119857371906186)) (node (lf 16980091061) (lf 1157559255793827878) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 8781695092272004923406) (lf 14564384981) (lf 14564384981)) (node (lf 3187075) (lf 8560235117180634153034) (lf 3187075) (lf 3187075))) (node (node (lf 819750800968704134) (lf 7896026214343152943150) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1630279) (lf 141304023384180) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 1071984262045827092) (lf 1827033) (lf 1827033)) (lf 3506487))) (node (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 105015105904783) (lf 141302814277665) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 78074720927756) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 107763280150566) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697059465) (lf 7379517363785671557136) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577454263) (lf 17248141326) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 137448483094542) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050110474928310) (lf 1126035158182314026) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1288081174635479071) (lf 9150485867354883948574) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 17114325175) (lf 17248370730) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066955) (lf 945846087204503572) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 9076897073632771997770) (lf 3293455) (lf 3293455))) (node (node (lf 128104447402149) (lf 9372062977818008420398) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 945830694041583624) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 7748380198661611896868) (lf 1892581) (lf 1892581)) (lf 3342663)))) (node (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 9372080996614564446262) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 8781397851398063046664) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 8781532974780047196196) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 954875284275494988) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703081) (lf 17248092168) (lf 7583703081) (lf 7583703081)) (node (lf 131405532684431) (lf 7231889365801174908940) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 134151559610406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429659271) (lf 6420241640352802766872) (lf 14429659271) (lf 14429659271)) (node (lf 172627486801979) (lf 135250735710228) (lf 172627486801979) (lf 172627486801979)) (node (lf 52232641470535) (lf 8560172033800502018062) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204578660539) (lf 130855037943876) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 160531650773029) (lf 9371846801737359360040) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515697) (lf 1157555959406379078) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 1044928579017981972) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 1126034062831419496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1188989886728896521) (lf 3309929) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 90671650296583557193433100) (lf 9150666036628746534988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 8781541966586139164680) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899561) (lf 1126010968523489316) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96216999387275) (lf 7379400270195359711248) (lf 96216999387275) (lf 96216999387275)) (node (lf 1523892) (lf 1157533965281181708) (lf 1523892) (lf 1523892)) (node (lf 7583965201) (lf 115458116829196) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205941) (lf 7453376411968333201450) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84628054252200188107194376) (lf 6420223628153316507676) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107771) (lf 882796797234806822) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068487) (lf 111060204470286) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310388927) (lf 9076743949046417866822) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1368103) (lf 7527172396562072010796) (lf 1368103) (lf 1368103)) (node (lf 178126521466949) (lf 1157555960211685458) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 945866977925742612) (lf 14967070879) (lf 14967070879)) (lf 3522857))) (node (node (node (lf 7379382255801213173892) (lf 3211639) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 9372081013107238862932) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 130851011411976) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250187) (lf 1126034058268016676) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854093) (lf 7527046280379342618640) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639143) (lf 765700456868823054) (lf 12416639143) (lf 12416639143)) (node (lf 6107619411) (lf 738668406630416398) (lf 6107619411) (lf 6107619411)) (node (lf 65428660084791) (lf 9002956957358282653738) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 9372080982320913285148) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 1157560355305472038) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 16778379278) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 1126015369120202826) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 8855337970971087274030) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179225630408775) (lf 8559919828922833928200) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 16375513108) (lf 1810649) (lf 1810649)) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 927848735286345744) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458746023) (lf 725157614459142152) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 765688905285664780) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407411798191) (lf 1126007670122774566) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 114910844559497) (lf 7822320286348798918672) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825639449) (lf 90170758299668) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400518164) (lf 7748371179367729233934) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950943288) (lf 9002902928456405270596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826975) (lf 9150512888952648220702) (lf 1826975) (lf 1826975)) (node (lf 9371806279240076607646) (lf 1157560355573907498) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003407855819) (lf 1098968476816801812) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490065) (lf 8781695129655400267858) (lf 3490065) (lf 3490065))) (node (node (lf 128105521160359) (lf 8855337974269622157364) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1107960283042840584) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 9076545771971115532324) (lf 1892547) (lf 1892547)) (lf 3490121))))) (node (node (node (node (node (lf 1138823) (lf 3293515) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 9372080995515052818484) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485861384) (lf 7453223270889304653832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 8560054952304818077732) (lf 15638241445) (lf 15638241445))) (node (node (lf 1207006484530167821) (lf 954870334661230632) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8781442908838841073806) (lf 747686057956655112) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 9395404812) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 9076689888258703278118) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18388500500) (lf 7896134284241535614992) (lf 18388500500) (lf 18388500500)) (node (lf 12416639157) (lf 141298653020180) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 7453232281387094294542) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456473) (lf 9076707919149887209540) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270365) (lf 7527046293573482151976) (lf 270365) (lf 270365)) (node (lf 499761) (lf 1044942876494856260) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 891803990382395412) (lf 6241869901) (lf 6241869901)) (node (lf 3473689) (lf 134154512400466) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 9150512912042392404040) (lf 96218878664843) (lf 96218878664843)) (node (lf 7969930299079227113608) (lf 7748398197666958622728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 7748524313849688014884) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 1144052856904466556) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 1157503178955145228) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 7453367388276404027404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 1126034058402234406) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905031) (lf 7600959361861928157208) (lf 14429905031) (lf 14429905031)) (node (lf 12819325099) (lf 882795697723179044) (lf 12819325099) (lf 12819325099)) (node (lf 119311441748167) (lf 1126007668512161806) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052309766652090) (lf 9076897070334237114436) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 99517145063557) (lf 9372026945722454507560) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 945866983227408458) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 891820483057057812) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 16779214964) (lf 3309861) (lf 3309861)))) (node (node (node (lf 84122371432581) (lf 3375473) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390243469) (lf 9150548944137946316878) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 111059801817096) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855486620552901755048) (lf 9076743930354720194596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198713999) (lf 6346391609265000529936) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593222676) (lf 10805673996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 8781695091172493295628) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748852) (lf 9076689890457726533674) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12550660253) (lf 7379481341585722294300) (lf 12550660253) (lf 12550660253)) (node (lf 8389107741) (lf 1157540564095877158) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 8560235084195285319694) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 134153707094086) (lf 1056893) (lf 1056893))) (node (node (lf 161631833489447) (lf 9371900847131911159852) (lf 161631833489447) (lf 161631833489447)) (node (lf 125907571875973) (lf 1071984265468428392) (lf 125907571875973) (lf 125907571875973)) (node (lf 14966972575) (lf 137452510068756) (lf 14966972575) (lf 14966972575)) (lf 3326251))) (node (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 9372026973210245202010) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724033677) (lf 1126030757854035976) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 8560054953404329705510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072140) (lf 6862972500923845558288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564855) (lf 909805195020738574) (lf 1564855) (lf 1564855)) (node (lf 981902380739748034) (lf 909805195020632078) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672215) (lf 130853293113386) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736230924) (lf 7379481342685233922078) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 909820594022334506) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 1126034056791621646) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 130855440597066) (lf 3383707) (lf 3383707))) (node (node (lf 57727112224777) (lf 9150512897748741242926) (lf 57727112224777) (lf 57727112224777)) (node (lf 113812943986823) (lf 1125977981295116296) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105561) (lf 1108019656671526932) (lf 2105561) (lf 2105561)) (lf 3260741)))) (node (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 9150512902146787754038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 110514274869385) (lf 9002749773083725561864) (lf 110514274869385) (lf 110514274869385)) (node (lf 1099005867796758692) (lf 9076563786369625047076) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112711552835723) (lf 1144021519950659638) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288719405) (lf 1157532865501102088) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 7748371178268217606156) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856913489) (lf 1126010968657707046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704687637) (lf 9372080975723843518480) (lf 5704687637) (lf 5704687637)) (node (lf 12416622761) (lf 111061479538708) (lf 12416622761) (lf 12416622761)) (node (lf 990910679573217476) (lf 7231889366900686536718) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445854497302812229816) (lf 8781596042767016542276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319069) (lf 8855220874082240544808) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1157560357318737988) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 1071947978161569812) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 1126030762820091986) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 837765199746654346) (lf 9371909869724328706120) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033081294923) (lf 9076563770976462258184) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 9076689887159191650340) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 6862873421732043227152) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 1157515273583230988) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 7748524300655548481548) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 7748515309948968140842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959230598) (lf 7896134288639582126104) (lf 117659959230598) (lf 117659959230598)) (node (lf 1532075) (lf 945846092506480676) (lf 1532075) (lf 1532075)) (node (lf 16577667287) (lf 108861181181966) (lf 16577667287) (lf 16577667287)) (node (lf 9445872513900345000124) (lf 8560199086184591867974) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229502117) (lf 7600842279266732589100) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 13557309514) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 909835981346619412) (lf 6376054863) (lf 6376054863)) (node (lf 3227943) (lf 1126035163148370036) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187370117) (lf 3482023) (lf 110511187370117) (lf 110511187370117)) (node (lf 792728653582860428) (lf 9372026966613175435342) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8634058123378647646346) (lf 8781596009781667708936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 1126027461198151716) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 7895918111459421437968) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443220149) (lf 1157559254048997388) (lf 16443220149) (lf 16443220149)) (node (lf 14027399313) (lf 135249326424076) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 111062083518506) (lf 2023543) (lf 2023543))) (node (node (lf 14698373279) (lf 7379508363183486566428) (lf 14698373279) (lf 14698373279)) (node (lf 16980091067) (lf 17248337958) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 9076743918260092289038) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 9076897071433748742214) (lf 2105597) (lf 2105597))) (node (node (lf 127005338443943) (lf 7600869301964008489006) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 17248993398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729169) (lf 1108000964973576212) (lf 729169) (lf 729169)) (lf 3506477))) (node (node (node (lf 1171595) (lf 3219847) (lf 1171595) (lf 1171595)) (node (lf 105015105904807) (lf 9372081032898448162936) (lf 105015105904807) (lf 105015105904807)) (node (lf 990906280989769868) (lf 6272532573176966791180) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503521126143666798638) (lf 7305793449980110340134) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 97316511015053) (lf 7895990169053459496976) (lf 97316511015053) (lf 97316511015053)) (node (lf 2023607) (lf 945844441963970574) (lf 2023607) (lf 2023607)) (node (lf 1744981) (lf 1071934784021889038) (lf 1744981) (lf 1744981)) (node (lf 1144050661371723958) (lf 9076870034442821681194) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1302559) (lf 9371765731446508404766) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 1044928582843695146) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 882795691481792532) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293453) (lf 9003083075740035301450) (lf 3293453) (lf 3293453))) (node (node (lf 97318121824421) (lf 9150666020136072118318) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 882780298318872584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445732885817342951584) (lf 7231871364596804927524) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211591)))) (node (node (node (node (lf 13221601413) (lf 3293523) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 9371927874227233570870) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 7305658325498614562824) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7748515306650433257508) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 1080973874818842696) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 945844441561317384) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717199) (lf 91268860657676) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161131920359472) (lf 9076743931454231822374) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 46732801187861) (lf 6346436649659320827928) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 1318932) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269854716100) (lf 8781415869095107444750) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204713140443) (lf 127556503011396) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 29140078370853) (lf 9371765736944066543656) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548465) (lf 1157552660871446598) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 891806189405683732) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 134155988795496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053944579064422538) (lf 9372062992111659581512) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1486246156383649867) (lf 107761266884616) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 128108608430249) (lf 111061680865316) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1215997190170869775) (lf 5829873768000938803216) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12550856885) (lf 882794047046451212) (lf 12550856885) (lf 12550856885)) (node (lf 5436448785) (lf 8560199054298754662412) (lf 5436448785) (lf 5436448785)) (node (lf 13724918087124272185396) (lf 9002893906963499352106) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 48932092846089) (lf 7379409283991684235292) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 1157559255659610148) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1126008768023805966) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578889967) (lf 115462009143366) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1026915284316102788) (lf 9371729710346070769708) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 1157552661676752978) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 1098987168514752532) (lf 14967070935) (lf 14967070935)) (lf 3424553))) (node (node (node (lf 110512261177481) (lf 3277173) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 127552476479496) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846282987) (lf 16778559524) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574514024582) (lf 8043537100045640073232) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675520925860) (lf 738678859104550926) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5839167571) (lf 1126030758122471436) (lf 5839167571) (lf 5839167571)) (node (lf 66528440148023) (lf 8560235099588448108586) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119859250970780) (lf 9371864809538799108124) (lf 119859250970780) (lf 119859250970780)) (node (lf 12684992669) (lf 1107976775717404705) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 130851414065166) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 115462277578826) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531660455) (lf 9150404811357684154414) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 47834058006599) (lf 141304023400566) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 1099005860212703252) (lf 1827025) (lf 1827025)) (lf 3506491))) (node (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 131404458746027) (lf 2105377) (lf 131404458746027) (lf 131404458746027)) (node (lf 43435743043599) (lf 8781289767206029213708) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 8781532975879558823974) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114910844559503) (lf 9371765723749927010320) (lf 114910844559503) (lf 114910844559503)) (node (lf 16577388711) (lf 1071945231530573838) (lf 16577388711) (lf 16577388711)) (node (lf 64327672045637) (lf 6272631653468280750094) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 7748524331441874059332) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549646) (lf 9298059819944828796958) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 1071950180607967274) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356819) (lf 1044925280483049492) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408145) (lf 1126034060818153546) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824393) (lf 9372080992216517935150) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 1044909887320129544) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 8560036937906308562980) (lf 1925349) (lf 1925349)) (lf 3375433)))) (node (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 1342104577880981547) (lf 9371864826031473524794) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128106595131529) (lf 9076545756577952743432) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 9002893903664964468772) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 1144026468625399884) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 1157555955245629448) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491791) (lf 7305676342096147333132) (lf 131406606491791) (lf 131406606491791)) (node (lf 132506789224625) (lf 135251071254566) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429905049) (lf 7379481339386699038744) (lf 14429905049) (lf 14429905049)) (node (lf 12685107371) (lf 141303753916436) (lf 12685107371) (lf 12685107371)) (node (lf 65427317907539) (lf 107761669537806) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144052860663447770) (lf 134153572876356) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 160532187643941) (lf 9371864816135868874792) (lf 160532187643941) (lf 160532187643941)) (node (lf 1515681) (lf 1157560357452955718) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 11408850964) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 1126035162343063656) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188989886728962057) (lf 3342697) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11068316686594672459788) (lf 9298239989218691383372) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 129206509478091) (lf 9002902895471056437256) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108474212521) (lf 8560235096289913225252) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 7600761199080276983824) (lf 96216999387271) (lf 96216999387271)) (node (lf 1523894) (lf 909815644810723340) (lf 1523894) (lf 1523894)) (node (lf 14027448525) (lf 8781596011980690964492) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 7748524317148222898218) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416393353) (lf 7379454319987958022172) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 891803996489564198) (lf 4094074909) (lf 4094074909)) (node (lf 14967038151) (lf 8781559984283183562766) (lf 14967038151) (lf 14967038151)) (node (lf 9445881521099733975230) (lf 1126015368851767366) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 30239724216359) (lf 8855355984270085161004) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 1108000964973576225) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 1044946171204288532) (lf 14967038159) (lf 14967038159)) (lf 3162411))) (node (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 9150666042126304673878) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724082829) (lf 134149546344456) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 1126035157779660836) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 7600833256674315042832) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515703) (lf 1157518572252381198) (lf 1515703) (lf 1515703)) (node (lf 7718232147) (lf 747675606019375118) (lf 7718232147) (lf 7718232147)) (node (lf 69826975031351) (lf 9076743933653255077930) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020867438799912972) (lf 6346436652957855711262) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228341807) (lf 141304022745126) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 9003083042754686468110) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 127556905664586) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 179226167279687) (lf 76974940848136) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 16509747220) (lf 1810641) (lf 1810641)) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 954870333587488792) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 1157503178686709768) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 882782497342128140) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773452463) (lf 7453376409769309945894) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638256168252850316) (lf 9371846788543219826704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639541) (lf 141298250317844) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 8560027918612425900046) (lf 119311307530437) (lf 119311307530437)) (node (lf 113643749955258445950812216) (lf 1126008771647684676) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14966579343) (lf 9371873817837565493278) (lf 14966579343) (lf 14966579343)) (node (lf 516157) (lf 137450363297834) (lf 516157) (lf 516157)) (node (lf 14698569931) (lf 1107975676205760532) (lf 14698569931) (lf 14698569931)) (node (lf 3522833) (lf 9003056058540317540434) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402121) (lf 9371864822732938641460) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 137448080441352) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 1125991177313894436) (lf 1925315) (lf 1925315)) (lf 3539273))))))
set_option maxRecDepth 524288 in
private def p29940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x514492811312a2438c0b643b7a1aa2f345e2863f076e10fe3a8874f0d890ede5e2863f0c6e077c229869100620fd43a6888f0bd6179c2f084ef077e42145c6846b076e1f843f187550eae1eac3b590d90a1e180421f9096a1b31a441fa874d005200bc1f3803d15ea2d3c50880b3038143563a6875114361d3c50e85e70bc21aac3578a13077e145a50ac74d0ea2286c447854b142a0fa40064691953a1d343a98a190ea2286c348862b132e435486c8059008a015c028892511ee06242a984bd21d6282c87490ef8e9a223c1d2839b159202044dd90b504a143ae3a6875314321d4450d86910c56265c02b88f700b22494028804521b2435444785eb0bc243ac23790ed80ee0032875c74d0ea6286425e87511436154c0c490e980f6439e07587790ec243963c2813aa1c7023400650e1811e003286bc6030d891a463a6875114361d4c50c874f143a1d1454e8bc5082a107c86a869110961d8443290d921ae284c357854d0e05435e3a6875114362a7486c8bc5082a107c5c68b9907ea13bc86b854b21bf0f7c86ec3bb21b73fa43f650d986060c144cb80591249435e54e8bc5082a107c3a6875314324354348884b0ec221943a88a1b0e8a179c2f087030d56145a348c74d0ea628643a285eb0bc2176434b8691096a12c425e86651416284447b847101da12a286ac29d053e265c02b88f6a1a70a7c25e8696a1a30d1c2ca87030e52218c43988709f933f2411150cda19a0ef2867c7550f420682866c7eb0f520682865d03b038d43263d390c7903e1fa2862c693015a199414450c382da2542860c3bf0d8942fe0378fde963f2c7c37c8b1492df28442d9896ea17b17cc3f090bb90da20b2345cb75159208ec59a46898d1617ec34450b9865e0afa85bc5e7074e0e8400f8144a16b01d400650b386660afa858cb75179609745a750af8c163ff2856c06f02b542ae30c8682a14b42945dd50a98666054a853c61b07e542960828b18a14705e40aa50a180d2003284fc5eb0bce005c007842aa13b1eac3b4c86d0ed140b63a7874d0b021c7a3d9c7b3205a0f7a84dc3a5072600bc0148282a1330e941c9802b004a0a0a84bc53907e54256037800ca1270cc439050918552068c107508f8e92152c2d485d087e70eb41f95085898e4212838c5d90e9a41c2846c4c1001a41cc1d58426a11701a40525083831e16748415089831e0d341b483a8a10f0a841285085877e109a841c5b90bdd42062ae851095ff0eac26085b915fe41d42f7843d0aba0f4a351c753099a1a8a83fc1cd041d2ae655b8ab9075141f61df859f08d941ee3a986a295ff165c2cc83d295fb2bfc57e83a89f8f17cc7e38220a0eb130483a85ee92e310f4237496792e202cc058896692e325c405789daa0f30eac1e850778346086283ac40b094541ce1d683e7001941c625184a90cb21a12837c06901411d963b2815e901b175425147cf8b2208fc22d87cf10522032836c8730fa141ae10b802f085141a630283d0a0cf0cac557c2e5057d2ab65578aad0751419615483510346092a3e9c167058e1e4443387d2a0c7197c30050618c1a11aa3b2c79507121d943ee505f96022c0c1d44b3996722cec1d450558cae415282ec6551b3d2c165828b070751416e21b8fbb9f76088a82cc4771ded1dc63b8886f10051eb62f987ad0389415e7df8802a0ab186c30050538c321802828c0bb0f5e1dce42f8772a09f1cdc30c86f4a09b197c1988236a09721cc3c7504990e62122407c879101d29363a9874f0e9a294c3348a4ca08f09741318adea08b17ac2f0801f001a004c0078470a0870e941cd8019002e0952813d02707b91fce40f87f28f87146409847598eb21f0a820c25b044940fe0e2903d833e40ee80387aa8f8f019c807475d8eba1f1a81cc655206f10ec7dd8224a06b3fbc1ee5033839240c63ae87b2a05f1ecc1f0902d8eba1fd2815c011036d40a63a987510c8619141fa81df07ba0714813c7f3103e1ec2812c6110c851fbe3f783e09027004c7ec47ef8fde21bc4094ffb9ff617ca402c85f10091ea63ae87a8a0470ebc00b846307a540860d0901fa00e1efa7dcc6531f71407600f800c902f207c40b4815908a205280dc25d044140662f987ad8f5a21bc417501783c6067a80ac2630391404e5e98475173d40461fd83dca01f005c006500d822a2c6a805c5f50ea61d442f585e70c2a109c32650098a0e1b12803c86d0f4140164d484389f8b3f14402500380860402800c6df13e93ffe36b8a509ffb1d443a782d10d8d3fee41a8fe1900e10ea7ddc7c5100f207c40349a9900e17cc3ad8834934b09747f08fba93231d4c3a8874d1352269433489909ff33f8c15f4ff780ce00a40064ff588ea3fce21d8ff187c23fbe7e888029fdb10e41de8feb90023fa643687e09fcf1d443a685370dd93f960ef81c49fc70b640e44fe18f821d5c3d681c49fbf00940064fdd801e17fc7edc0671fb300740064fd79f8208927eac5f307c23f4e4178fd190de1fba3e1c7c304453f3e2f98fc704493f3642f87c2906320c42f949cf8ea21d3c4e789e70d6227a27e5c53909d93ee67dc8fc98be63f1e3e18fc590be20c27e1c1c91f831f047dfc86f0f593ef63a9874d04e61a127ddc25d0ca608927dcc25d04493ede12e81c89f6b12e414e862d0d293ece1d283a1039608427d8c3e30849) (q (ReplayFast.packedGroup 6 0xe9c1d280ab0152019c08045c9858e005403d81950ea21d34521874f148a17ac2f383a7074a0e844ec89050202019c2e48957015216541a381a313fe0bfc3b38111111d1d9e0c387d28b9317ac1d283a7020202b4163807b032a1d343a78a450ea629043a2809713820a641a28a77047e1f243e687670ec61e5c43a87290b9205cc0bc897a93b30b1c00a80d913b2068c84549d98e9a179c1d383a113fe223c3abc7510e9a290c17f874f148a0d041638015032a154c03487570f6b1d7c3e882c48eaf1d443a68a4305fe227c3a288630e06189c50d800c858f06543a8874d14861d3c52287531482179c2f083a707420e6c3da86290c56288c4cf8a15120a1d5c0c589d9034627fc1a0816d12ae0b1c0a2892d02222c62163c2ff006201644968553022204f4163906d0f0528ee32d8fbc943717ac2f383a5074201148354a19805e085a4ecc74d0ea2290c3a98a410f6a18a4511862b133e285448285e1074e0e6c4e08ac900fa27623abc74d0ea2290c3a98a410f6a18a4511862b133e2854482874f148a17841d3839b0d6227fc0d181a713821d5c4ec4a158bd60e9c1d2805702051ed63a685e1074e0e6c3da8a1513b305b44ab47b593b22f143a6875114861d3c52287530bd6179c2f083a7074a0e844cf864b0f6a1abc51d8517083e040c0a28905125a00cc54e47b5978a1d4c3a8874d1486267c181864b032a1ed24eccbc50e9a06543a88a430ea617841d3839b0d5605b44ab8a15133e192c18187b58e9a1d3c522839b0bc20e9c0b68957068e16542f383a1143224143da803113b11ed63a9874d14820a743a78a450e8a07b43da875f10e21ca250cc7530e9a290414e875114861d142f583a7074a040c018805503da24b43dc85530ec621a64348702942b1d3450a89ff178a17ac1d383a50346069c10489c102061d5c4824a178c0e1d4c3a8861703ea191250acbc50c0e1d443a68a430e9e291416086b10d8e2f32509c65f14231d3c3a690929417152c3814a098be63f1421b49f9920a2766019888e937701bc4cbc027001925be1dc8951a1920672492c2d713fd23de3c788730f05223e0a2892c90930e841cd82d68ff70e941cd87fb035a003c12a47fb8bd60e9c1d2839b001a1fe40d1805f011203fc03882508ff30e941cd825500d609323abc15d047201f40558ac88c9b1d4c3a88bc9166e0824325c64d0bea192a1e1ca93151e0fec54d422b8e06101c434884f0ff505261d283a10422085c0088fd881871d4c3a8874d0e8a179c2f08a191436030c50484b90aa218a41e181490eae26ec14c869710961d843fc822b111e101a115c84900f61d341158925018628242f583a7074a00c401a810311ed21263a687531432030c50484b90ea2286c314874f143a1d5c4dd874505321a5c424875f0f9605245e686b113f20d141d0839b047e065416b47578e9a05243a98a190ea2286c0618a090c521d3c50e83a107361d5c35889f9178a0b5c3a98751035e068c326488f8766145a3abc149179908ae0a48bcd0eae05241e180c30e9a1d4450d874f143a223c2f385e1074a0e841cd86b113f2145c16b90430c1a1f8415f83cf011e08ac128475782920f0c3a6875314321d4450d80c3141218a43a78a1d0bce17841d383a107362f145e686b113f2145c16b81450c0a004c2c4c209036d05263a6875314321d4450d80c3141218a42a884b90e9e287444787450bce0e9c1d086ab0eae26ec14c83450d2e2124425875f0ec221c443287290e0616542c48591060a254450b8a0b124a05140a490448eaf1d5c30187510e9e1d4c06186430d8e185c32686ab0e9a223c1d283a1073642440d18031049a0954035800f12de1f84492496f80f61d343a98a190ea2286c0618a090c52154425c8745060a1c0c432876112de06243bc8951012e23dc14f80ea92df1d343a98a190ea2286c0618a090c5215443a78a1d0e8a43423f0d0b700190f0e3a7874d143a1d4450d8a130d5e0f0c3abc74d0ea628640618a090ea2286c348c6291789030e3a6875114361d3c50e85eb0bce1a4401880c314261abc5e683b721ae10aa1dbc7510e9e182436240c38e9a1d4c50c83b7141612d43a78a1d0b221a4401887450bd6179c2f083a707361d5c1d980c30852189c3f0896f11ee0a7c34b88490ebe202c22d807b00fe430a4b7c74d0ea6286434880310bd60e9c1d28101017e03044ec8a110d1219ac5e547e18bd61a4401885e7018610a43138757078a0ecc3a6875314320edc50584b50e9e28742c8888f0e8a0e9c1d287e100f6116c405875f10921a5c14f88f7018f1f1c08040c38eae0f141d9874d0ea628643a78a1d076e282c53b84b50b221a44018875114361d141d283a1072610340168bc50c56265c10c82170c4607743f0807b00d2116c50a880b0ebe1ddc41188490ba2030c47b80a5053e039c12290c481871d342f583a7074a040406380c312dd1f863a683b714161a4401885eb074e0e9408190ef11ed1d5e34880310bce17ac213802d0bc20e9c1d081450eab143c21fc539025d0ede34880310ea61d442f585e70bc20edc21f83bf0856402c32286030a2d10fe3a7874d143a1d4450d8a130d5e1d4c50c83b7132e18ac5e283c3979a180c21f43b78d2200c43a6888f0bd6179c2f083a7074a0e841cd83b70c4e10ac2148217077e0f0c0178a131632) (ReplayFast.packedGroup 6 0xe24149828f121a024c4e44a9f802e003c82487530ea217ac2f3889f213e109c30a86030c8929fe857806901c641243a9874d114a1d443a783a507421b1c301800d001e427c10c889e8fd3038c3a9874d114a42843a68753209224c43a78a6d0ea229ac2f585e70bc20e941d0839b002a003c00b820f113e427c21386150c8a180c3b1c51705ae29643f48a048b231814321447b8ea61d341d28393015a096c14189f281c7038c01285eb074e0e9400f810081c7007c07141d38ea61d342f590710d11038e071874d0ea6243482489310bd60e941d0802d0b2228d401a84bb004a1d8c3bd8217078607340e9907108f51dee3a987510e9a0e941d086110c8617dc303907f0d091d8e53f8a930ea61d342f585d909522a7c23f8a4e8b2300943a980e3005a179c2f58427143618dc00380010bb20e941d0839320d611ec251907108c6073414180a5048a083a23dc0e30e9a1d4c486875114d641244988553031201ec3a78a6d0e8a293c83b89f30d1202cc1498af915ca039c23d84750ef62bb43b18463104e08a42c885d0a0ef1d4c3a683a507260734141828b20e7196c34140e38e9a1d4c486800700024124498818900f6269c019829b003e227c83b87610ef203ac07184b3015a293c839906aa0ef00cc3a687510ea629ac182855303124392836c6070c8541ae3a687530bd60e941d38101121a179c2ec84b3097612dc5278a350452128c2318426a09342dc80587530e9a2294850500d84be2d4a805c5e7074e0e8400781449fb317ac2f0807708d93f1643588290f11265e039899692f718b44bd4fbd85ee1bba5c1c34702cd241617f8702878724141e18b8308022e224e0c643008a19124cec7530e9a267431489c0933b1d4c3a6899d14692cde1d283a120ed1f4e31587d2951f1d8c3bd4847908e29de43c8796948714e42744a41827a23dc0b3485d90de2172511c1f3133d287e3a8874d0a861bb2044c089001924161e18403120927fe5cc8bbb0a422f3a4fcc07904a12796036800c93b31fe400649c18c5e269a4cfc60b0371223e4d58629111d2676315899c92f700dc54d49578e9e1d343a88a6f0ea629b42f585e7085628e43148035153524b64fb866b14a524963a7874d0bd60e9c1d2839b0206095448789cb01022b22482c3fd172d227e3a987510c961d345358931134e28d4317888f80722a6a43ac7530ea217ac2f383a50742083c21386170c851fa6358900c8f9b00ac006475b883e0f3a1a0c3bd058f43240cf423f8ea61d4430b81ff0c8908a611f822d04521d3444f90a0847f007c0158a9d058e2cd43a683a5074208fa116c229058e1d3444f83a5073609544e0868b00ea003400f8229058e1d341cd83a504aa2704345822d120a01d444f800d15922cd41d08a9d01b62bd4013823f841e2d3c0f0899e845b0b1c3a6839b074a09544e0868b0452227c2f583a7020603fc0388fd884530d04163874d0ea61d442f083a7074a0e6c114822d04aa27045648a9d02da255c03e89050092012c325422d8452003c54e42298682189c16387510e9a290c3a78a450e8a179c1d383a1073600c443a8145125a154c1828229120a02444ab8b1921a20444355892484531d443a68a43074e0e8401885e710ea051449683050aa6062400b807b06820e9416387cd133e083c30b86270e9e29143a98a41053e12f401a8a230c7e08fc4e0809b12ae0d1c11489ff05321ac40888b1a84530e6c1d282c7049a0d04313874d113e1d44521874507420b5c35587030c022194114822d0ec2279450f87db06be0e2211fc745047e1a5c5c6884b07721d843f488650eb61c0c3d386b1033d21d601883a1074a0b1c3a687cd133e083c00180010bd60e9c1cd825502062704482868b159201f406d895715ea09c4117814701991f36018874d0bd6179c1d383a507421f3408189f88f9b1d443a68a430606077c01883410c4e0b1c3a78a450ea61d142f383a707420e6c00b8145201624b432285530066180c48282d7012227fc4ab86b121a10d0616387510e9a290c3a98a41074a0e6c1a082550f9a267c3158875213e003c0498a23153600dc48248758ea21d34521875314821f344cf862b058e2ccc1a087f9113e00340158b4b03c2007c54d47d380662a6a3e6c2c706821fe41cd83a504aa1d3444f87b5874208641088021068b003c0064341858e1d3444f875114861d4c52083a5074227045e286290c56288c4cf8a1b0432015c028908b216a1a2a163c74d0ea2290c3a98a41058e00541a0899f0c560d140db860717891d5e7e985f2868b1d443a68a430ea629041a0899f0c560d145e245c9804e07621a2c74d0ea20d140d782c7048a1d4c1a083a50726285c3228611050a42c44f243458ea21d34521875314820d044cf862b058e00543a78a4513fe06e4358860b0c0e2f221a0c2c700f606543a6875114861d3c522875314821d142e48a230aa212e4314823f1382068c4ff86b106820bfc38187b510c50a663a8874f0d8d08fe14c8345047e1a5c82487ca8b930b1c03d81950e9a1d3c5228753148217240188057120a062c14f84bd01d61ddc3af87cb0eae27fc0d189c1068a08fa3abc74d0b920164496875114861d3c52286b10ead172616380150e9a227c3a88a430e9e29142f583a7074a172435889ff034601a4052800d0f93009408047678bd6))) (q (q (ReplayFast.packedGroup 6 0x95206cc5eb0bc20e9c1d2839b00de01d407f816d01b208a43a683a507362b2412880e181c2230c04188e281c301fc040894481b3178403b85eb08dd024e3a9874d0bc20e9c1cd809301b205b44ad40dd89ca143a06cc74d0ea6024c1cd83a501b209544e485e10bd6037423788a5074e2b24345807d00f22434822810281bb036404987530e9a0e941cd822904aa27240418ac881b3038406e801101b21d7c40c874f0e9a1d4c5368595012622943a88a6b0bd617841d2839b023611c423783b3077e183452c86af0a9a13f4089893100b241144fc81b68237037407082290022024c56480930ea61d3445285eb074e0e941cd807f010624344e480ff00860944038800c81c303643af88710e9e1d343a98a6d068e16543a88a6b0e8a038452c86af0e51039630683d081c3065406c875f0fa21d3c3a6875314da0d1c3a88a6b01ca038450286b105fe0b12072c0dd0022024c3a9874d114a17ac1d383a5003e017c84a80fe81c30374008819501b21d7c43887cb0e9e1d343a98a6d068e16543a281a9034607cc10489c901ca0384355872881c31d4c3a688a50bce178428b83cf01c20522072c74f0e9a1d4c5368347012617ac1d383a501fe243403e8297156608f4553821b08f5038604985eb0bc201cc23740df80e6003206ec0d90ebe1d343a9811b0d560384072874d0ea603643af80df01ba2962070c7530e9a037c52c85eb074a0e9c0498103121a202c3a78a6d0b2a179c2f080e10a2e0ecc1df822900fe12dc22d411b8ea61d3406c875f10e21d3c53683470b2a1d1439440e18e9a1d4c1d383a10bce05144988111140a17ac1d280930206243451a889f01c2068c03e89c881cb28d43a687530bd60e941d38093020624342f383a1028a2a0c01a893081bf1d343a985eb074a0e9c0498103121a20643c7874f14da16540c3875114d61784357854d01be2e0c27e807f076611c411640df8ea61d342f383a70742044c06f40e18e9a1d4c2f583a5074e024c081890d0bce0e8453d803501bf051449840dd8e9a1d4c2f583a5074e024c081890d01b21d7c3c7874f14da0d1c2ca818701ba0efc114807f02c903762f385e1215e145a06cc74f0e9a1d4c5368347030e024c3a88a6b0e8a17ac2f385e1074e0e943c1886301ba281406c89310aa60c1409d81390062044c0818a59121a00cc01a89a7146a03840ca81a3139201f4072842b01be145a072c29707660efc11484b70f9d03863a283a507420e6c16b821901bf1aac313870281b3218c049874d0ea21d4c53587450bd60e9c1d280e114c2152c06c890d020629040298055134e192c1818ac501be1c0206cc74d0ea21d4c53580e114c20364181811b134d03663a6875301ba28140708a610fb2061c3a7874d0ea629b41a3874510c61d44535854b01ca0e2441185e7074e0e841cd81450236036400887e905ae1aac38140d9a16e0e9c1d085e7028a03643a68753114a017c006874d0ea21d4c535854b0e9e29b42ca818701261d142f585d9023a26042d883650ba227cc25b84b3045a293c7ec80c90882103c251411d8ea61d3408c80c306ba052c510411b874e0e842f38145216e1d343a8875314d6152c411874f14da16540c388a50e8a01640268a350976174484785b114ce26040a6800c81cb024c3a9874d114a179c1d383a105360a5c14989a7139227cc8328227028a01343f040e18e9a1d4c3ec874f14da0d1c0c3875114d61d1408d811f023a260406182f906c60e243a6875301ba28143cc8187012617ac2f383a7074a0e840a280e1121a03fc056817081c3024c3a9874d114a0a6c14b8293134e27244f9804d20ca089c00640dd8fb21e643c1874f0e9a1d4c5368347030e024c3a88a6b0e8a17ac1d383a505fe1ee449880e50b96152c530811b023e26040618363071205dc05680ff121a03843a9874d070603740bb811b130103863a687530ea229ac0728551146a152c53085cb0f061ee449882ff0fb21e643a78a6d068e061c04987450236047c4c080c306c60e240bb829b01c2269c02c8a7a81cb1d343a9875114d61e0c3dc893105fe1d3c53686b10582218c3bb8187012622943a285e7074e0e843818b19022e051485b8a5900621fa40068173148224345118acf01ca03aa511c0930ea61d3425b84bb045a28d41df8fd881cb00c404987530e9a0e941cd839305360a5c14989a7139227cc02c8227146a092c25d8a2301ca02b41414a4180a601544ce4173874e1d343a9875114d61e0c3dc893105fe1d3c53686b10e8a218c37f87d90f320d1c0c380930bd60e9406f8a610236047c4c080c306c605c41c480ad01ba290206fc8230f321d3c3a6875314da16540c380930ea229ac3a285eb074e0e9436b80c3023226042d885d102e602b406f8a4181fe24323f4c04f009a26723dcc2ff030e154c08881388f0b2c7c58d47638ea21d343108fbc83d307a43c3884f0f711d860c48a40887f1d443a79008867b0e2409d87db01c7219c3c2409380d2038c3a68753114a003400b8015209224c43a78a6d0ea229ac2f385e107420e6c3b18a7f215e1aac071874d0ea21d4c535904912620c142a9874f0e8a179c2f083a50742003c00b8a9f0432189c30187030d8a21d4432850f0ec21f6c21f87e90e9a1d443a98a6b209224c418281890e9e29b43a282b7039628844f9833d06be) (ReplayFast.packedGroup 6 0x17407f800d00e2419434589ca818f023401880890c4e0114355874f0e9a1d4453788a701261d4c3a283a70bc20e6c007829902da25740c380c71472192c25c8551009a0124499890f060a0a7c381886510ce1de4075807d0ff6272a063c74f0e9a0e6c2f083a7001e05b44ae8187002200c404486270d561d4453780930e8a0e94027804b1266243c1828553053e12f4381886510ce1de4075807d04aa272a046c089008a1d3c3a883a70bd6179c2f083a507420514063808d084e03641168165002a083c17587550d8902363a7874d074e031c2f585e1074a0e6c0a6808d077e29140b2816d02062574487819780fe2b220b2c74f0e9a229c850408d8e9e1d3445380c7029a1d1435580890c4e0e9c1d085e7028a24cc3a88a6f052601142f0839b14ba0f4c089895d02da02340b2414d878a0eda063c751074202240228753074a192c32186171ffa083a045c08b001902263a7874d0ea229bc4538093074e179c2f083a1073602240b68069018e05340a28933032e28e43148a9b006a243c048800c832f1d3c3a683a7018e0e6c2f0808902da01a4453909f00190536063839b0bc20e9c044816d00d21d3c3a688a70689031e00f874d0e9e42dc499875114de024c1d385eb0bce0e940a68a39143610a44d580290fa6040448740898e9e1d343a88a6f01260e9c2f583a5011242dc4998197029a031c51c81031436243c3e989aa832f007c04440c78e9a1d3c04490b71266000400383a70bd6179c1d280c7029a28e421482c500520404051414d8e9a1d3c85b8933018e0ecc3a88a6f060a1aac0498745074e17ac1d28197006a1f2448740c78e9e1d341d385eb0bce0e9421589571472243c1e18029020102263a6874f029a281c3a88a6f114e024c1d385eb0bce0e941d08089018e051421589331472255c31483c3121e2a6c06c81010072019c4d58219034e0032063c0890e9a1d3c4ae81870ea229bc04985eb0bce00c406383050aa608ac314862b147226ac212805701b2243c03d829f097a439a115c74f0e9a1d4453780c70aa60c1401884b712b9031e01880890e9e1d344ae81870d561d4453780930e8a17ac2f389330456109402a805901b2243c4d5807b053e12f4315830301d6031c3be8539105229944358a0a84571d343a7814d12ba1aac3a88a6f01261d1451c84b90c52154411589ab053a0c0c381886510ce212c34b422b8e9a1d3c4998a07114e0134029800d121e1d3c3a6806900ea2b14832807d1395031e3a7874d0bce1784287847b14b902263a6874f12ba061c355875114de024c3a283b30536022451c84b90c5215445db80c70062065c203838105f20c143fb87fd143a24cc43c88290f2e21ac08f81190df629944c1851f02e9031e049874f0e9a1d445378629114e0e9c2f585e7074a0e840a28a9b126600d448780c7020502263a6874f029a281c4ae875114de229c04983a70bd6179c1d0822b028a10a449980d9002e0b143b38b3713561f4c044890e858b01143a8874f218108ae3a7874d0ea229bc1158303060a26ac02c89328457103c018829b0d561d3c3a6875114de024c3a282c51266154c25d862b1356015c487829f097a13f437f854b148a0efc52e8113162608ac586454b830e01fc87344fd812612f414f874f0e9a1d445378553030e2194435886710521de43c480eb027a01fc0898a45077e297225dc74f0e9a1d4453782c51266154c01884b7830e1aac259c74506bb1c0c43588290f1204ea162c40f00620a6c0c380450d561d3c3a6875114de024c3a2805500b2243c4d5829f097a18ac5db8b9704561bf443286c510ce0efc3bc8a4500fe03aa115c74f0e9a179c2ec86cf0a4215145324197897218a42a8822a829b01143a8874f05821b1a022c74f0e9a229c304860b0c06053425b84b30d86281c0cb89cb0ff20b144ae89d90e9e1d343a88a6f012617ac2f390b71266044458a86290c5628e44d5804508550b1625b874f0e9a229c04b835d121d065e3a6874f09661b0c503860b0c06053425b86090ea229bc45385eb0bce0e941d082c500d200340118021084a08440cb42c58e9e1d343a88a6f0bd6179c1d283a1043210ac0cbc9ab133a065c599414d8c121d3c3a683a70bc20e6c0a682c502da272c5228ac90106257225bc74f0e9a1d445378093074a0e8484f900b001e28e44998219111d12ce3a787510c0618243a68a6f012617ac2f384b3084a1a4451c44b389661d3c3a688a7148512ce30186090e9e1d343a88a6f012617ac2f385e10a1e297423d86290c5628e44d5842508560114028874f0e9a229c85080d888f72c545c484f3176d116e30184418c2618021e8c7530ea217ac2ec84a7094618441f3864286bb0034016801f0237024c3a7874d0bd6179c1d283a1043210a44d580e192f628e206cc11b01b20eb43a685eb0bc20e9c1d2839b02da0f441148ac901c203fc0818179001a1d340708013008e0d7421fc53902550f4616281658c121d443a781650d890f261d68013081e0f3a1aecbbb16321d342f385e10a1e2e3427989590106271a162c5eb0bc211c214dc609087d0a4e0c483050aa604e47e28702847b20a43ca422d8ea61d4411e411b829a03641d6811b045a003211ec6150c8908b60d6829882e705e41454165879200320a6c3a50736182c12a411d875a3f2a08dc3a50736)) (q (ReplayFast.packedGroup 6 0x4094044429d8bd61d3c3a685e108e22494522429995562a0c06d8ad48527118c03680a28457154c25e829f031618a401a80eb080e1dfc3ef87fe823701143a7874d114e428400b814c818f1d3c3a6875114de024c01880c70c5218ac51c89ab0236016402b8933121e06241828553097a439c3a6874f01261d4453780c70c5228e431589ab00ae243c02c8933023600c41d385e1073601ec11581f301121994149816d12ba01f408889cb0346281a149c093097a1d3c3a6875114de24cc2a9830503121d1409e878910522144349422b80f6024c3a6874f0ea229bc0638629147218ac4d580591266189c1d283a1042204ec0f6c0430e9e1d343a88a6f0ec61e1209dc0430e9e1d341d385e107420e6c0b682d712ba044450340c7818e04ec20f814d80862f345c680bf163104ee063811b01261d3c3a68745074e17ac2f385d9074a2bc42128b97029a04ec34a84bd096212d44878a53148a03fc23184a28277031c0218bc9023600c43a7874d0ea229bc1d0839b109a214c42787df0f7a04ec499805913560c0c0f68195039b2c5416b82c3140d04ee3c38a750e9e1d343a88a6f060a154c09d411b81261d3c3a6829d053e26ac02b890e818f00c4021874f0e9a1d4453780930e8a28e425c8551018e24cc08d8bc915e22e5c58a80bf080e1ff44148851029a1a547da829f1356014c487414d8e9e1d342f585d90cca11fc2548a52817f010c3a7874d0bce17841d984f9017d046e3a6874f018e24cc3a88a6f1472154404984b900861d4c3a283a10736192c0ff820900a60b5c4878a07053e0bfc04486650c221a54321884d0c0a213c06c8868811317ac2ec83a507260222063c74f0e9a1d445378a390aa2024c25c80310ea61d140c4830502761e243c588290fbe21ac3ff8703080e0ecc063864b04120366021874f0e9a1d4453785e70bc20e841cd82d70a2e281c3598a5c818f1d3c3a6875114de1d141828a390aa200c40c4813b0f1220a443587010d9e024c25c878b0fbe1ffc202882b114e17ac2f385d915e2031c2e8847d0a46294c53284a30952151403b857f0cb2411422740c781261d3c3a68a39097200c43a88a6f0aa20624182813b0f161f7c3ff840707661d143c4882910d61c0c02185e70bc213dc05f40c1979a2cd41618b18808b007c02240bf8a2e2972044c4a9051602fa022c02d01261d3c3a6875114de011451c86290bd617640448af1172e03045d684a308ee294a044c74d0e9e17ac1d283a70202243c02287530ea217641c9864b011212a405f81cd051502fe3a7874d14a6024c4fb866b017d03063a6874f0bd60e941d38101121e024c3a88a6f008a28e43148001114e2bc454d811b0786036c30683cf08c62b12044c7530ea21dec32540458ea61d3c3a685eb0bce1764044890f008a11cc1f384a30182007c214861120e2095c04487530ea217ac2f383a507420e4c21484270c0a19140e6820f0506031c06c814d20522a2406d8ab2829b2a4c06d8abc81b30004003824508c60292063cae520522b6a022c74d0e9e022448787530bd6179c1d2839314a6011400f802d005610a405f828b2132184483940bf8e9e1d34529875313ee1a240598af8811b2144414877c81130e9c2f583a5200501163a7874d01260e941c986650cd627dc015828a80871d3c3a6875114de024c3a286ab0112189c02290b71266062418285530e06219443387791096023403d80bf0086243c14f84bd0d2a03ac3328035006628e44d586370182294c83b80d8818317ac2ec83e70951010e3a98751074e17ac1d281010086010432540bf811a01ec3a7874d0ea229bc3558045216e24cc18280890c4e1d142a9870310ca219c42587790312024c05680c7121e02fc06089f714a60a54258866b0d29031e14f84bd01cd02363a7874d0ea229bc3558045216e24cc18280890c4e1d142a9870310ca219c3bc818901260e9c2f385e107420e6c0b6895d011a243c14f84bd018e05340568029004e039c074807d00fe00d401989cb148a28e44d59091210a1b220a6c0930e9a1d3c022808d121e0a7c3a2875114de1aac85b8933060a022431385530e062194433884b097a1a5433285eb0bb20e941c9802d005612a4145892c81b319ac4fb40c7803e0112046c3a70bd60e94081801d01fd011604486270d561d3c3a6875114de1d141d385e107360234018814d02da25740c3804512660c142a9835c808b1d3c3a6839b0bc20e9c0a6816d12ba023406c80c7008a1d4445385eb074a015448786c5001a2b2403e807f1396291483e80791ffa092a0a6c089011a03640638045047e00c4313874f0e9a1d4453788a701261d141d2839300f60534499805500b2243c4d5818b053e12f418180eb0efa0034414806b00ce1eec428828303d61a5482389f6829b1d3c3a6875114de154c182808d0062062435580890c4e12ca06cc0c7008a0224046823f0c4e1aac3a7874d0ea229bc04987530e8a17ac2ec83a5072628e432184b90aa2185430880d9029a24cc02e830501da1c0c254828b10ca294c4fb88670cd60a544258694829b1d3c3a688a700d21f8206cc39b011202343a987510c9601143a786c70e9a229c1d385e102da257406c893300a6243c3fd874f0e9a272c03e8ac881b3022404687530ea2192c10480450e9e1b1c3a680c7114e0e9c2f583a50266) (ReplayFast.packedGroup 6 0x197c5e8416d82da0ec43ef416d837a066c2f085d902e617fc32f86610b0a01d41d385e1074a0e6c1c9832f057e056c0ac812102f20034145822f013605b20b9c1bd0fbe002c1d7819b0bc217641d2839314221614197815b02e608da3efc6fd0c011f660bc90ac8efb003c850419b8efa066a3c5c3fb0d2b13c41dd419b8dfa1d343a9865b0d0a09e451d819b0bd61a0c2ec84a300f20ebc19786950afe0afc276812502b51a565a381051605066e37e874d0ea6196c34282790bd61a0c2ec84a3075e0cbc0cd860107420e6c303860305ae0af20cdc5eb0e9a1bf43a9865b0d0617643428279094601e419782351422095c2398239075e1bf430082bf057a0b6416081af0d2a2e5c59581e3039240ec0cd4695857e0b641d785230a321a543c547d3a0a207223bac81f0ee91f4617786ee8df71d3c3a686fa8dbf25fc057890a8c5b25f4057890881871d443a6862d1ffe030a316c6d30dbe283a315c2d90b2115463a985510c5a18bc3158a248c5b1d4c3a88a4b0c5a289a3e7c1e5038d1f2e2bf84508f93211443047bd804600323ddc02100191b5636a8a488f131e245e947b9816602d446745518ea61d442a847a183be1eb23c5cba30f162f5a3c7c7a116b91e1e3c7878717391ece3d9825b04c62de23d9d00d16751e865a08521168d1e5e1f087959fa21f023c7c47908fe2e4a3c5c52117851e265ce852117791e1e23b8bb48f0b0134097478383421dfe2f990bb0f411df6197866c8ef70f8433787770fe10ede3a9874d076d1de681381c88eab1d543f8477790be210a3b3cfbf0fc51d7e85e83bc8eb70cbc11b4691804a1a423aac85f108619c23a2ca5113ce19a452547038ea21d340498a630c5228ba36aca0d0daa291a380c2eb02611bfe3298fce8dfb1d342fd874f17a21bee19987208d931fcc1f046978c5618b44ef46958afe13b2348c179026119b617782be8c9b0bac15f4637906617ca2d8c0132039165680c81c68b230c6c15f45519342268c3148998858b1d443a682c50aa21b5436989d48aa31d343a882c501861b5c4f6454d804a05e406b454b90de2102291d02f0391147e80c81c889fb20dc2f944f7905e17ca25dc51907c112e600a81b6896f114c802447b88f62f2a25ac00f203912ce32a905a896326d433389ae88fb0fec1dc447b88ea2e62203c1f3036d1016336866b01250f9e4758901016a23321e2c29b16da041458343c38e9e1d3439081510e3d0efe2f98fd307b90ede4ed8a2b0cd22892032c96711f5018e032800100c50d761ab81ec860717a42ee835302d90bfe2dd874285f317042a242c593ae40044f54299898e16642f7422d8e961a52115c4cf01fd07b60c7816c839b0aac12841a387520b241254165802618143ad414d8ba6175c237413b8aae16fc26085ee81c3009406640d9830e0d0c03e8166808b01b42254043829a0114021806f01b1010e021874f0e9a1d4453783a70bd6179c2f083a507420e6c0098017003205b408182d7028a25744878a071266044458d8a830d6600d452e83c514710366022874f0e9a229c7ef40bf8f66071a044c46f079901661388236808b1d3c3a6875114de024c1d283a10112011402c80bf018e2bc4314862b147226ac2078218818f1d4c3a88615081a164205fc04500b2010c06c8afa811725441dd4059808a02240458059082a1034021874f0e9a0e9c2f385e107420e6c16b814501b2145c5038933017e2c6a02cc08b008a0224021874f0e9a1d4453780930bce17841d283a107360b5c0638a070c5626ac10c8211081e01640f68517126602fe08a8a5c811701143a7874d0ea229bc0498a390c52022c05f80c780862f24599874f0e9a0e841cd81cc817f024c3a7874d147212e43a88a6f0aa202241ea8629080a1ff4414886b008a010c3a9874507420e6c30a86430c0a0b5c06c8905140d022e3a7874d14720e9c2f583a50062040448780db01c101160ca8089008a010c3a7874d0ea229bc45380930ea60e9c2f583a5018e243c08080ff002204ec51c86290c9a022c05f861520d9022e306808b079d04ee021874f0e9a1d445378093081e105402b80bf135618ac5e440c78112010c3a7874d0ea229bc04983a70bce17841cd80c7002204ec0b6895d02ca103c20a8517017e29745e48b1b159e045c315807d140e26ac0d189ca82cb1d3c3a680c70062024c25e808907aa1d445378745147218a42a884050ffa20a442890d2827701140b240bf8e9e1d343a88a6f0086179c2f0851714ba04ec27a80bf170a2e2437c8b8f032f187c7f3413b96362c2c3c284f10c3e3f9c58940c7808a1d3c3a688a7018e046e00a90a081c31d343a783a70742179c0a2893300861d445378093006a08ac55080bf1505031e3a6874f074e0e842f381451266022402180930bc20e6c0b6829912ba044c0888a5d140e145c3068ac900fa01fc4e58a4503460efc4d5822d01c102263a7874d074e17ac2f385e1074a0e841cd80c70202243c08d814502da24cc4ae8299022604ec52e8089210a065c522429d8c221912044c11b0e9a1d3c2f583a5074e031c080890f0ea229bc0498a390c5202245788a9b01b62b12044c29d0c1a1d343a785eb074a0e9c0638101121e1d4c3a88a1701110a7608d874d0e9e17ac1d283a7018e040448787530ea2179c213829d14720f0c50b86070113)))) (q (q (q (ReplayFast.packedGroup 6 0x7725b2c287051200bc15181da968f035c0678b41854a040a59dc52107c12cde17581d4966714844e54b2b88ea10da58fc3f507e12c6e2ad8144962b0bac0ed496f89de25ba3d0c25b0f412c2e52e837516161cca589c519161b13bc2744b0b8ba61d0a583c58109d92c0e08080a495f711cc1f04af185a20af2576c3b121412b561d89094959f0d4415083a8958b186c1f74a598e4e1c842cd8a5895872b0c56083a8957b04146444ab38df218d2555c6c10e492a9e11082391fca06da3d0c7a1036e08e47e34aa189e2364254fc2cd06592a6e15686a0952720c42f988050fe6146a536c61714d92a2619987d895070f3c7e8890e94ff04146754a7b8a420f7a53ac10519c929be26183ee94db07d40ec4a6b861e085a533c2d1057529960828d8694c70b4c4cf415d82ba021a4fbc9f7101129862fa83ee93b315ac2768519139502ae20f89d8814f02ac00180a694bb1c94390837505fd0d3e393871f069e1cca52cc3550e65294e186870e94a314e4274496f8ad613aa422c3f503be25ba28dc4770a351d663ac87a48a3721141ee43f987f2146c1ef49c784b6271c8204a4f906217cc40290c70872292e2b58a4a949b0c6c3934a4b89d613bc1de4a498b0213aa42ac3f510a91ff628c87fc948b0ec4521c657148318443004a3b8b8213b22bbc56f0aee17ba51cc55709d128d62d084ea945f140c2754a2b8a0e13a24abc8310be620148638956944f13641de4a258be611dc3644a2382d2054a510c1051add287e23a8a08943b130c350490b906220144854a118fe60f7a507c155031e05ac2f74a0d8c061802505c10517dd281e3ba87c4940b004c02f49ab805e26aa4fcc1051b0927de3ae822093e7004c207907893db10241f749eb8c2a10341f749df83c206724edc25f04412766009885e93af12fc1e749ab8c2a26aa4eac3f507b1272e23a83e0939311d41ec49c786363fe24acc8311f9a256411249b58f3e0e224d7c56b0875238e2398ff28faf11cc471431d863a05d43cf87d69023096c0e445d1902217424d5c40d07e126a63ab83de934f195c4ce49a38c8e190c18b89a18ab21c3a4cec6111305266618d815293070eac302860093033fac21b497f83ca1eb24bec83104b63f34110497b84b625760f087ac92b70fec1ef49598c56147a4abc3bd09b210e24a8c25b0441251620083de926717e485049318df21ada496c191031a04aa492c4771fe210da487c3f507bd169e0bc80e0865b0c8c15e4325864a0cb41d4435b8b4e0d6c0f6490d88d20f4a485c4dd0875021606d8084921304146bd490585821b2a480c2c1109d23ee1fe83de919f130c46748e38e6a1a3242ac85507dd233e158907a919b079c0ce48c380d2403a453c1dd03b6095c0ef88a58442227e80f819c911f0bac0ee48798636193243ac2eb216521ce034801710e30eac006486f8df21b8e27b885d0dc521b6168884e90d70b6485948678c1a00641e94857805a0eb408d485588e610da427c3330579211621b83f508a60f3a41dc40f0046017241cc1051b19208e111831b104520d64188fcd04461e0c414c31b05820af2411c2bd058206823b2c47707c1068e1a881a2830f061c3b240898756022240fc66510451f2e37e90708e8f1bf4814418b80ee1f2a0b1c18702c5057e0c3815e82c3061c0b04167830e059a075c18b01d5039e0c580e6827b062409e4139831204e2394c7470e511a4e3a586928f3f20a43cf476f903e1dba3b6c81f0ed920464278810903b219c40e481b90ce206a083c873020d209e4228856904b21bc41d476b90de1daa410c86d10a91f7643688388be720d42f945d1904e17423e3c8250ba11e0641085d087131f741c441078f02041a1aec7530dfa1d34341418587561f1a0bac18502e905c60c2817081d3062c0744177830a05da04dc09b06b90bfe3a682fe8457064c1154293802e0a4a072c01901c901161d7804490d31d2c8694865805a425a0e9c6fd03a5218e37e8a1e90c30c3c848485f875641a2429c4051499040e0c981028203064c08043cf87560f3a07fc19301fd11361d7844c8d431d4c35043cd87560f321e9c3ab07a513a61d884e889cf0ec427348518caa10e21e5c3ab07950fc61d683f087db0eb41f643ef875a0fba275c3b109d511461d78450828b06440a2444b875e112a227c3af089d1cce3a787328e271d4438947438e9a1d0a388c7510e211c3e3a8870e8e1b1d4438647418e9a1d0239fc74d0e7d1cc63a787308e5f1d3c397472d8e9e1cb20b2c3ab02c91f6e0b68b648f6f187451d41eb83d60e243ed88670f6d21360bc80ce9097186c24e802907e5210e03380ed014915360f181c68957194c77644a580de1532146c4ab0bae1292143c287071e0a32420c651176108fe50b86fd0ea61d44322823f10e920de3288436818717642f584a917a62be43c380c290673f443d1482f8efe0672416c82d0be5016603880588eb701d43ad4819935210ec2b5881909d920ae3288ffa8dab1094009842882db05b43f08a1316bd030e06187510e9a1b52380c02b0e01208e3c3847515d9206628c8fd4901726a43ffc43b0ffb15ac276c3b109d91fee7f7843a8fef00ac09847e984e2009c0ee47e185d642e20b6c16d0bee28445e847df87f61f4686e83dc874f0b6415d419b875e1f7a0b9c6fd0ea21d343e8416d82da) (ReplayFast.packedGroup 6 0x1fcc4e48863173114362f585d907f6100c5cc8a9d1432210c2534197832e278431841978a1a2e343a985e70bc21be435786b1179e27f450083fb032d14365c687530ea21d3c2f385e1140629a451986b30df20fec52b8bcf032f2e640cb850c93df17dc5e686a713dd1d8e5e685c9074a0e841088a470d4a1d8c5e74a47966a17240ef818b13e220b48038bcd20162c62368c5c9031617dc2f585d902da286425386d100e208ca4f8c84117950f060c585eb0bc20f0423544058e9a1d3c2fb872106361c7c2b5818b1082101441845c983162f2c2fb8bb113e205b423d8b750b9227fe8078bd08b932dd437e825704be42c42e48af493e32f2c4318bcf17a227c40c588411062062c5d888410bee1d3c3a6871f0e4215ac18d8405066a2dd24f8c5f70d5227be5dd902d17a127a65098b7493cf00bc0ed49e18fba20b24dcd0c7077526461d283a100462f22424c16d16e9010e02187530e9e27c44f447cb87ea192a0c5c18b21491d1600e8ad48e07089450380ba8aa301e411a43d980f208da0c5c18b0d8615441ec46d597322e341fe8a9c8d8715fc27645518bee1d4c2f5802d004a00ac0b68ffd0f950f6636a83d90daa1544361857f09d51b562fb85f90576049403b857f1fe60554006809d089d15462fc85e70bc221240d88517001a1124275418b8bee17e40c543d987420e6c1e2c60d0537182416b41738d4a1a9c7f340c188ee2e8a049c29b1762024c5e680c1078a05b45cc86fd0ea21d341d88173179e1bbc16c83df0fea40c45e887630c022d3c32b90b1039105ce0b683b116ea19545cc86fd0d4a13dc3008fd117a20f6432b847a8183179c2f586270182109414d8bcd176205b45ba865501261bf43a8874d0bb214640b983b10dda2f3c37c86a509ee18044128bd10c6a195c23d81df09421542060c29b1762024c31386d5179a05b45ba86550dfa1d443a687030a3205cc3768bcf0df21a9427484f70c6e13bc41288270c6a1adc0ef82c1037203020b9c17313fd1b560b683a107361b5400b904300321a2c06082d713711c0e1d58b9902da1bf43a8874d0c021c0c3528bcf17a21bbc3b1865705b242c45a7847b0ef11c0e0b68b750caa26a45cc43c582da2dd432a8b99178226a214dc3c5053642921e2c0930ea21d3c5c686c509de0eec3f587a9215e1d443a786c705821bf459a819f03be078c0f38b4f153a008458a414982da0f12049c5eb029217645e886fd0e060ec43008657094205b404985e1074a0e4c5cc840117961d148228a9d05123f74237470397a2052404983f50ea61d442f585e70bb205cc2a286fb0cae12844ff8a5f0e06291c3338bca829305245e847b7820a417a25cc245097112de3b184b68f671ecc57c414990ea052234bc6550e9e1d3427e85f30eba201c11289e1087505261d6809307ea1bf483183ad0c4e1d441d283930f6e0a145e590b113de1a5c4c889e700de05223dbc6fd0ea61d3432b87b70d0527be3a98751074a0e4c14290b113dd024e3a7874d012615ac5e8898f86661c8a3dbc6fd0ea61d341d28393093a195c14186848da317ac2ec87b704e2129a203c011080d12de37e8bd720c62df2049c4b70c52024c36885f10dfa1d443a68bcf0dde1bb42a1851917620fd42f585e117320fec2009045171a2a74229846f002e249457a801d01da047c02e44b78dfa2ec45e890490c5e18a41fa86270dfa1d4c3a68b750caa12dc2f98807087611cc50c83ef005200bc84d8af5131e1a243d944b782da2e645ba90450caa12da50cc6fd074a0e8450c504982da0eb48314a1987de008c50c50478f1a29dc0ba504587ea0fec2008b8d153a004c1e75037805a0fba7f3cbbb032e2f3a4dbc6fd08e63f9c4db4b558f5a2d52410c8211059403e32a874f0e9a403a81aca8f0f3940a60f181c4a04b0bac094500f8e3e1c842b5831b206d3f9e7f383eea01b0064006500b8586067a804c6a50be5401623985228dab17ac2f386d493ef19544fb500383c60674800d03b03893ffe16c82c1057527de4fb8436868b008c1a24ffd8dfa1d4c3a683a507260a1414184970d052f0635286a702e62f027fcc57f02393fce2f0839b0afe07b40aa4ff18ca608827f5c7f307b93f9e1d28393005200bc1454fe584c607127f0c4ef14a13f6635384f109c52f5601183f097872f5435286a717ae065c5e14fd584ba0712202cfcd100a0894202843a913f227c1114fd380de05e40664fcb8096040a7e3c06f02a6024406647c9a17a0eea372c7c90dc93f167f087c48e8b26dc3a987510e9a1d124f3c9b70ea217ac2ec84a71f6a279a4f8c66713e11b8637087c98f9218da7dec6f90dc13ed61d283a107360e4c8238adb16712f4e04f90e0979300bc1074bbda19606725dbc4f7104a18d25dac12501a92e760b6878717392eb623a8651174740d421b4ae588f211d45724b5f82da0e941d0839b07262e8c5af8adf16722e763d9874696bf2b6c3a38b5e95b7097c12e8ada972f009c0c244b18ea61d342584b9384ba3f1a4fac429079d27862b5831b0e4527760f989dc938b054400649b7880a1d4c3a8874d13de199c4fa44b1938612c44db49c3880a1d4c3a689c30cd227124eec02103b10ede3a9874d076e10144ee866713c120be11d882e971f436c1ee47b5874a1ed25c4c30d0e212e1600c83ce97070a9c3504b6d805e)) (q (ReplayFast.packedGroup 6 0xd7602185ee80a30ea4021c05117a2197402142c78ad611cc22842c588a611cc22642958f3e1f5211fc759034108b6863885884530b1c1dd421983e6076a0cdc46302c9010e021819a83ff11bc0cbc01708d505b605880af13ed0526076805c81d3197c19a8234818f0614235405180a22f3c06386a917762f443a7874d0b02263a063cbd110ea2f441db8bd1176227a45e58b4f074a0e4c10d825d050a1a5c2398479094a2bd2028c86300a1030e0f281c4812700640db4057801e2bb2028c04301262f1402b823f00a1015e0ff8149037a05b402187530e9a17ac2ec83a50726128c141868904320b140638b5f16f101460b6839b074a09340a481bd0086024c5d886fd0ea61d442f585e1074202b402882190c8a190c02b820f0062107c2358173032e1a2c4d688dd045226fc14a8669097a08b404680e880a30524021809304ae01445e2804306b901460a481bd074a05b41c982850086024c06186fd0ea61d443a683a108e61a0c2ff806f001a2f14322864300a2083a0ffc1ff076f195c37d41ff83fe05240de816d0bd617641d2839309420a14252405780861bf43a98751074a0e84322864300ae083a0ffc149037a05b402185eb0bb2128c0ff8219058a031c3ed8b9d15bd031e0de8043018e0d763a38b98858b2ec4572878715f108fe03780c300861bf43a987510bd6179c32286430412109c0d4c3ab2019052602187530dfa1d4411f86430c8a17ac2ec8149094612840618b4f04fe06a47e9423f8292010c0498b4b0bd6176425084a301861bf413f888e8293052410c41ff8cae0d720a4cb4f02920d7432b8bd083a7114c8454149976211ec5e580430ea61bf43a8864307ea285c11f814913e20eac0b6839b074a09340618b9907ba1fc47e681d311861a2a0e9c9c3044105265d889f1075605b402187db16f211d40a483dd16f63f4427b86a5096d030e061802d1091030e0168025058a030c11c8bb10caa086c02186fd0ea61d441d283930506074c06382210f823f447df82190c8a190c0ef83f503fe2b941ee8b988433010c10c42c584360e6c1d280c3049a010c0178a170433024c5e240c38056010c37e87530ea208640168043000206dc1d283a1003e085c5cc80c30a321bf43a8874d0dda010c012821b074a0e4c14181d3018e030c28c83c10f1e1e2440f87468187000402182c5036e077c06142c580861bf43a98751043300b404982c513822f12063c21b15b61eca061c21b004a0e941c982830002001c5d880430dfa1d4c3a8874d0bd617841d081b70186008c08082170c86031c1e883e908d61a24052819717962d3c12e89e28187010c00081b70126030c1048bc4818700941d28043000206dc37e87510e9a0e8410b83b7169e1bb402187530dfa1d4432183f501860b6405f8b988187086c1d283930506074c5d880c304ba08621e0c3a5004a086c1c9828303a6002402186fd0c0213b42c08662876f010c37e83a5004a086c1c9828303a600240938601057e0ccc33142c580861bf43a98751074a0e845e2820f0c89086602187530e9a0b145ae8b9f0e8e11cc344901283ff07145a941ab80de21320d4c5eb0bce015c50a8185084d062e03a815a8087062c5d880430bee1d343a7872117a1010e021833517a1010e5ba85f70e9a1bf43a980430d0611cc342825713fd010e0218bd0832f2e3422c8ac88087284c0cb85c9008618fc2f581ab1436062c2ec81a9094e17e484a41a9832e17242f380430c7e17ac306842b03e60e941c9828500ae10940d48a1b0dfa0fcc0ff8bb5057507fe02185c90c7e065c50d81ab0bf200340ff85f7078507fe02185c90bce18fc2f581970c1a10ac0c581a903e6109430583a507260a140ef8bc31796210457a8fb5176211e44e78b54832f0e6c1d281ff049a010c2e483a10c7e086402b805114360f040c585f91796422c3459095032d07fe02183a10b920e9431f821900a2286c2fc90b4834b072c09440438316010c5d841978bd617641d28393094e0a242584173801e210a021c1970c0e180c0c589f10b92077c1d2839b166a2f340218239049a06740b6900702e620b2021c5c9032e181c3018bcd0bd6062c4f881df0bee1bf42ec804302da26441f78173094e01c4119825704e21eb45a740438b92065c30383b71796180c302818b0e9e17ac2ec83a507262dd40d28405094228a442986d5008607fc1424405979a05cc2028bd0876f1bf4239847b13220fba0d2c18b13e22f2c5ba85c903be065c30385eb0bc218142358603179a2e34314850d166a0edc3a8874d0bce069451b83b50a2e296a314c5c903be062c4f885eb0bc2065c302846b1796181c59a8603179a2e345ba83b70ea61d442f381a514620ed428b8a54834b1ab435881a4876f1d4c3a8874f0452143451f83b7147914362fb86690cce27fa1dbc6b10d5e0d020cbc18b13e2172437e87530bd617841d283a1032e1824305846b0432084401086290da22dd45e58b35171a0edc3458ac9114e11647d98229135a19a44df43b7978a2f2c2f585d9074a0e4c00788430a1a129c14483b68c5317241cd83a504aa1fe42fc87b4834b1dfc0cf4197978a2f2c5e689ef0b921d8c0d485eb0316178483081ab034a18344f881df171a065c31883fb0c5214345cc8ac9136e116450446318dfa1d443a68bb70df22f3c37685190be6) (ReplayFast.packedGroup 6 0x4ac09480dd1252045c15b892292370634514411191e6003c00a86b1000206340c88111151a00cc095812905b21abc28c85e9073e063c2f183a3167a083c05f893f1702044c29c850f133504460848003000223cc00a800f022200cc358891b0bd206340c785e3032204ac28c896b056e253c08a89550776143c3f185391fa20f7c548496b831a063c0a9491b831a0644094411182220e7c0c783a31462286449f4111873e064c0c6818f0746064454280330252044449b893f041e072c06689b9128d04460c8818d150a04a4019839f03260e8c088891b132625ac10781cb019a27344dcc0af15ad246e0c8818d0252063c15b815291e71ac41cf8193031a063c1cc83a307222adc51988f3119624dc51b896115520444518896b034e2ab2479caa91466064c0c788f3021222f2479caa914661ac455b839f07320e8c1c889fb146e246c55888f3143626e416c8a79038200443d58a3d1559246e5198a3715521ac455b839f03260e641d18391032228fc53c869700c62ab4518891b0396286a51fcaa9147e28ca1f4c3e902cd28fe08489b8947b3fa480383bb022a067a51bc1930322077c019806314f128ce0c8818f122223cc00086ae9463044c088822891e723cc55449fb8002000c0c9818d146123ce4798a3313f6064c0c880630d62006c55b8001031a04ac06e892909f2045c56682d1124503762f485e301b928ce0c680031453063c0aa48f393f6064c0c8806314f22ac4358801b145200042f4818d0bc6044c088812b0a3223cc019899b017e143c29c8aba91e717a40c985e311fa23cc1688516945300040c68191145127ee5588001031a064455489fb14530b64094471b8e361d024fdc1df0002000c0c9818d032227ec4588913145228c612b80af019a2a92514c6b1156e0e7c1cc83a3072228a453c8011155a07043d887ab218e401c1dd8117033d28a601f909d038127ee0ef86b1156e00042f4839f031a0e642f183a307220644089811104522ab40d389fb0a1e04ac28c8539017e2aea4dcc0310d622adc1cf8193031e0e8c0c888bd122200cc49f891b04ae286c16c81cb041e2ac40d381c11552253c3d881151371286e0c8818d000204a248dc18f031a24dc0c988bd0002000c066891a8d630004001839f032606340c783a303220064009801714f21ac445e8937122200cc49f8129041e072c070891b9436251a358c013002e29e41c883a3073e0e6400c8aad123607843588ab09237005c55481091235286e0578aa49237004c00c8001073e0e8c0c8891b14331abc10746b1802e06f400086b0942f100c1fd8a90942b0c3c18381da81ab13e420186f90776273c31a40d381a6001c06a4a1380de05e43ec8a0f82a616740f64a03882a008c1f7425385760d2415f424f849e0e5c1294a0188fe40424ffc651165527f6004800b055e0a8c06849f187620eb41d785bf094617942a24365815e0d940bb46e58d4a1b924f7c01f026127a62fd89e383ba076c15d82bf06d60a8c18782cf00a109262ae855507e1091e123824900a127861ba85c10dd61d0a4e7d0c71079270e32c84970899270601582f103b926fe30b81da936f07cc00880210c0e185c53681b9080e26460ed8371060e010a4c7c60d0371260639687330ba6166c3a187269287166c398492f8002069c0ec42338466000c003892f03b117be30e85ee925f17d40db44b98e621b32113c1f50c0e000c00381b7044e29b21e1c245046608d41e184b8922b16ec38e873e91ef19841b8836907b1237634682a720f50a662db8298916b11641dc44b9802a091425c8843116a06ea46dc075046922d61a488b4919f196c11948c388b226041de48b585460142453c5a503d9223e2d181ec90c706ec18781b690b3004410281b690a7004410281b89093100c1dc4843848a005425c830f0375210600881f30fb5207e013861d04fe07723fcc59f06b91f6e0db835103711f562a1812e8f6b07d430b81b70002076a3d9c02f07e51e7e1a481ba8f1f101c0f985f503b51e2637786f50ab21c4a3c3c3fd07711dc618a81288ec700840fd81d48eb3188c5b647538cd218d23a8c5b90b7e13b23a7c57d09d91d362b6835c8533155c14c474788f210ea37ec3690df70c2415446e9846e0aa411946d788f210ec3b880ba8dab196c139861d0daa0db40a58233005607740ec82e105511b5632d827300ea08da2a8c6610aa10aa6154834b00a11b4627c83ba8d670f8c25146978326064401086968d631abc558469780221a5a357c18d03224092356c18d031e0cbc0a9469783e6016a345c193031a064449788b501622452334c7f31079199e00f90a08c7f1554318c5bf06b918a630c87370dd917be342868d119e0762099c0011fa21dac7df83df007e071c28c813305b204ba2f5c57d089d179e7df8fd107be1b5c0e345e18dd2294a2ecc5590e21172632b85778c2228322b2c53b09d114362b38319028912de25b807f0106236a25bc943010222f2258c2b3020511ee2ab8565025d101600781ec82bf0e041bf815f07d323dc09c43d18ace1c4a1e1c06b04660dac11a43c18b32167c27542ab8152028c155810083fb07f417181da8087010c56743b78086283a1d4c0430aed0c9602183248533010c14c413b808604ea0d1c04303450e960218afe8743010c841439b808642221c9c04320e9))) (q (q (ReplayFast.packedGroup 6 0x33a2372c52909d1174668584f919bd138e1fd83bb21b629ea163cd591a12199416385d11ab6138c2f990c7100e0eec69e8d490dca14641eb87fe8dcb13f481885f30fe6258415d825705b217dc2fa83e10fae1b922e8cd490ba214643a78d5c8ba301b41fb8be50b570ff486f43f78bf212d2163c2c71ab60fdc271cd3d0caa280c68a43f986620af21fbc5210c6e17cc3af88150fe6138c1fc8a7b07c2161c1fb842f0b5612045758ae70ba10b1e2fb806d1ab614843f78453077a1f8c3f38fd1102a0f8416384e28fdf01b4489844d0ad611cc3f784e2945b15f42f5838987121142514c55f09d1286e2cb835c943313f416c9031038d1056011841507e1280e19782bc93f7150c28ac02d07e1144e28a85dd0a250d061a089cd83c22f924dcc1e307f608a24dbc3fd03c208a24d4c46506b9267e27c8ce8869f01b42be85eb08ca0d3a4a7c4f109e633c2182c02b129d06260c48304926300047e343b780d20eda1f4c60b07d122f635289308d2712fc349408d853e0232333c00f0ccd0526007814884eb184c45e42158c1609d2109c215073a084a11ec65704790e0e20d8382886301b421841fd8c2607f22f5c65d0bd51e3e010878e8f6b181c3da46d5831a1b520c5c32f0315266e32a8436925b00ac496433d86de0cf2397c55f0e5d09e60388278822300b408847b38c461eca4c9c615140525de34b89b68d5b01d435643d186320f422f0c5590bc112c626884b092eb01d4074491586de24521ecc66107b125ce3068b848137168c04d45e78bce18d24b0cfe30575255620183ba929f0bac4a78a150575253e175894785760afc49fc34905ad1a4e2ef85e509820f3c1e686090a21023625e80e7011a1a4a49bc7770f5d24b631082f703b924ae17782ba92530a8414149279a5a355423a8d3a867b1c742dd8740860b154c182833c924706340c880010255244e036844e922308ec3c1490d8ca62e4a1c0c49707011a4e14f8692867f0cfc06c48ff8a0e13aa47ec18d031e055a479c5ed0bc60ebc1d5846a917b180c3828642903b11e412f89f68f8f1e3438746eb857e1bac27645258f8e207429248b18056076a12ac2a104a921de43b8d7d09e6387a43bc4f109ea35ba42fc3210579067611d819c903f17f440dc01d21291e6e1fd89a88f270c443c8c56102891e3639f85c90e851cbe18986bf0e25142e284850b06b909e632d8279046d1ca6853829915891bee17b881e8d730fc426083f2847f17c411f46b5889e12fc22846b1859a0af231fc59908dd065e05380a10b32065a2e7c8250f4517362078bd48b97000c851458f865e15422a7c6530be509d616886cc84cf09d4133805089f7005c486443f857a0c1c15f443188c6112a1a7c65d069d0fa61b481bb0df6267a1c4c4bf078213b431f84ea870b0ee421883dc870713fc42f43818cb21142072c3ab01c90dfe0078fda86cb184c4c143478c2a1034302864685fb064c0c783990bda178c1d1846b014e093414bc193031e0054051423d8e6e42aa0e0c2d1133d069616c812c830f064c0c683a30722034c0678027050905c6094812d005a15120b3c025019d058e350864a82c30fd40ef864882bf17b42f1898308e104e60f0900113bd04de81d819c81170ff40454111831a064421f40e38e0a1b1a06ec8510caa3eea06cd04702c5022e0c9818d031e064400180010d62022c45e88b101b2044c47e892d01ba055206cc193031a022c46581911162063c45e86b10002000c1c8892d1236037447e858f0a9e04a406c80e302ea16d40a9811111fd038e3cc879b2096038c0b3838502710446375891481b30dfc1c083e8811723cc00780150d620004001839f07320e8c1c88111150229c45848afd068e00cc0d280d90b9a163c114808b05fa0cfc14b815f030d0366001800111e600540078111068e0694540803307320e7c1d1839115fa1ac409b8171031a2c242f485e30a9e154c114808b12e625d419f80d90a2e1ae411e86ab12ee21dc3944137800600044798015001e04441a381a5150200cc3588b0907320e7c1d1839115fa29c40c68183031e06440b085cb0a9e04dc1dd822901161f8c19f829701b204ac0948fbf0f1a08f416c8a7707120d941b381c120be05540a982f701ba24545164161800600044798015001e04441a381a5150200cc0b041a5950200cc1cf818d031e0e8c0c8893f041e06940c7818d126e064c0668383128d05c6479800f02222a041a38033073e00541d18001031a058450c896082c30e641cf83a307222bf41cf818d07320e8c1c8819102c2057c3c68791025229dc07182d902e204e405782fd033e1e8c7df81c10d5e417a1c1c0af15a50d1e0c8818f12221ac40008003031a05541c1858f068d0e0e0c8818d125203740954347831a063c00188f302aa0d1c2c08015073e0e642f1819107061aac16b872f12461ad4495438389de04440c8818f122205843c98a8f0f22206c3c68a77068e134c0c68913000613ec2e585cf09d2249c0bb838301cd249e0c6818f02aa15fc0c889130bb617b405680b1124e14e425143478006063c0c6811102a605540c889110d622c242f485db0bc62c4428789290b1e13c40b0823d10ee0d1c4a78584868f1c6449583470e51253e088818f000606340aa81178b062c82088c6b102220004001891b12d606440c78911031a) (ReplayFast.packedGroup 6 0xf0a5e0c209002206e24cbc3af132d2446329891095d7197457544518cba1142534c2c114d12eee12e8fe2976b1bdc32449bf83ea26fa5d8ce090cc238da5d1c2f304f607725cfc6611e612e7632482b10d412e6632c90529323185c4c84b939e6619547644b8f9e9a194c7644b8d84b6352a5c2d03120292df676986531ee12c6658c8ece96f7116464b4b799dc219547ae4b758ca63e8a5b6cb5d1dd92d7e7b686511f452d7632a8f6c96ab097c1124b539dc21aa477a49058b821d0234bc6f71209101e34b8406969f1c143654aa78ad6112a4eec25d154d210632f8236880f21044ee81f3080e076c0dc82a106e228540284a6d893a264a4c8ca6d03ea06e44c881b69697285402142d585aa06ea59ac6cd0d8a0c4c2ec44e78cb2139a595c65d0c012c8637b84ef0d951d262a1884a83131d240c44b1f8bea150c3794b198ca63d9a58ac4f91b352c266a986031ab1126e7a086031e8d122e24d848b06b92c0e23c8f3890ab431c403885507712bfe32886551dcd2bf632885f295d7160c227435986b21c82407c0ed014504de0f1825d026d1fee15982b100bd1e0618687128d4711dc3fd8764860b08f4182869d0d4512063c0880f0901253e4a786090c0a3e5a573caeb15cd2be674c86031d392bd677186031dd12bae303860b1f2d2b9e72986031c95297652e8f7a95cb37743018dd295bf3d7c3018f6895b732443068ca8959b2b3472286071efd2b3630586031c7d2b263048ca8955b11cc25d4a5d8c063e1a148c7370e4d07ae14881ea826f04dc81449b7936e20b24e6c4f31399294627984f11bb928763058c90939b13c46d049b79fd211f2228c58308a11e1e1fe87868ef7097c23f877a929f3c7c3018f16926f077418481d884330bb410c493381da028246ec2c1033d1e1e5c78786908b0fec60547ff87fa0f723ebc05d108a016a2f5c3fd0da1163e3d4900a891313e47c3445f8ba6177c25044138ca63b621a2c66f126e40a21a0c2a500a10c162fb85f50e6e237411e42c789e213cc6db4229930229720cbc27303b9058e2aa850e82030c1416389b702023f8408083b30582058c6808d091a7a297c5f281e1033e401c41686510912355a0b1c101058201b468083450682114c2f58d5c820304041608d011a12058c5f281e1033e1e8c8038fbf105a07146ae87d704ae01ac8264163801e008c4994101890a058c22f87ff00da0b042fb85f5032e0d04229844d04520fd41f88001159a104c1ce8100845308a44e68d08832f01b41d9860f058217dc55682d7073a0c3c18981970fd61ea40d082390b1d058e3ff845f00da0ecc30782c10bee2b241a082d708a60e74187831302c6113222fc06d068b17e41a24413849a253c528434186823422116c22d0d6d065e2fb8a1c820317d41d9860f082a0b5c1cb839906a60d441a48acd07e20fcc35c84130202029c22f819702b12b3e15682b301492b360008023147d28761de8a1d08a612442264a1d8bee0ef41dd845307ea28742264ac986a60d2415f812502a52ade2fb8327057e0dc411b4aad863e0d4411a416389060f8c248816288bf123c22f4a1d943a192a4dbc305136d29de2018a76953b42f44aa4a7783ce08a253ac18f0326028251fc35306a228fc1cb835306a204040504a718aaa145a534c1df033d26de4db8d5909f233b24dbcd2f058e34041608d09136e2f9452fc06907ed296e17790b294af0dc40214a558ca613f2528c24d1605291e1bc86ee947f02a426580a093530da4028445f88be26a251ec36914791dc62fa8770947b0dac3ac47718a4e092427446b58d6a34fc3298d108d6b194432a8d168c63114435a863085c300ac170877103b528de2ef85e50a2d015e0108056946734d437c8d2c86af028c1ab80a48e5313a439484ec946311d469e47298b2e145a31dc75109450b1e16383058bea0c12273c49108a21ca4226449985d60aea219c63b0de50d3e17682ba858f0b1c24c84ef069e12145188d5f1a8219442f987f3100e10cc5288d3288671944277847513960f7428c83b50866139a518cfe109f228c4677865119cd28c627c84ef146217cc3f984e90a3233944e58ce6946313bc69f8d3109d217cc27585190fe6201c2b583df076a10e21a7c4851fc20d3c67a84f91acd253e26280a49017097481444999462253c24c86510ca634441fc8d4489331d3424c880a929f0b1c6ab480b858e28c46ab894f058e1d345188d571a5e17cc3f98d3d08ea272c28c880a94631d3403685f715e628b46ae434f80da17dc1a7857d08a21ad42e284a8933f0c6c15e496187fa0eea4a7c6511a79244e01684130a5a0fc240ac10519dd1ffe67e810519b91fbe2cb859f089d1216242894f1a990b1e1638d2f0e9a0ecc24444998a721fba244c5f50c1e2bcc432802d0a720474244849907e213a42cb841306b910ce2b584328fdf17d42f990c7077600b458f47e78caa10ea3ebcd3d0caa34523a6cd49020a33b22e8c10519e51216278899e874f29d469542c79a0224ac16385d1129e12146ac84ef09f21f5c27c8ce90fce0e9c3a6806b19ce195467043a787fa07841d347e789f213bc2f987f3100e0f7c1da84eb0ad610e4673474d87ee2f82242c4851ab10e9e1d380be890b13bc4a784f915a617dc2428ce909d213ac2db85290e991216036848508be11323ebc51909d2)) (q (ReplayFast.packedGroup 6 0x1f043e28fbf0392201c16c885102523f84229808100020aac55d41518bb60e440c68d3f15c61cfc2f681110c7619542b585e30322000c003806902a204ac15e851909ca0b0414d846d07b623b40328a79116e1a8c54843db8ad617a40c985ed03220fd4213842500b6082432081df0d12259421d880310023f4480383db033e2ca214dc39f073218fc433829b07a518fe2f6863e811717a42f683d50115023e0c9818f14ea023c051408b884e022a476c193032223b225bc193031e12dc4a988f900fa26f21edc3db15d2272457b43db92ca0f6a55cc4770eca3fbc21a4a978c2e260a05fc1930322016c02e81df07ea02fa540c5070ac919f62ed8193031a17b4251867d019924d630c86ef0ce719cc3214921831a06445b948df9502041454b48b78326063404080db07cd02060c9818d11be020445b8083118e02d446c48b7832606340c788bb016a22da040c18d031e0204058807f1269237e45f807f124122fe0c9818f11be020c45f4a79873e0e641d1839114f22aec1fe8ab8962f01bc0aa40dd8d5e0372465cb1711962e020ebc1f50c2e075a3dbc6550441061e3db8b4481bb061c06e4b7385de04a258bc8cb170e10045464ae38666160447e496b84b62dda4b2c96517222c5c5cd496588ee11fc5d9494b92a224e67e08810830f0e641d1806904a103764b285e90bb6064c0c68191030e037401280e102ce19f4340812902560bbc2a283b11f890a5e12b9004834b06340c88fd11f7e0f840e485190349037606e8ae916e62d0c12d8239031a063c14b8999043d0a5e06e8ae916e62d0c12d896517220e44494824d032606340c887c11fa23efc40881c505b2077c14b8a95025a14641ef88af807200dc45642978326064400888ae81bb09341cc83a3052e2dcc11c891b0ad6037418d896a924306340c7894b015e24e214bc453052e0942476c01f00b90bf61cc83a304a1061e2ed85ed12ca12840c383a307220a1412682390326063c1cc819104a20bf400a80a30756114c006903f15c62e445a18bb315d211fc131865312a2248447687c11fa20f7400f803515292b8e8168ae3103a2e6a81fc3a307220a142ed85ed09420e7c0c9839903222d9c5bb8b3916c62b743288b1704c6030400f892111da00d45455033875a41524b2c24d07320e8c42b825091cb274c47280b112c93f16126839907461804128860d05f92e561cf839907460e4412f82631671276e32989da962f11d423c8ae295333f141104a17933e088a4b3c47f07c1059e0c9818d02cd0fae2ed85ed07d6186425448f395a6145e0828aee80cb064c0c6806481bf0ebc06f409f892e0a12047c24d011e0ecc479809f0bd2178c4b38a1709d613b428b800d05a2049c15d4a17876615fc17e49679772041458b48cb942e2a641fe8b9480cb259c03288e9016a232a032c193031a0192126c39907460932816d02d15ee2b6412e847513ed40b623b881d13ee096c5a847d78326064400f87d68fab00b43ea4bc18c0e2f0206fc01d01bd40962cf8510a0272c6c5c1501185920aea807c6050c9140360e882baa00328ec0ee837700a13ff61fd90de9a5b11647f6436d86da34b251ac019131e0aa40dd472d8e5a1ccc2b78a349fef1c442ec8a289477076c15181dc92871cb44a18e790e610bfe3a182ff14753fce2ad856109d13ec62ab8fb09fcf0abc08145898c0e16227f1c37106d60afa7f0c01f02513f6e1d790ec9f8f0a9434448af803e016a10ec8ad11560874457434186e20d027ddc60d036d3ed67b482bc81ff134407f424580d609141174fb3848208040db43e985a20fa27cbc12502ad3da61a981ec9e7304940ab8f3386a6223a73cc50509d5295e26d84f693530c1c4d449e38bfa00244f140e9860e03a452b904c9c7f0aec15e83090735387e17b88b09bbb18543004d9b83ca035237ec2bb057a06e437e81ba84ef181420b86468417078481f40fd81fa082c210806284d309dc134426f8cc201e4193826f046d2e0e015812894e329c4275498f8032263a318c7ef0c6119e62618679170535be168860b0369357e17786f49a7f159429d82ef125634d64f787930259099616e802b1a660aea119c2650465139e01684e695432a847398e7909ea3612550cd351542362269ac4f909e63a52699c2df062204a2698c1531a5b0dcc15f423383de08ca68bc02703a924be166831f057108ce12082330bf617dc4974b3780562cda688c32f00ea08ba07fc2b301fd08ce120826504650fa61f482bc9a1713a40008609053114b61b882a700a1113e016852d028a04a21c4c5fb0712113a318c5550c610a6614c907899c3116421c430d860e0c34363429987a60a642754a6f8b720d723fcd079079e15543fc4411882229bc3214cdf9d6a098c7304b1589e22c5246ec1e111b9337612e903314a92f964a186cc963302744534aff95fe2c62595c3af1655101e01084068433188410c4a2d8cba28b2071c60301c52e8e3108ba2832f18740cb4149803a052241dc01310752bae03b8aea88a301dc22849138c2a244a20ac615082927ee30f89fa8d5f00ac3574bd7801e03b400e805e97ab0ebc01480de97a302ec2b5831b02de056a5e7c3ad1fed09a61348050979b1d9c4aa4bcb88e2112a5e4cd7100222fc25e2c1e317792f0e2668a9a925f06d449781b69323181c4c843c380d6) (ReplayFast.packedGroup 6 0x644001800702520adc0dd81b30c0e085a044c08301ba00ec47e818d031e064400c860d03760adc0448128811f195423b825b208206943e04089800e0552041c077010500d64c588d3006a2462041c03b123502060f081e5166100ee0c9818d07460e4435780890076009403980e1013e033a01dc03b0afe022201dc03b01122ee40c8818d0a3204ac016812d05de160c5d08521020a2c7201dc3a307221abc14180890bd2176c1cf8193031e0e642f181910076000449189210a8a020c41d8011001e143c12580c901022da45778ac316222cbc12d823b136224740898940810700ec2f480890d5e0e7c0c9818f0732178c1d1839101060a4c00a850f030e0e8c1cf820f07220a0c46f808f01022c4459781e10146096c57740a3831e06444c68919022624f2041c6af0112032404780830b062a8a047c58316fd020e0c6803b00060e8c1c886af050602240c789990105022e06d823b11b1020e0c68191000224841cf8193031e0e641d1839101022bbc561825b01b622b445d88c911ce24544788109020e16d41b3879902e90206082811680771abc01d80c880cb08ec11f403b8322063404182d91fc204a4003803b031a063c8548aa280771abc04481910bd2176c0c6808305b205c47f0812d0a8604a449583a307220a0c003808b11e6064c1cc85ed00762d8c55d825b01b6019447484270852184c047836511d6111c128808080cb064c1d1839105060644456800701160e7c1fa80650072028c10b88d280771abc04481910bd2176c0c6808305b205c47f0812d0a8604a449583a307220a0c003808b11e600ec1f083df08e611fc1fa8065080202fc0518bc680770b640c885e90bb606340b8808907460e443578283125604b42a18fe10252001c04586cf03261fd481880b101b600ec1fa80650802028c5b7825b038a00e445640b195820414554403b8fe21dcc3f6876901b600ec01e8301037e02dc05c85b306c605d414a82da81071abc044818d0322020c177892b12421f547f080b111e502fe2f683a30cb21864226868702be41ea058c3a307220a0c003808b0bd20e642f680b1084e10a43098365011e1964223825102ce01f45ca8aca81630e8c1c88283016201940a883cf017e10f430c8167172a25ac5a84167832606344724151873e0e641e240bf875e180422183ce8147184c302808f079d0196003808b075e019446583eb088e028c30040b18326063447a89d1015e25b2051c39f0732116c30382d680cb0e641d18065119629e4309808f04a201f2047c44302bd022e1d785e90326063c2f68293055629d40478427049a10f422181af15c2019430086131195020e1d183910d5e0a0c04483af0bd2176c0c9818d031e17b40c88171010601b414980a3001a4074047843d005a049c5b08b3d15c22a34213868b04b6019401a88ee81070bf40c885e90bb606340b883a307221abc1418089075e064c0c7808b15b22ac4058843d0892003480e8127150e036c46088e10106240a058c3af0d5e064c0c6807d088a003480e8127150e02c406d87b9120d022e0c885e90bb606340b8808901163f6a03ec193031a063c04083e7017e26b403e8948817f02bc059897881170e8c1c886af050602240c9818d031e00b400f812701162b7455a8a8b0162036c3dc88c111c2241c041843d1205022e0458af28163064c0c7894d11de01f44d9408b832606340c7825b129a25a447789b3016201f42918aba81131abc2ed818d031e178c06e80890b0a42a4859806f00d20b6404580bf01932d140828b00817f0e8c1c88283017e145c064810516d103262b5865510221ec44038851087611cc04080c7820a2b0205fc56b073e0e641d1839115a62c1455488110caa1ec44038851087611cc040408b974e04145874089975e044406e86af0ad60e7c0c9818d073217b41d18391032202245b18b39011618ec1418add08ee02fc21a8ab9100614647e88fbf025a04ac1ee82d9003e071c5458037007222ca05fc193031e114c04080a71569022e1c8839f07321abc1d18b3902222d8c0c68191004a04ac094851905b201bc0644089822203740c9818f0bda178c0a880250112022c55d80c7014d022e0448151004a195408883b10d5e15ac0c9818d07460e4404580e1019e003412b828508e619f4340843b20721804404831b0eba0af43db81b104762ca2045c06f02a10226045818d03220544012812905b204ac27285190caa04442b581930192000c03380bf0112238c06940898bda178c12b81c90f621fcc40383df10a20fd40448a7908b22e2a064c025032606340708297019d022e0a8802502220ec406e86af167e0324558806706fe061453a8a8701162cf2064c6af0222054401283b10ad60e8c1c8862d050a032403781668193095c32a8473019219f4340843b20720034300880906361d7415e87b7036208ec591462d831a00940c9806f01990f6e40188091f7e0a6e3ae89c682a303741d183910d5e0a0c57985db0722063469f8ae30e7e17b4088863b0caa0ec4357856b0bd20e7c0c9818f0bc606440a8815306360a6c491812d20de407416c83db0c8211dc81c825b0dbe2d645438ab10da622dc316846d14561c3a320cb3f0c7f24e482043db8caa064c3518b3f15762a4412d80db11dd0a6e32a8111031a063c2f681910a321a8c59f904104b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229a10bc2a305060e3410b46ad8d4a1be45db468b84761eda340c25d1fe1154623c865108b210da1ecc30707b2154447b80428923188c4f3445189221142178c9c105e20ddc5c1467d8c7617ca320c477103118f6865819e8c771fcc86383df0c63146458683ba8c5b048c0ad409b80ea29242c08975066a026c0ac45ed88ea3fac57e42c58fe6431c1ee82c5077115961fd8403187509862bf826109d9044629d81110ac9044e29c81128bd3208435b45e38be6176e2008a1084c317dc2bf807704c102ce0e280b30079176682c8d1a8227044c27645b389d215b409d458b89da098613084ea8b130bac3ac4567857a10fc021452d80ea145e85980e981d2280a075ca8f01d5142e39b86570d0913d600380010151139e84382a107160a2225bc5b9094d12ce1bc873e8917155c09a44898012002c42642db85b6299a236c2b31f8d05de1b081768893172c85f43198ace0c6438744458dce15642e08444888f12fc4b844458f8e176221ec53309d910d60ee8a3b142a0afc155c34906d601420c6c61700560bac301818d05561802154c019005e188c0ec89e7131e3eec1b882a8884b13fc09a43eb8bee17ec4d143e988ea097481c43e78d521d5c53d43e583923f043db42598a0e0962145c397071608d4117865b05150f8e0bc8128878b35ac0f28d768787078c5f543b7980a211460143a98aba28e21d2c4bf01490e8e43b8e171c8a13e46ba439f962a3abc27a8d948733273475b439387320e4c528848887333c3478f84f51b510e4e6d48a511b950e4611d8c96846f09cc36a861d046e233c0ec89c105c2060a0afc6230f661ae42dc8134825716e42cb84ff034604d40af89d6816f04ac0988561016d0e26012817902550e0669f853b0cda053c2764365847606821b1c615005a219408e8539122616e435c8571026907ee0fb81fb00a10a4632b829086bb12fc20b83ce868716fc1e784bf05250d062838298867f096c3814299853213a2192d02f03890c5e26084cd04790bf60828d6c807700ec37e42db80760fa2155c03b13c50a6601d8298855300ec5a5429580760d02134c03b04d10a4e01d87f884cf00ec2964261807618c212cc03b1a15093601d838881d300ec074424b807626a2123c03b146908fe01d84e683b700ec80041b3807626420d2c03b0785068e01d848a833300ec51641938076142a0c8c03b048d063e01d8266831b00ec4f4418780761ba20c1c03b0551010e01d804282e300ec1d4416d80760c9209dc03b0275059e01d81a282bf00ec1d2415180760e4a09ac03b06b9014601d8050822f296415e4113805a00ec2fa83f30b721ae42748771143504462fa802b05ee076c379863d062e1aec2af871281bb117406e81078006113206ec40908ba11341e7800714c103660398380819301bc0bf8b46818f17c446140bf825602de1858144816300ec009840f0a720fb41f885f5016241e408e83c1097e13fc53740b58a6a15e427640b18bea0f941e740938c1a024a053c01301bd028e0088588813f01cc4e1408fa19e2002045c45910a10226810895081070c6c11f408186620afa03fc65b133900ee356803a80fb07840cf403b807617a42ed818d0bda0edc357807d15622aa403f8abb0222031a03fc07d01062afc55a803b11fa0c6c047807f154901f601d807d00ff06340c78b1680fb020c04480dd007623f418d839f031a063c1d183910322027c051807d14fa2b5c56e86af04761954141820f15b2088c0f087bf1312257c49d8917130a401c2d6858b04b2042419f819880fb028c044808301ba00ec1cf8193031a060c0c7839907460e440c886af0506083c03e8a7316722a2c59281e101b6235c45c88a9118a234c468858b068616b4147826101b205d409a89b480fb0e8c044839f01461abc10783910506027c03e808301ba00ec47e831b0326064403f8b23150a023c12d80db1652234c456803901021034474407f8caa064c0c6818f0476088c3e287bf0ede401c0458a8704b623644b1894100fe05b2045c23b0bb6064c0c685ed0322036c0458085119a231c45588d1016a096c22988bf169200e4251840d096d028e03e8089073e064c1d18191003e004c476805b083e1abc108409f80fa022404180dd03260e8c1c88b6715d22cb4357823b05062d0c12d808b20062a545d58013083e23b203ec07b0112020c06e803b11fa0c6c0c985ed0bc60e8c1c8846d0d5e0a0c04f80a300fa11cc05b80a716ce2d0c54a80b11659029e22c80a6816f064c5b08b3d151a2c9c058c25b0115029e1d1839f041e064c0538b23150a2c9412d80db11d5029e1cf819307320e8c1c880a716722a2c0f080db11a9029e11d84b281470e8c1cf820f0bc617b403d846d01ba29f456b8ad915ba2ba4570823b03c211644c3409f8106022401d818d031e028c56b8add15d22b8411d8459013e1f5a051c191031a020c00f812b00760e8c1c886af0506178c2f6807b08da03742ed818f00fa128c1f188ed013f000c0aa40898d5e022404180dd007623f42f48193031a063c2f685e307460e440c8809f003e3f8400888ed00b6082409582d907ea3ec40ef8425056e04440dd9061014e028c0568283066601f456840a3958e064c0c688f301a6095c5a681c30f62431c5d788b51715027e01d818d031e055404180dd007623f41cf818d0746) (ReplayFast.packedGroup 6 0x2144a0838515ea01ac4b4849b15ce24d41fb8af912d62522345c1e112a50e164b1896d1612096c1c28949010a297c4a0438592d2126c573838503c240c40e2408592da2c244a68adf129e2b9c22c868b12762bd411d895f0936008c4a480850ede2612345c971126a2be44b68b0904b61a2a4afc96d1612253456f894f08b211dc4af899b12e1257e4a68adf12da2c2423b894f100620047e88fe907c20ef428c84ef12bd1a2e4a68adf129e11644b68b0915ce17d432a823b0d1627dc3e2847710aa126a4b6c9630bf225b44a4837f128225d44b889858f8a1e9c4a68adf15ce25e632a88238476208a4bac94d15be17e41bf8941129e11648638807077a13bc49d8af510a215ac51384eb14b925c649d8af492db25b424d896995ca04144b4496d95ce25ae0f08953070b253c1fe894d15be1fd43f5838511f60eec27e851909de13542748a5c92d3044c52e4965801e246a4b1c93515f1257e27484d714b9254e81887a9116d25361308a5d020a2b924a4cc5f0c06315a4a0cccd0c06331249ac02b05d624d249ec1a10582126249dc5f700ea2adc1794939804e077249ac5f510c9248e01280d685570c3c155492180a63f82021c3110085247e184830f05750c2e18583110575247680c881092370ebc4f246e18df21a9437049198a4235fa24ac4950269245e0f28fd4920f281c05c446988d20f32482ce210c163c9a481c6551e1123a62b981348cdf22ec24e83048a97152c33748af83ca3f9201acb9d0c8500ce01a88af11d200cc48f48d192062344682490399be096c12f8e768d9b15b409a46c78d8e1b342af8b88889f00b422781308bcf10040f288250bcd1fde0f0863c8e271a6c14e46b38b7e1aca124c2f70fed057e2cb824902bd1a4e34989ec8de700b430585f505de27ec15d85430de611ec164871291fb079c0cf48f98bee24d2437c6a510dd23de3288ff491570fec455427d8c3a09f2064c5d70191057e017815e91eb0ca469842478c1a091a3bdc6530ef503162e380c48f7f007c3df46df8d4e1b7a2d0c6030b410e5e0138396891f00b424748f38ca62d52223c599088d23c61d78b9891df00447d946b1863e1ac2203c011080d086601082189177127445d46d58b321b52476c65313b923ae38286030d8a0d545a745c18de6170437748e780a206441018092825f00ac175812e86bb18541ae48e58ab204d228ac61b0a29238e265846f08d6025483c48e19a0208ec63a48df8b7e170434648d98476345246bca311aad1e2639b87888a5716fc09a852b094123464688d20899f155c267813491ab156c09448d39b5609746ca48d184ba343a467c6551531230e067849f118523360828c4a919713c47fe45618ac204ba464c1051afd231e4848e42915b08ec45648c59a7a347c22c8c749187123409a4435a03215321e2c7250b761c821cfc36b008500e601c839f07890cf6177866d0a760cf4461434f869e0bb4310843491870aec27684e905621bd4309872e85e701d4197875b0ace08d20bbc02d075a0bbc336861f02ee1802171c2f305c60142460c2cb059e0142375c00f179d1b062c08a49109e0ccc85986c115561c8c1ba86570dd60bfa45fc8bd1c820e0472a86a51ca6395c2c08a49109e0ccc58390b30d822aac391853505ce195c3a148bd820a35e238ac71513050f6619783d8917700a456248b98fd61ea43f18fbf116f071c45acfff033d072e151837103960a12459c02f0c4607620d9c02b036522b67ea8fc10d010d76206835c91570f743e88fd114ad0f0e00183418c120d021cfc1e103ce362a062c3ad075e0314251421d9442385a01ccbf707862fa201bc035007200dc10e4399873e0e6476e44d186a62c62159c4d1056641ec30886a0915300ac175886490b704ec1e7458f858622f40f1858f10b521de1fd86d08de3078c31e42b1857e1bcc3788619067909d600082f70a19083e38285f70bf609d432482b1041d219621a82ba909b15d42eb85d309da16fc5e540dd890603721b7c6f30dde0dbc48241dd9476077450a82aa908b0e744d085fb0bee0fac1588648907701cc0cc48218a7200b4406c0b709d11fe628181348faf1a9441088bc8f8f17dc36547c38bea1b2a35ec4c1099e033a35dc5f50de61af415d463187f618c44ad435d8c0a0fc41f7835d0c0a1aea058c02301611efe2948141025d168e22485a30f6d1ee6811846300da17dc22647b788921f641a6c34d03d91ece3338f688f3300940c2450d825e143437947718fb609423b4c2bb057a0c6c16c863e8bdf009c5d1427d84fa17bc1ba81dc8e8f0fec53d471b8d2214be094852f02891bf62528aad0d211ba60288191040606da373cf910dbf1aa47d742dd85ba404236bc5e510191ae632887468cf7194436b416d82de1f0a077c06702f203bc028816d144503be033826d01de03822e2c4ed09d20fcc35c85b90b2e092409a41778c3e0fcc37a85c506de19ec38d40e781ce40d40bb424b8692092a36ac5b9097e04d2369c5630e1d1aee2df8292882b1814009841501560f244c985550b3e16fc1ae81348b431c145a785a10d8d14fe1d68ddc83070da40dd81b90612060a247c53f091e0fb21cbc26b03a90e2e1c583970505142e30c850a8b870cc41ecc2bd07b20afa230c57f08c61174230807709fe04d435785c30d851abe0ad8155069a)) (q (ReplayFast.packedGroup 6 0x387a184c0130c3e103c01183f10d2614f4149420f8c260eac382845b041e403c1c68309061e170437788f901c61c543a0420d8a8608340bb49558bca11ba334c521080225143348ab286bb00b41ae495380320b6a4a7c47f04c60c92465c5211195251e34a89cf1565249e00882da91cb078427b882d1f7e401c437c1c71ffe01f2220c60708811ed616e82eb093214dc15f4697a17a17aa185c30b0d2e19aa3c7c02b137d173e55985cf033d14de0f980210f1e0e7c0ea41d783ae0e7c3da45318c2e22a20b0cfd11f7e0f7c0b081c68a2f01c428b44198a6e14c429386090a0e204420c81348ecf2f343e740c392aa1d9c06147bd83460fb22e2c539005a1712301c2eb14cd14fe301853e8f770eb43de4755939611d43aa456f8a4221ba20ec56f1cf1095620e825486770cec45b433d867a13b2314c021069d16f630c87370c52157c241418588ea09742de40bd804e06140c381fb00261eec0288d17062202f2381c7970e0614640b7870090b70cc433647f990ea3a7a0b1c4e502c51e0649387811ec211dc7a1478188fe11e479747258b6e2392245c5b7091505fe0bf80ce8ddb08ec39246398a5204d22dec401204e030a176c2ed0c4200ac432442b8c7210aa241c6ed0f021bd2218c02d0a720fb408e84090b7a1fe427440dd8812120c06e844d08611b1660c8c4b03c630221e6c503079910c62fb83ce879b15fc13084ed10b610c21c2c3cd07a613041c24495882e0f2a243c487092911360008003089a17ec1f745158ba6175428841318ada28ba05fc0bf026112de28a84b7023912e62128711072a0c4c25c44258f86251c36241ab804a06aa081c4ed09d215e4212409580261d12024c2af099602540248102928f0d5439848d986a20942438c01310e1018600f8060916f15543fc4841997a08ec7204833802e246a137c26f00a120463048b350b3623fa234c13509f611a4302842888d3005c281846889f7140c27d463f8bbe17942888419881241e41e58001083116b618989a0883312fc4f64255883204d2127c24f04aa2102083c3cb07a6130408342a5a17e01bc25280cf054a3f2a19dc419079d0c7632a825b07ca204431f87d306761ec41b088070fce16b418e415f8c4613a40af84ec853740c414d424d80ee15fc126423f80ee08fa412c659075e28323f7c76710911b362ba86cc8fab1a9c6f347bf9e1a04146d447539d5e1d460828d948e5b238463788d919ed1c9612e8fc30d011c7e0f781f100a11c7620688ba8dcf0ef486687e505823f3450b460f88ce005c84545b3a0f240941e744038a421d921fbc6a50dcd0f4677b81051b4d0e162fb875109420e142d984ea870b1fbc2ae8134811b16fc067403d811a0e1456d803d12bd057e017815e878f22d42a6435b905a13f48039031116d083617783d0811b0234313819506b61aac307820d0bf224ec65183f7080631d4014909500260f1c5ef8c871176079c8058ccb0f522952201c3f71276328c0468403197219544af845183c6096c3d643f786b61a9c66883f71979100e49d8ca306b602341068261197a1a9c49a8c9703c6096c3d6865319a21144665408d880624d40468c9687ef16041fb466b91fa20cc4a2420d926a0832185c1e708021d4c4a2420d992e19ac185820d0de11bf60e486f388e6035203cc0790b1519ce2fb832d0e3d0c2e185866b992e3314302808d19510c2e64b82d903c632c415d830b05821fcc0cf87a31f7e071412b893b0dfa328c12d8c74880733143028ca886b719cc3928ccc86171e9c3d888b6811b02344a7422b85b22ef2106c2c1109e3342046c03d070a06546628725199a0ecc115808d17be007c64384f906b60b643df82bf05761ca41a4851905ae0c2c1068d330626437c1fa80630c9605e407f435b8e4a33340468bdf0806321c27c803d070a0b0c00f8195198a0ecc31e81df06b6000c33587290a32437c1fa8061027e047c4a3466b9fe6108c03046339fe61ca2201c5f50d4a333c668853b0cda0bbc276871d0de90d6e2fb826106b624ec65c8b6d1946206427b891d08e63efc63a81c901ab095c252408d807a0e140f0808d09de13a428c88fb0167254c3fa408d87fa00f41c281e10e5900f64a7803d17be007c0468cb107f61c941d986270c1e00f45ef8011199a321c27c87d104c22b5465c847718e902361ea8962807b1c9466681e5080600f43d887ab0fe6431c3ee89550d2a18d42778cbd0df213a43188ccf0a6e32c201ec40303ca1c941d986270c1e33340618c8701aa1b4466787e30de63f443b5882519621ffc01e86330cd602cc04643d18faa0f4458f47258e4a258e115894f990e041465e4725929e32f4392895f926a325a4a7c6ab010a253c7fe84f3190d253e49a8c9709ae1aac0428a1d129b078c4a4c3fb0e5b22e41dd4725943a1aac042872383c6254c45c87f50c6119ce5648ccc8457044c65840bd800e000c030805b017a0a9411544d18bee19ca1cbc2bf0e4a1c8c32b89e0865b1cb41aa832c83ef000c199884f15d6160c2688158830f07dc1cb4059830e0c9c02c43f786660fda4a0c4eb057a3ccc0ac435b86661604392835b02b123c613088f08f2f11fc3cb88f2921f1464487419980ee0662351ca2b11fe14642b586a290370414642449b8bf2206a1fbc4eb09da0afc79c82bc870b33143038c90810b) (ReplayFast.packedGroup 6 0xf9a316c1f70c5a279c7568a15878e1fcc4ad84d7129918b607781f70c59072e0e58a118a2e0212503c06f1001267e160899f1f7127ee35489f7906220b47e690071045279e11d886b1789072e08281ca90e303bc0fb81fd18891bae2b58a888397296c0e5453f88b221c429f90c7144d072e0fe81ca8847078c41741cb839603bc04284dd0846195442782c113ee25e43758bf713ce2ff24fbcdb31b72279e80b86a90efd108e2118bec89bb137404241cb83fa02140fb806f09ba072a4f1c475066903be29680ee864b097423a832481df0cb4077490b86fe168a36ec655084211d426f890a8a471e644bc40ef81de0a96042879912f202120aec179054903be0ae80ef03fa31320d1c51905b21a420aec0ef02ba07f4505415d81de02140d1852303fa244c082865500de42cc0ae8bd912de0bbc5fd86dd17f9244e0828bec8a4707dc08281fd17e5068e077808500de041429183ad005200340d1801a8a4707f45f841a3866601bc0bc89130fb242a42b98091034606aa26ec07b12f1108623a825d0a450cd627b8ffb1fa213741f0430789b613847f641cb866a320a0aec23b066611640ae40ef810a42cc4278307003a01bc0bc82e712f203bc3be80ed0842072c06644239b2e1bac63e415d8a7e21c42b5876f02ba0562210c0ed066601bc5eb8423084205e43ec8489074242a24bcc333109e01bc0bc8a1306a642a24b7d0b3109e0c1c17380ee90e31f143d3897890270ff4615476b8ca2031c438463b8c7607843b541bf85b20afc15d831b058206fc7e7434783be0d1a373c6e712de14fa400c3ab1025142e34d850a8a7f195467088011012401c3ae8822872f0f54332847f050e0a34445433597e617046d7409b866a01d41d8858101362c1a042c085109e42cc16082d9072e1bc46a94397a1660b6442782c1065a1bc47bd81f7109e0b0485982d90de23d7c1cb86550a7e278c7a089e71f290e5e296884f058242cc16c86f113c9026e04d839693d3067c81d81c28d2714b476b884f05821a4c03485c103fa312a4f2c1051b3918b60828dbe86b3195c39b8359052116c61d585b08c4f283c0ad40858c5a0cb43a690b305b20cb4042853f0c4d100e20186a90ead189e29689e91db114fe23b831c810b42cc16c884f065a0ccc296862713ca195c4fb8ed90caa3cdc819853f010a296439b896b1f1127de85989e505b2189c4f4865513ee27ec4f3d03313ce02124fdc9e71e8d27de32b853f13db04146da49eb820a365a4f4c52d0d81279629690b305b20cb44f28ed913c63e124f2d0b305b214b44f249e78d4e24724f2c6c113c604146ed49e388f20c724ebc1051b451b060828d9e8c5b0cb44eb43978c5a0032196cb070b021b04199832d072d27760828d9893b304146e149d783ee3d5c0fb81051b8120de23c88368fa311d432887d08c770ff431d49d185760afc160831b033e407c11249cf8caa08924dec61b0b89253e7f2894f0f62146440384ed0ad61ae24d8cf050d4a3c1a4c8c9b10d711cce26184a28e4326444de42918e6e195c148859b8e42166c39949cd8d4e3dd24e4c1e31ef50f1e0f187a70f620f1a4e3c6050795270612d81e31381270e3528ede93831da481482c1207926f632a886e8d8b06f40f086c4936b1aa43538d6484d309a411849b385b20b0431e49b1a0ae3f924d7c66717c5027685f809d089107f642781fd2165160e23f86c9135107de03b8583075e07dc8598333001a04840ad416d8ca611fc3cb816d067d26b61fe82c493531f143d889a8935718ac7e7486f8f621f144e3476b8f4e1ec4437407d80fa00fa10fc23b043d01f63b587a300f9087e12d892b0cda0b0418d81a1203e087a4d4c653138d268e12e86530f592576329825d12b9259601189648d27194c65d823b0d2606824cdc01f12c920ae23a882a9333286415f4991900e1f9a4c6c3fb0fa1262e12b8b369313095c4c3c49914d22cda2f6c4010bd92616198864c90ab11d442a46e78caa08ec22c86e6818f11d40634975859625c616f82ba92db194443847558a0e19e236ec6a90eae2cca36dc6dd0db61d524b5c6a5123925a614d86a509f9258e14d84fc818f031c2778678921b08ec486495f8dda08ec16c808312191c3e3878a5306260aea47cc7f3100e146a475c6f903ce18d2459c4770ffd21c623a85f31ff61fcc4ec485587f619543e8c3dd0fa21fc42778805135e13aa3ddc3ab0c12414a3c3cd3305ad16ee12c83c310e1120e2dd84828b7b16f427441fd85b207f22a1c467079d10ce3fe8764881b005c5e7420f882a103410743d78be6431c40b86951ff60f5c7ec417785de150c4fd843302ed06fe0df819e8167078c059436f8cda0bbc1b7466f8cde40ca35dc4db07750836106854305de1aec0bb40b387f611d405983dc8e8311d43c340e981d202022e6c1e50b2914f616c853c8687004c01185cd081e0d0c1f7422b8456020a38ac1e1105d1a4e80f901a8cf313ac274856b0a3223da20cc419145512d622c885480d701ac25a45c1801e1eea2c8c45908f914f616086f088b7078c1ad40e9a0c6002c074441183c622e423e434787ea2f5a041c2bb057e0b0404142e38b223f3a0fec2c10fed07e638286050c4200bc4d58347082207f429e81f905c6064c4754347805e27ac4598679068d0b8e31082e300a2291c3ac43f18c42))) (q (q (ReplayFast.packedGroup 6 0x381235dc64f025501e603c86bb0ddb057c36ec6c51c651aee45e86ba8db301cc7ef468f87f61a3c3cd46bb8cb204ac720407980f21aec362c1051ae50efe20083be8d771a4c03c46b992560bbc01281791a661c6a359c10517911a4e0fb862d820a36022d5c4f30f91162e5a081aa80f339040af8df91c8238a42bf84ed0a3213ac27780770b1601e42d5862d0d26393467f85831c0d1a4e35986b91c3a382c349895a8d73160c5d846b39ffa33e2316c0770afe13b428c807909d609840fb838511fe11844a0844b063611cc2df83e106761fd47e88381206218b47268cff0f2e381a316c4f706a20d1c7d088af182116ae2bf84ed0a3213ac27785550d66386431685ab18151ace2aa857f09da146427584ef1ffa386a316c57f09d60ec448545558afe13ac276855500ee140c230862c870b118c00b83cd070a1ee2312c6250c011a4e3f9886e8d1f2c4c3e4467b8bce13da316c48708950cf629d833c8b8b1ae423c825f17a223ca2d7c45912ad165e11d82228b1b38242c3c0831dd914e603385990b3a203a042c6551db1013e02785870109013e29c84ed09d2165c29c808500520eb485f83890282013c3de458782f220822bdc8450c92247c028457389f234b22aec7ef0f9d106620c8e3c8227077c81540b1840240aa042cff9010a02c4089808486c73b543298f72810b3fe4042412b8afe01dc2c54085937a04ac042815f865a38f2042c53902be04ac0428e8d01063dca042c53902be04ac1b180851a890d8e29c85c50bf6057c0958363065a0bcc7478f651daa194c4e045478d4a3dda293c6d30c890216683808519f5085e8438217012511767cb82be823b19547594113823a044a1f6c1df0b290d462938d6882570d44095811d85b60b4400882bd023a053c410412b86a202c421681138a7200b42748729146e157422e83ec8163044c0168539003202c4276812b05310d4619683508a7f195475d435186a23572293c6a51acd0d461b18351137a149c29e8547023a15ac72c853f1c21151e29e811d0ad6151c0f189c113223bc22a3c53d1f363b9429fc3db0d7114f632a86511de1149e2e284dd8bf60bca25bcef30d4a3bd223ecfa708631a947d444198ca239621a8c3c706a1062e197807503161ac45074351896e0d42204c25f0dfd0d461c0836306a210242188e7d083218241a28a2b0a0e149c25c4409823a0d442bc840886a304742b585c50c3611f429c84e909de34b464d8d0d0bf600b41d6885705e6199c1a88dff1cda02dc0b7814f057a0b0453b8c1d04be19ea268c65b05e510262e2861b08fa14e4274811d0b2e15ac0168ffb08e60fb41d48135081239f2218cea70d4a3aa2095c12b09fe10c405f44c58caa30c225bc539160d12be00a82da8677004c19d415d804a057222ec539096d0f3600b83cc884b17d4212420f8a0e20420fcc1f9041d041e22e81068913184426842b1856213b20bbc61502ed058e2cb816287ef1b3c1fb40798cc201e2240c4c10d65037622e80dc85570a8c15540c5898a0312041c195010500de1fa803684eb188413a447d8ca23a8a1a8c363078e3a62145c2d706a20a2a179d0b905e60dc43ad43ff865223021e3c62311510d1e3528e5c868b15c473c432587d61a1c2598682863b1a9c72d42a58d4a3912115c2d90639072e46082ba838705bc7f0413f81063902077cc8506fe2fda041c32d03960a94042813f010603bc0e1865503c602cc7c2896f1979070e04180ef010a145c09f8edb038625bc65041c3810a145c09f83c7218e16440e140ef810a04fc0778f7d09ba25bc65d40b3847608ac4fb4083827e194423a808303c602cc12e880b064a268c1a287b10f5e1d2c34787f3100e3f343bb83dd13fe1f9c112867107fe161c2d4831b0db219b45df85248167020c05980850a2e04fc0e1c5231d5d020e32880850a2e04fc0778ed7038604fc07780850a2e3b5c0418cbb04ba11d40ef86c517ae0fd44358778810704fc07780850a2e3b5c328823b0dda0b6404189f6854b072c09f80ef010a02b40fb8f5517522e941528347196a1e64780894d07f60f1c3f990c712b60f7423e85470b5e12bc2c68480868f04fc07781f71eaa021428b89e71d950a9609f80ef03ee3d540f180850a2e3b2c32981c283970cb40e5421198ca1a9463141cb839604fc077808521660b6442782c1066601bc0bc87d9215215cc7b4896f0de23df20fec6bd02b9072e196813f01de072c12e884f21660b0416c81fd03c627a20fec6931e69072e042813f04220eb4042806f027e145c427833302f21f640fe81530ae61ecc61341c384ba274416c81cb0385084628b8ebe83971eac80389a51052067a09fca11054a04fa0a4c7e30d7613da09fc1cb027e052410881f7010a03bc85981fd068e0b645ee8c290dba25bc62c4347804a0f54037884f21660ccc21f817905820b6417387d9215218f42b9857b06a6077c2028051103642fc079896f17ae122435e84a082930524108c84f0a7a42ca0a4c13f01de05247588a5b0caa27ec78d414981de14fc4f2413f839618b41a381f7027e28540fe8c32827f0f1c3f980ef010a07dc50a8ca706fe04fc52d8f06827f06f42908a7b07c20fd4239814917ae04fc4fe8210868f03bc0fb8cb7068e296c7b1434790e203bc0fb8ecd010a0d1c4b78f60868f1aa432989a3068e) (ReplayFast.packedGroup 6 0x8760ae8e5883f71aa479540498092265a064c53d06c501c62dc80c8809b013402cc07104e20bac59b87e9201a17ec1878058809b0f1c026408d82ba2422026c08d043a1bec2f7806f004e05e417082f707e2013412481fb1242150406784a108be12fc2c2835706990876037870905d6087440f88a88b1716642c2458981da003c02d4555820a36ea2a5c54b09ed0d3e3548f52811b009c1a78073132e0bac0bc808d0e110fde1fb8f928a5f2dd477345278a4e191a284c6a91f59012630e8048809b0134170427f8c121422024c073092e09fc024809e830f061c02845098a120f2a25dc5df0bca14421c4c4bb071107661fd83fd1889012601380d1009207621cdc15b073605521a6c17900de1f641a68154817f174c2ee8545017d05763a5832d02b910861c08e2e82bb19940ae874b080b013c718426584ca1c22106c807106d05de0bb820c87d7188c17585891fc62d92170c621004e05e417b824905c214ba1dbc58b09490bc6728815d85e2003404d83eb0aaa0574178800d1c3642e4175828b21720bac33c84ef05ce0b641798a03065e24ec03a847507620d1416788c10a021afc1db901d00d610144a081530af204643ef813501fa392a1dbc5fb08ea0f54680842104c6253c3bc81df07ea0ff432483b68aab0034178855180e20ec47ef832f140605e421f87d902a615c47b48353031e24c21f5c5511c790576178800d01360574178800d07d615543aa828b80ea0cbc501843f051515563f0800c87d70fac71e415d85e200341ea855502b9160e22c8bac8833198420c4575826a105c26583ca8ad3156421244198c12141c47f8a2b0262041c2ba863885e3231c720800d0aa214b420c832f0a5a041433682f10ad20cd471e456988ea35ca0aec071065e24ec3cc817902ba054c2ce8fb48aa30f64006416d8c26191a006c16d065a0032219c29b0e421fd4219400d9cb205b4196800c890f1a94706427587fa19f2006c00d1c2108ae02380cc83470ea428081410a521c2c2b4404587621b6402281a2831b14ec17b83f10f0a09d2048c5010dc900360b6832d001a02440b6822b1bfe06343fe83e8845700340b6822b1152185c71188551c9d0246006816d0122099419683b106fe02742b583e91bfd112622c8c90812305b4006822b0121108660080b787fa1f42048c679004a0ec40bc90bf00de108405b851909ca272c3ec84490fe20c6c0488fcd01c2095c4e7442187620ffe00d90be85fb0ef41f0845308e6112a0afcafb089500360b6800d02bd02761d8809c84cb05e4175826509320afc129818707fe0b5a006c00d02da10844cd82fc884300344cd81a302d90036006815f02d900360b6822b001a1bb40fb857f09da14640c64397949a1e5a17ec0770afe13b44a0851906361e5c680400d876201cc7ef8045004a0ec4039801b001901161d8857f008a172a13ac53b04e9068e1d8857f013b168c2754045813a05ac36180450a52121a0b6c16d118d06364358dfe82db05b470286530456385c0c682fd085a22bc6fa825d034633f41cb8667191e0f6c2a841a388ea1b543f887af1396068c7db42fd82da38cc0fb8e4882db0bf4115818d0d26007c405816d0842194423a86d50b06203c3b145838fe2041448c89ca82db1bac67c816d0b051a4e34986c486df07dc1b742f18d52397a10ec179011b007c7f089ef0282011c0468544809b007c17b892d07e2188410e8a3b009a0bc40bc8288843b0bdc1f8804d1fc10636463871b043a1b740c686951022302234ac7b9031a11d41fe87ff175a1fc422c87731f9a20144088c8f104233f20c6c875182611d432983fd0ffe1fb47f48e4911561a54727818d1cb91ee623a87090daa1fc43d789cb0ffe14646008bbb0d211b567e688050fce15ac3ec831b0666273c12e8dfe843b08ac10e45839bde1b542c146eb8dd6296c71146eb9c461b5437588f68dbb1ee436e4763820a22ac6bb46d59c2e1484710467b8d4a19ea115c22b0ec60cb472c44cb89961b540d54819804e2b523b1c22b1c862424115c22b0ec638141968e108ec708ac17e438d8a32275205ec5bb07561264175825305ae0e341ce8763017a0a2220dc98b1f9d08ae115838108350fa623a87e710063efc1f4862b1f6d106e115832d0836397c3aa832d08ea194c1a388188a1b188401582f70a76143220dc3eb02be08ae20d822b1c82202c43845c59f9a20142e2487180260eac00f90bf084310840b6c2ef0cda296c18d8dff02da340a210c1051ad610846bf422b90e222bc20d8df508ea392429190b3045633f2457c8751c9121c620d880b10230414408486b8b06340a410c0690b8920465f48d6b030a35dc2108d7f101f296c1b744218a4210844358d809017041443a8d808e130bac0bc869104ca404a20dc3eb083638ca357c6a71c71106e1f586c482bb0eac2d1817900de1abc3db83cb0bbe117c0ae40358c12179420d870b00691c163538e5c86df184c1b7892b0cda1c24382893e87d70fac3dcc1f70f723602094c02502f20aec348812905962c6a1f5c3d5085a01dc095857f0aaa1bb427584ed11fe01e42818461089616fc254813b09860cf41f547ef88fe2cea1c2c06d07091bb612688a880f301e437647bd8c9e0bca334c1e50cd101e635d80788f73041472447b389c635fa35dc6bb0e9722f4720471b85fa)) (q (ReplayFast.packedGroup 6 0x5d617881750cb210b4075804f00ae065a0bac175033f026c72b417580ae03ac1c082f1009e05d4138819f134e01e406d8e0f0c821a8c243419f9c2205d406d8e3c832f267403c41759bda37cc32a86a302e903ae02780eb1c51053e216807881d703ac70484d105e103ae027806500ae0e040278e2904360ec472b8657029e18445068175032e03ac0fb8270832f07dc71d86a51c7105d632a80db0c8237f43528dfa829f013c03c84770caa036c6f7898d1bed03ae27e829b1bf1036e32a8477086502f61a38e5e80af036c02b80eb00560bac0a78e27017a186c432414f80ae03ac02783d681d7015c1ab40db89a60d3405ec0570492015c046406585e20d8a02bc0db07020d3406d832d01d6019405e86ed029e349c6b18d450dce02dc5f3805718f1053e0278d3681d70d3406d8065017a067c0cb821b0d6a198c54b802b11521264439820f058223841a88782817b01943f08d1480cb0d3403240bb8bca0ea4237827e817313a439782b080cb019406d832d017a086c454814f049a14643bf80b905d60afc18d8f730eca1fb43f890071f9a262411240b984be11fc3bd879712ce0c6c3f882bd0ee63f343bb82c1017202ec4ed8671097a0a7c2da836702ea08ec3e8879d0cd603aa05ec0db065a1f840a78519017a3bc20a7c2eb057e13b40a78700817b019423f80db065a1bb43f080c90a6202f475d8ed5131a3b9205ec06512ce1fb480380db05d60afc19484990582094c3f085310dda02f420d875503ce261a19ac6a50c8101961a6806485c301a451f885e80cb065c06d804f0fc23d3402783b10a620bac24c82bf05820c6c1708f4500ca199c47e8c4085c31e947e688f31d9101967648cb304be019437f419f8dda036a0cbc32d01b7065c6a4834d033e065c06d83350fc200ac1758f8f05c23b8219ac19f032e261476c864d1f09067e19a81978ff20bb40cb8875020a37aa0cbc19f0fc2065c1a7840307d70d343bf434f869a065c29087e10d521b3c0cf870b0d2a27620cbc34d0d520d3c43a83eb032e3d321a7c8a90c46137443a8ec8833f0d340cf8d49033e036c1a7840903ee00ac1758f8f05c3219430b82bf1f060c6c1708a0088270f6476f4409833e07dc1b0c3d91dc10d3e0cf8335878e3cda170c79511e5067e1a682ed05c2036c0fb8409066a177410d86eb033d0cd61768335020a379219ac47f0ca60cd445583610d520d3a1b0c25f0ca611fc2a786950a961dd428e80b9017621a41b087c6881307dc08283d91b490d3e2988f9e866b1e5c26f840885c30bb40fb83eb069e0b8410d8b8f033d0b861f587e113d5065e43c840881b70d343b180db032e346c78a8f0f05d619340408eae832f036c0cb88751a4d065e17687630826036c43a82e1032e07ec78484770a7e0cd2170c76301b6104c43a81fb0fc2032417086cd1e0d0b8606482e11e49104e06d87630826346c78a85c3069a3c3a2e1c5c30c9a3aba209c0db03ee1ee2170c7570fdd073e7ad86a51eb1036e3b182e1039e036a0f3c5df05ad073e1a68d490c521b54209802100260eac3968f5705d624d4549887516a6126415f82c1063601943be8cbc81b70d3417087630fc2203c43a8d5105da21d45bc8ee11f1e073c629802b10e6330406d8692839f0f54146853104be11fc3888c551eba3e0c01582eb0db6079c43289d3039e2652326c65304be11fc326831b0e05203e170880b83ee3e2a209c4131f091fe643a87de8fd31aa47d4472d802600847ed46d5802600841d590b48bbb1aa46b442e1869a0b821f8c1051bc10b8617682e085ef1a9c77942e18fc21d8c2ee872d05c21ad46b082f71a850b8636a83f11ed611dc19a887505c11b567778ed308fe1b523efc10519e91c2e385877f90ea0322396caff0e5a1aa429085f30fe6235c1f0472d95fe1cb43bf47d184be1dec05c80bb0ce221a42da83670f8f211c0ba472d8d521484396477f95fe1aa4290870b944a17cc3f9870a8e5b289434a8f668bbb17740de87f91f5117763e386a90fc217743bf802b10661cb449e47c78fc21d8c0fb81050d5212ac2f987f30fde376a170c2e10a1113162628c488ec70d343b1419780560bac0cb47b9820a36b23c2c10519151de61768f3c8ec70fac390c9ed1e6d1c6e12b82391a210fae3f083ea8e2321e47e7427184e23822385ced11da61fbc76546fb918a26da375cd630ca634622e2c7730b8902160428f56823b047478146e58a6a0cea2eec5dd1a291b7632a8ef28dab0b8436a469384761a4a36ac65106691b3623b83348d9304145f0469588fe1b242a7452596d61492349c47f04be241c4ed4679880223aa332c64f04e908de015865b046d18e601590a08bdf005c1a045df873a0a222eec6531aad05760ae8d7a8b972c0c695418d804e063440c45a38ad602722b4c3b1141914be1078600897309d462344ab895614ba107c50709d2141c2fa820f0ad212e21aac6090a0e23fc5158443166a0f2c4a183550aae0e5438887c6892b110c24a86cc8b3b42f4424453d8d522732250c6a51f0d10be35486a71e9d106e766866b1849013643a804c87e319545be419f89fa1ea4326849906360b040cf81df08350f5e1a6836382ba38aa1abc2f1069b1874454431d8d520c72187d00907ae431c19a842f144d0bde4f182e189be138447b42718caa38da124c15d1c85) (ReplayFast.packedGroup 6 0x2e419a84331d7613e46d244338d5612dc5b686070bd21bdc2198c2b0d26028c1048ebb055a1f2c33e443396da17cc8638440866b09841c08b6d0c0e0ec421884fd12c610cc31f42618702181c35583350022120416481a704c2111638789a114510986308804f0c920ea413043358c0e0ec4308860107022db43558425017200ec1608335096e17cc27b87f3088a13bc27485190b5a0f7c0b083f505b21a542bd44458d562db425b85f3218e18dc41386b70dee1114615844184ea11046ca44458c0e1a4c1048712888317ac75d43358d56049a0b6cb6d01720ec42228663088205b40088489099e31fc19a8c82899f32a434b8bde89131a9466d444581722db43558381088a004424080d3193a12dc63e869717b512063088607084a0af415d832905be0c64028869b0e26191c2b1870e888b02e4355812719451096166885e8633069c101885f00a105b605c8ca30c0e1aac5b683b1024e198c22090bf01720cec41884f712c63f347df88ed18ed049e303803b0172049c069c2cd16da02e40278425146e034c394870f02da0c6421340d38c0e0ec4308860105920b3405c83a90abe122432186490d3619dc33a81df04123f9c0698050884b0b345b684eb09d215e42b885190b5a05b41fa84cf02760f7c0d58fd1067613da0b6c607076218443008b6d0172122442286430c9215ec34986770cea12c40ef80d386da0ca4069842506764062093c60700760b24166804f0762049c02882030d3606dc389816d210e1c1c39484450d1212042608745084d11b634f82030c95119634c84170c850fde306801f0cd50d3e00888ef00760b24028432780a20c9c35a433597b202dc6444319803e249c00886071782082405182cd04a2170c389838106310b863038a42853b097453382d105b20af47db831b1fad095612e89ab19b9091632c8a40824709b423680d2823b094453581b681730054034811d0172183414c84fb007613fc16682c902461b7c1b6832902b615e412a85430269048e00a860d00760b24166829909fe13ec35183f6823b01a400a893b065e1ac442190b9048a08bc1b8805081730cb41d886670172005457682db07620e0485f82e10d4618c4091857f0239048e03484ed0c1e048c0b58154823b12dc0278b6d023a16f414e411d809e3aac75c8ead023a3adc19a8d0e853b365c7628c231d82366c76342618c220a743248699084d02e600a82db0172246c036834f0afe0984307803b08ca05ac16484f511ea064236cc36b0dbd0d3e00a860d069e0a62093c2e90d2902e600a80b921662bb40938b068dab036c4d889628c630054303803b05921ba205cc0150172181c01d82cd05921a8c37446258d4a3caa307ca7109d9119e33186248173005405c806707623f7a05cc04f0172005416d838108ce3d2a061c58908f21e040618c3c88cf2d7419d85f312c61fcc8638d270c62354a0b2c32b0d6902e619683b108ce0594306801500760b3416484670dbe0ec41bf86d9053202e416d833b04362db4299c60d0a661e846ac453384362db4306803b05820a6427782db06761e846a987d71ab5119e00a860d00760b24166829909fe13ec23383f780a2064404982af0c1e0fdc29a810288cf06f410d86d50db22db43068015053213fc01d838f06da29ac049823905ce0afc69a831b0a3214d411183f70f82119c541433b86a2036c1eb40b985d202e4299833b08ce22da36fc051032202c236dc60d00760b0414c84ef05b6013c7a886db0dbb1a947a946db8f4228cc2f446d987021b5410d8b6d009e005416d860d00760b0414c84ef1ea23d243eb8f4082cb028c0b2801f17a51b5600a860d00760b3416486a311cd1ad617382be8d470b9c34ac329057d1a4e00882090ee2028a247cf790b223e7a0c9c48f032519c600e8fd28cd7004410480a3083e1f6c0e6805e8ca31d1463943b7892e027c06c8367076d1936430871311b118fe85f8d568c5342fc6b445df80320d020fec17900520eb445d849d03f917567e88fbf0dfa1ffa2e1c1b70fb6073402d453f8a7e240c75645bd8be6431c27b8fd104ea18c4614459b824605522c4c47708f23bea117c241036e0a8c11744838baa16dc241453b8a7616f22bbc73908dd152e22c8a4b0115151e75684751d6914e629c8275185a25b461245399d5a25b475a452f8ca2287a28ececb0f4234e2265c459007912f60c881b6890f18643c4446f8b361c9a140c281030203321acc7370cae29641ac81ba88d319145e1864888c709745c644338eba40c44764425838e071416c825706f91086324831900c508d63538f9c827301d43ad832f04ae08d411c813888371a9c7a842f785ee3b82204c6a71f4d101601490948807013c31f43f7809e11a21ebc5471ef102e605c82ba879b41746e04385885a09c21b3c5e509950d8e027838486af1b747bb434f88c60f321a3c6df07ed0d0e00e8588864b0ebc36c4309801e14e2158c04f06110a2e6fa804d809a015a13fc6110649089632d83b10c1201fc3dd852e81d703ac680420d841a26a2107c6090685045e199811683cf19642bb41978aee01e20bac611104903ae3a580eb02ea065c2838a490809065e0278175032e015c6f88e2d0262380c210804f03ee389432a8968832f05d4202413180ae0a2a083c3b10c12141c47f8601020e04c421287251455)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec20184a7206e0fcc20588e908b9048604580850242048c626415189f21d9a091c3b302ae42cc16c808b04c20a72090c1570666022c04282cd02a204847578f111e163bdc78081850cf63c3c1488f128243055c85982d9024601a419980150116021416482cd10e609841738121032201440ad80930ad6077c15781c70b2a422c3d88453100e10e40e7415182ae022c0428c350a460952091c08b02ae048c1d9808521660b6452d8151053b04b41c98766825b3dfc7c08dc90d4a04b20a8cc5118762fd462986a502a1048e045808504c2048c7888f0b1dee30d433d8f12824709840ab808b010a25e4091825484c3296c0ab41238116021400c8123039e1472091c01902ae42cc16c808b04c23b5c79a81231a8d09860f287cf0f621fcc4038f370a3610046a686ad1a9d09560458c27186a30ec621812317c508be19788da8447103c1e489f30b66167c4aa4217820a2fca10ac6a71bd105267df814883fb1a9c6b341d98022037a0c7cbe10b9a33aa0c5c08b1db1008e011877c82af0fc40ab416f87261d7a0b6c06f03f9058e164885282af022c7c541518d2e31320a6c4f90f9215940968c4a8267181c1648207037104b679a86971e15048e00c860d01a5040e3538cd881a723e443740c38a2a05341e940b9911e229c1e9409598e20414636408b809e02e42128095011624ec26882f3065e280c03a818b09ba42e43278661087e0b440b7836d05b201441a78241045e344400c81a704ae063c1538125070213a439484ef075207243238fbf09ee0f5c1a887d308ee030a04ac33314921604583888f08b9022e21280b9012a034c04540c9863235ba045c0c9009e3b0c04580110e8a249c064804f1726025405c83810205022e21289430192013c5c980950172048c27582150ad6022c7558ebd193e365c2b98ec48117048c275856b084a250c10a80c9009e2e4c04a80b9009e3d1c0278ef907021b742f988071e62022c65841238192013c76180c9009e2e4c04a80b90702048c08182d10ed234ba081c04f020634ba091c025013a05e40b1880c8207013c43783db12c6431c65986dd07ae152c77e4095884a02e430680190532223c04a857f00ee3f6c2cd84ec812b03240278b93003202e41c08103012a0fdc36d8ec28207183400c829909fe0b6c1c0870f0076109405c888f037a1e4c081860d003200ec16482990a06109409641038c1a013c1d8812308cd0326064860d00320a6428181030afe01dc23084ed079e04ec225410382660324306801900760b2421280b90532223c27f850305b6013c1d881bd16da054476783810e1e119c0b684ed020615ac20b83cf08a6132421c864b1006077c1018fbf038e014416c869482a304cc064801905b60e0425b8151012a2db468a86411d9d0546064860d00320a6427f82db07021c3c09984b716da00ec1648425017206f4091864d0126077c101805106522662091c60d00320a6427f85030076109402783b10246047409a838f0d3a1cfc85f82170d1212fc0a883ce826703243068019053213fc16d83810e1e00ec16484250172223c281804f076206f4099879302ae119c096c16d0206105c1e784c90c96080c028836d05ce04b20b6c0190c1a00ec164829909fe140c21284e50a6a117409a8329082e11b4028413396da0e04064801905b602e404a83f70265055e064860d00320a6427f82db07021c3c01d82c9084a02e44478503037a05b432686110126080c028836d0652055c2bc8465026905b65b683810192006416d83b1217e04ce19d85328247175c0a689f48193109405c80c901a715fc03b84eb109a223c0aa857f09d613b4095865900ee013c022812514ce183c51b83c10952112a064c13301923ba40698ebb0172249c7678ee71946204c2c140d3884a02e409980c907023ba41688a670c16048a064c04f076206f41c080d30c1607640b680c908ce0b443b482bd06520c6c53382d905b6249c14e8975063235bc11c82230f8231742ea8d5683b3034c29f829d1e3a05b606980b905a2182c5338381084a048e09189430d8d048e16882bd0652182c4938a6705b6109402783b10c22250c186821500a20c64280869b1ade191c84384270bae13043c6868881a70e0406980b902660d5c79481231ede0f5c12a4123824617cc4b690c7100e152c669412399b2031c7d540d382660d5c1c080d3017210941d88f1f02da0cec04e90bf004a05e450985790ae200444068329122a14a409a812300a2049e164897081a70e040698481024d048e2468122826702e402786ab026604ac2bf80770cb209820b6c0b90be6258c863880702da00443a2867d07f610c20b6c5f3100e431c13a867d07f607642a58bdc826705b43558b6d02660e0425b8ecf0c823acc19a8d1500221d12099c6ab02da2db405c8381088204cc0088745067617cc4b190c7100e10ca099c6ab07620cd435283d70912123c7cf8c6b01b61f8c1fd81e5026618a2220c3810d5605b45b686d5088200443a28d1e88832db431284f71e2e3c842f38c3688671bec218c6510a9634ea19ac2750cfa0fec62b416d8d5602e402783b10c0e05b42bf8077048a0986275860f109a28dc1e0844b008a12a20b6c6ab16da05b41c08261066a004421884b70a7110c6218843304aa3c72219c5f3100e431c2a584b8866b181c01d82c10702) (ReplayFast.packedGroup 6 0x2740bc817f0ad601c42b8880d09ca14a409a83670d7a0f2c0b0818b03c200f44568fa282c3058401e418b87ae08441f486dd187d06161968799000a01940bfca0700de009404e817900e215c440684e50a5204d4461848d06ce1af42588923079612cc2fa85f70d0505f62168005037a01e40f3806482cf020c00280650cae269c3dd853a82cb257c6564163801a384a0b0c8e5121a319a0abc1e3178a18ac44f4151800a386a07bc26d0d3a03dc15a412d820a3dea091c0150172182c0c882d50dbd037606e89f3081e064a090c029093a035a08ec60b05a6081c0da40b1832202c414240e98a320582061c06901da007424f817e81730814531408b8566018a040c067126501060828cae806704b46254005800a07dc0ab400582ae00141988af102ae001432f86b1066211bc020803301021d0c4c083c48103055c42d80048067197c3588331006603a415e82c9035e09a2020c375010100ce32f83310d6211bc33f83f904620b2412080c300a1001600286c1000a062a016c015097900160ab886d02ae00b4019800504c205940018015216625e416c80410a7a33747b34041a1660b640828ddb04ba07243d785c519d900de11482be800b181c1708123000a0104090813302ce028a019c11d02ae00b40198bc1059a0984091860702c600dc2fd8150806f028c10480110c0e0614293869315362f0c07d84208067055c0b28a9f002a00640008003005a09840918607011642cc427833302a2189c16c82c9035a069c2fd83730a4e014425882670d3e25e4092817d0232129c1f98f5708c607243d88807218e1fcc05c8033006e109c18181590ad61f9c2ec85cb077622cc242416582ae2a7c016813304c2048c0a885fb030a059402841858c0e080c0db82ad0a4d048e170800502662a7c0c2812300a10616308860704061c4c34d86d30c8d059e303835906560e7c0c8850b02cd0486309860705c2195c39b800b000a00240208a5902662a7c19582b700a2413c37782030d361564323908d0d0500b6016811d90da055a016c02d0c1a022c08e839904c2055c76c8121020a36846ce8da312021f5a08ec11d1b82022c08e81051ead054685983331616045a08ec261005a05440c2818f002219542fc849b0cce047426586a914a21d7a0c2c02d04c205440c780110caa18340ab8195030a13dc4b1885d0bee42cc08b849b05b21cd46928d231f7a34720c7c65502ae17e4859884f05b206c485f8105031d061635486a712090546130802d030a004432a808b0c1a055c2fc90b309360b640a8866709960e4c1de87eb053635220c2c261005a19540ab860d0bf217dc04581952166213c08b82d903621cd485f8151072606140e38acd0ece31420e3c6a5123a1b846a341859f021d9c62941519e263c444b58d1a805b055c016884e82470cac0614041800a00ea016c157059a0b2401680410227059436f40c38cae15da020c0c30d820102061c11315fe010401682c102ae296c0ab90b305b2004404580c3020a048c6ef8db509ee3efc2908cdd07ce071c371862f1ba9030e85982d9075a088c202811d0d5224746a980c31ab1047608e89631ab504763538fa48227044c0ab82cd05920544819804121660b644eb8105079a36846ce856f1b2d044e0ab82cd0592054432b9033008200b400890b3022e0b6439c8051040202c44bc801f0472073402f83f502260474090c105079904764a58d431a8234a42b78d3a822719544a5810519ca0f9c67940c387261f5a042c177195d01060458f57023a055c85982d90116021401682c9059a030c08986df00d20e3c1b983750b820e6c08b856b0bfe3f743be80411ff63b6c75f847f1a25044e0458ed902ae42cc16c808b059a04842ca88d90225030e08e815721660b64199802d05920b3404581850dbe01a4174837306ea056c08b856b0bfe3f743be804113863b72020c01108c6030c0e482390f6240ac403804103a621420c2c08b02ae061476e86a514b63b7a0c2c11d011600b4250815721660b6416482cd0116048402882e91f1104860588239210e073433880c2823b055c85982d90116021401682c9059a195c0a881170e6a1ce436f8051016225e411c811d1dba3b5c3708ede823b252c7bd8d4d0dc2353a016c11d02420054016815721660b6410b83cd039e079435381851b8907962ca84fd03be07943ae81b71baa09546ce418580d236846f18dd7030a245c6db87af179e171467841cf82ae42cc16c801505920b3432b8151022e048c0e7425584721a0210bc1050059073e39c819107da06da0a8c291056e121a090c02d024227740ab802d0242085c16690b305b2073c57f81051b8a05446df41cf86660a444bc8105079a339c09189628243055c016812120662bfc36090b305b2041452d8979031f048c4b1818e82471aa43ea4121805a0474091812082a31a9c2e6412195fe055c85982d9020a296c0904123823a055c199802d059a0a4409181051b42365c6d186691b39048e0ab90b305b2195408281219ba607943e785950f6210bc26f85da823b00b40828bf8805b048442b802c8187118c1f240b9984e313c5f185c50f5e4052016c15721660b6404581bd189a00b405c8f591eaa36f40a88f0081733c3465e84590aba3dea016c333216640cc1d682cd0032030c05c8a5b080a04741c78229005a)) (q (ReplayFast.packedGroup 6 0x3660828bfa80fb01b403e83af06fe036427b8fbf11ca03c47db8bfb020a313a06cc3b3013e114c0b7407d80e617cc3f980d901be01f416c81791fc21a44023851915f606aa03ec4f71f7e17cc3f981c904ae05e425280e108e6011c1c4406d81b617ca022cc7112be352a01fc1fd1aa100f604480bd012200f4022807d03ee0ebc01f87a710de35242ee8667125623745f3403f80da07dc3f9876d218e05440f083fd135a23ec01f89610cb21354231820b022a37820a8c1f702a2266c0c5c10517fd05464cd81f718a901f60448091017a01f401e4117875e027c0f384530822312a03ec045075e0dfc0fb807d1bc10116022863b03ee0ebc06d886f032500f604480bd012200f40e6811701b6057a08bc1f701b621bc63c40dba18e1fcc03b857f09da13ac28c84ef05f900f608b81510f4e20f40af804503ee0ebc01e8cc903ce036c0bfc7e91985036e002836e807b078c45c803d01b5057e3e287a71045054608b804503ee05440e3895f02af37940828f8e80fb01f40828c5482a3431c0398659013e0b1422983fb077a0ebc0f384db1f05045e0fb83b302a2057c0ab87f300ee045a0afc7a70f8a21bc4118c7882af0d1c0e181051aa2087c661415183ee01140028156822f15fc276860f0a320f040af40d9800a0ecc00d8324817b001404881f7085a0ebc04481bd05e201e432c8197017a03ac178809f08a6196403983af01b217cc4d680eb06fe1d7c60784f917d1036617883b301d6027c22980d90b3211c43af85d7074623c40c540bd800a07dc05e815101d50246048811701063db20a4c3fb02921532087c459060d042e0418de081e320b480381be817f020c7c54091822e020c6f08089022e024405f40db87f6078c80b863507760b04590407d83c20ff445c83bb0216043c03e40bf8106073a048c0db010602fc07886e701060ecc002817f00de0ec47ef801b0122335a0e1c2151ba1055e0a88346820331543538c6881b7020c06d81cf1bc1036e041815708fa20b4803800501b625b4373867d06b6074c1fa81df03f635646768d531aae31d408081c283f7020c0ab847d04ea1b9c1d881fb17f20dfc64341fb8106055c23e835b03be19f41fa882d200e074c13a86e712da0ec40fd837f18c107ee662803d199a332c0e1c2c309f217a43088bb482af070c27e829b0702055c3a641c381060e042048083000a0544177892b0cda354412982c10636096c23b82d704160cfc18881c31899058618e82a51c8d045e0448161022e07ec002874a83f7001417880eb037a0ec40fd81970cca301c7ee809083f700141d880eb04ea293c606837f0891045e0b08005011207ec08b8e33000a1b1208bc00505e23904729830f1caa045c72b41fb82c2022400285f3100e431c13a8e37076203ac2a58c0d06fe32420d7c00505e203ac4b7897883371abc7194161800a22fa044c035011205820c2c1fb1e290586002818501d502260b08035035e080412d800501d61da4160820b010600140968de101120414626819b108104b60418de1138204b2100c00501d61da41608083025619641b18089047633420f2ca7f1a8d074e0f188b50869058601a80d31e0600140758d1f1df2020c06d87b91e29034e01a80d30e4234bc4b1800501d6020c3b482c102c217bc7a883810db905860418089047632ca069c03502c2034c4b1800501d6020c0da40d3800a03ac04181cd002e06d406981cf820a3e2a069cdd1042a034c6e341cd800a03ac04181b50ed20b04044823b038f1e1466141b58fbe3542069c60901a506c61c08350835f001407580831ab9064e3338be682c3001407580831eda02fe06d8d5c806b00d405f819302c106b60418cac834f020c78a41939e1a063e04187b882fb0c24061858482c70b642a64161800a02fc01a8e17000a288205fc03502c602fc3cc816082cb1aa4635416182c20594053817102fa04141db890d0e2a2fea0bec105190d05c604187e882cb029c65e808318aa0edc0f088ad1f1d058650383ab010601c6012817900e102fe3cc8163075600d40b083ab140e00940bc852300e302fc3db80710b09058e50386b882af00140a841178cae1cdc08b4151925619b4012817906921e1a04ec7051c9100d60a88381006a01140b180831dfe0274078c34507620dfc0338975004a05e440685190a6a14a40a2813507c603c416c81ab052e038204ec16301063bfc0b1817102ae020c1d8806f068a059404e8179034615ac2bc813502fa03d411d81ab01c211cc12b88cf1e1105fe2d183e882cb00141ff4157810602742b5817d0476055c0b28f1882fb329c1f48caa82c7086c002816302e200941d8837f00ce0d140bc880d0a6a14a409a80f1118505c600283b107fe02460378345013a05e42bc80910177007409a80f5118500d647f85070c1202ec0418171020e17ec32c8355006a12520b8c083043605c451588ff037a05f43048507068a14a42db857482fb18241d8846682e3020c0bf40bb800a0ec40be806502fe0f0c30482590a0e17bc2dd88ff145610744d38b350e561c5c38c82bf057a049416580bb02e2230c24684b1052a1a220bfc5ef02fd054602281508317036424b809f0ada11c426385e50d3209fc3944161885a00140de807900ca1814122415182c205440c2c0831e4505861c08799030a281c037832d004a) (ReplayFast.packedGroup 6 0x3b82011c045000a008c01f8023008a063c30d80450046134400280eb00ce380432a8034810b001471080831e55019e0118045000a021470a4023808a008c05f8066811b020c79f40678046036c022402380460114002861b0c32184430e85fb00ce02341798e0e811b0014009865500f1019e01180450c3204140418dea807b17c401e8b528047186c022802309ba019c041855480cf0014701806d000a195471281f71c61008e02280050046186c308861d0a42019c04683fb0e8e437c3f684ef200e1f740598095070a01e2059d01703c60b0431a86f70f85025602280051cae001404a409d8106025628b80ea811b1844022806709a20234002808303ee381c32a8e34811b04146ec40678c22011429086a90f36004c0828066810b0114002861b0c2218740a7404b800a380c0418ec8808b00e4082861d1b1900e630e8e928047186c30c86110c3a008c0028aa1007201146c48d871b16138c6c940458c3a008c00281051d2500e6002803880470114011804b020a02140468091827e3922046c61b0c3218440418f83058613e42c789b91e7902160828e4501063e42025c04b1afa020c6f4404b8c361864308804b1b9235d46e78db103c61be41fd86350b9e20fc160903102c60aea025c61b0c321844278804b1ae21ecc6bb404b8c22020c0258dd880cf13446ce404b89e2186c30c81e3009625246dc404b83c6020c30d894707f636ea022cda90046041401fc1a71c2d008e30e8023007336140828e728047187430886190c3600a4011861d0c3600a45508039020a3a5201cc6190c2218740828e9705163a4435286f9058608b443b402994ca3a02011cd911b12362c4658d92803704147484017820a2faa009c08d002601b400b809d01aa258c00d823f01aa008c014895d102900a64b286c88047006c06a823f020a008c4868cee8047013c04a401b81aa258c1d6801b0046035408288e517c1006e06a8c75020a16bc6734017811a01b400b809d075a0dfc06a810511ca2fe200bc06d011a004c1d68017006200a400d84fd0f5200e411f81050926264c01f8423121a375201fc0ef1912267c80b4039802e006c01c8423121a04142d78dc314da36fa01cc017003613f43d4808303a6256412e8cc514da335a00dc083003500a6046801300da005c01484fd0eba1ea4411806d009e32f2014c06d00520234027803f0926264c022823b00720fbc03980df0096034412b89c90121011611f804f000a32fc65d825d1082400a01fc06d00520234041804f07aa021411d815f007212d47ae40398106013c30a861b1f0604dc7c7401b89b61aa400d815f021e431c1de80390776114c2498bd507ea113201cc1771ef1006e027817702fd005e1d98005075a006c2024013811a01b404e8013017a005c0598039020a338c4bd8bee8073005c0598067043604145f7817903c21eb412b812111a5005e1d68023081a035400b8105007e00140de835d007100fe08287ad04b633b2009c06d011a02740228013007e08ec41a80b38106013c078403f808a06b4009c013082a02cc11d803f084625f453f403f8476105404186a9007e036430480dd07920ac422985090bba08347bc403f882a020c027861b041e04b401f40b380261054041804f0166206c228809481b31a9c0418235026e3eaa059c04f020605fc30f820e808b011406c81e1016601140d640d9810630e2022c045022a03640f080d512ba20bc55e40d9800a020c0808117121a036208ac045022a0354211895d157903560bb8170808b0354094804f008a07840ab882f0f5a096c04a4157800a020c35381711f4e07e47cc4045800a020c08084fd0eba04145f0804517b104060278165020207e462d41298e3a054438e81e1025220bc40d4151820a2fda06ac0d5010627046ae40d5893a045409480d512fd04a63a48170822f04145ec41158106062a009c013075a101204ec06d013a0232078c177030902f61d68022813b020c0278f8a810b02140bf408d80da027405e823f011902f6002823f009e092204ec0bd013a0236002808c81c3001410e409d817a0014075806d11760fd4078809d000a1f242798d78813b0ecc00280eb093a22ec1d686a9022e04541bf809d01c240cc2e483051191027607588bb1096155c24e804f013a0584819823d062e10aa08bc0eb009e0eb40cd8e3d1c7617243374115800a112407588bb07ea0ee43f2880509c22142078c06d017a03c400280eb075a101400b8a2081e300140b680ea81c3001431640db800a390205ec06d000a013c720406d80da00f40418f4a813f03b42d3409184762292036c03d00d901f620d8f3e80db001471440458476254201ec03d017a0244044807d00da17cc1d780db11ca258c0228115135d01164b1882d200e074c2f980db075e07940f38045012a243440a406d80fa022405e803d012201b427b8fbf105a401c1d788e503a6027c03d837f01e2045c08280e0822f0ebc1bf8c4f1f6e0b6409440f1875e079c0a88116813f07dc04f80f1121a055a078c09f09ee3efc0fb8cc3020a03c47db8c88813f20b480381d311ca17cc3b781f7075e027c0f384530ebe05bc11d8087021a37620b7c3af1976054608280ee81c303c47db8bfa80fb022401e809100fa038208ac99b0d9103862f980db03ee258c0da407d811202f401e807d0121))) (q (q (ReplayFast.packedGroup 6 0xec40888d09075a002c2ff83af0bfa15142db815b01f6237c054c0eb111621f40578884814b03b40c080a513de03342ad8fe0813f002400580a901da027c1408081811e17e400781910dbe02040dd409f815203e404f83af075a02a407c845f08e603b405685f90bfe023c0d28005076204441d5800f00f6095c06280b1014a0de41b589ef0a5604ec25684bf09862f5c0b982090fb208e42b580e7022604541fd8e71119e398208ace7f119e398a089ce89119e399a073c89710f622644488883053e16d407340b18bf217fc04781a50762044405840a98bf217fc04781a5000a0ec408883ad075e342408980a9051a0a1c075888b1cda097c75140a98226023c1d885f900160ebc2fe800f022a04ac091802d03221b7c094820903760d4c08b84830b1602a2095c3ad0bfe0ebc2fe82f50e7a1bd4346868511be1cca094c08f0bf2003c0c8879f0dbd045e08a808f0bf2002c007811703221b7c0dd835302b1045e17a873d02f60df208ac113011e0ec408885f90bfe069400585fd071603ec36f837906ee0bd437a854102b60ec400583af0b0a05ac0a94113811e17e454f811281f717e42ff808f034a0ec4088838b0db1032e1ba80cb13de050417c40cb86f60dd47f040c5875a002c1d78377018a032c2e38929074a128a04fc3ad075e027c14640f981da06aa075c0eb1cfe11e474240eb88fe11dc74640e3850e0eb41d7828d1a120eac73888d10b12222a06dc2f11be103361d88009075a002c06789ef0b7e1512061c0070b29030600387ac8177001c28f408186a60202052c00900160dc41b980cc811f023c1d8811110720ec40888e93011f001c06180eb0bfe0bcc05e8013011e346400380130bfe0bcc1d58ebb0bfe0bcc05d80a5000e0ec42ff82f300263b62052c0070bfe0bcc15d80a505b2004c1d881490d9a0bdc5a980e31dc9029600380130229023e0038013018617fc17983af011e029476784770177001c0098128814b001c06d408f800e17fc1798013018602f468c8007018617fc1798013017a0ebc76a8007002617fc17983b1075a048400380c3002602f405d85ff05e60eb41d7808f051a222c1318ef0811f001c06185ff05e6004c05e80bb0762002c2fe800f011e1a3434380c108a62b3c08b82f7014a2d4a060c007076200240608a0907ea0bdc5a987fb014b1cf4460408f800e030c2ff82f3002602f41d883ad075e17f40478453097e249450484a30a322d4c39d8d5e811f001c1d683af01861b5c0478013017a17fc17983b10016003c05280a901f603e406283a102b60ca446082f7022f1b3476c408f800e0b042ff82f300262dc406180bd01d60ec41d58239022a045c04781290ea6001c23b81a108aa115c3d187a7200e3f44403882d0eca0f7421d8b530a92137c2d486cf0a4904a61d883ad024327ac75f408f800e02f40098115022e0eb404784771d91023e0038013017a023c08a4117817a346208ac3af1da9023e0038239011e10da061c0bb013f002c04f40bb8bfe0bcc1d8811100160ebc7f18115073a10fc1418285066605f48518fe3076204442ff82f3073a0a0c14280c3087e002c0b581470176050c1a182ab1c7d04567f185ff05e60ec4088800f022a0a0c028832102d2159c040411580120eac00583af001e0a8c07c82a100be029483784c70b4a11aa088c5f90bfa101c026410186021d8409e838703d1010e02b87b5078e0e9c02b804305ca00ac17689bf02023522021c2ed000e0bac1e383a700ae00ac4df86031ab204046a78be31a8e33a435284010bc61a5c35685191a36077c0978093131e010c59b4101820217440038521020a2f842f18cea821f001c2f94103800e13da080c0570c0626d2071c0e30b42217c427873081e30cb46ae40ef85b242e206ed0b91366280a06dc0131a290366301805681ab052c15f40d18222188406840d386560c8c38f40d1880e143205fc0070d1d02f6002808301d5012e0258e6281671c2402b409d85d60c84024c2cd057100de18883150371001e04e80370092001c750805904661ac416e826e806f012405980370c9e04e2059c0050d76001a024c0b3000e012403340b3869a001c0fb84aa813b07dc003c0b3000e027405e86551cd102f604e8e8a81670fac003c52d000d02760038005010609c404ac0050139001e0038ea1006e001472b81e116da193c04a8257038a1eac80389df047208ba04acb6d0c9e1d6a003cb5f16da08dc5af8b6d04e6187432780590466001c113893704fa0144121831f0461022641c8e92806f1ef401b8049800a01240fb808304e101c64898c26809337845b6864f020a04ac7c5403780e2022401b84ab0c3a012402b8095126a101a04acc61006f01c41a6807101660254327805703e6004416e82190382419c54f8037126a06e415b8536816702240388049012a20ec0268011132d0256615865318b9024600c899681130fac038ce6900ce1954745406790723a840cc8e9280b3016402b40359842131401a404583c6078462d4035802630c2011c035020a008c0fb8de08047019c01180450c3618642fe84d1000a0ecc04480eb035e01bc400879900e102260418da51b8e1954044406780ce186c02280051ae2020c6dd4067820a00d201fc6a90d4e3a9201cc1051b2500d601c880b000a024430d80230766020c26e8b7901a6) (ReplayFast.packedGroup 6 0x3540d8805d0eba23cc4ed831b04720afc0e8809281ab11d42a7882b0a5e1fcc2b5845309da0e344b9402d80f602c402b860d00da003400483b101aa03c416e836304be198c1eb80fb0c020b940e8802c81ab01ec058800900ae0064306806b053213fc3da814500560bac5c180d5035102c603d808f804e042a03dc0cf000e0032036c00d00da001c74d406d825a023c306801900120ec4058807b00760b3406b89bb00da1c7c59b40b1825a023c306801901f200ec14c82c109de02c46638b9706c635540768f6081630bb401a811d172e0d8c07880ed1ede02c47b8411d99aa02c4669408f825a03e400682f1023a023c04090071f9a048c66540f9867a03e40968035025504b605f832d1e4904ae352832d1f5503e61968fac801b0024096800d025e03e400280cf006a0024176812b0d4a3ba2095c0091dd503e6004812b025a003409780f9003200147738e691a2a265c76785ed026103e600280091cd20024773847f01f204c63da8c2a825f002405f8eb2825b002405f8eb3017e0024096813105da04bc3528eea825f02fc004812b025a04c40978ee7011e1f740ca82ed00ae04dc41d906705fe00247758ecf0cf220ac2978c2b0ad6114c27584ed0ce61b9209bc0091dd904c609780091dd104be00480351d6504b600481271cd104ae0048ee282530fec05690c70da102fe094811702520cb47cc832d0c060bb47d48fa70d4a02fa094c0cf0012001400382f10e463b8a093c00500121632064c0c9183d048e1b2882901c504765cb8056819b03342a383dc822f099402b410b81ae1264175870902f234cc129818681af0ca455740bd831a02f2000c0030002035a083c003045503f6135827b00a103de745883b1d41016e11d805a81df001c3738c9680eb013c741400980b2002407e80f7140642e416082d90aa203c402e87a92062041a004c00900b203f40278a0321720b0416c86f11e810026077805901fa280c16087f7010600140278551026231040048074820f068438d81c881fb0164002819e81ef0f6402c80051c6e03dc02c80050aa204c207bc03500b2020c07b8f090c76312400487231eca01d60d1832f00ea280c85c834512820b3c17385790c4e230409a811901f903de179804f173d017623b87f510121d943fe805c81cf282c61a40e1820a037602c800502ba042c02c40ab8496060a04dce79083a14145f240598136016411982eb125e02aa02cc059013720e404d8e9281a3116405040cf865a3a8204dc09b1d4103260058c98807b134c01e40bd81a2015a021c0f1008502ce35380e68157049c193407f9c4e0014740406d8512139c0f7809280d70e741ca825110c501960828a0717d5012e08e832901920b6a022c0190706184c30682cd053201442818203036e0ab413b81350af210f201ac035078616c42ef80b2806b0cb475083c30c12141c12c804f037a001401a81f7017a020c0b38065148a16ec10985ef068223fc274841d166a1cac38c824f008a0f2c47181ff088e033c07b8181024a072a022c48b0d7a049415f4035800a06f402780351c62001c02585bb1406310416081e121720b64002863d1c6100d6035806d006a16ec624403580da0114036806b037a141c055875518ce01fc01a406d8c12141c08381170fea13ac2218a2b121e0f2a022c06d00d606f42dd804501ba00d2036c06b000a16ec609406b81c2048c0f0850709d213ac28c81170fea0f7c1fa89c708a601ac221810680d7045c404850709d615ac027806d01ba01ac76a412383c2182428380071456146418580dd1dc903862838609022e1fd4275856b101200141d580e109d214644a283df1c9e0fd412289c71c7a114c0354117822e16ec00381230d1630c403f841918ce1d546244123800e001407082251c21045e54086090a0e13a459a89751fee1b2c1678942822b24e402b40a189e21a9c04c401387f60282003c0070025044e003815e8223001c22d406d800e01b2019c00700650426003859c8203001c0a640fb800e0b8a07cc007077d03b6003864081d7001c54e40e7800e0c3a071c0070b2d0336003867c8197001c2d740c5800e1f2205cc00711c902c600387d6815f001c67040ad800e4022054c0071f9102960038fce8143001c1f3409f800e1e6a04cc0070ebd025e00384fc811f001c4164081800e20c2035c00708710176003843a80b7001c1104009801201aa02ac3911cd1014e00385aa806f00243334031800e1e0a005c37f0013003c03d80310bf20eac00483b10222023c0ca80050016081401b88590172214c02d80970132144c5508313110221fc44e88871146164c2a981090201002e2fc85ff011e069400283b102220eac005800f0062027c02a8123005a064436f8129010208240dd833707160d4c38685131542028444688931112228c029835f051e062443f405582f6027c1d883ad019602a402e808f000a0ec4088809f014a34242fc85ff034a00241d583ad075e17f400782e713de24847f088d5036e01542a280990ba6143c15f80fb0d1a038c075889511360ed445040a9813e02944f882e713dd017604780050762044404f80a51a120eb400585ff075e17f402e89ef06e20dd41b480a9051a1a1426184a30b72056a054c3ad0bfe0ebc2fe868d0151017604f8009001e02b40a0855700b902b64f8808f000a)) (q (ReplayFast.packedGroup 6 0x3a2c00b8011124e00fc74e810f218e0094503878b007500964938e9d119604145038d84802f0004004808f1d1600e460b800b140e00f2007c017006e005c503800100123a2c0078017001600e401e80310192009473d4031924e00c201ecc931cde009649380d11d39007e11d8046801f005c5038003000200240268e8b00b200e40128e6b1bfa2d6c5ab80c91cf61164007801e80633a7405989f8804b000c01c86a9009a002400b800b000200946468003009a37bc0658e8a804b00e4004801700161aa47508059109e0b0402a8030802f000c01c8009004a013400b40258072002400087091d16305c008c011182a009403781a88023307c0598e9d00220b6a01cc0030012000401c8709183100e6001800b00b2281c01b8e971d16399464a8e7308b200e4145823b02261dbc8638087077a04346c44039800639cc4938e9d0d4a2a8404c4037800600763da804c8013001c004801d006b000c76c401d8012000c00dc0951f1500260048105065e09e406e4009800e1b02000c0010012006c003801d000e0f644eb401d8006104a00dc00300363a5c01e8c528037006c0ec801c8037000c02680388013006c0008035006e002402581050006013429086a900e6013c74e80ad01421fcc40b845307c23f642398aa6809f000c026817501b62fac0408fcd00b2002c6c18d8f18f6038c41489108097012c1928011820a00445f5404b8c0e185c4bb810516562ffa004c0030096002460c404b8006037c008804d1d25011e0188829015100de00180371d0230ec01ec977009900de0018037182e002602682eb001100de00180df002201345324035800e00d401b83d913d500de00183d91d7d00d600181f7000e0d841ec86a9006a043c06f85210d521fcc1f0847302f212940d58257008e02ec16c8fe0806b001c489401b800601cc00d8007006a20041ec8070806b006c003803500060f64757403587b2001c3a8401b8006006c06f8011009a019a00dc00301ce306c00180910099000600d8035006e000401e8c1f000e0f64617403d885a01e460d800703c6012c001803d07b2309a025c3d9184500f6354810f0fe6148406086f307c10006001801b006a10b401b8079014e037c1ec8001009600f474b80071dbd00f600d8035085a00dc03c80a701be00041ec804b009e0fec01e8d93019239ac27983bb218e044a01ec00703ee00f40298da2809f3a1c0038ec68097000c025800703ee2d4c088404b80063a4c0098a64808b148404f40018076000c02280071cde0004739404580060f6475580011d5d00ee0428e7a80031aa42908097021e40c43f989f920520f8412b847302f2000201bc1d90006001400b8c18806b000c039804d004e265c0d48011006a2fd46298c3b186a04a43018c50806b000c0268011032a1acc00e86a9021e1fcc3a38a0a8037006c1ec80031b3a041476b401b800e0c9400180350036362a01ac003009a00444668bf6805b00540d9401f8f8a1e9c0ce836501c6016c17d833906be07aa00ec10517f9003e8638807077a1364057400d8006180c0264003801e033c1a6800d00060afc15d801d0c2e01b200ec01d000642ca00ecea1001f001c0934009804e26fa001c0030012003c003802d0b0e0bc2007c05700ea003c2168057005a3a8407b865d0afa1d3c0788e9b0a3227841cb400f803a015c00f8e7500ae007c745800f005a3a6c05b8c1a803f003c00e802d00060bc40038083003e020c003802d001218ec618400f805a015c00e8003001e01d41788e751d1600dc077400f8012000c016801d05e20b640038083001e007c76a8ef1018e00d4078800b194900d65c2805c803f002475d400f803a0024003802d021e1fcc00783f50199003e01a8009005a0b6400e80070186077c00f803b00c2003c7598ca31d9e1dac773403b80760b6405d83b10232047c27484ed0d7e0af44e28257008a00b201ac00d001200b400182f10106198c01d856905b2030c0ef80bb04ae192c01a82b30232007c02f8045820e03c413180ed1ecd00ee01682d9003a030c0ef810f0fe600ec19e801d001a0b7c222807b0c960184031800f01fe03cc07a86a080770fd41d483df0a321ca201ac08b0c950076016800305e20b640068009006a0074003808307020b7c25b84450172030c0ef803b0cc6260c022841f003e2814159864a808b0024615403b806a00b400182f1001200740038083070212dc08182df088a0b640068605005a093407486c2803b015c0674003801a181c001803500320e0c14c81330076140c16682e700a201141018445036e0ab43258417016a04d2001c00d0c0e000c00a803b059a0b9c318400380ae000c0278005001a3a2c30380091d3601d473a8b7b00960824051801104722074684801d0b8601ee08f8632809f001474584af124e39d4025ce9b005a2dec3a08c1a80070034303804f05a20af4001804a80eb0024734400385a20af416d8003095e0d2c04d857f03da13b40928154809f01d4126857f009e17842764075801a247c1018077084a15fc028836d0735013e0068607009e1924322846907521334051842680db045416481d6805b00b402bc531001900b6004804f1d86001c03a400d801a0cb40278f4a801b0cb403d80bd00f602c406c807b0162015c036800d017e00241d88f230c1a00b421686630c02) (ReplayFast.packedGroup 5 0x3800b022e06540008015000a002441c8003000a3a4c004c003009a254c001804d003200241d587cc801301a4001804d0f6a004c00182eb009a0064306802b036601ac004897310ce11ec25d879100190026001804d001e039425d859f0011003e0098003009a00640d9860d00d600ac175847b098e0514006c4291706188c008800f03b50026001802b05d6013400c860d0a2a420428882930ac1000600b82eb0002006c00a80170f6a003401581f1001200742274009801a07d453387b5069a002200ec623013a076a006c78f0006003401188b0801b1ed453384910013000c00482ed0086003400e83fb07fa0544019401d8006002408787f3018a0f7c1ee84d708fe37340808f8c801b000c85983468003005400b82dd05d60004001802705da299c12982bf068e03f406981d48003003400b801505d60b74000875904ae03f416682b906360292000c017002a006c17582ed00060024533800107fa0e4c062401b80061efa00bc015002e00540028838802f000c0028e92802b000c3a54007800e0036006801385e6196c070800300360162008c2a903e207bc0178623003228f405581dd048d003e1758048801b1b0401a400b80060222004c013000e000c004804d0051002600480151902000c00a80410013000c0068011001200740058f2d08b21ed461d8109003e3cd2005c01d020a21d46dd40098006001401480090016155400a800f20ce2a7c38f8093210e2cda006c0051d06003435482ed1e91003600180051d0200340018f3b0d4a1de200ac0031e6e041400184af003a0bb4217801705ba1c3400a8da71b6636dc6dc8513058e1be407588a317e2008408d4015803a00541d58638803b000c0028028802f000c00a8005002e06cc7404017800a00b45324011802e041400880050c06361a00bc0030022001400e401180063cdc0028a65020a01dc0188025006e369c008801717e203ac6d94037820a36dc03b8105006213c46d34031805606a2012c00514ca007e01582eb137d005e001801703ee01f200ec6031d01005e301800510da3a82009c003001e0482008c003001e0044001801d000600a2008c0070241003e02c80951b7604140018059037a023403f400b80063cda004c00307a10006001800900b200e4008804d00023a1c60b8e631be21aa4005801f192500060018011009a002401c80010d523a7a000c0030026003c008804d000200247458039002e032408790c70b22281c73d4017940e000c026804513f1004e0018009002201340078039183e005c0098c14802f000c0048011009a019401c4011801e00e40048001011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29940 : (runProg 6 (evenMask 217) (s29940,get4 s29940 0) p29940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h74 h75 h77 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s29940 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5634,Z1027,Z1027⟩,⟨Z1828,Z6793,Z1828,Z1828⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7502,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z263,Z4164,Z263,Z263⟩,⟨Z1194,(R Z5962 u74 74),Z1194,Z1194⟩,⟨Z2001,(R Z6908 u74 74),Z2001,Z2001⟩,⟨Z2832,Z7598,Z2832,Z2832⟩⟩,⟨⟨Z404,Z4868,Z404,Z404⟩,⟨(R u32 Z1430 32),(R Z6182 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,(R (R Z7090 u54 54) u118 118),Z2165,Z2165⟩,⟨Z3077,Z7741,Z3077,Z3077⟩⟩,⟨⟨(R u75 Z767 75),Z5309,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1628 32),Z6534,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2340 77),(R (R Z7214 u61 61) u74 74),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3403,Z7821,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1065 u5 5) u17 17),Z5749,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1863,(R Z6817 u61 61),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z7529,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,Z4624,Z294,Z294⟩,⟨(R u96 Z1229 96),Z6020,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2024,Z6975,Z2024,Z2024⟩,⟨(R Z2890 u118 118),(R (R (R Z7626 u54 54) u61 61) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z555 75),Z4971,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u89 (R u77 Z1498 77) 89),(R (R Z6230 u61 61) u74 74),(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨Z2203,Z7133,Z2203,Z2203⟩,⟨(R Z3153 u121 121),(R (R Z7761 u54 54) u118 118),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5393,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),(R Z6598 u61 61),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),(R Z7235 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,(R (R Z7844 u54 54) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z173,Z3820,Z173,Z173⟩,⟨Z1122,Z5813,Z1122,Z1122⟩,⟨Z1901,(R Z6855 u61 61),Z1901,Z1901⟩,⟨Z2673,(R (R Z7547 u54 54) u118 118),Z2673,Z2673⟩⟩,⟨⟨Z333,Z4762,Z333,Z333⟩,⟨Z1307,Z6074,Z1307,Z1307⟩,⟨(R u112 Z2061 112),Z7020,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,Z7654,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z600 75),Z5088,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1532 32),Z6416,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2234 75),Z7149,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3261,(R (R Z7782 u54 54) u118 118),Z3261,Z3261⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5480,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1750,Z6648,Z1750,Z1750⟩,⟨(R u112 Z2433 112),(R (R (R Z7267 u54 54) u74 74) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3519⟩⟩,⟨⟨⟨Z191,Z3855,Z191,Z191⟩,⟨Z1165,Z5859,Z1165,Z1165⟩,⟨Z1955,(R (R (R Z6877 u54 54) u61 61) u118 118),Z1955,Z1955⟩,⟨(R u113 Z2726 113),Z7568,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,Z4807,Z359,Z359⟩,⟨(R u75 Z1394 75),Z6130,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2102 9),(R Z7041 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3021 u51 51),(R Z7672 u61 61),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z693 u13 13),Z5198,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u32 Z1575 32),Z6454,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z7168,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,Z7804,Z3333,Z3333⟩⟩,⟨⟨Z992,Z5550,Z992,Z992⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6731 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R (R (R (R Z7286 u54 54) u61 61) u74 74) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z5671,Z1031,Z1031⟩,⟨Z1845,Z6799,Z1845,Z1845⟩,⟨(R u113 Z2556 113),(R (R Z7507 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z4344,Z276,Z276⟩,⟨Z1198,Z5980,Z1198,Z1198⟩,⟨Z2009,(R Z6913 u74 74),Z2009,Z2009⟩,⟨Z2837,Z7606,Z2837,Z2837⟩⟩,⟨⟨(R u9 Z460 9),Z4880,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1444 96),(R Z6194 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2176,(R (R Z7102 u54 54) u118 118),Z2176,Z2176⟩,⟨Z3087,(R Z7747 u61 61),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5322,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z6548,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z7220 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3437,(R (R Z7825 u54 54) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,Z5766,Z1072,Z1072⟩,⟨Z1869,Z6823,Z1869,Z1869⟩,⟨Z2645,(R (R Z7534 u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨Z298,Z4735,Z298,Z298⟩,⟨(R u96 Z1238 96),(R Z6034 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,(R (R Z6996 u54 54) u118 118),Z2028,Z2028⟩,⟨(R u49 Z2907 49),(R Z7632 u61 61),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5014,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z6366,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨(R u75 Z2219 75),Z7137,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3184 u54 54),(R Z7767 u61 61),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z924,Z5416,Z924,Z924⟩,⟨(R u96 Z1658 96),Z6603,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7252 u54 54) u74 74) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3496,(R (R (R Z7848 u54 54) u61 61) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z179,Z3827,Z179,Z179⟩,⟨Z1138,Z5827,Z1138,Z1138⟩,⟨Z1912,(R Z6862 u61 61),Z1912,Z1912⟩,⟨Z2678,(R Z7551 u61 61),Z2678,Z2678⟩⟩,⟨⟨Z342,Z4770,Z342,Z342⟩,⟨(R u89 Z1335 89),(R (R Z6084 u54 54) u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2070 112),(R Z7026 u61 61),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2995 u121 121),(R Z7659 u61 61),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u77 Z653 77),Z5106,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1546 96),Z6426,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),(R (R Z7153 u54 54) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7789 u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5505,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1756,Z6664,Z1756,Z1756⟩,⟨(R u48 Z2456 48),(R Z7272 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3527⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3862,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1178,Z5869,Z1178,Z1178⟩,⟨Z1968,(R Z6882 u61 61),Z1968,Z1968⟩,⟨Z2796,(R (R Z7573 u54 54) u118 118),Z2796,Z2796⟩⟩,⟨⟨Z378,Z4816,Z378,Z378⟩,⟨(R u89 Z1399 89),Z6138,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7046 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3035,(R (R Z7679 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u77 Z705 77),Z5229,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1599 96),Z6466,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2292,(R Z7172 u61 61),Z2292,Z2292⟩,⟨Z3351,(R (R Z7809 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨Z1010,Z5564,Z1010,Z1010⟩,⟨Z1800,(R Z6750 u74 74),Z1800,Z1800⟩,⟨(R u112 Z2483 112),(R (R Z7291 u61 61) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,Z5686,Z1037,Z1037⟩,⟨Z1850,Z6804,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z7511 u61 61),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z284,Z4516,Z284,Z284⟩,⟨(R u32 Z1206 32),Z5994,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2015,(R (R Z6954 u54 54) u118 118),Z2015,Z2015⟩,⟨(R Z2862 u54 54),Z7612,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z471,Z4911,Z471,Z471⟩,⟨(R u96 Z1451 96),(R Z6206 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2185 u74 74),Z7110,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3103,Z7751,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5337,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6570,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),(R Z7224 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R Z7831 u61 61),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R Z1090 u81 81),Z5783,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1874,(R Z6828 u61 61),Z1874,Z1874⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7538 u61 61),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z309,Z4741,Z309,Z309⟩,⟨(R u96 Z1245 96),Z6050,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R (R Z7004 u54 54) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,Z7646,Z2959,Z2959⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5053,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1510 89),Z6378,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2226,Z7141,Z2226,Z2226⟩,⟨(R Z3208 u118 118),(R (R Z7771 u54 54) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z929,Z5424,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6612 u54 54) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R Z7258 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3505⟩⟩,⟨⟨⟨Z183,Z3831,Z183,Z183⟩,⟨(R Z1145 u118 118),Z5836,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1923,Z6866,Z1923,Z1923⟩,⟨(R u49 Z2693 49),(R (R Z7557 u54 54) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z349,Z4784,Z349,Z349⟩,⟨(R u89 Z1342 89),(R Z6098 u61 61),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2076 112),(R (R (R Z7030 u54 54) u61 61) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3000,Z7663,Z3000,Z3000⟩⟩,⟨⟨(R u77 Z664 77),Z5137,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1556 96),Z6434,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R Z7157 u61 61),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7795 u61 61),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z971,Z5522,Z971,Z971⟩,⟨Z1762,(R (R (R Z6688 u54 54) u61 61) u118 118),Z1762,Z1762⟩,⟨(R u48 Z2471 48),(R (R Z7277 u61 61) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R Z5887 u74 74),Z1186,Z1186⟩,⟨(R Z1976 u118 118),Z6894,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2813 u51 51),Z7589,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z383,Z4825,Z383,Z383⟩,⟨(R u75 Z1403 75),Z6148,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2144,(R Z7050 u74 74),Z2144,Z2144⟩,⟨(R Z3048 u121 121),(R Z7684 u61 61),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z5269,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u96 Z1603 96),(R (R Z6473 u54 54) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2328 77),(R Z7206 u74 74),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3384,Z7813,Z3384,Z3384⟩⟩,⟨⟨Z1017,Z5582,Z1017,Z1017⟩,⟨Z1815,(R Z6755 u74 74),Z1815,Z1815⟩,⟨(R u49 Z2499 49),Z7492,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1041,Z5704,Z1041,Z1041⟩,⟨Z1857,Z6811,Z1857,Z1857⟩,⟨(R u113 Z2612 113),Z7525,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z4588,Z289,Z289⟩,⟨(R u32 Z1216 32),Z6006,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2020,Z6969,Z2020,Z2020⟩,⟨Z2872,(R (R Z7618 u54 54) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u75 Z544 75),Z4938,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1458 96),(R (R (R Z6216 u54 54) u74 74) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,(R Z7117 u61 61),Z2189,Z2189⟩,⟨Z3141,Z7755,Z3141,Z3141⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5374,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1650 96),(R (R Z6584 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),(R Z7230 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3462,(R (R (R Z7836 u54 54) u61 61) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z161,Z3793,Z161,Z161⟩,⟨Z1095,Z5788,Z1095,Z1095⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6847 u61 61),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2666,Z7543,Z2666,Z2666⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4752,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6064,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),(R (R Z7011 u54 54) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,Z7650,Z2984,Z2984⟩⟩,⟨⟨(R Z588 u11 11),Z5065,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1520 32),Z6402,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2230 75),Z7145,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3252,Z7778,Z3252,Z3252⟩⟩,⟨⟨(R Z933 u81 81),Z5433,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6634 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R Z7263 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3512⟩⟩,⟨⟨⟨Z187,Z3848,Z187,Z187⟩,⟨Z1159,Z5849,Z1159,Z1159⟩,⟨Z1931,Z6870,Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z7563 u61 61),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z353,Z4799,Z353,Z353⟩,⟨Z1360,Z6118,Z1360,Z1360⟩,⟨(R u9 Z2090 9),(R Z7035 u61 61),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3011,(R (R Z7668 u54 54) u118 118),Z3011,Z3011⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5177,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1560 96),Z6442,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R (R Z7164 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z7800,Z3322,Z3322⟩⟩,⟨⟨(R Z985 u81 81),Z5531,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6714 u74 74),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R (R Z7282 u61 61) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,Z5954,Z1190,Z1190⟩,⟨Z1993,(R Z6900 u61 61),Z1993,Z1993⟩,⟨Z2823,Z7594,Z2823,Z2823⟩⟩,⟨⟨Z391,Z4859,Z391,Z391⟩,⟨(R u32 Z1420 32),Z6156,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2156,Z7085,Z2156,Z2156⟩,⟨Z3054,(R (R Z7736 u54 54) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z5277,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u96 Z1607 96),Z6480,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u77 Z2334 77),(R (R (R Z7210 u54 54) u74 74) u118 118),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3394,(R Z7817 u61 61),Z3394,Z3394⟩⟩,⟨⟨Z1022,Z5597,Z1022,Z1022⟩,⟨Z1820,(R (R (R Z6759 u54 54) u74 74) u118 118),Z1820,Z1820⟩,⟨(R u113 Z2509 113),(R (R Z7496 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,Z5648,Z1028,Z1028⟩,⟨Z1834,Z6796,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z7503,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z4216,Z267,Z267⟩,⟨Z1195,(R Z5964 u74 74),Z1195,Z1195⟩,⟨Z2004,(R Z6909 u74 74),Z2004,Z2004⟩,⟨Z2834,(R (R Z7600 u54 54) u118 118),Z2834,Z2834⟩⟩,⟨⟨Z405,Z4870,Z405,Z405⟩,⟨(R u32 Z1431 32),(R Z6184 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2167,(R Z7094 u61 61),Z2167,Z2167⟩,⟨Z3078,(R (R Z7743 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z777,Z5312,Z777,Z777⟩,⟨(R u32 Z1629 32),Z6536,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u77 Z2341 77),(R Z7215 u74 74),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3433,(R Z7822 u61 61),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z5760,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1864,Z6820,Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7530 u61 61),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z295,Z4664,Z295,Z295⟩,⟨(R u96 Z1232 96),(R Z6026 u61 61),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2025,(R (R Z6977 u54 54) u118 118),Z2025,Z2025⟩,⟨(R Z2892 u118 118),(R Z7629 u61 61),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 Z556 75),Z4981,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u89 Z1499 89),Z6350,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2206,Z7134,Z2206,Z2206⟩,⟨(R Z3154 u121 121),(R (R (R Z7762 u54 54) u61 61) u118 118),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z920,Z5394,Z920,Z920⟩,⟨(R u96 Z1655 96),(R Z6600 u61 61),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),(R Z7236 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3489,(R (R (R Z7845 u54 54) u61 61) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z174,Z3821,Z174,Z174⟩,⟨Z1126,Z5815,Z1126,Z1126⟩,⟨Z1905,Z6856,Z1905,Z1905⟩,⟨Z2675,Z7548,Z2675,Z2675⟩⟩,⟨⟨Z334,Z4767,Z334,Z334⟩,⟨Z1327,Z6076,Z1327,Z1327⟩,⟨(R u112 Z2064 112),(R Z7021 u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2992,(R (R Z7655 u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z611,Z5092,Z611,Z611⟩,⟨(R u32 Z1533 32),Z6418,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2235 75),Z7150,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3262,Z7783,Z3262,Z3262⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5484,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1751,(R Z6652 u61 61),Z1751,Z1751⟩,⟨(R u112 Z2434 112),(R Z7268 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3521⟩⟩,⟨⟨⟨Z192,Z3859,Z192,Z192⟩,⟨Z1167,Z5861,Z1167,Z1167⟩,⟨Z1957,Z6878,Z1957,Z1957⟩,⟨(R Z2731 u118 118),Z7569,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z374,Z4812,Z374,Z374⟩,⟨Z1395,Z6134,Z1395,Z1395⟩,⟨(R Z2104 u33 33),(R Z7043 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3023 u51 51),(R (R Z7673 u54 54) u118 118),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z694 u13 13),Z5208,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1578 32),Z6458,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),(R Z7169 u61 61),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,Z7806,Z3335,Z3335⟩⟩,⟨⟨Z993,Z5553,Z993,Z993⟩,⟨Z1796,Z6741,Z1796,Z1796⟩,⟨(R u112 Z2480 112),(R Z7287 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1034,Z5679,Z1034,Z1034⟩,⟨Z1846,Z6800,Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z7508,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z4392,Z277,Z277⟩,⟨Z1199,Z5982,Z1199,Z1199⟩,⟨Z2010,(R (R Z6916 u61 61) u74 74),Z2010,Z2010⟩,⟨Z2838,(R (R Z7607 u54 54) u118 118),Z2838,Z2838⟩⟩,⟨⟨(R u9 Z463 9),Z4882,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1445 96),(R Z6196 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2179,Z7104,Z2179,Z2179⟩,⟨Z3092,Z7748,Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5330,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),(R (R Z6550 u54 54) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z7221 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3439,(R (R (R Z7826 u54 54) u61 61) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3764,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1076,Z5767,Z1076,Z1076⟩,⟨Z1870,(R (R Z6824 u54 54) u118 118),Z1870,Z1870⟩,⟨Z2646,Z7535,Z2646,Z2646⟩⟩,⟨⟨Z299,Z4736,Z299,Z299⟩,⟨(R u96 Z1241 96),(R Z6036 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z6997,Z2029,Z2029⟩,⟨Z2946,Z7643,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5019,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1505 89),Z6368,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2223,Z7138,Z2223,Z2223⟩,⟨Z3191,(R Z7768 u61 61),Z3191,Z3191⟩⟩,⟨⟨Z925,Z5417,Z925,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R Z7253 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3498,(R Z7850 u61 61),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z180,Z3828,Z180,Z180⟩,⟨Z1142,Z5832,Z1142,Z1142⟩,⟨Z1919,Z6863,Z1919,Z1919⟩,⟨Z2679,(R (R Z7552 u54 54) u118 118),Z2679,Z2679⟩⟩,⟨⟨Z346,Z4774,Z346,Z346⟩,⟨(R u89 Z1337 89),Z6086,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2071 112),(R (R Z7027 u54 54) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2996 u121 121),Z7660,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u77 Z658 77),Z5107,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1547 96),Z6428,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z7154,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7790 u54 54) u61 61) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z967,Z5508,Z967,Z967⟩,⟨Z1759,(R (R Z6676 u54 54) u118 118),Z1759,Z1759⟩,⟨(R u48 Z2457 48),(R (R (R Z7273 u54 54) u74 74) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1180,Z5870,Z1180,Z1180⟩,⟨(R Z1971 u118 118),(R Z6883 u61 61),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2797,Z7576,Z2797,Z2797⟩⟩,⟨⟨Z379,Z4817,Z379,Z379⟩,⟨(R u89 (R u75 Z1400 75) 89),Z6139,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7047 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3044,(R (R Z7680 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨(R u77 Z706 77),Z5237,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1600 96),Z6467,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2295,(R Z7202 u74 74),Z2295,Z2295⟩,⟨Z3352,(R (R Z7810 u54 54) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z1014,Z5574,Z1014,Z1014⟩,⟨Z1810,(R Z6751 u74 74),Z1810,Z1810⟩,⟨(R u112 Z2484 112),(R (R Z7292 u61 61) u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3699,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5692,Z1038,Z1038⟩,⟨Z1852,(R Z6805 u61 61),Z1852,Z1852⟩,⟨(R u113 Z2603 113),Z7522,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z4528,Z285,Z285⟩,⟨(R u32 Z1209 32),Z5996,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2016,Z6962,Z2016,Z2016⟩,⟨(R Z2864 u54 54),(R (R Z7613 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z472,Z4927,Z472,Z472⟩,⟨(R u96 Z1452 96),(R Z6208 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2186 u74 74),Z7111,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3104,Z7752,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5342,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z6572,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),(R Z7225 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,(R Z7832 u61 61),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z158,Z3771,Z158,Z158⟩,⟨(R Z1091 u81 81),Z5784,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1892 u33 33),Z6840,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7539,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z4743,Z310,Z310⟩,⟨(R u96 Z1247 96),Z6052,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R Z7008 u61 61),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,(R (R Z7647 u54 54) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z565,Z5056,Z565,Z565⟩,⟨(R u89 (R u77 Z1511 77) 89),Z6380,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨Z2227,Z7142,Z2227,Z2227⟩,⟨(R Z3210 u118 118),(R Z7775 u61 61),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z930 u81 81),Z5425,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z6614,Z1712,Z1712⟩,⟨(R u48 Z2410 48),(R Z7259 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3506⟩⟩,⟨⟨⟨Z184,Z3832,Z184,Z184⟩,⟨(R Z1146 u118 118),Z5837,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1924,Z6867,Z1924,Z1924⟩,⟨(R u49 Z2694 49),(R (R Z7558 u54 54) u118 118),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z350,Z4785,Z350,Z350⟩,⟨Z1348,(R Z6102 u74 74),Z1348,Z1348⟩,⟨Z2083,Z7031,Z2083,Z2083⟩,⟨Z3005,Z7665,Z3005,Z3005⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5148,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1557 96),Z6436,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R (R Z7158 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7796 u61 61),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z972,Z5524,Z972,Z972⟩,⟨Z1763,Z6696,Z1763,Z1763⟩,⟨(R u112 Z2472 112),(R (R (R Z7278 u54 54) u74 74) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,Z5907,Z1187,Z1187⟩,⟨Z1977,Z6895,Z1977,Z1977⟩,⟨Z2815,Z7590,Z2815,Z2815⟩⟩,⟨⟨Z385,Z4828,Z385,Z385⟩,⟨Z1404,(R (R Z6150 u54 54) u118 118),Z1404,Z1404⟩,⟨Z2145,(R Z7051 u74 74),Z2145,Z2145⟩,⟨(R Z3049 u121 121),(R Z7686 u61 61),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z5270,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1604 96),(R (R Z6474 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2331 77),(R Z7207 u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3385,(R Z7814 u61 61),Z3385,Z3385⟩⟩,⟨⟨Z1018,Z5583,Z1018,Z1018⟩,⟨Z1817,(R Z6756 u74 74),Z1817,Z1817⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7493,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3710,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1042,Z5706,Z1042,Z1042⟩,⟨Z1858,(R (R Z6813 u54 54) u118 118),Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z7526 u54 54) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4592,Z290,Z290⟩,⟨(R u32 Z1218 32),Z6008,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2021,(R Z6970 u61 61),Z2021,Z2021⟩,⟨Z2873,(R (R Z7623 u54 54) u118 118),Z2873,Z2873⟩⟩,⟨⟨(R u75 Z545 75),Z4942,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1466,(R Z6224 u74 74),Z1466,Z1466⟩,⟨Z2197,Z7130,Z2197,Z2197⟩,⟨Z3146,Z7757,Z3146,Z3146⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5375,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z6586,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),(R Z7231 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3463,(R Z7839 u61 61),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3794,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1101,Z5801,Z1101,Z1101⟩,⟨(R (R Z1897 u5 5) u33 33),Z6849,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2668,Z7544,Z2668,Z2668⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4754,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6066,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z7016,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2986,(R Z7651 u61 61),Z2986,Z2986⟩⟩,⟨⟨(R Z590 u11 11),Z5073,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1521 32),Z6404,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2231 75),Z7146,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3254,Z7779,Z3254,Z3254⟩⟩,⟨⟨(R Z934 u81 81),Z5453,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6636 u54 54) u118 118),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R (R Z7264 u61 61) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3514⟩⟩,⟨⟨⟨Z188,Z3849,Z188,Z188⟩,⟨Z1160,Z5851,Z1160,Z1160⟩,⟨(R Z1950 u54 54),(R Z6873 u61 61),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2720 113),Z7564,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z4803,Z354,Z354⟩,⟨(R (R Z1383 u11 11) u25 25),Z6120,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u9 Z2093 9),(R Z7036 u61 61),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3012,Z7669,Z3012,Z3012⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5189,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1561 96),Z6443,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),(R (R Z7165 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,Z7801,Z3326,Z3326⟩⟩,⟨⟨(R Z986 u81 81),Z5543,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6719,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),(R (R (R Z7283 u54 54) u74 74) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z4012,Z247,Z247⟩,⟨Z1191,Z5956,Z1191,Z1191⟩,⟨Z1994,(R Z6904 u74 74),Z1994,Z1994⟩,⟨Z2827,Z7595,Z2827,Z2827⟩⟩,⟨⟨Z392,Z4860,Z392,Z392⟩,⟨(R u32 Z1424 32),Z6160,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2159,Z7087,Z2159,Z2159⟩,⟨Z3073,Z7737,Z3073,Z3073⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z5284,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u96 Z1608 96),Z6484,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u77 Z2337 77),(R Z7211 u74 74),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3395,(R (R Z7818 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z1023,Z5610,Z1023,Z1023⟩,⟨Z1821,(R Z6760 u74 74),Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z7498,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,Z5649,Z1029,Z1029⟩,⟨Z1843,Z6797,Z1843,Z1843⟩,⟨(R u113 Z2551 113),Z7505,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4224,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1196,Z5974,Z1196,Z1196⟩,⟨Z2006,(R Z6911 u74 74),Z2006,Z2006⟩,⟨Z2835,Z7601,Z2835,Z2835⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4875,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1432 32),(R Z6186 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2168,Z7097,Z2168,Z2168⟩,⟨Z3080,Z7745,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5313,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z6544,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,(R Z7217 u74 74),Z2342,Z2342⟩,⟨Z3434,(R (R Z7823 u54 54) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3760,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R Z1068 u5 5) u17 17),Z5764,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1865,Z6821,Z1865,Z1865⟩,⟨Z2626,Z7531,Z2626,Z2626⟩⟩,⟨⟨Z296,Z4720,Z296,Z296⟩,⟨(R u96 Z1235 96),Z6030,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2026,(R Z6981 u61 61),Z2026,Z2026⟩,⟨(R u49 Z2895 49),Z7630,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z557 75),Z5001,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u77 Z1502 77),Z6354,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2212 u11 11),Z7135,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3156 u121 121),(R Z7765 u61 61),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z922,Z5412,Z922,Z922⟩,⟨(R u96 Z1656 96),Z6601,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R (R Z7237 u61 61) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3491,(R (R Z7846 u54 54) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z177,Z3823,Z177,Z177⟩,⟨Z1127,Z5816,Z1127,Z1127⟩,⟨Z1906,Z6857,Z1906,Z1906⟩,⟨Z2676,Z7549,Z2676,Z2676⟩⟩,⟨⟨Z335,Z4768,Z335,Z335⟩,⟨(R Z1329 u25 25),Z6080,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2065 112),(R (R Z7022 u54 54) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u121 121),Z7657,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z5101,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),Z6422,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,(R Z7151 u61 61),Z2236,Z2236⟩,⟨Z3264,(R Z7786 u61 61),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5487,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1753,(R (R Z6656 u54 54) u118 118),Z1753,Z1753⟩,⟨(R u112 Z2435 112),(R Z7269 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3524⟩⟩,⟨⟨⟨Z193,Z3860,Z193,Z193⟩,⟨Z1175,Z5862,Z1175,Z1175⟩,⟨Z1959,Z6879,Z1959,Z1959⟩,⟨Z2787,Z7571,Z2787,Z2787⟩⟩,⟨⟨Z375,Z4814,Z375,Z375⟩,⟨(R u89 Z1397 89),Z6136,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2110,(R Z7044 u74 74),Z2110,Z2110⟩,⟨(R Z3025 u51 51),(R Z7677 u61 61),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z695 u13 13),Z5223,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1580 32),Z6460,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),Z7170,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3337,(R Z7807 u61 61),Z3337,Z3337⟩⟩,⟨⟨Z999,Z5558,Z999,Z999⟩,⟨Z1797,(R (R Z6743 u54 54) u118 118),Z1797,Z1797⟩,⟨(R u112 Z2481 112),(R (R Z7289 u61 61) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3677,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1035,Z5681,Z1035,Z1035⟩,⟨Z1847,(R (R Z6801 u54 54) u118 118),Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z7509,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z282,Z4396,Z282,Z282⟩,⟨Z1200,Z5990,Z1200,Z1200⟩,⟨Z2013,Z6946,Z2013,Z2013⟩,⟨Z2839,Z7608,Z2839,Z2839⟩⟩,⟨⟨(R u9 Z466 9),Z4900,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1446 96),(R Z6200 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,(R Z7106 u61 61),Z2183,Z2183⟩,⟨Z3100,(R (R Z7749 u54 54) u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5333,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),(R (R Z6552 u54 54) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7222 u54 54) u74 74) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3451,Z7827,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3765,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1077,Z5773,Z1077,Z1077⟩,⟨Z1871,Z6825,Z1871,Z1871⟩,⟨Z2647,Z7536,Z2647,Z2647⟩⟩,⟨⟨Z300,Z4737,Z300,Z300⟩,⟨(R u96 Z1242 96),Z6046,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2030,(R Z7000 u61 61),Z2030,Z2030⟩,⟨Z2947,Z7644,Z2947,Z2947⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5028,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u77 Z1508 77),Z6370,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u75 Z2224 75),Z7139,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3206 u118 118),Z7769,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z926,Z5422,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6608,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R (R Z7256 u61 61) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3500,(R Z7851 u61 61),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3829,Z181,Z181⟩,⟨(R Z1143 u118 118),Z5833,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1920,(R (R Z6864 u54 54) u118 118),Z1920,Z1920⟩,⟨Z2680,Z7553,Z2680,Z2680⟩⟩,⟨⟨Z347,Z4775,Z347,Z347⟩,⟨(R u89 Z1338 89),Z6090,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2073 112),(R (R Z7028 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2997 u121 121),Z7661,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u77 Z659 77),Z5109,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1548 96),(R (R Z6430 u54 54) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z7155,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7793 u61 61),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z968,Z5511,Z968,Z968⟩,⟨Z1760,(R (R Z6680 u54 54) u118 118),Z1760,Z1760⟩,⟨(R u48 Z2461 48),(R Z7274 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,Z5871,Z1184,Z1184⟩,⟨Z1972,(R Z6884 u74 74),Z1972,Z1972⟩,⟨Z2807,(R Z7577 u61 61),Z2807,Z2807⟩⟩,⟨⟨Z380,Z4818,Z380,Z380⟩,⟨(R u89 Z1401 89),Z6140,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R (R (R Z7048 u54 54) u74 74) u118 118),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3046 u121 121),(R (R (R Z7681 u54 54) u61 61) u118 118),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z5248,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1601 96),Z6468,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,(R Z7203 u74 74),Z2326,Z2326⟩,⟨Z3357,(R (R (R Z7811 u54 54) u61 61) u118 118),Z3357,Z3357⟩⟩,⟨⟨Z1015,Z5576,Z1015,Z1015⟩,⟨Z1813,(R Z6752 u74 74),Z1813,Z1813⟩,⟨(R u112 Z2485 112),Z7489,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z5697,Z1039,Z1039⟩,⟨Z1854,Z6808,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7523,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,Z4560,Z286,Z286⟩,⟨(R u32 Z1210 32),Z5998,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z6964,Z2018,Z2018⟩,⟨Z2865,Z7615,Z2865,Z2865⟩⟩,⟨⟨Z475,Z4931,Z475,Z475⟩,⟨(R u96 Z1456 96),(R Z6212 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2187 u74 74),(R (R Z7113 u54 54) u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3133,(R Z7753 u61 61),Z3133,Z3133⟩⟩,⟨⟨Z883,Z5355,Z883,Z883⟩,⟨(R u96 Z1648 96),Z6578,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),(R Z7228 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,(R (R Z7833 u54 54) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z159,Z3773,Z159,Z159⟩,⟨(R Z1093 u81 81),Z5785,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6841,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7540,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z4745,Z320,Z320⟩,⟨Z1250,Z6054,Z1250,Z1250⟩,⟨(R u48 Z2044 48),Z7009,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7648,Z2965,Z2965⟩⟩,⟨⟨Z579,Z5058,Z579,Z579⟩,⟨(R u77 Z1512 77),(R (R Z6384 u54 54) u118 118),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u75 Z2228 75),Z7143,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3211,Z7776,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u81 81),Z5427,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z6616,Z1723,Z1723⟩,⟨(R u48 Z2411 48),(R (R (R Z7260 u54 54) u74 74) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3509⟩⟩,⟨⟨⟨Z185,Z3842,Z185,Z185⟩,⟨(R Z1147 u118 118),Z5847,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1925,(R Z6868 u61 61),Z1925,Z1925⟩,⟨(R u49 Z2700 49),(R (R Z7559 u54 54) u118 118),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z351,Z4790,Z351,Z351⟩,⟨Z1351,(R Z6104 u74 74),Z1351,Z1351⟩,⟨Z2086,Z7032,Z2086,Z2086⟩,⟨Z3006,(R Z7666 u61 61),Z3006,Z3006⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5150,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1558 96),Z6440,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z7159,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3318,Z7797,Z3318,Z3318⟩⟩,⟨⟨(R Z983 u81 81),Z5526,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1765,(R Z6708 u61 61),Z1765,Z1765⟩,⟨(R u112 Z2473 112),(R Z7279 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3578⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3877,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1188,Z5930,Z1188,Z1188⟩,⟨Z1989,(R (R Z6896 u54 54) u118 118),Z1989,Z1989⟩,⟨Z2816,(R (R Z7592 u54 54) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z386,Z4839,Z386,Z386⟩,⟨(R u75 Z1405 75),(R (R Z6152 u54 54) u118 118),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2146,(R (R Z7052 u61 61) u74 74),Z2146,Z2146⟩,⟨(R Z3051 u121 121),(R Z7687 u61 61),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z5274,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1605 96),(R (R Z6476 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2332,(R Z7208 u74 74),Z2332,Z2332⟩,⟨Z3388,Z7815,Z3388,Z3388⟩⟩,⟨⟨Z1019,Z5585,Z1019,Z1019⟩,⟨Z1818,(R Z6757 u74 74),Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z7494,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1044,Z5707,Z1044,Z1044⟩,⟨Z1859,Z6814,Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z7527,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z4596,Z291,Z291⟩,⟨(R u32 Z1219 32),(R (R Z6012 u54 54) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2022,Z6972,Z2022,Z2022⟩,⟨Z2876,(R (R Z7624 u54 54) u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u75 Z547 75),Z4952,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R (R (R Z1489 u13 13) u25 25) u61 61),(R Z6226 u74 74),(R (R (R Z1489 u13 13) u25 25) u61 61),(R (R (R Z1489 u13 13) u25 25) u61 61)⟩,⟨Z2200,Z7131,Z2200,Z2200⟩,⟨Z3147,(R (R Z7759 u54 54) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5381,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z6588,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z7232 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,(R Z7841 u61 61),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3799,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1116,Z5811,Z1116,Z1116⟩,⟨Z1899,Z6852,Z1899,Z1899⟩,⟨Z2669,(R Z7545 u61 61),Z2669,Z2669⟩⟩,⟨⟨Z329,Z4758,Z329,Z329⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6068,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),(R (R Z7017 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2987,Z7652,Z2987,Z2987⟩⟩,⟨⟨Z591,Z5074,Z591,Z591⟩,⟨(R u32 Z1523 32),Z6410,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2232,(R (R Z7147 u54 54) u118 118),Z2232,Z2232⟩,⟨Z3255,Z7780,Z3255,Z3255⟩⟩,⟨⟨Z936,Z5464,Z936,Z936⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6640,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R Z7265 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3515⟩⟩,⟨⟨⟨Z189,Z3852,Z189,Z189⟩,⟨Z1161,Z5852,Z1161,Z1161⟩,⟨Z1951,(R (R Z6874 u54 54) u118 118),Z1951,Z1951⟩,⟨(R u113 Z2724 113),(R Z7565 u61 61),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z356,Z4804,Z356,Z356⟩,⟨(R u89 Z1388 89),Z6122,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u9 Z2096 9),(R Z7039 u74 74),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3015,Z7670,Z3015,Z3015⟩⟩,⟨⟨Z671,Z5192,Z671,Z671⟩,⟨(R u32 Z1573 32),Z6444,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z7166 u54 54) u61 61) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3328,(R Z7802 u61 61),Z3328,Z3328⟩⟩,⟨⟨(R Z988 u81 81),Z5547,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6725,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R (R Z7284 u54 54) u74 74) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩⟩,⟨⟨⟨Z261,Z4020,Z261,Z261⟩,⟨Z1192,Z5958,Z1192,Z1192⟩,⟨Z1995,(R Z6905 u74 74),Z1995,Z1995⟩,⟨Z2829,(R Z7596 u61 61),Z2829,Z2829⟩⟩,⟨⟨Z398,Z4861,Z398,Z398⟩,⟨(R u32 Z1425 32),(R Z6178 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2162,Z7088,Z2162,Z2162⟩,⟨Z3074,Z7738,Z3074,Z3074⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z5289,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨Z1624,Z6488,Z1624,Z1624⟩,⟨Z2338,(R Z7212 u74 74),Z2338,Z2338⟩,⟨Z3397,Z7819,Z3397,Z3397⟩⟩,⟨⟨Z1024,Z5613,Z1024,Z1024⟩,⟨Z1822,(R Z6762 u74 74),Z1822,Z1822⟩,⟨(R u113 Z2513 113),Z7499,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,Z5652,Z1030,Z1030⟩,⟨Z1844,Z6798,Z1844,Z1844⟩,⟨(R u113 Z2552 113),Z7506,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4288,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1197,Z5978,Z1197,Z1197⟩,⟨Z2007,(R (R (R Z6912 u54 54) u74 74) u118 118),Z2007,Z2007⟩,⟨Z2836,Z7603,Z2836,Z2836⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),Z4877,(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25),(R (R (R (R u9 Z429 9) u11 11) u13 13) u25 25)⟩,⟨(R u96 Z1440 96),(R Z6188 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z7099,Z2170,Z2170⟩,⟨Z3086,Z7746,Z3086,Z3086⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5318,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z6546,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R Z7218 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3436,(R (R Z7824 u54 54) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,Z5765,Z1071,Z1071⟩,⟨Z1866,Z6822,Z1866,Z1866⟩,⟨Z2628,Z7532,Z2628,Z2628⟩⟩,⟨⟨Z297,Z4732,Z297,Z297⟩,⟨(R u96 Z1236 96),Z6032,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z6993,Z2027,Z2027⟩,⟨(R u49 Z2901 49),(R Z7631 u61 61),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 Z558 75),Z5013,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u89 Z1503 89),Z6362,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2217,(R Z7136 u61 61),Z2217,Z2217⟩,⟨(R Z3157 u121 121),Z7766,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z923,Z5414,Z923,Z923⟩,⟨(R u96 Z1657 96),Z6602,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z7248 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3495,(R (R (R Z7847 u54 54) u61 61) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z178,Z3826,Z178,Z178⟩,⟨Z1133,Z5825,Z1133,Z1133⟩,⟨Z1911,(R (R Z6858 u54 54) u118 118),Z1911,Z1911⟩,⟨Z2677,Z7550,Z2677,Z2677⟩⟩,⟨⟨Z336,Z4769,Z336,Z336⟩,⟨Z1333,(R (R Z6082 u54 54) u118 118),Z1333,Z1333⟩,⟨(R u112 Z2067 112),Z7023,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u121 121),Z7658,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u77 Z647 77),Z5105,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1535 32),Z6424,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z7152,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7788 u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5493,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1754,Z6658,Z1754,Z1754⟩,⟨(R u112 Z2436 112),(R (R Z7271 u61 61) u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1177,Z5865,Z1177,Z1177⟩,⟨Z1963,(R Z6880 u61 61),Z1963,Z1963⟩,⟨Z2795,Z7572,Z2795,Z2795⟩⟩,⟨⟨Z377,Z4815,Z377,Z377⟩,⟨(R u89 (R u75 Z1398 75) 89),Z6137,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R Z2130 u121 121),(R Z7045 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3031,(R (R Z7678 u54 54) u118 118),Z3031,Z3031⟩⟩,⟨⟨Z697,Z5225,Z697,Z697⟩,⟨(R u32 Z1582 32),Z6462,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z7171 u61 61),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R (R Z7808 u54 54) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z1005,Z5563,Z1005,Z1005⟩,⟨Z1798,(R Z6747 u61 61),Z1798,Z1798⟩,⟨(R u112 Z2482 112),(R Z7290 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z5684,Z1036,Z1036⟩,⟨Z1848,Z6803,Z1848,Z1848⟩,⟨(R Z2574 u118 118),Z7510,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z283,Z4512,Z283,Z283⟩,⟨(R u32 Z1203 32),Z5992,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2014,Z6952,Z2014,Z2014⟩,⟨Z2846,(R Z7611 u61 61),Z2846,Z2846⟩⟩,⟨⟨(R u9 Z469 9),Z4903,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1450 96),(R Z6202 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2184 u74 74),Z7108,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3101,Z7750,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5336,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6564,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R Z7223 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,(R Z7829 u61 61),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1089 u81 81),Z5778,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1873,Z6827,Z1873,Z1873⟩,⟨Z2648,Z7537,Z2648,Z2648⟩⟩,⟨⟨Z308,Z4740,Z308,Z308⟩,⟨(R u96 Z1244 96),Z6048,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),Z7002,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2958,Z7645,Z2958,Z2958⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5030,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z6374,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨(R u75 Z2225 75),(R (R Z7140 u54 54) u118 118),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3207,Z7770,Z3207,Z3207⟩⟩,⟨⟨Z927,Z5423,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6610 u54 54) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),(R Z7257 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3501,(R Z7852 u61 61),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z182,Z3830,Z182,Z182⟩,⟨(R Z1144 u118 118),Z5834,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1922,Z6865,Z1922,Z1922⟩,⟨Z2681,(R Z7556 u61 61),Z2681,Z2681⟩⟩,⟨⟨Z348,Z4778,Z348,Z348⟩,⟨(R u89 Z1340 89),Z6092,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2074 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R (R Z7662 u54 54) u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u77 Z660 77),Z5117,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1549 96),(R (R Z6432 u54 54) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z7156,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7794,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z969,Z5513,Z969,Z969⟩,⟨Z1761,(R (R Z6684 u54 54) u118 118),Z1761,Z1761⟩,⟨(R u48 Z2465 48),(R Z7276 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3533⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3868,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1185,Z5872,Z1185,Z1185⟩,⟨(R Z1974 u118 118),Z6889,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2810 u51 51),Z7588,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z382,Z4820,Z382,Z382⟩,⟨(R u89 (R u75 Z1402 75) 89),Z6142,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2136,(R Z7049 u74 74),Z2136,Z2136⟩,⟨(R Z3047 u121 121),Z7683,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z724,Z5257,Z724,Z724⟩,⟨(R u96 Z1602 96),Z6470,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,(R Z7205 u74 74),Z2327,Z2327⟩,⟨Z3378,Z7812,Z3378,Z3378⟩⟩,⟨⟨Z1016,Z5581,Z1016,Z1016⟩,⟨Z1814,(R Z6754 u74 74),Z1814,Z1814⟩,⟨(R u112 Z2487 112),Z7491,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3704,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,Z5701,Z1040,Z1040⟩,⟨Z1856,Z6809,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z7524,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z4576,Z287,Z287⟩,⟨(R u32 Z1215 32),Z6002,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2019,(R (R Z6966 u54 54) u118 118),Z2019,Z2019⟩,⟨(R Z2866 u54 54),Z7616,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z478,Z4937,Z478,Z478⟩,⟨(R u96 Z1457 96),(R (R (R Z6214 u54 54) u74 74) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2188 u74 74),Z7114,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3134,(R (R Z7754 u54 54) u118 118),Z3134,Z3134⟩⟩,⟨⟨Z894,Z5362,Z894,Z894⟩,⟨(R u96 Z1649 96),Z6580,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R Z7229 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,(R (R Z7834 u54 54) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,⟨(R Z1094 u81 81),Z5787,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6843 u54 54) u118 118),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2664,(R (R Z7541 u54 54) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4751,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),Z6062,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2045 48),Z7010,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2970 u50 50),Z7649,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z585,Z5063,Z585,Z585⟩,⟨Z1519,Z6392,Z1519,Z1519⟩,⟨Z2229,(R Z7144 u61 61),Z2229,Z2229⟩,⟨Z3248,(R (R Z7777 u54 54) u118 118),Z3248,Z3248⟩⟩,⟨⟨(R Z932 u81 81),Z5430,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6632,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2428 112),(R Z7262 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3510⟩⟩,⟨⟨⟨Z186,Z3847,Z186,Z186⟩,⟨Z1148,Z5848,Z1148,Z1148⟩,⟨Z1929,(R (R Z6869 u54 54) u118 118),Z1929,Z1929⟩,⟨(R u113 Z2718 113),(R (R (R Z7560 u54 54) u61 61) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z352,Z4794,Z352,Z352⟩,⟨(R Z1359 u74 74),Z6114,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u9 Z2087 9),(R Z7033 u61 61),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3009,Z7667,Z3009,Z3009⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5164,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1559 96),Z6441,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R (R Z7163 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3320,(R (R Z7798 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z984 u81 81),Z5529,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1770,(R Z6712 u61 61),Z1770,Z1770⟩,⟨(R u112 Z2474 112),(R Z7280 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3595⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3878,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1189,(R (R Z5934 u54 54) u118 118),Z1189,Z1189⟩,⟨Z1990,Z6897,Z1990,Z1990⟩,⟨Z2817,Z7593,Z2817,Z2817⟩⟩,⟨⟨Z389,Z4848,Z389,Z389⟩,⟨(R u75 Z1406 75),Z6154,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2153,Z7083,Z2153,Z2153⟩,⟨Z3052,Z7734,Z3052,Z3052⟩⟩,⟨⟨(R Z749 u11 11),Z5275,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1606 96),Z6478,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2333,(R Z7209 u74 74),Z2333,Z2333⟩,⟨Z3393,(R Z7816 u61 61),Z3393,Z3393⟩⟩,⟨⟨Z1021,Z5586,Z1021,Z1021⟩,⟨Z1819,(R Z6758 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2507 113),Z7495,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3756,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5724,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1860,Z6816,Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z7528,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z4620,Z292,Z292⟩,⟨(R u32 Z1221 32),Z6016,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2023,Z6973,Z2023,Z2023⟩,⟨Z2885,(R (R Z7625 u54 54) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u75 Z548 75),Z4969,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1497 89),(R Z6228 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2201,(R (R Z7132 u54 54) u118 118),Z2201,Z2201⟩,⟨(R Z3152 u121 121),(R (R Z7760 u54 54) u118 118),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5389,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z6596,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7233 u54 54) u74 74) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R Z7842 u61 61),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3800,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1121 u54 54),Z5812,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1900,Z6853,Z1900,Z1900⟩,⟨Z2670,Z7546,Z2670,Z2670⟩⟩,⟨⟨Z332,Z4760,Z332,Z332⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6070,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z7018,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,Z7653,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z599 75),Z5078,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1531 32),Z6414,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2233 75),Z7148,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3260,(R Z7781 u61 61),Z3260,Z3260⟩⟩,⟨⟨Z941,Z5477,Z941,Z941⟩,⟨Z1749,Z6645,Z1749,Z1749⟩,⟨(R u112 Z2432 112),(R Z7266 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3517⟩⟩,⟨⟨⟨Z190,Z3854,Z190,Z190⟩,⟨Z1164,Z5857,Z1164,Z1164⟩,⟨Z1954,(R (R Z6875 u54 54) u118 118),Z1954,Z1954⟩,⟨(R u113 Z2725 113),(R Z7566 u61 61),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,Z4805,Z357,Z357⟩,⟨(R u89 (R u75 Z1389 75) 89),Z6124,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u9 Z2099 9),(R Z7040 u74 74),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3018,Z7671,Z3018,Z3018⟩⟩,⟨⟨(R Z692 u13 13),Z5193,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u32 Z1574 32),(R Z6448 u61 61),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z7167,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3331,(R (R Z7803 u54 54) u118 118),Z3331,Z3331⟩⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6726 u54 54) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R (R Z7285 u54 54) u74 74) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3620⟩⟩,⟨⟨⟨Z262,Z4096,Z262,Z262⟩,⟨Z1193,Z5960,Z1193,Z1193⟩,⟨Z1996,(R Z6907 u74 74),Z1996,Z1996⟩,⟨Z2831,Z7597,Z2831,Z2831⟩⟩,⟨⟨Z403,Z4867,Z403,Z403⟩,⟨(R u32 Z1426 32),(R Z6180 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z7089,Z2164,Z2164⟩,⟨Z3075,(R Z7740 u61 61),Z3075,Z3075⟩⟩,⟨⟨(R u77 Z765 77),Z5291,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1627 32),(R Z6490 u61 61),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u77 Z2339 77),(R Z7213 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3399,Z7820,Z3399,Z3399⟩⟩,⟨⟨Z1025,Z5624,Z1025,Z1025⟩,⟨Z1826,(R (R Z6763 u61 61) u74 74),Z1826,Z1826⟩,⟨(R u113 Z2516 113),(R Z7500 u61 61),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3660⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29940 ok29940)
