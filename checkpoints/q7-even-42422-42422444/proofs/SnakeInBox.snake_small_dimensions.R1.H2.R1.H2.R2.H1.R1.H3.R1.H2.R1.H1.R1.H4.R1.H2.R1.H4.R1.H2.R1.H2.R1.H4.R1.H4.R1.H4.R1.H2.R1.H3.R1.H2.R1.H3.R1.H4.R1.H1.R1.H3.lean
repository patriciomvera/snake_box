import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s33437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 3020234789) (lf 8043537104443686584344) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 6051162634893771505672) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1125990074984235044) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 819744752580083736) (lf 1006739467) (lf 1006739467)) (node (lf 11879686315) (lf 7896026204447548293148) (lf 11879686315) (lf 11879686315)) (node (lf 113813078204559) (lf 1071931485487693832) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 137452510462026) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 1116988376039227438) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593222676) (lf 7896107275837910876200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 8781316789903305113614) (lf 134704738771093) (lf 134704738771093)) (lf 68727732084829)) (node (node (lf 1677893641) (lf 6198817656675055681552) (lf 1677893641) (lf 1677893641)) (node (lf 8389107741) (lf 1071945231530573838) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 9002776801278559600660) (lf 1810525) (lf 1810525)) (lf 3440925))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 7895990173451506008088) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486230763086635018) (lf 639585920856735752) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1925291) (lf 9002902911963730853926) (lf 1925291) (lf 1925291))) (node (node (lf 13624500363) (lf 918823944650850332) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 6715398556030482104350) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465225) (lf 8781316788803793485836) (lf 5436465225) (lf 5436465225)) (node (lf 1135043461982863572) (lf 9076707920249398837318) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559497) (lf 963870386754863158) (lf 114910844559497) (lf 114910844559497)) (node (lf 7986405415) (lf 7896026217641687826484) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068499) (lf 7453250295785603809294) (lf 135804653068499) (lf 135804653068499)) (lf 16846151871)) (node (node (lf 14698373277) (lf 7600842263873569800208) (lf 14698373277) (lf 14698373277)) (node (lf 4228243487) (lf 11006148641) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1071938082557460500) (lf 16980353237) (lf 16980353237)) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 89464347826477860678582280) (lf 7600896311467144855576) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082829) (lf 8781388844198808289288) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957100478636) (lf 134151828045866) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 112710479126669) (lf 1134996726899245086) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651750) (lf 9150512888952648220702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 93467883945996) (lf 16174948553) (lf 16174948553)) (node (lf 16577781975) (lf 1126034055449444456) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 1080976071694614604) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639529) (lf 738678858701897736) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 7748542316153569624078) (lf 8120901705) (lf 8120901705)) (lf 3293443)) (node (node (lf 10478164998020239958036) (lf 6715317487938654404632) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1564833) (lf 11409825834) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 7305676355290286866468) (lf 14967038159) (lf 14967038159)) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 837759150552727568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342104577746755594) (lf 6420178592157042720796) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 52232104534087) (lf 108860778528776) (lf 52232104534087) (lf 52232104534087)) (node (lf 131407143362735) (lf 1098971775352242218) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 25840603750407) (lf 810742501865848876) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879702701) (lf 9150368779262130241576) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739747986) (lf 8781541968785162420236) (lf 981902380739747986) (lf 981902380739747986)) (lf 2056315)) (node (node (lf 954862087519248530) (lf 1135043456478969976) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11585104751533025091626) (lf 10805673996) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 12765696389844770185290) (lf 738671709728833556) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3211535)) (node (node (lf 999903581619609742) (lf 7822131139562495524888) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12027664488512367419398) (lf 909835987185123398) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1777825) (lf 7453376408669798318116) (lf 1777825) (lf 1777825)) (lf 3391821)))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 94569275629730) (lf 7379472332187444281368) (lf 94569275629730) (lf 94569275629730)) (node (lf 99135754527527676485877768) (lf 7453115184498247565320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121098345) (lf 7453250308979743342630) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033287691) (lf 927831143637172248) (lf 5033287691) (lf 5033287691)) (node (lf 11611234445) (lf 6420223629252828135454) (lf 11611234445) (lf 11611234445)) (node (lf 131406606491847) (lf 6051171644292049518604) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727597867093) (lf 135254024044626) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 918833290969448500) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 7822347321140702724136) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 7453223274187839537166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14020102025499227422780)) (node (node (lf 119307280490633) (lf 6715326490739862650896) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091067) (lf 738678859507204116) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 9932963860) (lf 6241869853) (lf 6241869853)) (lf 3408159))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 6715425574329711493144) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314784459) (lf 6272559592575707807752) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250187) (lf 9002956955159259398182) (lf 16846250187) (lf 16846250187))) (node (node (lf 42332338626565) (lf 981874339434151964) (lf 42332338626565) (lf 42332338626565)) (node (lf 34637770711055) (lf 7600869293167915466782) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 6272631652368769122316) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 9003083073541012045894) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252850312) (lf 1135007172595253302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104465954168998) (lf 7896134307331279798330) (lf 104465954168998) (lf 104465954168998)) (node (lf 999917878962176198) (lf 108861181181966) (lf 999917878962176198) (lf 999917878962176198)) (lf 137455464202462)) (node (node (lf 14698373267) (lf 7896044212248988041232) (lf 14698373267) (lf 14698373267)) (node (lf 1564859) (lf 909817295487451172) (lf 1564859) (lf 1564859)) (node (lf 16980353181) (lf 9076897043945958047764) (lf 16980353181) (lf 16980353181)) (lf 3506477))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 9150485864056349065240) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738507) (lf 6272640657369000624136) (lf 14832738507) (lf 14832738507)) (node (lf 62129856700463) (lf 7748524317148222898218) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918820095555379338) (lf 819747502097350696) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8781505959233624260750) (lf 8043744273325080887326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9002776796880513089548) (lf 1728595) (lf 1728595)) (lf 66528440393833)) (node (node (lf 46732801122309) (lf 1080977171206242382) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639129) (lf 891801246032773128) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 9002956941965119864846) (lf 16711885015) (lf 16711885015)) (lf 3416479)) (node (node (lf 12684861589) (lf 7895909108658213191704) (lf 12684861589) (lf 12684861589)) (node (lf 1515697) (lf 945849391041364010) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 8781415881189735350308) (lf 14966972575) (lf 14966972575)) (lf 3227975))) (node (node (node (lf 110510650499207) (lf 954852740864573456) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167055019) (lf 7600770212876601507868) (lf 129205167055019) (lf 129205167055019)) (node (lf 61029271330887) (lf 130851011411976) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577380161132323209296) (lf 111063962566726) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81605370723237347941498886) (lf 954857689941966892) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879686313) (lf 7896017203845363302440) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 9002920912068589207564) (lf 1744981) (lf 1744981)) (lf 16980599027)) (node (node (lf 5838725145) (lf 6346364587667236257808) (lf 5838725145) (lf 5838725145)) (node (lf 16845856939) (lf 88520082128908) (lf 16845856939) (lf 16845856939)) (node (lf 14832853195) (lf 9224110708565712601108) (lf 14832853195) (lf 14832853195)) (lf 3408145)) (node (node (lf 270361) (lf 9150296712871999160344) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 1107994367903711265) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 9002902910864219226148) (lf 1990887) (lf 1990887)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 8043555118842196099096) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 9002641686692668473352) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 115459861659686) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155211) (lf 1116982327987077144) (lf 1155211) (lf 1155211)) (node (lf 11611185293) (lf 7379454321087469649950) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297862) (lf 639588119879991308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727329169461) (lf 16778215528) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 1080962877555081268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1098981675520925860) (lf 9150548923247225389096) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7986667603) (lf 91268994875406) (lf 7986667603) (lf 7986667603)) (lf 16980599005)) (node (node (lf 972878685320454280) (lf 7895918111459421437968) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 891801246838079508) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 137448886583316) (lf 8389369933) (lf 8389369933)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 7379517368183718068248) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 666607518621007880) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16980467885) (lf 1107976775717945382) (lf 16980467885) (lf 16980467885))) (node (node (lf 42333143932933) (lf 819744752982736926) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403519221903) (lf 9150404802561591132190) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965201) (lf 9076536751577721241612) (lf 7583965201) (lf 7583965201)) (node (lf 205616728432694) (lf 9002956974950468698186) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 5570207763) (lf 1116994973108994106) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974287311014) (lf 88520082333708) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568553951430) (lf 130851414065166) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056893)) (node (node (lf 981886983952629906) (lf 7896134284241535614992) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 12819226783) (lf 765703206922960934) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 7453232293481722200100) (lf 6376087583) (lf 6376087583)) (lf 3359035))) (node (node (node (lf 22541129293829) (lf 734170311808974864) (lf 22541129293829) (lf 22541129293829)) (node (lf 792726454291169416) (lf 7896134288639582126104) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432077) (lf 9002758780282980319240) (lf 14027432077) (lf 14027432077)) (node (lf 16175194343) (lf 9076689890457726533674) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 927833893154439208) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 7379472340983537303592) (lf 3288719377) (lf 3288719377)) (node (lf 1522263958689046546) (lf 115458116829196) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 113643749955257345633878072)) (node (node (lf 117108525670547) (lf 1135023665269669972) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 1071945231127920648) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 1125977980356329486) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 6346391613663047041048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295867593) (lf 13288874054) (lf 14295867593) (lf 14295867593)) (node (lf 1827037) (lf 108862657576996) (lf 1827037) (lf 1827037)) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 1116982327450206224) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913991695749628042) (lf 9150296715071022415900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 891787499989942280) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 134153707094086) (lf 16175194321) (lf 16175194321))) (node (node (lf 113809185431687) (lf 810743601377476654) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686377) (lf 7896026211044618059816) (lf 16174686377) (lf 16174686377)) (node (lf 14564368595) (lf 1098955282677825548) (lf 14564368595) (lf 14564368595)) (lf 139105067229371)) (node (node (lf 5838725139) (lf 7895891089861657165840) (lf 5838725139) (lf 5838725139)) (node (lf 4094124077) (lf 738678859104550926) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 747678908983590932) (lf 138003676356811) (lf 138003676356811)) (lf 3178773)) (node (node (lf 1319065) (lf 6641584554839210524696) (lf 1319065) (lf 1319065)) (node (lf 118210990497927) (lf 1107996569813041226) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 8781559996377811468324) (lf 1990819) (lf 1990819)) (lf 3195219)))) (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 7379481339386699038744) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 6124958618387998687240) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 135251071254566) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 774708756574732316) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 8043537107742221467678) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 81373255860236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 135256305746036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059469) (lf 900819991971561526) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 9150485876150976970798) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 8781397854696597929998) (lf 119311441748167) (lf 119311441748167)) (lf 16846348511)) (node (node (lf 12550643859) (lf 7600833256674315042832) (lf 12550643859) (lf 12550643859)) (node (lf 4228341807) (lf 1071945231933227028) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 8781559987581718446100) (lf 14832853197) (lf 14832853197)) (lf 3309863))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 7896026202248525037592) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493458444) (lf 6272631650169745866760) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16174915757) (lf 111062083518506) (lf 16174915757) (lf 16174915757))) (node (node (lf 112709673787531) (lf 927831144039825438) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 7600977379558972555294) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 7453232280287582666764) (lf 14027448465) (lf 14027448465)) (node (lf 16712130775) (lf 1071972167417921618) (lf 16712130775) (lf 16712130775))) (node (node (lf 1728659) (lf 1117002669690388552) (lf 1728659) (lf 1728659)) (node (lf 3825655849) (lf 108862456733766) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 7748524301755060109326) (lf 8120901719) (lf 8120901719)) (lf 3195139)) (node (node (lf 33537050976269) (lf 5829873772398985314328) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788214909369626001440) (lf 909818394999078950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 9002758795676143108132) (lf 14967070935) (lf 14967070935)) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 774708755769425936) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 8043744270026546003992) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7748398197666958622728) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 9076707904856236048426) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43432789811215) (lf 1080956280485314600) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 135249326424076) (lf 133605361361107) (lf 133605361361107)) (lf 136905708437720)) (node (node (lf 117110136348821) (lf 1135024764781297750) (lf 117110136348821) (lf 117110136348821)) (node (lf 9150418326558640242840) (lf 666609719321985036) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150562459341049888920) (lf 6125057704176870785044) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3326217)) (node (node (lf 10551960982613844549646) (lf 6862900447727854010392) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1736908) (lf 15973228654) (lf 1736908) (lf 1736908)) (node (lf 1810649) (lf 130852890460196) (lf 1810649) (lf 1810649)) (lf 3244363))) (node (node (node (lf 900812294115631238) (lf 756694357796782104) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 24741897609229) (lf 7600815248872875294748) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 9002920909869565952008) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 13556842570) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 927837191689322542) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 7600896320263237877800) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416787) (lf 6272559595874242691086) (lf 16443416787) (lf 16443416787)) (lf 16846119099)) (node (node (lf 10256632915856673882118) (lf 6420169578360718196752) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 4094074909) (lf 9530515470) (lf 4094074909) (lf 4094074909)) (node (lf 14698569931) (lf 7453250299084138692628) (lf 14698569931) (lf 14698569931)) (lf 3326231)) (node (node (lf 1400995) (lf 7527028270378879615000) (lf 1400995) (lf 1400995)) (node (lf 963883583378350214) (lf 1108000967859552338) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 958501) (lf 945846088681275428) (lf 958501) (lf 958501)) (lf 3342675))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 2751766533) (lf 8855193843688383250456) (lf 2751766533) (lf 2751766533)) (node (lf 44535120453641) (lf 6124949611188743929864) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 9224443983734231646244) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 837759151089598488) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059301) (lf 7600977378459460927516) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606491851) (lf 1098953083654569992) (lf 131406606491851) (lf 131406606491851)) (node (lf 16846315731) (lf 14093713490) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842271574581174410) (lf 819754099167117364) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101716973625493) (lf 8043681228427855724584) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 6125057700878335901710) (lf 16443482325) (lf 16443482325)) (lf 68727732084797)) (node (node (lf 3825410069) (lf 6346391609265000529936) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 1098966829294845966) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 108861583835156) (lf 6241869909) (lf 6241869909)) (lf 3473693))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 8043564126041450856472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486237360156401674) (lf 8781289765007005958152) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846282987) (lf 9076689888258703278118) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 927831143905607708) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 7379481342685233922078) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965263) (lf 9002677717688710758412) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 945864780378947654) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6493974569610265067656) (lf 981884785264377910) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437512784544570728486) (lf 8043744285419708792884) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 135804116164807) (lf 7748398200965493506062) (lf 135804116164807) (lf 135804116164807)) (lf 16577847519)) (node (node (lf 12550660243) (lf 7379517363785671557136) (lf 12550660243) (lf 12550660243)) (node (lf 12819325111) (lf 11007172644) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1098959680724336660) (lf 14832803997) (lf 14832803997)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 7896044216647034552344) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738507) (lf 9002749773083725561864) (lf 14832738507) (lf 14832738507)) (node (lf 138554170245292) (lf 135251339690026) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 112711552868493) (lf 774711505823563816) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781442908838841073806) (lf 9298086841542593069086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399313) (lf 7305676342096147333132) (lf 14027399313) (lf 14027399313)) (lf 16577650871)) (node (node (lf 46730922074117) (lf 1117004868713644108) (lf 46730922074117) (lf 46730922074117)) (node (lf 8120639513) (lf 747686057956655112) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 909805197034340366) (lf 8120901657) (lf 8120901657)) (lf 3318163)) (node (node (lf 10478164998020239958028) (lf 7379400274593406222360) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1548473) (lf 11409563690) (lf 1548473) (lf 1548473)) (node (lf 1827031) (lf 7453250307880231714852) (lf 1827031) (lf 1827031)) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 900809545336029200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342104577880973322) (lf 6641539521041959993372) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 61028197556295) (lf 111059801817096) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 1107978974741200938) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863536647) (lf 819749701120606252) (lf 43433863536647) (lf 43433863536647)) (node (lf 11879702697) (lf 6715425583125804515368) (lf 11879702697) (lf 11879702697)) (node (lf 1089988771796639890) (lf 7748542315054057996300) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 68727731871803)) (node (node (lf 2080579603) (lf 5756068777307456864272) (lf 2080579603) (lf 2080579603)) (node (lf 16845873339) (lf 891801246301208588) (lf 16845873339) (lf 16845873339)) (node (lf 121510733439179) (lf 8781388850795878055956) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 1318945) (lf 7895918115857467949080) (lf 1318945) (lf 1318945)) (node (lf 1468216364308684806) (lf 945864784204152902) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1712289) (lf 7748524313849688014884) (lf 1712289) (lf 1712289)) (lf 3457357)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 98967322140834) (lf 7527046284777389129752) (lf 98967322140834) (lf 98967322140834)) (node (lf 14027399367) (lf 7748263089678137262088) (lf 14027399367) (lf 14027399367)) (node (lf 7584161865) (lf 765703203097755686) (lf 7584161865) (lf 7584161865))) (node (node (lf 5033517067) (lf 954852741401444376) (lf 5033517067) (lf 5033517067)) (node (lf 11879686309) (lf 6641584558137745408030) (lf 11879686309) (lf 11879686309)) (node (lf 122609439662223) (lf 6272532573176966791180) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 15972810856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 927840490224205876) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460773) (lf 9150512894450206359592) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 738668411193950222) (lf 1761367) (lf 1761367)) (lf 14020102025498824769596)) (node (node (lf 828750302635262088) (lf 7379409277394614468624) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685058221) (lf 747686058761961492) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 130851816718356) (lf 6241820749) (lf 6241820749)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3277175) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 7379508360984463310872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 81372987424776) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 9076743931454231822374) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 1134996726765027356) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 7822230222052832739358) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 90169349013516) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 9076897071433748742214) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 927843788759089210) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 7896134315027861192776) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101266) (lf 111060204470286) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 137455464071358)) (node (node (lf 14698373259) (lf 7600959357463881646096) (lf 14698373259) (lf 14698373259)) (node (lf 12819292335) (lf 90170758856740) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 6272640672762163413028) (lf 1826911) (lf 1826911)) (lf 3391797))) (node (node (node (lf 891803995215036551) (lf 3506557) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 101716168319113) (lf 9298059816646293913624) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980237) (lf 91268592222216) (lf 13758980237) (lf 13758980237)) (node (lf 201218144985134) (lf 891806191687614506) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 918828891648401546) (lf 837761900606865448) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1450033) (lf 8855401012569777553438) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 9076563773175485513740) (lf 50033618231379) (lf 50033618231379)) (lf 66528440295481)) (node (node (lf 83417800140907063963435012) (lf 1135020366734786638) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622839) (lf 909815644542287880) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 1071934784022577166) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 14832345237) (lf 8043483061248158040088) (lf 14832345237) (lf 14832345237)) (node (lf 1515681) (lf 93469293740074) (lf 1515681) (lf 1515681)) (node (lf 1826975) (lf 9002776810074652622884) (lf 1826975) (lf 1826975)) (lf 3260743))) (node (node (node (lf 110511187370119) (lf 963859940119330832) (lf 110511187370119) (lf 110511187370119)) (node (lf 6862972516324592599178) (lf 7895918118056491204636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 61028197523471) (lf 134149546344456) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 115462009143366) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 81605370723245044522893318) (lf 963864889196724268) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879686289) (lf 7379517376979811090472) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 945832894541742092) (lf 64327135158293) (lf 64327135158293)) (lf 16980599003)) (node (node (lf 5838675975) (lf 6420151563962208682000) (lf 5838675975) (lf 5838675975)) (node (lf 1126004373065261226) (lf 1071945231396356108) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122610245066955) (lf 6272640663966070390804) (lf 122610245066955) (lf 122610245066955)) (lf 3457297)) (node (node (lf 270353) (lf 9297870665461944008728) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 945866983227408458) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 9224263839749136498724) (lf 1892515) (lf 1892515)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 1324083581899038726) (lf 8855211858086892765208) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14027399305) (lf 9076428662987640897544) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642313) (lf 11140923430) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 1134996726496591896) (lf 11476770955) (lf 11476770955)) (node (lf 12684992653) (lf 7600815249972386922526) (lf 12684992653) (lf 12684992653)) (node (lf 8191291231262545068174) (lf 6051198665889813790732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 134156391448686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072136) (lf 1116991674574110772) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1098981675520925844) (lf 7527055302971760164908) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6376054855) (lf 7305658328797149446158) (lf 6376054855) (lf 6376054855)) (lf 16980598973)) (node (node (lf 7969822190145161560200) (lf 8043492064049366286352) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091053) (lf 909815645347594260) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 9002902902068126203924) (lf 6241755165) (lf 6241755165)) (lf 3211559))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 31338833174565) (lf 7527091320773662916632) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173263995018) (lf 8781316786604770230280) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 15772262573) (lf 1125991174495862822) (lf 15772262573) (lf 15772262573))) (node (node (lf 42334217805837) (lf 837759151492251678) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 9297978755151535980574) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 9224110704167666089996) (lf 14027448525) (lf 14027448525)) (node (lf 205616661053494) (lf 9076743951245441122378) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 679955) (lf 927851485340483656) (lf 679955) (lf 679955)) (node (lf 135252682399910) (lf 88520216551438) (lf 135252682399910) (lf 135252682399910)) (node (lf 1777753) (lf 134149948997646) (lf 1777753) (lf 1777753)) (lf 1056889)) (node (node (lf 981886983952629898) (lf 9150512881256066826256) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 1564847) (lf 11140382753) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 7748380198661611896868) (lf 6376054863) (lf 6376054863)) (lf 3391803))) (node (node (node (lf 40133315338245) (lf 734172510832263184) (lf 40133315338245) (lf 40133315338245)) (node (lf 828755251310133384) (lf 8043708241229526974488) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1810637) (lf 93467615510536) (lf 1810637) (lf 1810637)) (node (lf 132507192058031) (lf 9224263843047671382058) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 17043571204107) (lf 954855490918711336) (lf 17043571204107) (lf 17043571204107)) (node (lf 7583703087) (lf 7600833269868454576168) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157712302098) (lf 9396092940) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 136905775554777)) (node (node (lf 99516339658901) (lf 981902377450422358) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416524441) (lf 1098966828892192776) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 9003083042754686468110) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 1302559) (lf 6420178589958019465240) (lf 1302559) (lf 1302559)) (node (lf 14228750536) (lf 13557309514) (lf 14228750536) (lf 14228750536)) (node (lf 1827033) (lf 111061680865316) (lf 1827033) (lf 1827033)) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 1134996725959720976) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 9297870667660967264284) (lf 1417261) (lf 1417261)) (node (lf 131405666967755) (lf 9002902895471056437256) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194289) (lf 135253218738246) (lf 16175194289) (lf 16175194289))) (node (node (lf 96217938927759) (lf 819750800632234030) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 8043600163634562908200) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771155) (lf 9076870017950147264524) (lf 134704738771155) (lf 134704738771155)) (lf 139105067032763)) (node (node (lf 5838725127) (lf 8043465042451602014224) (lf 5838725127) (lf 5838725127)) (node (lf 4094124061) (lf 747686058359308302) (lf 4094124061) (lf 4094124061)) (node (lf 14967070923) (lf 8781397857995132813332) (lf 14967070923) (lf 14967070923)) (lf 3277077)) (node (node (lf 1319057) (lf 6715371531134182948888) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 1126010968322555978) (lf 127008023109831) (lf 127008023109831)) (node (lf 133056612319394) (lf 9002920925262728740900) (lf 133056612319394) (lf 133056612319394)) (lf 3227987)))) (node (node (node (node (lf 89070240874630) (lf 3408241) (lf 89070240874630) (lf 89070240874630)) (node (lf 96218610196615) (lf 7527055291976643887128) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 78074452492296) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 137450094542886) (lf 1958123) (lf 1958123))) (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 9150341752166807830558) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 7453151215494289850380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 137455329034356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316511015049) (lf 918834390481076278) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655847) (lf 7600977388355065577518) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415315) (lf 9002758783581515202574) (lf 135804250415315) (lf 135804250415315)) (lf 16846348479)) (node (node (lf 14698127507) (lf 7895981161854204739600) (lf 14698127507) (lf 14698127507)) (node (lf 4228341791) (lf 1098966829697499156) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 9002920916466635718676) (lf 16980353243) (lf 16980353243)) (lf 3326247))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 31338833174537) (lf 8043600154838469885976) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495245659191222284) (lf 90169080578056) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980222125) (lf 115460130095146) (lf 16980222125) (lf 16980222125))) (node (node (lf 95118293049483) (lf 963859941058854942) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458746023) (lf 7896125284738862252062) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 747674510937079820) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 9003083080138081812562) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 954875282128011340) (lf 1220629) (lf 1220629)) (node (lf 8120639543) (lf 725156514947497992) (lf 8120639543) (lf 8120639543)) (node (lf 5973401625) (lf 891790798524825614) (lf 5973401625) (lf 5973401625)) (lf 3219847)) (node (node (lf 51129237020685) (lf 6198808653873847435288) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564861) (lf 945847192018108454) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 9076545771971115532324) (lf 14967070927) (lf 14967070927)) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 783715955024183312) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 9150548914451132366872) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 765686710423339016) (lf 44535523139655) (lf 44535523139655)) (node (lf 131407411798191) (lf 945849387216158762) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 43433863553039) (lf 1116985077504344104) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 7600842277067709333544) (lf 3288670225) (lf 3288670225)) (node (lf 120410819158163) (lf 137448349712396) (lf 120410819158163) (lf 120410819158163)) (lf 1121531563521802424)) (node (node (lf 810733705035423890) (lf 1080983768276009050) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1531963) (lf 738678858970333196) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 6272631656766815633428) (lf 1794139) (lf 1794139)) (lf 3391755)) (node (node (lf 12819095695) (lf 7379409281792660979736) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 16375881844) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 134151425392676) (lf 1810641) (lf 1810641)) (lf 3260747))) (node (node (node (lf 900812294652502150) (lf 774708756306296856) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538124898317) (lf 7600833263271384809500) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967695) (lf 945830695518486536) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 130855440597066) (lf 16846332147) (lf 16846332147))) (node (node (lf 113811198828687) (lf 954858789453594670) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363464596172608667668) (lf 7527172394363048755240) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14295916693) (lf 81373390077966) (lf 14295916693) (lf 14295916693)) (lf 138005018534075)) (node (node (lf 10256777031044749737990) (lf 6715317483540607893520) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 8389107765) (lf 891801246435426318) (lf 8389107765) (lf 8389107765)) (node (lf 16846119123) (lf 7748398204264028389396) (lf 16846119123) (lf 16846119123)) (lf 3408153)) (node (node (lf 1351717) (lf 7600815246673852039192) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 1126034058066739316) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577847527) (lf 9002956954059747770404) (lf 16577847527) (lf 16577847527)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 3020201989) (lf 9150341748868272947224) (lf 3020201989) (lf 3020201989)) (node (lf 48933166964745) (lf 6272523563778688778248) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 93469628776486) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 900809545872900120) (lf 5033271307) (lf 5033271307)) (node (lf 95119232770189) (lf 8043744272225569259548) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439694991) (lf 9076870015751124008968) (lf 122609439694991) (lf 122609439694991)) (node (lf 1126035163149394130) (lf 130855977467986) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 7600842271574581174406) (lf 837768497676632116) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702591025317) (lf 9150485872852442087464) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 6272631653468280750094) (lf 14832803989) (lf 14832803989)) (lf 14020102025499227619420)) (node (node (lf 5972893717) (lf 6420178585559972954128) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 1107974028549603342) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 111060607123476) (lf 6241869901) (lf 6241869901)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 9150368770466037219352) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486237360290619402) (lf 6051198663690790535176) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040943819) (lf 909818391173873702) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 954852741669879836) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637770743823) (lf 7600842271570151194654) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465169) (lf 9076464693983683182604) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 1071965570348154950) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674566190327676371080) (lf 1080963977066709046) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 8043744286519220420662) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 9002776797980024717326) (lf 135804653068487) (lf 135804653068487)) (lf 16577847487)) (node (node (lf 14698143891) (lf 7527091316375616405520) (lf 14698143891) (lf 14698143891)) (node (lf 12819325103) (lf 11006910500) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1107966880113295380) (lf 16980353229) (lf 16980353229)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335525) (lf 7600959361861928157208) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679563) (lf 9076536749378697986056) (lf 1679563) (lf 1679563)) (node (lf 138554572898476) (lf 137450362978346) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 112711552966797) (lf 783718705078321192) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 7896161313535881281566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948497) (lf 7453250294686092181516) (lf 16174948497) (lf 16174948497)) (lf 9150697582724241866934)) (node (node (lf 46732801155093) (lf 1135019267223158860) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 765700456466169864) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 9076707889463073259534) (lf 14564384981) (lf 14564384981)) (lf 3326211)) (node (node (lf 85837127663781805736230924) (lf 7526974227183351070744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 891806195512819754) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 7748398213060121411620) (lf 14967038111) (lf 14967038111)) (lf 3162439))) (node (node (node (lf 79791760605869319544422404) (lf 918823943845543952) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 6715326497336932417564) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 115457848393736) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 1125993373519118378) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 43433863667727) (lf 900814494413422636) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 7379508369780556333096) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970819895442) (lf 909804097522712588) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 1702428837122097210)) (node (node (lf 5838675987) (lf 5829855753602429288464) (lf 5838675987) (lf 5838675987)) (node (lf 12819325099) (lf 909815644810723340) (lf 12819325099) (lf 12819325099)) (node (lf 138003542139091) (lf 9002749779680795328532) (lf 138003542139091) (lf 138003542139091)) (lf 3293455)) (node (node (lf 270367) (lf 8043492068447412797464) (lf 270367) (lf 270367)) (node (lf 1468220762355195910) (lf 108862456528966) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 999920078052524192) (lf 891802893152731172) (lf 999920078052524192) (lf 999920078052524192)) (lf 3490125)))) (node (node (node (node (lf 1161938600137375748) (lf 3539297) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 98967590576290) (lf 7600833261072361553944) (lf 98967590576290) (lf 98967590576290)) (node (lf 14564270279) (lf 630578721601978376) (lf 14564270279) (lf 14564270279)) (node (lf 7584161833) (lf 108862791794726) (lf 7584161833) (lf 7584161833))) (node (node (lf 9814001136676590682123) (lf 963859940656201752) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 11879686285) (lf 6715371534432717832222) (lf 11879686285) (lf 11879686285)) (node (lf 131405532684431) (lf 78074720927756) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528305913909) (lf 16375513192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854089) (lf 954862087988478004) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 7896161319033439420456) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 8781388847497343172622) (lf 65426781003847) (lf 65426781003847)) (lf 16980599029)) (node (node (lf 972865490711117960) (lf 7526983229984559317008) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12685058205) (lf 765700457271476244) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 134150351650836) (lf 8389369941) (lf 8389369941)) (lf 3473695))) (node (node (node (lf 73735) (lf 3309943) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 7600869289869380583448) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398221003) (lf 7453151213295266594824) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772246187) (lf 1071947978162110502) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 756694358199435294) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 7896026205547059920926) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965257) (lf 7453223273088327909388) (lf 7583965257) (lf 7583965257)) (node (lf 66528440148023) (lf 945866979402203210) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1204243) (lf 954865386523361338) (lf 1204243) (lf 1204243)) (node (lf 135252682408119) (lf 8855365006862502707272) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108004270019068102) (lf 115458251046926) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 137454927200446)) (node (node (lf 837756402579685514) (lf 7600977371862391160848) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 12819292319) (lf 90168611373092) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 91270471270436) (lf 6376087639) (lf 6376087639)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7896125281440327368728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712333) (lf 747672311913824264) (lf 1712333) (lf 1712333)) (node (lf 1648379043718479918) (lf 8781541985277836836906) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 918828892453707914) (lf 900812295390167080) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719405) (lf 9150548917749667250206) (lf 3288719405) (lf 3288719405)) (node (lf 1522266157846528083) (lf 108861046964236) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 113643749955258445950812216)) (node (node (lf 83418980732527781374738436) (lf 963886879429279828) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 945844441561317384) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1098956382189453326) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 12684861581) (lf 8855139800492854706200) (lf 12684861581) (lf 12684861581)) (node (lf 1450145) (lf 1071950180607967274) (lf 1450145) (lf 1450145)) (node (lf 1056861) (lf 9076563786369625047076) (lf 1056861) (lf 1056861)) (lf 3293511))) (node (node (node (lf 92919001391241) (lf 981874338628845584) (lf 92919001391241) (lf 92919001391241)) (node (lf 8633859947400709554314) (lf 8043492070646436053020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 135249057988616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991730552880) (lf 13288407110) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96216999387275) (lf 1080958479508570156) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686381) (lf 7600878305864728363048) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731860) (lf 8781596011980690964492) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 16980598971)) (node (node (lf 5838921753) (lf 7526956208386795044880) (lf 5838921753) (lf 5838921753)) (node (lf 1548349) (lf 1125988426924900364) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 91269397528596) (lf 138003676356819) (lf 138003676356819)) (lf 3490065)) (node (node (lf 1319071) (lf 6346436649659320827928) (lf 1319071) (lf 1319071)) (node (lf 113812943986823) (lf 111061479784522) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 7748542328248197529636) (lf 1990891) (lf 1990891)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 1324087979945549830) (lf 6641611576436974796824) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14564270217) (lf 5460875831733246869512) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642281) (lf 130853024677926) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624254603) (lf 734173611149213724) (lf 13624254603) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 7822176178857304195102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 6124985642184786214924) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664576213) (lf 135255903092846) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 1135006073083625524) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098979476296204436) (lf 7600977387255553949740) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 7986733143) (lf 7453232281387094294542) (lf 7986733143) (lf 7986733143)) (lf 1139548161054572732)) (node (node (lf 12550660253) (lf 6420241635954756255760) (lf 12550660253) (lf 12550660253)) (node (lf 16980091037) (lf 945844442366623764) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 7748542319452104507412) (lf 8389369885) (lf 8389369885)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 7600878297068635340824) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 9002677715489687502856) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980517069) (lf 9003083055948826001446) (lf 16980517069) (lf 16980517069))) (node (node (lf 81000834017446539126980612) (lf 900809546275553310) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 7896044219945569435678) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027448521) (lf 6272640659568023879692) (lf 14027448521) (lf 14027448521)) (node (lf 16712130803) (lf 1071967769371410506) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220755) (lf 963880282359513160) (lf 1220755) (lf 1220755)) (node (lf 1515577) (lf 91270270689318) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 135249460641806) (lf 5973401685) (lf 5973401685)) (lf 1056881)) (node (node (lf 981886983818330250) (lf 9298086833846011674640) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 1564831) (lf 11141390374) (lf 1564831) (lf 1564831)) (node (lf 6376054815) (lf 747687705076613156) (lf 6376054815) (lf 6376054815)) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 734173610343907344) (lf 40133852209157) (lf 40133852209157)) (node (lf 828759099802173576) (lf 9150512885654113337368) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1679501) (lf 7305676339897124077576) (lf 1679501) (lf 1679501)) (node (lf 16175194319) (lf 909820590197129258) (lf 16175194319) (lf 16175194319))) (node (node (lf 25839664226311) (lf 963862690173468712) (lf 25839664226311) (lf 25839664226311)) (node (lf 3288703017) (lf 6641611585233067819048) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519826) (lf 130851279847436) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 136905775554745)) (node (node (lf 117108525703317) (lf 1080981569252753494) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622825) (lf 725157614727577612) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 9076870019049658892302) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 4228112399) (lf 6641539518842936737816) (lf 4228112399) (lf 4228112399)) (node (lf 1671368) (lf 14094180434) (lf 1671368) (lf 1671368)) (node (lf 1827025) (lf 115459727441956) (lf 1827025) (lf 1827025)) (lf 3539273))) (node (node (node (lf 756688309946753158) (lf 734172511369134104) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941055131661) (lf 6420223628153316507676) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858300559) (lf 7748542312855034740744) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507191877809) (lf 137452242026566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113810124972175) (lf 837765199141748782) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855234388183685070992) (lf 9150404808059149271080) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832804051) (lf 6051198666989325418510) (lf 14832804051) (lf 14832804051)) (lf 16846315739)) (node (node (lf 5838921759) (lf 8855121781696298680336) (lf 5838921759) (lf 5838921759)) (node (lf 8389107771) (lf 765700456868823054) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 93468420816916) (lf 16846151899) (lf 16846151899)) (lf 3211543)) (node (node (lf 1351843) (lf 6862945483724127797272) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 115459526295634) (lf 118211393151111) (lf 118211393151111)) (node (lf 958569) (lf 9076707901557701165092) (lf 958569) (lf 958569)) (lf 3277139)))) (node (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 7600842268271616311320) (lf 127005338443943) (lf 127005338443943)) (node (lf 1486237360290627659) (lf 7305550239107557474312) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2056427) (lf 7748524314949199642662) (lf 2056427) (lf 2056427))) (node (node (lf 1400971) (lf 810737553593761820) (lf 1400971) (lf 1400971)) (node (lf 61026184060967) (lf 7527046288075924013086) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 7748299120674179547148) (lf 1712209) (lf 1712209)) (node (lf 136905641074869) (lf 137455463252086) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059465) (lf 927841589735833654) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228309031) (lf 8855364992568851546158) (lf 4228309031) (lf 4228309031)) (node (lf 135804250415303) (lf 93468018163726) (lf 135804250415303) (lf 135804250415303)) (lf 16846282975)) (node (node (lf 12550643851) (lf 7379481334988652527632) (lf 12550643851) (lf 12550643851)) (node (lf 4228309039) (lf 1107974028952256532) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 945837292588253204) (lf 14832853149) (lf 14832853149)) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 9150404799263056248856) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432139) (lf 7453223270889304653832) (lf 14027432139) (lf 14027432139)) (node (lf 138554573144268) (lf 11409358890) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 112710479093899) (lf 1080953531370700830) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384938639) (lf 7896134291938117009438) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 8781397853597086302220) (lf 16174948557) (lf 16174948557)) (node (lf 16577880279) (lf 9076897078030818508882) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 963882481382768716) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825639449) (lf 725157614459142152) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 8781541969884674048014) (lf 8120901717) (lf 8120901717)) (lf 3227907)) (node (node (lf 10478020867438799912972) (lf 6346382606463792283672) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564857) (lf 91270270484518) (lf 1564857) (lf 1564857)) (node (lf 1827035) (lf 9224119724561060380708) (lf 1827035) (lf 1827035)) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 810737552788455440) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833034) (lf 6198817663272125448220) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535523139599) (lf 9002776794681489833992) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 9002956957358282653738) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789794827) (lf 1134999476013858856) (lf 43432789794827) (lf 43432789794827)) (node (lf 7583703081) (lf 7895990182247599030312) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 7453376395475658784780) (lf 133605361377491) (lf 133605361377491)) (lf 136905708208312)) (node (node (lf 954848893111279762) (lf 1135026963804553306) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11585104751533025091626) (lf 747686058225090572) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 67626341195859) (lf 90169885884436) (lf 67626341195859) (lf 67626341195859)) (lf 3178765)) (node (node (lf 14966579343) (lf 7526983234382605828120) (lf 14966579343) (lf 14966579343)) (node (lf 47834058006599) (lf 16510099574) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 135250937036836) (lf 1810593) (lf 1810593)) (lf 3293515))) (node (node (node (lf 900812294652559497) (lf 783715955561054232) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 90671650296583557193433100) (lf 7527055294175667142684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439695047) (lf 8781596009781667708936) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443662547) (lf 134153975529546) (lf 16443662547) (lf 16443662547))) (node (node (lf 6420178585566483398790) (lf 963865988708352046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716799950966136852) (lf 7600959370658021179432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16443449557) (lf 7453151216593801478158) (lf 16443449557) (lf 16443449557)) (lf 9298289549712696230074)) (node (node (lf 10256777044238889271302) (lf 7600761199080276983824) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 4094009373) (lf 909815644944941070) (lf 4094009373) (lf 4094009373)) (node (lf 16846119115) (lf 765693307493105684) (lf 16846119115) (lf 16846119115)) (lf 3490073)) (node (node (lf 29140078370853) (lf 7822176175558769311768) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789254) (lf 5239505895649074839560) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911047) (lf 9224317882944665042980) (lf 16040911047) (lf 16040911047)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 9297915701458217795608) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 76974940848136) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 7305676356389798494246) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2885804043) (lf 918823944382414872) (lf 2885804043) (lf 2885804043)) (node (lf 11611234469) (lf 6346436652957855711262) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717199) (lf 5460875833932270125068) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 134154512400466) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574514024582) (lf 900818892459933748) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702591025301) (lf 9298059825442386935848) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 90169483231246) (lf 16443416725) (lf 16443416725)) (lf 114852675792889672658288700)) (node (node (lf 84628054252200188107194376) (lf 6641539514444890226704) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 1125988427059118094) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 115458653700116) (lf 8389369947) (lf 8389369947)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3211639) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 9297942723055982067736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416455883) (lf 6124985639985762959368) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 945847188192903206) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 963859940924637212) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810447) (lf 6715425577628246376478) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448841) (lf 6125057699778824273932) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 1126008766681907270) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850316) (lf 1116992774085738550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 9150548930943806783542) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 9076563774274997141518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577716415)) (node (node (lf 14698373279) (lf 7896026197850478526480) (lf 14698373279) (lf 14698373279)) (node (lf 12819325087) (lf 891802896977936420) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1125981278891212820) (lf 14832738461) (lf 14832738461)) (lf 3457325))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 7896107267041817853976) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 9224110701968642834440) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 7453376411968333201450) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523466) (lf 810740302842593320) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715618958) (lf 8043735266125826129950) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855378520966094717072) (lf 765688909446594572) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2039929)) (node (node (lf 46732801187861) (lf 963883580894396494) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 10805641224) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 945833994053369870) (lf 14564384969) (lf 14564384969)) (lf 3350935)) (node (node (lf 10537312397) (lf 7600761203478323494936) (lf 10537312397) (lf 10537312397)) (node (lf 1548449) (lf 909820594022334506) (lf 1548449) (lf 1548449)) (node (lf 1827023) (lf 765702103586127908) (lf 1827023) (lf 1827023)) (lf 3211591))) (node (node (node (lf 92918464454791) (lf 927831143100301328) (lf 92918464454791) (lf 92918464454791)) (node (lf 129204361732267) (lf 7526983236581629083676) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556239) (lf 9127657480) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 9224480015829785559082) (lf 1974385) (lf 1974385))) (node (node (lf 81605370651179753903570950) (lf 918828892922937388) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16174686383) (lf 7600869298665473605672) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954113170) (lf 8781559983183671934988) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 207815952777274)) (node (node (lf 3691241497) (lf 6198790635077291409424) (lf 3691241497) (lf 3691241497)) (node (lf 16845889723) (lf 945844441829752844) (lf 16845889723) (lf 16845889723)) (node (lf 14832853203) (lf 9076536755975767752724) (lf 14832853203) (lf 14832853203)) (lf 3375377)) (node (node (lf 270365) (lf 8855148807692109463576) (lf 270365) (lf 270365)) (node (lf 1468220762757849094) (lf 1071965573770756166) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925351) (lf 8781541981979301953572) (lf 1925351) (lf 1925351)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8781280757807751200776) (lf 13490512009) (lf 13490512009)) (node (lf 8121032777) (lf 111061815083046) (lf 8121032777) (lf 8121032777))) (node (node (lf 9597722763) (lf 1080953530968047640) (lf 9597722763) (lf 9597722763)) (node (lf 12684992677) (lf 6862945487022662680606) (lf 12684992677) (lf 12684992677)) (node (lf 131406606491791) (lf 7453124193896525578252) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389566517) (lf 16509747304) (lf 8389566517) (lf 8389566517))) (node (node (lf 44531361898505) (lf 963869287243235380) (lf 44531361898505) (lf 44531361898505)) (node (lf 846777897163456660) (lf 8043744278822639026216) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5839151175) (lf 9076536752677232869390) (lf 5839151175) (lf 5839151175)) (lf 139105067245757)) (node (node (lf 972878685320454292) (lf 7600770206279531741200) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091061) (lf 10805739540) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 135249863294996) (lf 6241820701) (lf 6241820701)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 7896017195049270280216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300426) (lf 7748299118475156291592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16980517099) (lf 1098969576328986662) (lf 16980517099) (lf 16980517099))) (node (node (lf 42334217707533) (lf 783715955963707422) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 8855256897381701435422) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 8781388846397831544844) (lf 5436416017) (lf 5436416017)) (node (lf 205616728432726) (lf 8781596046065551425610) (lf 205616728432726) (lf 205616728432726))) (node (node (lf 172051) (lf 963872585778118714) (lf 172051) (lf 172051)) (node (lf 135252279746726) (lf 88519813898248) (lf 135252279746726) (lf 135252279746726)) (node (lf 1108007568621101254) (lf 9530310670) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 135255903944894)) (node (node (lf 981871590655541386) (lf 7896125277042280857616) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 1564855) (lf 1098968479837356068) (lf 1564855) (lf 1564855)) (node (lf 6376087631) (lf 7305658340891777351716) (lf 6376087631) (lf 6376087631)) (lf 3424567))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (node (lf 828759099802173604) (lf 7822347312344609701912) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027432077) (lf 8781397851398063046664) (lf 14027432077) (lf 14027432077)) (node (lf 201218077605934) (lf 9002902914162754109482) (lf 201218077605934) (lf 201218077605934))) (node (node (lf 918828892453732493) (lf 918826693899681832) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719401) (lf 9298122870339612098590) (lf 3288719401) (lf 3288719401)) (node (lf 12470404365078758055954) (lf 111060070252556) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 113643749955258445145505848)) (node (node (lf 83418980840614172431630340) (lf 1117009266760155220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 88519813693448) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1107963581578412046) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 14832345229) (lf 6198817661073102192664) (lf 14832345229) (lf 14832345229)) (node (lf 855787295642878112) (lf 1107978977626996778) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 106390194915959185433296928) (lf 9224137738959569895460) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3342663))) (node (node (node (lf 110511187435657) (lf 1080953530431176720) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 8855148809891132719132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 137448081276936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161131920359472) (lf 130855172161606) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96216999387271) (lf 1116987276527599660) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879653521) (lf 7822239234749645635624) (lf 11879653521) (lf 11879653521)) (node (lf 12544308438262711230484) (lf 9002956940865608237068) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139105067229403)) (node (node (lf 3691241491) (lf 7600743184681767469072) (lf 3691241491) (lf 3691241491)) (node (lf 4094124085) (lf 725160913396727822) (lf 4094124085) (lf 4094124085)) (node (lf 14967070931) (lf 7453232284685629177876) (lf 14967070931) (lf 14967070931)) (lf 3522833)) (node (node (lf 1319069) (lf 6420223625954293252120) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 1071967772794011722) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 909817291662245924) (lf 1925283) (lf 1925283)) (lf 3162451)))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 1335435) (lf 1335435)) (node (lf 1324087980348203014) (lf 6715398552731947221016) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 972891882211819656) (lf 6051171642093026263048) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129453998121) (lf 134151559610406) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171595) (lf 756694358065217564) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 7895963155152276619294) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 6272559594774731063308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134706483601589) (lf 137454926381166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 837769597188259894) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098981675319459988) (lf 7600959373956556062766) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7986667591) (lf 747675610448707598) (lf 7986667591) (lf 7986667591)) (lf 16846348527)) (node (node (lf 14698143901) (lf 6715389541134645952528) (lf 14698143901) (lf 14698143901)) (node (lf 4228341815) (lf 88520618999828) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 909808495569223700) (lf 14832853205) (lf 14832853205)) (lf 3260711))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9076464691784659927048) (lf 1679437) (lf 1679437)) (node (lf 16980517037) (lf 108863060230186) (lf 16980517037) (lf 16980517037))) (node (node (lf 95117487743115) (lf 918823944785068062) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 7600959365160463040542) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 91268860657676) (lf 16174948559) (lf 16174948559)) (node (lf 16712130791) (lf 1098989367538286666) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 1080973872671359048) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 93469293944874) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 137448483930126) (lf 5973401673) (lf 5973401673)) (lf 3162371)) (node (node (lf 981886983952547978) (lf 8855401004873196158992) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 401441) (lf 891803996489564198) (lf 401441) (lf 401441)) (node (lf 6375989279) (lf 8781397866791225835556) (lf 6375989279) (lf 6375989279)) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 756694357259911184) (lf 22541666230281) (lf 22541666230281)) (node (lf 828759099802157192) (lf 7896161310237346398232) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738445) (lf 7453250292487068925960) (lf 14832738445) (lf 14832738445)) (node (lf 16175194287) (lf 8781559999676346351658) (lf 16175194287) (lf 16175194287))) (node (node (lf 25840603766799) (lf 981877088682983464) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 6715398561528040243240) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 134149814779916) (lf 120410953392339) (lf 120410953392339)) (lf 136905641107641)) (node (node (lf 117110136316053) (lf 1117010366271782998) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 725160913262510092) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 9224443971639603740686) (lf 16711884953) (lf 16711884953)) (lf 3227913)) (node (node (lf 6375596047) (lf 6715326495137909162008) (lf 6375596047) (lf 6375596047)) (node (lf 1736904) (lf 1319016) (lf 1736904) (lf 1736904)) (node (lf 1826977) (lf 11006705700) (lf 1826977) (lf 1826977)) (lf 3195211))) (node (node (node (lf 900803498022609030) (lf 734173610880778264) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 33538124898341) (lf 7379454319987958022172) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967751) (lf 909801898499457032) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507124760752) (lf 115462277578826) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 113811198713999) (lf 918829992434565166) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 7379535391378320605224) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 6124985643284297842702) (lf 121510330785941) (lf 121510330785941)) (lf 16846315707)) (node (node (lf 5838921735) (lf 5829873768000938803216) (lf 5838921735) (lf 5838921735)) (node (lf 4094074925) (lf 10805690382) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855819) (lf 7305676346494193844244) (lf 138003407855819) (lf 138003407855819)) (lf 3277079)) (node (node (lf 1368227) (lf 7379454317788934766616) (lf 1368227) (lf 1368227)) (node (lf 1035945575865450695) (lf 1098993768604794962) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 860197) (lf 9224281854147646013476) (lf 860197) (lf 860197)) (lf 3293523)))) (node (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 7822203197156533583896) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500821782538) (lf 7453124191697502322696) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1925323) (lf 891803992664358950) (lf 1925323) (lf 1925323))) (node (node (lf 1663115) (lf 819744752848519196) (lf 1663115) (lf 1663115)) (node (lf 34637770743847) (lf 7600833264370896437278) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436465229) (lf 666609717644263436) (lf 5436465229) (lf 5436465229)) (node (lf 139104664330421) (lf 909835983359918150) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559503) (lf 954863187500105782) (lf 114910844559503) (lf 114910844559503)) (node (lf 7986470967) (lf 9298086850338686091310) (lf 7986470967) (lf 7986470967)) (node (lf 122609976631495) (lf 7305676343195658960910) (lf 122609976631495) (lf 122609976631495)) (lf 16846282943)) (node (node (lf 14698127499) (lf 7527055287578597376016) (lf 14698127499) (lf 14698127499)) (node (lf 4228309023) (lf 747687708901818404) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 9002956945263654748180) (lf 14832804045) (lf 14832804045)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3244411) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 7379535382582227583000) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432139) (lf 738665112659066888) (lf 14027432139) (lf 14027432139)) (node (lf 138554573144236) (lf 130853293113386) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 95118293082253) (lf 1116982328389730334) (lf 95118293082253) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 8855364983772758523934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432081) (lf 9002758782482003574796) (lf 14027432081) (lf 14027432081)) (node (lf 16577880247) (lf 1099009158747635816) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004497941) (lf 981896879892283468) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639541) (lf 725160912994074632) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 9076689875064563744782) (lf 5973385241) (lf 5973385241)) (lf 3260675)) (node (node (lf 10478164982626875768844) (lf 6420169582758764707864) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564849) (lf 1071947981584711718) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 93469494558756) (lf 14967070879) (lf 14967070879)) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 819744752043212816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342097980676988938) (lf 6346391615862070296604) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 61028331806791) (lf 9224137723566407106568) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1071950177185366058) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863536651) (lf 783720904101576748) (lf 43433863536651) (lf 43433863536651)) (node (lf 7583703057) (lf 8043564134837543878696) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970954121427) (lf 891789699013197836) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 136905573990584)) (node (node (lf 954862087250813074) (lf 1117024659922944112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1414197357364871227) (lf 765700456734605324) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 67626072694859) (lf 7748371182666264117268) (lf 67626072694859) (lf 67626072694859)) (lf 3244301)) (node (node (lf 14966841503) (lf 7600770210677578252312) (lf 14966841503) (lf 14966841503)) (node (lf 1468220762757857351) (lf 16778535034) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 137449960325156) (lf 1777873) (lf 1777873)) (lf 3342667))) (node (node (node (lf 1138699) (lf 810737553325326360) (lf 1138699) (lf 1138699)) (node (lf 11068316686594672459788) (lf 7600842270470639566876) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405532717255) (lf 9002956938666584981512) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846348531) (lf 135253487173706) (lf 16846348531) (lf 16846348531))) (node (node (lf 7600770206283894702214) (lf 1080959579020197934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11363716799950764670996) (lf 7822320299542938452008) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 14564368533) (lf 666610817155891214) (lf 14564368533) (lf 14564368533)) (lf 2072701)) (node (node (lf 10256777044239291924486) (lf 7895909104260166680592) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 8389107757) (lf 945844441963970574) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 8781415872393642328084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391773)) (node (node (lf 24741763391493) (lf 7895963151853741735960) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035945575865442438) (lf 5460866824533992112136) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040911015) (lf 1071946878650482724) (lf 16040911015) (lf 16040911015)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p33437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf643c087428f4f16ec25a84270f4d3eb629a8021003a007c0848fc31f9a06f47c082e9002a3e74027810d03d603447d28fad16ae0f3c1c281b30fbb3e843c080d9138e12d43ee4fad85d201341488256938f271c5168a411e4a28d27d0c9b913ae276479289d49f170ba400f8021070a0a4417f4535803a007c7e18fcd0a6a32623eec5bb0fb914d606881091f3a3f0c7e681bd0022005400c8139009a008400e801f1f02013c0298f551f963e2c1e080c90a6a06cc2dd85991f3f109c7da4535821206f400a80d11f3a3f0c7e68011003204e40268021003a007c7c0804f00a63d547e58f8b05d20e8c0268f9f1f5a14d27cfc04d0ba63eba7c5c4b505d2007c00e8f8b16ae0f3c1c281b31f1b16ec3c087dd8fba3ed27c5c4b505d201340648f4d036616642dd84270926125c2bf862307d60ba42f9867f081a0cb47d74f4d886e09cc00f802106b60e1417f8f2f1e9e3d341e7844717253d5606d80d91ea906f67e18f9d003e00740de8fcd1efa024464c4f7d875206b23eecfb30e8715342f241bd9f863f347ce804f021a07ac068801f003a00840268003037a0a5c171824d09da024404e809f16b23df45ab8c97057e326c13983cf04320e1412f81b10f46156c3a187dd084a03644eb89d90f562752276c2e309d906f67e681bd002e02446498f7d16ae3e823c0c5970b320f620decfcd021206bc0d68f9f070a0ba40de8b57079d0bfe5c483ce837b0344174824d021203240de82fb89763ec42dd8427092506f60f58f8b1f1a0de40de87810e961eb417d82ff067e1a1c7dc85530dbd3f3609a815a9f97277c06b8a1c8f731ee41dc44ed849a13b400d47a784aa0aec24b427d85c60df40de87830e9a1e9c13e82591f93198c1624fb5896a3ed42f24fc793ae035c50b4fc587a2033a7e1c04d1f7d3f06007809f0926125c2fe83fc9f7f3d2c58bc555156f15441eb4aa3956e036c06c8aa2956f2adc06b8b169f7b07dc00d424d83ea07dc1264fbb9f76359c652820701953eee0ac83d89f3b0ed47ce4fb994aa036c5124fb7888a10ca29ac53501913ed620684929f67109c1ec4fb187da006a7d7c4b5082e3eb61f5822f04a93c9619b8f249f3b07b40688f9c9f57007c7d4c01d19313e9e04880c69f0300540638f81192520363a8880c9f4b08641944fa3946228ac3d58a3e9f430ba414783ce9f3f056c0638f7d03ea324a7cec5cb03c13e6e0078017013a0afc16285ff045920c63a588309f3306fc3bfc5cf0efe21144014f9786f206f43c0874b0f5a0bea265c58309953d967b281bc9f2716042ce85a313ca2784265c5ad09953e261e880ca8f570e5c7c4474990ee0f241de80d10a9a054400d831f1f26274a18fc26504360afa180c73306021eac3a487b9105e0ee418f86cc8a6b12ec223849289db086c12a427f84fe2772265c5350996173c2768f9590061fee42287fa90131d3c40485ce9f27036c4ef8f91896a0fb420b427f8b1609fa7c7c3ed00951f9606283d88f530e44106825684ff09fc21d87a910161f923bac83d0ee93e261b7833707723e2417d4f8d942a036c5164f8b937e036c4e34f898f5621143dc45158e6613bc3fd8749100620bc2e785150d993e1e2a986dc9f0b18743214f8393a20df41e889dd0b2607143c1874d0f4e09fa7c0c01904193dfe30e86409efb056c1068c929ef70ba41c5820716b60f3a7bcc2e90716081c14a4f2586f23c927bbc1c506021e0441987ac9eeb19fc2f94f738c5617ca7b8c2071edf0e2c1884f25872e3c9417d4f6d8c0a17ca7b5c38b05d20f3a7b4c1f103153d9e30e85f2951f2a3c1a989d89ecb1e141dc874f0f7d3d8e5c583ce9ec307b40f889ce9ebf2f041e74f5d97620f3a7adc04900353d660fa8303048a082a7abc15b1ea205827aacaa30322274a77ec4d51dfa1dd27a9c43708453d462a88f4a9e9f2e341e74f4d80063b8e2108ee304c106460f8855503213d2e0f881908ec31d8441e87d68f273bf43c94f498fb21fca7a3c0eb1e7a1f227a2ceff09a93d0e2fe85f29e8318b42f94f3f8c4e3ce279ec8290ec53cee31684349e7317ec2f9473b8f8e1cec3eb84208f63213c3d84f37908a1dfa79ac3b9103e20843de4f3389f61392798c7f3107f20a441f4f2f81260a1406347e7909e1f9a796cee31dcd3cae774879e9e530c341064f278bf61b12792c7ab0f5a1d243a587b90f020ee42e681c49e471e5c3bbc8130eed3c1e78383e28f9b20043e64f21884a3c7e77182629e3b021c15082629e3700fc07f4f19882e0f5a3d2c7cf04c61d1e3a387a49e2f1e8c78ac00d0e831d0c3a04f139dae0f8a788c7470f353c3e3cd83e71e1b1d1c3e74f0b907a1d82784c3e304263c1e3e688010f313c1620083d49e071354780c3e71dff1f1c77ec83d0fe11f6641487d89df7111c1ec477190761dc23fbc8010fed3be640987f49def00f410a4ef58546097a779c0350556085a778c83d00721e4c10a475d90761d72777c4231ddb00343ec8eeb90521cf2774cec904253b9e04584229dbf023c76f4ee59dc21092771c7a31dc320043ee4edf808e006a76ec4631db7109476cc3e71daf3b3c3eb4ed5811e00fc00d4ed3811e006a768c7a304c53b3e41e87c68f4320a43d04ecd842e3b2e3cf8ec9907a1e4a763c46307cd3b1601e82169d8707dc0fc82be895b12b416e86170cd9) (ReplayFast.packedGroup 6 0x289e51b817514ad286e0ba8a37099628ea392c0d703d604247aa89f5144229d43928a1e9413173c7ca84ee8e4b12d44e18a2309961cc43998a27144a1a6c36f427f84fe0bee171838d143509fe43b81eb021203447aa8a090ba6151c2a9854d13c627a44f08733099627940cd827f05f6087e0cf821e85f7066c4f489e310ee275c356872484ff066c4f0887703de3dac4e881a1033e276417d837104fd1c9625a819f05f63ec47dd87250931282625a89f513c628244f4873314ea278426589c313c929d61c681ef0b46056453a81d0843f3ec400d821f009529d6048830f040e3e22504c4b50dbe1a744e1869b13c227944f587310995270e0f78a088f530f642d385e487db013400f810f009e014c7ce81b305fe0fb43d489c2943707bc50ac3b3079d28262ce8fac8f530b8c12687a89387035c0f781eb01a23d5450a89c30a66174c2ec85470aa615345108a25143e1ccc19f868d09961454511858b1f3e286a4e1c4b501ae07ac4e18a250e6627d45108a0903de28ae2e385e4941316742d18a230996287a4fac4b507d2105a4e1c0d70a6a1b7451081750d763f1a1f6c04d003e043c02780531f3a06cc17f887707da0b8c3d4c3b303de1ea41e743ed93aa21dc0f580d11eaa0fb429985470aa615344f189e913c21ccc19f868d099614544f2858b0336067c17d89dc87db12d40f7853513c60fb44fa89e90e66270a4fac6bb0db90fb643b83ec8e8712d40cc819d0e850fb625a841707da0fac7d7822f05d2083412949c38b8e3e4c2f24535896a07bc2e085e50b46169c1ec44ed8a0e04d40af42ff83de062c0c881d582aa0f5a0dfc3ab1f4906ce7ce8053009e014408681eb003e00740d98335037e13b44fb8a9114ee0d3c1ab81d515ca0bfc58244ed866a0d341a983551456276c4e184ed149106fe0d983c9077a0cd47ce804f00a204340f580d1003e0074010804d037e14d44e789bb01ae075406c89ef13f61e9c7b2837306fa27d44f682651f911e9e25a83c90e6a280c33186768a6b0f2c1e483bd066a07ac0688555069e0d241ab818d0a6a1e9c0ea80d9141204d47cd8f81035d28fe1e483bd1d8528265738b0b05fe29e23d3ca5d1f2e2a2a29ac1eb0a6a035c0ea8ad514ea0bfc570453594ba2a2c54d8a8d15120de4399839d1ec906fe0d983cb07920ef419a8f9d009e04340f580d1003e0074010834d068e0d4c1aa81bf0a6a282464981f5048a08343d382be941304244dfc0910fbb115406447a784ca1f740d8453583d63f1c29a80d7073a26e44ea82ff13d114d64e989bf142a2894276c1d505ff0de43998f648507036c06c89d2837f06cc1a9834d1f9906ce7ce8053009e014408781eb003e007402681b3037e27dc5488a771e96075c29985510aae2bfc582858f0e663e620dfc1b31f3a013c028810d021e07ac08480d1003e0074010804d0322273c43c80d701b227bc4fd81bf0506324c5ab820b04123e041c582e103620e941e74283809a06444e789fb096a21e404880c9050627c417f83c1074a0eac0d889f30b7616640ba85e50a8e27fa17fcfa707160b8404880c9003e00847a682ff1f4206c40d68f2f0b32109c09c82c5062615fc330865b063f19ec2f942839376007c00e802105060e941d589f51e4a27ca141cfa705c2024406489fb1e9a06c42dd842704fb198c24b41bf832226ec09a815d07a227e42c981bf0f061d343f1843a83673e74029804f021a07ac08480d1003e00740108fc30366276c4e180d701b22864522831f0a6a2d646498b5707660b8c13e84ed079e28241418385057e08647d145359f4e0ecc4e1801f003a008429a8f8b1f4a28ac51f8f2514610c7e4e18885026a3f3418f83b309db09f47bd8a08863f0b8c0488fa7003606b40dec3a5063d06ce0de84ed021206cc3d38faa9f071f1c1f247a787763e9c103830e89db06cc1e08fc31f3a014c027804d026a05742a684ed001e1e9c1d281b10b2e3e0c25a8fad8b7617927c1cfc3026a05747ce81b3009a00740278053037a13b400780910f4e0e940d883ab013a3de41e0810d003e00840f58fad0b723e0a7d6c4fb0b2e15340f585e5081614a47c1cf8301b228d40ba8a509f073e0c4dc47a78a9a0f047aa84b50f4e06c42dd85970bc91e9e2a683bf049a0e8c7d744ed826a05741df81ad074a1e9c7aa41b3837a0084276801d003e042429a81b29f1b15342844f559eaa3f2a29ac2e90a6906ce7d38c98836306cc00a81b09f0312d47c649c78a9a0f6229ac20707160bfa276c1bd1f863e74029804f02120344026813502ba14d44e384ed036206b404e809f02ba0b8c068825705c60afc10e82c50b2e09341848fa109f615fc31186f50be513b602682e3049a008400e8f7b026a0f44276809d057e0b1410e838306d6188c2f986f10c85271e09a815d01a23d547e589c7036206b40078017013e3ed42dd85970a9a13ec7c0857e938f04d40ae80d1138e003c00b809d013e3eb47dac3cd01a214142e38fb49f5b0e0c2a68fa11f020daa7d0c5d7079d3e0625a8497092617f431185f31f5e19fc19649c7896a153409a81af0b2e16ec3d383cd0bc91e9e25a854d049a1d0e7d884168a6b02441e880c8837b3f0c7ce804f021a07ac08480d1003e0074010804d1f9a06f400a8f8105d214d47d683c1074a0eac0d98fa101b2271c25a85bb0f4e)) (q (ReplayFast.packedGroup 6 0x1a542f94a4385d6049a520c64d08423b8440a4a398b7a1cba51bc5c30a4d28d626282f3025128ce25d85990bc919b639a866c945f130c0934a2d85a619aa514c69f03a3168438a415183de0742077c0ef02a1289e1c08708944b151c2e08a21896a179250fc63b07b1286e17c8d82943302542174a0d807e046c1248078941301b407e41c5838a0852503c2b304e12816049801a8fab111c04a80c88edf1dbc3e187d49407208c3b6c80b0ed9280616f84b1022106f604881bc8a2b079c28a49fd881e0f524fdc1f5103927e6425878590161e124fac6790be51e3e207807a8ea31d443c749f18c2a0d04337cf350cdd273e01f819e938700fc29a48478142006a0e0c1e70381043e08783b89087071c0ae477f83ce16c43bf81c28efb202c3be479181361e423a4c68b0e911dae09a815c8e9b1d343b54787909e1e1a41dc4e907b1209e41e8826906b091c105481f83f2006a40ec1350035082e0fa820a8feb056435047e586d606b23e9c50707b11f460f38f768f77056418747ad8122006a3d5c74d103d1ea641a88210fa51e9e20083d680cf019c00d479d8fa220cc40e4791808a006a3a9c7510f391d3e04f801a8e970b7c258866e8e930dec3854743908a210a17ec8470e961eb417e45358132006a28ac595070207043c2874f10961c2a265c08908410fd604b81b687db0dac0db430189aa09fe00687f510261cfa10fc5fd07fd086e031879103af20ec3a941c58f363c341f241bd8272006a0d9c139033f025c00d419d8abe134a0c5c3b90d9e043e41887ba821b1dfc0e2404b80a6013c028810d021e07ac068801f004201347ce81b303de062c19a819f0096273c4fb80d701b227bc4fd87a7033a27f450f85330ba617642a3855313fe28140ba84cb13e628041a289f10d1a14542c58f9f13f1067625a81ef0b461534515404b833e07ac08480d1069a0d1c1aa81d7147e086c06c804b1462291452481750e66291c7d183ed02a306741fa404b86aa0d1c1a68335009605440de821f144e28e45178a5b0a7a1a341808377141e09fc1b78265148509fe1e483c3077a0afc12287e5052906f651f8355068e0d341e483c3077a0cd45168a3514aa293c399853d0d1a1eac1808a4106ee06f4506415183de142c0ba8a27146a28a451e853d0d1a145439985810b16286c51985bb1f3d012e0f785a30a9a1d0c29a8a3f06aa0d1c1a683c9078628b451a8a5514a21ccc3d58a4104fe05440ce804b00351d0e2a685a3068e07bc0ba8a350a6b12d4515421b81a228fc1aa8347069a0f241e183bd066a07ac4ed89d513ae27a439987ab151e086c4f0853d0d1a0c041bb89d1037b06f413282bf048a0a5405d83f58332006a10dc35513d2034451f83c90786042413f81510436067429c801b13c6012e1f8804a84ff168c0f781d1033a066400d81bd1f11086e2d1835513d20d1c4eb834d13aa034451f83c907860ef419a81eb02a2067400d87490436274415f837706d20c04343868b0e2a27aa0ebc347033e0a0c7e38fcb03ae035c0ba8a191442087e2a389f483af067c1418fcb068e3f1c1aa834d03d6276c4ea89e90e661eac54781d713c2087c2a389e3099606844f2421f896a14d44e189e3099627920ebc2831f9621dc2a68742833f0f241e1833503de07ac068834f06a60d241ab819f147e09fc0eb80d907ea2b945758b0502ea1ccc58087ab0a962bdc0c6815515fe14f4346830106ee087c56843f586ae0d241a9834f066a07bc2aa818d02aa0fd425a89c314061ea45748b11161a2c3c399853d0d1a160c5044a0382ea2bcc5718aef15ea160c29e868d0a290fd651f83c907860cd45858ae715da2c24399853d0d1a1eac1808af906ee087c569427f947e0d5c1a48353069e0f241e1833503de2a445458a8d15361554399818d0f5605545478a950a7a1a341808377150e087e13281c704160a520cfc19f1522035c56c419f833e07bc0f58555031a055410f80d715ae05d43d48adc843f12d44e18a9b152a2a643d4873309962a5a0cfc19f01ae036456d419f9512036c549418b83663e74029804f00a2043c0f5810901a2007c026821f0316273c4fb80d701b227bc4fd827f10f2280c1fa89fd143e151c4ff8175099627cc500819b033e006c1118f8e87eb0e3425a81ef0b4615340ac85e503a2170404889ff02ea27cc1d583cf05c23e2213fc9f113ee12d40f78a0307ea27f450f85330ba6151c2a989ff140a05d4265833f0d1a27cc5008515075616342c58a0704fe27e250fc9fd096a270c3d48a01099627fa1fac9f70a9a0fd23d4c4b503de17043d44a03896a1cd45018a158cc61c96173867687eb27dc25a81ef0b4628aa17fc0910195062e0f781eb01a2062c7a5819102a6055429985d30bbe155c2a58a9115ca2bfc5828b0101ae03643468733067e05d42658ad915fa14545758b030b1a162c1d58b0715f609fe1ca8427079e125c1578328843f06cc0f78f9d00a6013c08681eb003e008402682ff043e276c06b8a1905c609fc1c68a1487db0fd4025c21b00950bee25983d484ff0b8c0f783b3079e0e1c1ca8a4b0e6206fc7d1421f809a008400e801f021e043402780531f3a06cc17f81ef07da0e3413f82fb0a8e154c2a6821f05c6285210fc0d703d603447aa887d1442289450f81750e663f1c2658a230336087a17dc2fb0e49) (ReplayFast.packedGroup 6 0x100481dc465006e3c4c265503980920ff281bc041048e01ea7b9c1f91ee53c7e78f9020a06b1d343c65033846e084a818c24704113c860458f209f7b011404b8fbca05f135c2bf4f9d81163e72816c36915693f9e1188fe6a057186c2f94f9d9f3a1082814c2ab006a084a813c04307f940963108289012609b2811c04703653b9677287a2a043022c210501f813a0da4138501d884e15fa05ac08101691d7e040875ea0371d643e75017848e405a80cc61f15bb025456e5017808208aa80ac08304bd404e30f8430a023198c397500f801e049c09282ef00f5403604d801aa01701241175009881a0f5a7e4c6830af63f22803c7c707c5401608380ff20070b94095500188c610827ffc1db0572041a7fec7430f713fee78b82608adb00b42b64ff98af604e47e04ff783ea17ca792c2731e493fd604b81009fe70e2c17083ce8f6b1ed41dc4ff18bfa0fea7f7cb67079d3fb678b825e9fd7103c12a4fe98aa2063a7f3c2f704153f964158796949f00dc5274fa3826614441908fa29fc714347bb4edb82623b6a7f0c4b707f53b6e0178eda9fbf17142954fdd869a09527edc51106423baa7ecc66505e604027ebc30504153f5625f8a429f3b3e743ef4fd388ee3e5a775c12f1dd53f4620083e49f9f1bf41d78a38949f11945274fcb886e0f627e4c13909c90cce26f850b07ae10047bb432f86660ef41974a4f949e0f8a582c55b086e3b9a2b6c12f160915962b2856d0bc93f1e2d086fc9f8713e41ec4fc18d06139a7ddc02d003e1cfa7dcc4630e763b1a7a4c4251e92134a7dac03107c93ebe311831e839f06bc0f781cf0bc93eb627584d09f571d943d14fa584fe13427d1c03902fd3e861b787c09f3f0c8401c82169f3b1d1c12f4f9b881e0f5a7ccc3430f813e5e20583fa9f1f3e3c3ed4f95809603a27c9c2a704bd3e3e77c84d09f17118c1ef4f8988b2074c0834f8390561aca7bdc2a1006a085a766cecd04bd3dde01e83e49ee304c464c47e98fd2173a7b5c3d707aa15142cf85e49ecb1ecc3dc4f5588023d3627483d69e77156c2114f358542097a266c3d909d21332796c40707c93c9611882089e1b1e8c12f4ed9806e119476c84209dd7060400f802d02fa1ddc39f4ee380563c5276dc01f0e893b0e1a3832c965317fc31181f7063d2c3e1b18b0e96230c14122820a961f0d9c1e74b0d8aae057a184c30904192c2e2d4839502a12c2641787430e0d0abe2ff82af160f090c1154b05803e3c5205ac10b01692c0e285845907fd2ba615e822a95c315141eb475f8056042c00e873d0ebe02d256ac6230bfa213a54cc4590841293e2108a2d88022a62513c03b07c927c65278738905300dc414484f83ea0c7a422c091026a071c0da483d881e20ce0218076905311941f348218cd61eac2e7481d85ba27c2086c1e70219204e04f8ae88fa30de43e8477f8b121dfa0dfc347037d202e01d8ae0900f025c7e0428385063f2a402c09f15a9200e39a8a2c8fff1cc451347498e661d223f5c09110391b4639986d08d9f1ccc36741c383ce070a366c7330d9904560f58114822307ac08846698e6a19a20c3c1e9030d1c1e39887068e171cc438547058e621c12384c7310e1119ae39a866a8f6b202c3f547458f6a1d123bcc7b50ef11d663da87588fd320843f447e390421f8a3d7c8330f5d0236422808c8ffb21143ff47e1908a1f823d9c8450f651efe42787fc8ee7204c3b9475f90521d7a3aac83d0ea9173e40385ce8f7b20142e7475b9006173a1dcc7bf07711cde3de83b8811b1d6c046400d8e6e00323a2c74500191ce639c800c83b307940ec411383d6044a521c1f3148528be0f98a2e940307ac500474b8e6a1d2a57fc34d1ee104ae0f9812a824b07cc092412383e6048a094c1f30251049e0f9812683c307b40f0426b83f209aa256c7350959064e0f88192831b07c40c6418f83e2063a113c1f7044d08ae0fb822a845b07dc116422f83ee08ba114c1f7045108260fa8208841b07d4106426f83f209ba138c1f904e109b60fc826c956b024c55a4a3583e628d2406c0a11e751f061dc85cf101a1f023dbc3b906be1ec43db4afd8f6e0ee23e1c3b90f861f0257dc5fd091a2be602383fe95ef023c08b80ca9077134c21b883a95eb00e410a449b8a1a157c24d800700122bce2128aef9e92135224dc50d0abe126c0058f02893714342af8eda892b0aac1538e068593126c2ea849485870b0c1df82c8938707e44e141c5807a0712576c099056601140834a0783f202645034ae9886a2b9e0d3810695cb1a0c2f94ad3806e3b6a55ac1f90c422b4a26ec4dd0be526a655a8b2901b226a239fc73f00192b8e04c81069003042c074476590021d92570c51707cd1e6e3cd84250f6a1f7a556caad01b2269a560c043003526ce56080d713651cf639e800c95bb111c2184ad98082006a56bc23d04292b562bc84349057204c4154ad3851209ba568cecf0f3d2a6e09c857e953310dc1ea4a9595160f9a408c82910212a4e7768424951f099431f4741801a1d043cc4a4b807a292a545c7c9151320a4408864e94f3143c01d8a5494ef1b9c79884d494eb06044fb4a578a2e29561f387c7801a1f1c41e8738949f20f47c1480f907a203a525cf0f042d29260458ee2948f3cb4130499f933e26b4072898c93572a8c4d5476381d600347758762948b))) (q (q (ReplayFast.packedGroup 6 0x454c8aa90a309b6095420b91591e1215e45dd8b4d17ea14a411e8b0113ee05a45484f098af23c228acc57917c53c265a6840717e9136e03f81f303da451c40f91451fde02048a990a322aa07c4003803f22ae03f407f8231052e116421389c300ee10041ec84db17c63c245dd515783e607c403a515583e607b4023848101fd454e2bc8b7ea28b451440f5147903e451c8a94fef87960f1c1e683c10af23fba8a9c81f0af22f228a6c1f303de031a40fc81f229a45468a8808b01122dd28a8cbc7010e2df28a6c81f03e645445be8081229a2d928a8c81f010a02245aa81f3229b1154860514b83e607bc064481f83da07bc1e383c100fe207c8a5808b0fca2f228a5c1ed03de0f1c1e08beb0fcb04e483387e4a293452c8a4481fa29a2f4c8a8881f0bae1774816857e903f01fc09c881ea2a302145b0514d802207b40f7807f035a45348a7906717d6022c5e4514f878e0f041b5514d80fe00440f781ed035a011c2eb81f30bc62f4c042914d020612443138f2f04d945360f981ef04ca3e9c5b0514b8116020c5b2514996be02145e3514787960f1c1e683c1010615e47f7914583e607bc3ea514387021c1a8a0c23d17552bae0f981f10462015c03e8b3a946307b40f88a9102ce27da4d1c1f303e22bac5188057134544fe06b8b54a27b0d24116513b869a0d14116410585220832081c103001e041289cc1ad0b3b16740a8513780ea01ec2618a42a26b26440b38970a26700dc2328a54a2630b7c258866c8a630ec42e586570e5d14b629885d30a5944be1a186cca25b172c0f0512b888e0f52894c54d0a8a0ff2893c28f05160f3a892c3af0b861b0c39750f788f2122c87b85e5224710341fe4a29871e28a2890c09b090210c287bc3e921ee0f542cf83d69fc3438c7f08676942b0b9c50a90e321352ba602285ff15d1287e8718677098a01e2354ca1f0d51447e3018f74a23b18942438430a237143c26841238246090c1758208855f17fc02082472062405c157820b0576443c7f95119898604a288bc4b9222b16ec24c414b8302052a889c44b0522032a888c7c907c5443e020910d069e082a886c075145e40da884d1092217442c233846b1cd1442e73d84651cdd44266988d2908c634aa883c2870c8144162de86f90e55440e2a991018a9e0f5a87fc3b3202143b6050862d21ce0834104826f070643b287ec3af0e5543ee2dc85e521f3151c57050f7944a17041eb85450bc928861ec843307aa15342dd8597144143d631690d7101a0fec1ff8a338b7228ca879c4bf02553d262af8f48a1e3003c875c26f04da082410690e7070643aa877c62704d943b6316904104da43ae1d282e3079d169e2d38150a1d3168c0a850e7841a0d34104424b8496082a84dc049213543960858062a1c7130433b50e1871e426286fc24721b5437602285ff057a08ba86dc2090716082a86cc04907fd435e0508430a1ab157c26a50d38966125a868c38d0419433e2a486dea19b171c39650118b8e4042865c0d700bd402e302900aa193060403250c78abe2bca85dc5bb0b82139a503c0990566011431385ff2176281a862c271070a09b2519c5471465430e2338424a03f18ac15a901ea1731814024822b217209c2860c28920ad42fe221840d0bc942f6050862d0c0a012481f90bb845642e613683a3216f0d1c85550b5875a42ce2e281e0a16310943b0c76101d542b62e590ad215f0e9c0f050ad8c4e0ad404e8270a08318b482050ab85d20e141e750a98982105a851c0452145429e0f981f10082091c03a50a583e607b4851c2b301f9428604387449e5f3cbc5bb808105122d82797c00b000e07cc0f681ef214603f40818ba30022011c22c8f2f17a22d840428bd3035e156c2bc90a117a9428e0f981ed03de099485180ff002206b2851c2650016001c0f981ed03de11645d18f2f16c202145e981b10af212042ad8bd517a242862878f0297472e8c2fb8bd6955b07cc4d881ed132229440b38aad07960f041964a5183e607b40f88a5112e203644f1509f871e18d451483d8a13b18fc320838f0b4a1c5250ac4b71429426e30283faa133179c321863f212f12f433b47798ef21f3a84ac5c10bc915de2bb8432a1271d0410a5055825604941729054a123026c3148432a11f152436e508d8a8a135c295508b86aa1b7a3dcc397066e1ee2844c5950166421e0e189f90e11421619f868b0d99420e0fa801aa027111480950818aae063a83fc5570dbd3ce633f8f38a0fb11541ea507b812609b41d2826ea0f3033406482eb025113de27b831782c205741a78f4a862b0c5c1e1831487bf14341ef50778cee0b9c140826ca0eb09b4115822f05020d1c1e75073806e0f8a7a0c1f91e811e460fb8790a0e311b43a8c1d90ea21fb2502c1f9140941be7dd877702f141b65358167139141ae3418f72a0d319fc7b95067827215ec0d7506581b2035c7ce5063822e01da830c62b06d209ba82fc1c314021d343c1505d87c62bc65169020951b19b45018112838b145c19081c493e72a34578816913e5416e27d83d8a0b318ac80f50578126032a3b7c76f0811415604c826c8f7b20c43de5053809208b2828c091038e0332827cef909a5413604380e8a097071c09a8160a093074c14b8106a08f00fc0d95045813e15e421950439f5603aa820c0a104dd40fe0508270a07b) (ReplayFast.packedGroup 6 0x3db6143904e9e53150c8974d3b812a42da5fdc0952225281e50390dc970716e484645778c5215da599c09921492bfe04c90a2959b00f4109478f80861e3a3ffc5950ffd208631688209597153c8b64ac58132459a557c09b22a92aae30290d8951f0ed48a94a73876a44b2538c605207129be2a9908a94c70d5c83f4a4b813a41824f4c3572101278e1d4910493ab18b481f498783ea3ca244ac55b0a16139a41bc01b00ee04d4417c353031d208605084328ff707dc7b647e1888a27f23dec4b507a91dee23582ab14951d2e1df83c906511d2625881111406461a382c51707c91c0e38a85d90dbd166e2cd87148e030b8415f46f1869e055c18946c187121bc438a46bd85220822336c6490cd91ad669d8d4b08c6350a32ec5e7087a0f5425a84308abb19748c985d703da07bc1e385dd07821bdc39586790d021af435f86b50e2a0dac04e81af026a27ac380855d0b2a1b022aec5dd0bc214240f6855d158e16b4562455d83da07c43448bfb17ee2e6c2ae814113c91c060f681f113d22b340b68ab08d831ccc2eb83c123261bdc39583c7079619e40f781ed06d602740d781350626177434085e10a121afc35e86ab0e5a19740f981e303e21b043a487011326279425285430f7a1c0a360c3810e6607cc0f681e303e2195433186c10e0a25944f189d513a6275c16f84b10a720cfc1ce87c08e9307b40f889df155204fc3458b9a8e0b0e0439981f303da078c2a18703105e20dc79b8809038212c409f89868e03175c1e091930dee1cac1e383cb0cf207bc0f6836b013a06bc09a83130bba1a042f085090e2a1af4355872d0bda17a432e84590e022a3c33247018e6607cc0f681e30cae09b431c87010a861c0c41788370e8620243a484a5130d1c0e1a1854322de421455547018e6607cc0f681e303e225944f189dd0a72106c3f046c183da07c44f38acb02da2aba32ed19303da07bc53681ed03de07cc4bb865d09621294537919f14d119760f681ef112a1c0c53985870e6245ec0f989770bae078c1e086c10c8e186c380865514de20842d68a6b0e0a197439586f70be51c160f681ef112a186c2fd917c8e031b0432381ed03de22543818a730b0e1cc48bd81f312ee078c53485af0e02208453747038dda1dea380c1ef03da29a430d81f1137222540f989770bae078c1e086570ca2298408182d101b62ccc2f986f70e561dec8ce8b870d7e1ad45398b830e061c045328a71073a3e62360d17b03da07bc2eb81e307821cb437086ed14e61cc42c386c114d216bc2e788090f56212c384870506fe0dec3438a5f14c607b40f785e3079a19dc3a58a6e8d8307b40f785d707821cb43768a730b0e1cc437b861d22f622540f187fb104620242d686c114d51fee0f681ef0bae0f0439686ed14e6161c39886f70dc245ec0f187fb14d616b4404884b0e121c141bf837b0d0e297c531874b233e29ba3a5c1ef03e607b44bb85e107961b7c538874b15fe29723fdc61d03da07bc44a86c18be6175c1e0865d0d821cba3bdc3c70bba467438a44ef8282061c27787fb0ef51d2e30a874aa33f178c1e686550ced19be16f84b10cdd46762eb83c10e5a1cac8cdc67923191c162c387048fc312ac056875b0fc210e28ccc0950865465e30185f2a0231bf433f9010a32b1e8479a519383da07bc0d8519180662a4a8c7c5fb13e946362fd902aa3171a0429184e69ee7121c7b95189879a0f0415f85ff0589461e16f866aa30b27e40e151838c5e17ca410c2df096220827ccc5431f312bbe30f8095089610ca567caef08452ace23382a71f3927ae0f681f113d62acc0b68ace83170d0c2a1818aa303011c07e517f8e861c228bdc1ef03da07c44dc853b0a8629ac8bd8a70a2fb1af42f94b0996121b428bdc5e1079645e635c86dca2ef111c56e843322423e041ea4f8ba2ca00f43e783e28e77118c1eb83d9080210dc39d8f8aa2eb44a42f24f35810e3cd24e7c5eb139d064e1a781570aa2064a8b9c2b3045545c6153864ca2df14f434486cca1af18b486b516d86a21a7436f516b85d604aa8b4c4fd0a0617928b3c627056e09c28b2c03d0e8942c623382ab2161458e1fe84b507fd45861c5830ea2bf0e4c1708294a087410c131515d886612cc21a515b8c3a19ec38686fca13f0a4408284550c82427c3215027881e409a8acc02b08ce2a4a8a9c5cb0e5543ee2cc83d7097643ea878c139100a15e42f684e68333066406650b7888e10ba077c289204a2ad40fc845520ae03bc066504f8c4243c27f7c3a3041a42dc1054f738c4a10d2798c1310abe1b962698f310dc91f7680985bb0865197e33d862b0e1a1bf47b983b30cbe28e226dc04701fd001e03f85dd0bae136c26480070afe1f748a48f2f20c11f7603f81ef03e61f727d9cfb3010202245b24fb396fa02145aa44299e0a0f8a003cfef09b6156c21484591f6613a4213800b000e0f5420083e3209e1f2a7d9cfb30851451e2008aeaa28b07cc0f780c916c53fbe5e88429084e10ac8908a9103e607bc03f80c8885301fc214844508613c6e2ff82b50cc910a60f981ef00fe18b421486251e1203245804f0983e607b41e683c1020603fc02282c096032c045af808716a92c06041808116e92a465b089f781022dda40fc1f303da3c6a26dd145103e451c2f085d7079607cc0f685e3079a07c403f8fef0102)) (q (ReplayFast.packedGroup 6 0xe9c0d752879466110c5128434a50b0f6451984e4a507241c48583dd121d4a060d685bf03692b660fb8ad8a4ff0a841558e3e90033cf440052638b9212628f9c30d041520fe2408b328dcf20fc37350f7808e43da851c0412145476e00f91da95a702245694ff58bfa3fd2277c58f09dd19be39a866ea1630224858519783ee465a79fc1f91e7d405e0209016a193007c86448138c4a204a844c3c9211143ee87d83d8a3d7180c931517d808e47ca336c5ff22f90a4e31382928947128c33647dd8c3e1f72831c03f20c546ee04f91ea9667027c8dd44418c4a1102503ca07008a2cca93ec117007e01e293dc047201949e61d882c6a4ef071c0d65275869e0c42423c1f9108d447e0fb911ea4e707d44fa52718cf618743fd520780922ccc04c9206a45f07e4917526f88fe087a936c1f51ecd496e0fc925a8d830284143826f0c8218fc22486c0a14b026c240804721492be62408af89f0b1c347c2512f802a44ba935c5f91c810c16386863e84970c141255269807a1344933ceff07c948de33d9236a3d718a48f551bb8c5246ea3d8c3211ef50d863d8836083cf079c0f4814ca4cb15143625263864e0ae41175261810a330a8a1c55f08c6450a92fc625231d2b9e3168ae6a4bb1d0c385525b8cf23cfa8cbc679232d49663cc9028a4af1c3431e47f78a221fda92ac0890102333a897caef08960a44897525385de04a2394c5c30e5149462888fa48fef0c843fb524f826a3622926c70d22b642641df8a38a4671a8c1259232a4970ed4397524980f601dc923c2ef049d491600c8faea4870064920c61d063d48fe1398640a47b1d04779523ba416456a91ccec91de548de38686a6a46b00d485052338a9e1b723fbc55f0d661fdc26a5231805a06040be4ad7805e2b5a917c62113e948b61438208a457020c64750eb8c4243aa914c01505221af403880caa3db18048f6522781161092875c015050e43aa8acc55f0112456284ed09d041948963cc821495cb188c5725223826a33ea910c1351b3d487690e873ea14b0fec85283fea36f021c8db521f826a362a90ec77702fd480e2ad9202a42f168c83c5017a14e405a840c2b50c4e4202890c2a31e2a1e643d192169eeb18a47ba50a5955e12048529120a43704d46c852198546485e12f8f250425485609a8d5ca42715a42175017a1be405c1239031045a082c17083ab22760f3a908c3210429483e89d8ff2a41b0ebc194520b87521cba864c02d21914826185820ca40f0acc840508f8d4e1a841a8908ea40b180483451f5846e00d48fa51b7806a46da901c437104148061d98663219947fe15580eaa3fb0e0c18951fb8642363a8fcc1391a591ea636787a90811115e2288456a3ef0f0c0c751f58e8240a2245c48b08f217928f9c52509160ffa8f8c1351ae920de41b8078a3df0a8481951ed8a4a12241ff51eb8afa10ca8f4c083199d46de78a91b6a3cf00545b08f2f229947962338a40a36300cc7f6c2a71fd93fd624682bd15d247948d88ff4a3cb123415e8ae91fea01c41fd482d80222b1415b848d03462b8a3fbc7f71059478e0168c20a3c30eac15f4ae7802200542438ae6a3bf1b141d790cca3bb109c84d8a331555147628e83fca3b700ec2038181047a01928ecc23d0425475e27584d295a7119456951d5826a36128e9c1391ced37b609c8deca3a304e409a8d9ca39f04d46b051cd8f8e289a789cf130841472e3ef9000a39304e466847bf8f7e1c228e3ca271dfe42fa8e2c075145e01ea409cac5056e121c40951c389d642fa8dcc4012371209625682410ea620923dfc8410f7e15828e0c0811e2946fe2a6855120c546f614b8212a37715f421a51b9821201e28dbc7a31e6946d62868f00a36708bc1a3822a95cf2b9c21a51b185de46a28d7c11700e946b61238ae89e033c042684f458a1e3d1451351ab8a1a0f92573cac5056e2b9a8d4c22b045e0d1c12b51a79bae08f46d651a584722bf28c3c03b230d468e08b801120c620be4178078a34317442ed8490a2ef45dc03a519d807246728cfc50f00760f9a8cec2a31fd9461e2878f01217d289e2878a26a2fb0ad4117517b8a1a0f9a8bbcf69031e155403c445788ae17928b9c50b155545be2008459213545b617682f30195459e188838d02b945561a7854b1e95454e09991438a1e00ec781513387060c42897c19b019944b61d183ce9d8708bc761822aa2370e8c1d2900aa12b10d48ae9094a2270ec40f0510f83e207bc0ad510d85ca04a2882c3b30e590a4e15a90c4851b0a4c14683cea1b3152c03d50bf8266446a85ec5970b3e10ca85cc54f0db1110604a8473088210c285bc52309c54296519843485cf0b9c15f50758c4241d2527c089149d3e660f48f98a147091c88644ef8a7e13ba337c1eb0cdd062e0f4818aa11b02248995043810e410a0e7c091039d2076399881ca11702548bb5089848e443a091c123055f429c15747b986de1ee2842c40b217d420685c900a944328842184fbb825e3eea76cc0891db141fe25987bc8e930b7c3a4466d85a619b23eec4450fb9291e0458a46833300540cc40b5803a02d2077c09701dd3ce63118f38a0ab45ac82a437f86fe4222830d0bd20153cbe03f8f2e8a2b1cc428a504f8962461a81fc595228540e602291729f6f187c7db42538a0e0f5a128c2530792094278dc6271e35) (q (ReplayFast.packedGroup 6 0xa0c06c8a61022a108c21b80ad228904562ad80e1236e04f40538b9116c604d497a40e18ab607b40f7812d035d035613981ed03de038415486cb14923e74810906506b60dcc1cc82a1053203543eb87d9176e3b3c08a80a70e7a04b40d6411583da07c41419073166a07cc0f681e303e2100402c84af1686045403e876d040e0ee419e8aa88d970aa40f881ed050609cc21b914b015a2d745b1803d1e6a0a843cf8ecf1d920f8c8a38acc855307b40f78a7f01ae29a2070c27303e607b40f781f11342263c4b7897d054203845db82a9086e452c5ae80b107aa100483987cf02c61d12154c3cb03da07bc1e383cd07822924810835b0fb206b409681350e7a04f47b1429b97ea175c2f1849307821c048a88aeb079607cc0f681ef078e0f340f88bc71eba2f145ba84651636206c4c7896f163a2f1423281ef03e625f40f8896f03da263c14d82a916be1b2c4cf80b107aa10040b18f8a8d972f2c30d81ef03e625f459b85e10bae0f2c0f681e3078218ec31c89b50cca0e042ca85fb0e561b745e786e113661c243658ffc90372c6c23286470bae07b40f783c103e20a0c06b8a69163e2d7c30d80ad157218ec31c8ac30cca206c55f4b1f88ca00f40f981ef03e2032421b903b1db2132c20080590fae2d14764807d046205b410a4b1b88ca07cc0f681ef03e228745528b1b163b032421b81691db12c6e0f989a103de29fc32385d707822d7c30d80ad163618ec31c8b1f0cca2c7440dc3810b2a17ec827872b10361b848bf4aeb97ea4bfc13985d7079607cc0f783c70bc60f341e0849105823c241488aeb178e2f347ae8b7516be4c041558a7f134202b48c04aeba5fe0a442eb85e317ea12447849151079a0f04160827303e607bc766922515d62f9c5df8b8116d6119415092f095d748941e683c1058207cc0f7930115d62dcc5aa82a325e329fc05689a095d70f341e082c103e607bc0f8930504be29fc50e89a10f3e02b47678ec916ba2d8c5668aeb080241ca766c5d70bc612440f681f117c22ee45f78b7d08d60aac50e8aa502c63b32912d2f116f62acc5f35181879a0f0416085d70bc612449798bc69d9b07b40f88be117722df423582ab236e287455281671d993fae30d8ff697ef0d6c5234bf5a60e2f641e092ff0bae17f45fa861b1fee1a04341872a97eb4bfc0fa930d1e724bfc9868ad523023fac04881f303e220f45da8bf517ba2d1c5eb8b61064204cc00e823d24492fd65fb85f517e93fae2fe92ff261a2b542f085d707960f1c1e692f7002204d429583131fd60ff2986c5d7078e17741e0836b0afe464a8c0d30d260e46045bb84db83e607b424684daa30307cc0f683cd07820b045c0809723014c3604b8b76a61308f45f652f78bae07b40f785dd035e15fc97b926c8fcb07b40f783c707821f927f5cfeb04154c1e2eb864707821cb498386010cfe4c22985cff725fd4c2693692fea60f0f042eb86470e5d4c161e583c7079a0f0415382ab1eb94c0e0f981ef002a0322980c46308ce2dea772cee504bd4bfe97f83cd078e0a54048914aa5ff0f341e392fd88aa0a525cfc5d703da07bc2ee81af035a0da42bf4b69847e08f45cf4b5b96b617dc5b4499d83e607b44ce52fb85422b32551d14f232526ae099812f1729267655189ab133a03944c549ab83e607b44d552f98bae07cc0f685e3008a03f407f82bd09214bde2eb81ed03de17742bf86fb03594bd62f085d703da178c0e752f3a5e62f9c5bd8ab317894bce1e581ed078e0f341e081f125e22f347ae8b7508ce0aac76c8a1d02d22a92978d2f117022dcc15184631f394bc62328ab31f3a0a845df4ecd8006000476652ef89fe14142f245a98b520542976c35525d70ba412a500d807e4032974c55103194b9e2cf8508a5cb176c20b52e3a2061b72970d2db045e0ec41e747798ef20f9296fc20b2156083296ec54f09c54b6e11682e3045d3f3e30e8fcea563152c2a884e29a3315449584d159a2a34642318d12a5b315142d085e49e4f1cb4793872aa5af0d3c0a9818ea5ab1bb439547fd8dda2a3a3b7c54100b618643b781128ac3106c2c2875b0ffa1582204c3dd081111be1ee846ea5a7025400d52cf91064b3c00d47538bce18f2120c2410ea620e2968c1f706514b3e43d825b10f9220e441801aa59b05442d385a307b14b2e1c88294a5930bac14a48b39166006a963c2e504d94b1609a89c2a58709241045225806a48948e0c03523814b0622683d4a57f144426852bd8c0a405a7a6cf4d217d4aee85f8f55144d4ae604180230e714ade11e8407038944b61a2912ca56b0a8c1094b07855a2c1a416c099105a006a959c5970b7a1792958c157031d45d68ba8498a55f180c302852ca55b0bc41045095a17a4252955d0990be5434e2dd90d29dfb1f5c407864e82ff3bf40bf52a988b2404a953c52d0a56151c1fd52a5808a089a951c4c50ced4a8633e8011250a138a94fc67d09c94a762a986d8a53719ec35386a10aa60d4436e5299819212e40789078829f060400f814ea52f190431e81d18726074294ac67d09f2138a949c5e90bce10cc27284e70b3e42562a29094a523165c2a285b90bc94a3e350838f061d4a1694283d6961b2c34352528d875a0caa945d15d145610d23ddc6a30d421b141c683450f754a262ab83570db9382e0fb81f51b5617dc70543a786d6) (ReplayFast.packedGroup 6 0x7b40f880e501b625925dcc0ab13892ede0f981ed03e226340b1896c974f186c7a14ba3807200ec5db4b7397be108c0f681ef0ab6157c0d7813917a92a6e2eb81ed03de17748c98a9b03592006400873c96d3009c1804b378c3e190a419c13910652cd615a90ee965700dc78a4b2783e607bc7d34b1d841248b40254b13826e291a53fc0ab14fd20ce0f681ef1065262e0f681ef13152ac609c8579134528f60258fa69317025c0d646c181321b02419c579013e06ba364c98b109e20cc5da865307960f0419485e10dbe07b40f88bd717b62f743648ab1147a05a4593498ba0d2213e36083cd078218142fe82c720b1207e40f8a710c0a20ca02ac1f303da07c44c5805512c920ce2f085d720d22c7240fcba3245a0f2c0f983cd03e220cc12a46c183e607c4589803f103e1b0442783eb00ed213e0f981ed162600fc07e82b70bc60f3433b8aff0c560f2c8ab8aad049e0a1c22286408aef11142bb46c1965607cc0f68b13007e03f415b85e3079a19dc57f862b0796455c556824f109e1b047a04b2b962607cc0f8883c963f0da42be9192963b41ac2954b1b8c0248ba589c1f303da2bfc5d183cd079609549164aad8bae07cc0f685e301fe2ab407e4aeb96ae042c5b740e181c2018a10dc21b042914d60fc853495872d8c0118b90957f11648394741807a1d045664aad856e12424d1c1ed03de268a53eca7d16d22ef253ec235228126be38686a2933f156c180499b92fe266c05989ae855307cc0f681ef0552267c5568b13015629f2556c0d701b62ae2554c0070ab63b9c212845905512a960f981ef086e0aa40678b5e899b10dc2664a75a14e2e9c2fb8be48fcb025c3f2433d867a2ee2530c1ed03de02740d74a1d943a2cfa524c3c70782464c272868306d5291e0f781f109f60572518c44507a9287600e8b569333118c78949959d9e3ed24bcc01f00462cea32dc5d703e607b42f184930cb603f240dc0230e890aa60f981ed0552206c4bc80b3130603944ca497983e607b40f7897901ca25da40dc1ed03de02bc06c80ad14bd0aa631980ad055118ce0f981ef133202cc4be407d8d023faa025c5e3103601f4025860325fe429c0fa85e1082e26cc31949d38cfe49b240dc07d0096274c2918aab1366206a4e9c07d0096180c97f89b324da4c324d9c6810cfe4c3240dd2ff00fa0124025860303ea175c2f181b31fd6125a025d2ff00fa07d40258045036601f4025804525fe07d413981f303da4c3404b92f901fa03fc302829708b227ec00d92430bc21774284881a9347025c0d749a196fa2d2c3af8b64933b0f2c1e383cd07822e4c7908f4e930b143c28b8bf886e72d2c0c08b92827b17fc7f5404b86e6035497f807d04e617842eb83cb0bba0f341e0832d00960124302900b052e0b143118ad5027a14ac4fd8aab0a12116440dc3d9086e2f047ce8bd280970f041b980d50bc2175c2f183cd092614bc40d82c52312188c09e8bd122a24bfc03e90a700762f4c5a38b7717ba2f54232851702662ab40258a5490374bfc03e90a717a22ddc5a3881b17ad18ce1ea86330be5206e2f085d70bc60f6c2038493082e26721b9d15125fe01f485385e10bae0f2c2f183c1065a2f4c5a38b7717ba0dcc8058bd7092614bc5e88417080e119428b8b2a86e7429c5a38bc1002a003c13982972312097c11687a3040e15b48878b8e8537007c070c7550e7101f65da83cb07820ca414d881b25fe2fd403e8bd3001e09cc1e581f3079a07c41b9820b0462095403b8401012e038240dd2ff0f3707d479c930d0d971a048c640e181c2194e1908bdc81c300e410a87990f9a03840e283e308ca2e12070cbc501c22dea1b9c373001e07cc0f8820700ea17842f1841703e22f445a38bd7171e101c11e8a7486e7005400785e103e6178c0f8910f040e01d420b8bd1168e2f5c203823d1462268a14dcbd3007201f45fa827317a22f042eb81f303da178c1e683c109220b045ec810305464c0414d433d88ca2dca14dc07f03da07c412f8a1d154a1e7c767816907cd097612e8be126022f9a12ec46508d62fba08ac16914a9038679a8ecb1ef501f603e8bb481ab1f94986407d97ea2f4403e8bd301aa2bac0708011022a2f040f681ef035a0d6c2ad92ff04e607cc5238261086e1e8c77084250c361164081825d0c7a194c3f292f684bb0f1c1e086f306d5045600881ed03de06ba070c07d17a607cc0f681ef01fa03fc14b845901c204540d7413d8d064c2a08ac55b03da07bc0d6835b1e422f02070c07d03e607b407e8aeb01fe196c22c8661052e2f4c06a92ff0bae0f2c1e385dd027203848c9855b0afe213c09a8313041608c43cd8acc81c30f2c1e3807d03e607b407e8aeb01fe196c330813908b20a5c01e8bd301aa4bfc139835b261a04d44278313041608c456687990f2a1f343d083e704ba143c5e440d581162f0203ec0d516fa0a6c5dc82a122a209cc12f80d516fa0a6c5dc82a117ea2f8401b83c10e021e7c7678ec91ef62b34118807d26122d2a03ec1f303da07c403e840107ca05b40ba89d281ab4bfc5fa915107821c042eb85e309260a6c5bb827303e607b40f781f101aa11945db8f3505421e8c7708115130a25e44b5833d1dce156c07091b7035e04f409a8b90867b09cc21b914b16c602c40b191b6822b3cd43d18ee1054211940f681ef03e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e3c4d5862b03f2013c1e581f3078e07c439c8bd10eaa20f4427881f168e0c7c2008eeb0626432418c82310416414c53e427d819e013c0f981ed03de09f456180972292419c26789ab09ba1d143ef8bd1008e03fc22c8653884a2f4a26ec09703e607b40f88029005a03fc22c84dd107a4be45d144dd969a2bcc5a544cf812e0f2c0f783c703e23f3409a815d09d2141c18889fb0052011c2678be284fb07bc0f8915104fa3d0c26e8b7b17222f8c019813502ba13a426744dd83e607c441e8b8f17b645440f781f1026a057427484cf17a909f60678bd104fa2dda266c5231ff109f65e081f103e620f45ed9151009613341ad8b2704f91336027812f0e721dd45a3818102f62f4c3a287df084a03945e5427d809e454409781f103e620f45ed87390eaa1d143ef87f900960f341e091930af62d1c0c08eeb0632073c5f58b671552042c8c482bf00be08c482941cf97a6133477340cf933a2f4413e8b13019e2e3c5e98b130272298400381f103e620f456487d903e207cc41e8007084a108c22c8437168e001c0c08eeb14162ddc5da8a510a46194a067c27d16262e3c8a8804b03e207cc41e8bdb04fa04e4589812f019e2df41b981cf09ba2c9c5b244dd83e207cc41e8b4b16260dcc027810b12e21ce42918b830eaa1e9c03041cf8bc2175c0f981ed03de178c0f881cf139625cc50880ab16c9033e1e383c1019e0dac8c940cf825e013c0f881f3107a2f6c8a887450fbe012c13e83cd078213740c080cf16ea10942118459086e2a9450582be819f09f40259151009e07c40f9883d17b61d143ef81ef1dce109421b8459019e288c507c1f303de07c44e48971141e2944529c0ab16a9288e2eb83c10a461caa505ca0b15562e0c1ec44dd83e207cc41e81ef079a0f0459e8b451dce109421b845908ce033c5a88b3b0bfa2aa415f81f71556186c26e499d84fa04e458981f303da07c404b89a31316001c1ad8a2314a620f4023837301fe03f422c8297084a3c843ec8ac9133a04bc5404ac9809e3b3439e8a59825e2e3a529c98b06b6268c0038097009e2f845c892f9025e06045d18a9d1692270c5e24a2397a209f40f88047144622340d94a23812e07cc0f6804701fe04e44d1852317060fa41eb427d8bc2175c1e08a590a5209f404b84db0e5909f656481f103e6175c2f08a590a5220f42ee857f03da07bc5ed827d16fa2c9403f9151010a479c0d7427d83e607c44b981ed13ca175c2f180d901ae294c13e8a22899f013c099827f099d2c960278b7f164704cc1804ac983e207cc2eb85e114b214a441e85dd0afe464c1e383c106d602740538b8f150b06045a34a598bae17742bf9193079607b40f783c7078207c452c8ac9150a059c592836b065202740538b8f030204fc5918b47214e0c3a53acba314ea25e2561c08f0d822fd24ffc68309bd27ce4ff89f2952f29f45a78b41046e2d0a4f9c1ed03e227ca4ffc9ff02ea05b47b049ff83da07c44ff8167152d2a060278b45005a2a4a0a5c04f02952876222861f0c79282e2918aaa92f300ec0168b488ed70fec1fc80a98c0214aa027c04f03de07cc3ea84551415029e5898135173d014e5c984671731013e3b58b610046014c02780a91e9d014e4bc8b610ed6014c053497996c2008c3b581f5000600040f981f1162625e45cb883d214e17d45618b8b173613e47e183d7086e11142008b1d172608c478981c508c62e748cd8b988ed72d6c0f781f1004600945c48bab0bea2ebc283876a92f325e450e49a78bc2177434086790a11029e011801d167e429c0f881f3107a2e442f085d707960f045ca85290a1e3b4419480a680a7007402983cb07820ca48538b4680a707c4589801d0bc2175c0f98b47107a14a47688053014f07cc0f78a81014e269a768c1f303da07bc0f8817520da029c89a4a67907a2d1a4edc4e9238d02c6770900080ab07d42fd8f3f0be618943cd404f809e2d845a38f4303e207cc41e85e10bae14a4768805383e207cc41e8a66809f07b40f88055009e014c4ed40a98046007405483d101623d0c533cbd1131b143c5ea40b183e607bc0f8883d0ed62cfa054c1f303da07bc05889770152299a058c1f303da02c4053898c9e9f3b4400e802303ea07cc0f781f11e9e20f41f88b3f026a1d3c4fd815d013a0f4402589829e9f17842eb85291e872c4c5c7419f826a067a768c1f303da07bc4c880a714d53b360f981ed007200b45ed8aff16852fe6776841e97eb012c8a64be783e607bc0d48fa7156a012a5f2c96d137a02b45eec0b312d126f60f981ef03e225b44de80af12c5282e0f981ef019e0324049804a938b143c52a498397ba260a4b6c1ef03e227140f981f1141602ac4b64bdd83e607b40f78bdd14ce02ac4c64bdd83e607b40f780b3015e25da5edc02d00662cf25e7c50f06012ede04d911c962b099407e4a9d83e607b43a28bcb0fbe0a5c21284590205297e2888300930707cc0f681ef153a297c0568982950700cc04181f303de07c407280d917962edc0b18bcf12d126b60f981ef135a2c540558a82977300cc04181ef03e2098c5e590430f3e058c785904d17b602bc5dc4bdb83de07c44de80ad14152f663128bbe97af156c8a947578066020c0f981ef03e21d5c3aa8f3d0f421ce40738261176e058c5e7c0b312c52f2e78a8ed0977f027c2184bbd83e6) (ReplayFast.packedGroup 6 0x154067835b009607cc0f8898317ca015401d8007009e3c543cc809707b64be41b981671d8a2a745d8411580aa00ec025800703e607c412b898317ca013c02a803b000e0452198c1ef135a18cc05780ad14f505ce3f285d7014e178c2ad805507b6025c0f981ed01fe124407e8659019e012c98686f30c89033e1ed80970bc2175c0f981ed03de178c2ee81ad153600640088139026a03fc07e83d909221424330865b063d029e04b8007009e17840f981ed03de17741e683c1156246ec5db8f0908b22a8c2ad842b00aa00ec05381ad025a004409a874501fa0f641ea87cf058214242009197130a0f82053d1bb229d001e0f681ef078e0f0403f8007036206bc0679303014e2c048a4909106d5029e0f681ef00fe001c0d780cf2606029c0088821155a3eca067c07f000e05cc7db80ce82e705cc8a88447160105ce0f681ef00fe001c0d789f723cd033e05381ed03de01fc00381af00222ab406740a783da07bc03f8007035e00440d881f302e603fc07e84db0902029c06786e1056605dc132826903e207cc41e8135027217842eb83cb078e178c2ee83cd0cee095431f922d0e2a0c3c26783f3245e14aa13ec1f103e620f409a83cb078e0f3412a8209061e133c0d5c3e907a905ce0b981ab1e5e012a0d5c00700fe3eda0b9c00703de01fc0f980c71f6e3eca053c0cf06d201fc5f98089010a029a067c1f303de28f48a440a783e607b40f7836916da2e1c58a8fa680ab07b40f780a700fe001c0d78135019e07cc0f88bd1171e20f4542800702e607b40f7807f035e04e41e581f3078207c44b989e5139628ec06980a5065206ac02a8aff261a2b0c8a4405583e607c4003897303da279406981ef139602940d5807f00aa45420d5c1f303de1f545578b5482e707b40f8817502da27920b5c44507b1029e0b580cf17a2142c02781f303de07c441e80a7002a024404e809f009605cc5388aab08b206ac0b2816904ae260c21b83d102ba2fe41b94257809e3bb413e41ab8a1605cc5558459014e027c04e804b012e02440f981ed03de07c412b89b913ca25944e881ab015627645aa8b5f04fa096c3b042578a1605cc555845914e21004053809f013a012c04881f103e620f402781ef02e205d412b896312d21d1439c87df0eaa09f403080b3083e2d2a12bc5d70bc6025c04f8aab092e11645388401013a02440f881f3107a013c1e583cd0a2a08c412b879b06622cec13e80650eb21f7a198c1f103e620f41e581ef07820cc419689c08a2b175c2f18097013e125c302800f0cc608aa198c04f015a02ac5fc89a082e7029c04f809d0096142c0078097012207c40f9883d079607bc1e683c1057e09541048a9713e60cc430083ff08b2207c04f809d0096024402781f303da07bc0b28169130229742c98a86814f142c053816902da05cc0f9816d02d207c441e850b079607cc0f683cd07820954194898913e6015c5a3417383e207cc41e80490c0a29c45558173155e49bc32981ef03e61f540f68847026a145421383d114da264c563814115d62cfa28ac13510660f2c0f681ef0bba0f047a083d91f1a269c34386950d2e0cb45538a6513d604fc28a4653955e20cc302804903ee07c40f9883d07960f1c2ee83cd07820b1480591a913f60cb47ba836b2326109c21583d924e63e320b9caab009211640fb8652814f05cc05386c10d92116442781f70092194e00d804f025a1d143ef8652909f012c1e683c1057e07c40f9883d079607bc1e682551f4e082454b881f9376259c4f689ef1ec202ac89f46c9809607c40f9883d0a160f341e08aab057e2c9c1e581f303da07bc1e681f104aa082454b89bb12ce27b41418a528d83175c1e086c11f6e15f439643eb87d60f52360c47f2025029e0b9850b0bae0f0402a8b1f014e49bc39640a783e607c441e850b07960f341e08049065209544f9922d152d01560f881f3107a142c1e583c70782029c02a801100922e7c19492950626133e1e583cd04aa27cc1058a9680ab07e428585d70bc60154427862b20b20ffc18f8497056a1b2202ac50b03e207cc41e85d70796178c1e683c11536133c3028aab092e0ad433691a9065a1afc02a44cf83f20f2c0f683c103e20ca400d81a913ca05d451d417383e207cc41e850b079607b41e68aaf008e03f40b986c115fe05dc54d825504ca27cc1048a9682e707cc0f6804701fe116428585e3079a136c33b80fd155e03440f8883d009e07bc1e0804b058229c4200817302e203542678ac3139a25d450985938e8a02ac3ef827c899f013c3a287390fbe1d54027842516962fb4306806484fb10945b2417383da07c40b989e682ef0f2c0f981ed07822bfc194417383e607b40f8896503de26e41e683c100960b044e88a7101560df482f858f0b2627841e889dc82d7033c0f981ed03de07c4014802d02e605dc0b589b913ca25944eb827d107a3b345ed8b45155e025c07f80fd1696012c22c82971e4227441ad80ab13162f9c59d427d806600a40f981ed12f22dec8ab8097037e03f2067cbd104fa033c0f781f30faa2abc58081f1107a2f6c41987a684fb033c419827d17a2133c3d3c04f16462f52267caaf03de07cc3ea8a9084fb07cc0f88ecd107a29d2067c1f303e2033c13e86c1099e13760198bdb107a2dea267c27d013a029c0f680cf03de419c1b49193000e)) (q (ReplayFast.packedGroup 6 0x12c0078b61086e07cc0f681ef03e23b9c810855b03620d6c130826304f609e413a80eb16e2083458e82f70462045459e883d214e01dc9808b7b067a10045c081c502f1045602a8097019e001c02780d50e721d5439f877316c206040a580ab00bd03ae2d781f303da078c0f781f108ba119415280e501b62ef44bb8183030206142c487c1167220f4597405381aa029c02a809f012e033c04e8017086e001c02781ed03de2e345c98b6f21423c543ef87a31dce40842ad846500a606c45c8861b06b617f413185f301ca157202ac05501ab2964589817280ab029c21b8007009e015401d811501aa143c075817706b6267c8c9417787b6175c2f184c9173e004455684930bc214a4287804f0076001c3a287df04ae0da40bb425783e607b44d48b7681d7015406a850f014e0454027803b000e1d143ef843703da07bc5e08bd31dce42342ad80eb16ed0356053843700aa045412b81ed03de03548338bd481ab045406a4257809e00ec00387450fbe2f545e9813914c2156c0038422835711648cf4055814e10dc0f981ed03de01542ad81b1035e0d6c00881ab005a133c06780ff01fa116414b844503e607b457f800703e24be441e8b4b1e3e2d120d5c055014e04540d58bd0839f187488f41ab809e001c0f681ef0ab61d143ef81b1086e07cc0f8883d02ee0da4027800703da07bc0d787450fbe04d400881b106b607cc5e98bc1171e107c5a39021052e060407e8bbd16ed05de0038b7317a5045622280a681d704540d740a7814e02740f981ed03de073c57f817701d601542ad81b11346095c00880ff01fa099413e40eb83e607b40e78aff099e03ac1ed82570ab606aa12bc09d134620840088aac839f2ddc06780eb03da07bc0e7825700aa156c0d8836904d2157c5ef426981d62f5212bc04f02e6001c3a287cf08ca10a20e7c1cf04ae01520e7c1cf04af156c4108bd2839f033c0d5c00717aa143c3d340eb800e013c4198b13027229842ad8055007629643a280eb0fbe2ddc02a800717a6119421240eb90662f4c003813914c2156c02a8b13013a20cc1ed8aad007e2b243ec81ed03de419c2ee83c71f861c5421281ed03de02740d681f308b2040c13482650c85029e05380eb16ed05e63cd8b8481d705e4053804f03562d8c07581cf16ce04cc28782a9211a2d920e7cb6316be2cc40678007009e175c0f981ed03de178c0f888331626124c5b28b5708ca04bc12b8f150e8a156c3d187df036240841ad8bcb04c2035c4b7897d039e06141be84a70efd03ae0bc81ab16c62d7c59880a7019e001c02785d703e607b40f181ef0bc607c419888331626012c2498b6516ae11940978ab9153e095c4c78a690e7a0b5c1be85851e7a070c07589df0f0a0a940c183b8866305e40d58b63014e17842eb81ed0bc62d9c294850f0552124c5b2846515790aa60bc8b630a1e04cc05380cf000e013c4cf84da835705e405380cf0bc2175c0f981ed03de06ac04f883309b614a42ad805520261164154898d157629ac056899085530f5420081f303e2073c4c6897103de07c44e480ad1499073e003804f02c605a43a287cf07c106ae2f085d703e6178c025849313060cc406c863302ce06ac29781cf0d86265a0e7c1ab130618cc0b381f3039e1b0c4d241cf83e607bc05986c312f506ae4c1863302d207cc0f7899a82f3029c0678007009e07b40f783db00aa156c0d8835b09b613740bc81330796073c1ed80550ab6136c0258983009e033c00381330e8a1f7c78a87a3052e035c07282a90c6605a45e081ed03de0f6c02a855b03620d6c003826117a6001c0f981ef084202cc0d5897e8797001c02781331e2a1e8c0f681ef07b601542ad81b106b60f2c1e08b6516be157c5b68bcb1e3a0a5c1538b5d16d607dc8058f39065905e626e83db00aa156c0f681ef03620d6c0f881f3107a029c0678007009e14545b38b5f16762c4c09c8b57035e04bc0c08fbb001e1ce45e587770eaa0a5c15382a116d62d742fe900b04560c6411890cb02f1145626e83db00aa156c26d804b03da07bc0d8835b03e207cc41e80a7019e001c02785d70796178c1e089830a2a2c4c7e18593167e2d145a9812f150617e45e5833116820a5c15084970f362d0c196900a8b272c4c1ed80550ab6136c025898309ba07b40f781b106b6029c0678007009e042c319816303022e342c98bca8c6707cc0f8896d17ba26f22c9c4dd07b601542ad84db00960a5c15481ed03de06c41e383c106d606ac7fc451587b601542ad84db0096260c0f681ef03620d6c0f881f3107a033c02785d70bc62f245a6810b15061d5c1988bb9092e0a5c15085fd1776012411582311e0a018a26ec0a716ed136e8dd8aa2819f07cc0f8803b09b9029e04b81f303da07bc06781af002203f414b812d03620d6c20f8097014e07cc0f8802d099e299c97c44cf805a00e40f981f1174620f45a1441f800e013c0e7cbcb1781045604b81f303da004407f8459025a001c0278a78819f029c003804f0ab6015401d80cf06b604540b987450ff21f7c20f850f039e2f0220fc0550076001c0278beb153a2f220b9c13317a90456053855b00aa033c0d4804b03e607c45238115025e2d5c4c1816317c90456053855b00aa033c0d48a4702e600fc1ad803b000e013c0f981ed022a11640818297083e2d9454e8b5e883f) (ReplayFast.packedGroup 6 0x16ec27385c908b2252c0458d3512e23a24150835b0f4a467a247c5f10032012c2e085bb09ce172422c894b0116123c3a189711d123a541ad919f05461e923a1c04b0ba60e9c22e8e728e8316f40db404b8bd6004c4be83ff12ba252c045801703ea3774739897f00960d6c0ee80ff12e21d04099856f1d111d0601e87430e82336408b8c6c92ff004c00b82970b96041a025c5eb002625f41ff8e73007a07d46ee895d1296022c131879f1d922b34118823518da252c04582630f3e3b3c0fa8ddd0be200644bf804b1d1125fe0998a270e86100493e8cd892fb25744a5808b0026005c0fa85b90b8a041c14b80391bba25c41ad82630f3e3b248198e8e92e3006400b81b692c306dc3b5c019002e07e41d2876a92bb170c4ae85eb00260ffc739495d8b8617c400c8d3508ca251c2de84e712a3143c74449158be2006448a494b83f207d46e685f71cc52516375863c922b15342a384e291570e9c00985eb07fa3fc42e0847788ee07ca454c45507b1228e2f8801909c616e4272484f8be2006400985eb0a3e0ffc2dd84e69067147c0f94741846a00843a0474384f2009478b9014895712ac2c881110e121d0c3b44147828e051443a481f92c2254434689148f7f17c40fa8315069e4a3a3c2c1f503ee09423c1c8d911b6184c466424d85d209322c0c0190026005c0fc81dd035e041c0d68575074a10e61c4836a874f17bc4b885a10b3e25f41d386428837140c4b843a78bde005c4b890bd0b4616842cf8597103e176c2e8858100320e141d3863d109e1b8405180c9035e22a44198439114622ac450841b0b5e0dec3df4439915225c42d0859f103e16041bc81c30f061e143f1884b0ffe25144a5841b093e10e2454c9710b4616842cb881f0b022574454837b210d25f600b89710b46165c4be49098b420f620e0c9f90381211e32a90cc903f25c440f85ef0b3e16842d18597113a211c3218385121125f600c81b492f307d40fc82e912f125ee0fa81f912f30e1414a497786a6093a484c909074f006400b81f9074d25d624f841b08d925ce0fb81f905c20b02484c81f121224541c085810dc20d8c1bf87ff11c2212c42787850146070a4b8c45307b1207e229881e92db27e481f49698032005c0d64967846e2c224b1c0ab015a239a40fc81f07b1213e2f781f503f218f41768294908f006400b81b4906703d432a84968ac316bc24f8560903f176c2e881f5086a18cc18a480783ea07dc12888c310f623bc47485f100322384352815f0d1a05143798d65047e368a367c3410c2a1b3a3f2c2df02251f1e1e283c906251e9e1a78f688f3704dc27d80068eff181455591630b7607ca3b5c1af070e0daa3b0c08b010632e23acc1f71eb510962338efd08491d5e25388468de730ec63582f918551b262e083d50d8312cc13d46958cfa13e400346638a8a149a330c6292149001e00384e28cb70f641eb8437207919667878acc800f001c9424653800e483a319c00725dd179600392d88bc7001c84a45e1800e4a2a2eec0072541175e00392928b27001c9594589800e4a422b2c0072259157600392de8a2b001c94344dd800e45d226dc00725c1115e0038456899f001c84044a7800e43aa245c00723b91176003848a851b001c1464435800e45a2210c0072115107e00390f687c3001c89343cf800e3db21e6c00714650f2e00390fa878f001c7f743c1800e42aa1bec00721d90dce0039084867b001c87a4331800e4182154c00714410a96003907484fb001c7f9427b800e3daa13ac0070ac909a60038b0e84cb001c512425d800e3e0212bc007145507ce00385e483e3001c1e741ef881610f41ea41ed800e011c04d83f9252210d20f1c445001e004c00890131f620f520e2c643030b0bb487141838902404a0bcc55f159d05de0998f9f0f2613420b9cfa320923e7a0a5c09b1ee50456061916a81d70a2c95640d590221e8423582a722e2097c333923e819f026c3ee40a7812e0774802405581121194029c0370f8e41ca027c12714864b1a025c56f09cd001e0f781f3137e001c02781ef03e2015400a8097019e0354025815d09d21d143fc80eb217e03ac029804f00aa025c06780d5000e012c58987450fbe0274053843716fe2f24232902081d704540758bd0822b014c0278055012e033c06a80070e8a1f7c0538437153103ae0538055002a07c40f7804b02ba0f44589800f0bc2175c3b540a981520fea029c04f00aa025c06780d5000e027c0258b130e8a1fe400a81f103de057405383d109d2003c2eb85e317d642fc2688be10a16201c1fc404b81aa015404b80cf013a027c0258b61000e013c0f981f100a603ac5e38b7d022a2f8441e8b4b06e6042c4b4873904f21d545d4805f04622c7208ac055013e025c02980eb16fa02745e380d50bc6033c00b8b61000e013c2eb81ef079a0f041ed873d09263cf408a89b3231a0b145f7825d054e46c453f904c822b013c02a8097019e035400387450f9e027c2eb85e307b6124c02980eb013a012c00785e103e607c45f8852f0a2e1c14507840100ee0dca075c0eb00aa027404b8b75009e033c06a80070e8a1f7c053809f002e005400784370bc2175c21184210ab611642338465179a2f1430d8ff10bfa087c1e885f31366292429540eb809e015404b80cf01aa001c3a287df1e2a1e8c053809f013a))) (q (q (ReplayFast.packedGroup 6 0x7cc21384f10c7e18742bf49ab94de1b7433c86a68a431a0429084e693530e0c1d281f0854b0ad431382710bfe19b41d182a4934f0124302822b20a6082c10486538756194a4d2c09d099d268e8098fb704ba28c24d0c4f103e5262e3168b3320b215f41b4901093133bec2c48d3a8bbb0c8428b817c8a7f13e42ee40c18182171c29f486983ee21a446bc989189521a645188808dab154c25a81f28a7f03041d3910320fe07ca1a5c98b0a7e2142060c34b11ae261443480c1074e004c1aa835700f6154c94e81f307860ef436a499f854e34424cecdb50bea36e24cdc5f51885265e00c8013002e4b3a4c4c32118d9235e434834b01820e9c00985eb06ae013488181f311ae265c428805b131222124cbc869074e440c0f988d7009a0d2c06080130bd6262c4c4c6d9082e24ce29283fe91af0f24434804d025207742e980c1002607dc00b81f907920ef408382c10e461b62441c657058121a6441835706aa221c43448a583ee07e41e483bd147e0b0406886471519221e0098075098601ea441c53b069521d6716823f1b6d21ce06d8d1490d326141a54861897e217626183d48fa312f426083d48eb721e443088c88daf229443c434b86aa0d5c43c834b0dae1ae4452456183f20dac37c86e10ac2235a36bd10301821b6236ac019002e07e438c85bd0b960fb22d7c0591199032e2f786408183030436b834b06ae41fc1d381f30b92170406585ab910221dc0ba888c81970e9c0f985c10b92228a060c6d50dae0e9c2f880130bd60d541a883bd019616ac0f980c111a216cc2d788d511ae1cac37586a709ae3e5c29340c181821c2e29d89848b1712fc1ea453b83ee07d4086449f9266130c433410da34e08d411f8e12819707d40fc835707860f2429d810d10a2222425280cb110e127c97e887a8a7f016c442449f86ae043429d888910a21294065888706aa21e41a8887f018217c400985eb03fa127c35383d107f62624442449f86aa0d5c086887906a221fc0fe853b1112214425280cb110e00641e1869902be222c22a849e89df356411e8d60893f0e9c0fa815110ea051c0558c9281970d5c428835510f20d4443f834b1102030434383a70032005c0fa833507860f241de8437093e1a640af888b0eb613bc43d80cb03fa05440a38c9289df006400981f7002e07d40fc86370e1a223c1b58883072e0dbc4c2866f047e469a24fc85105b607ac0fa81f9066a0f0c1e488930e620dec2c8849f10f60a54051870b109221343a687c302220e740688a3f10f9127e21b85ef04e6190a086c53b01821b5c34381f503f20d541a8835707860f244cb849f118e234442b84a510ba0a54461837709de233c057810d0d321f42086c8c7074e00640af88d302a214fc0a2858b112e2d6408644ef874e004c2f584bb09dd21761aa849f11a214ec42b84a5069623244cb80c10dae0e9c00985eb10ba233c25d81f3082e0ffc2e2886182ce22b242ec0a306aa215c1a888c7069623240f48687002e07e419a83c3077a10dc06587d10d321c3431b88d306d6236429f858b11961cd416f89a08fa31f4446e449f9336265c29d80c10dae1a1c00b835106960cd41e183c9077a015c42f885d10ce2674051899f10ca032c24f88610d3221cc3e8c37b0b221f42430c85d03d217c40fc86a710d21c3431b853f0b160dac43788610e6a0b744d0c3971f41267e42f83a7002617ac25d81f3082e0ffc2e2816710a9267642e81f703ea07e414a885903fa469a4cdc0c103ea319c2fb8c3a930b07d44c249978a7603040fa8355132e23344c58984932f265c02e805910ad265e2f5801307f626244c9c5f718cd264611b8c26930b261461d498f8aea1bf24c6c8d1119a0f7446a498b80ae0174431498583ee26124c4c1f5187637442038dd6930b312c4c1c23718cd25fe0fa8c3a8a77030429d84bf07921154095497d8b7206ba29dc53b07a925de2e28526928f17dc63848a5919205b446a48a3914624840b388ba914705a40b688b08b1f051409f88a48a77030436b83a7002617ac26184ef83e6105c2e183fe81831b5436b8687074e004c1aa835106960d5c03a807b098607cc2d580c10d3213bc3c783d109f2141c29685c70a76163c4ac816d1125163e1e183c906f6163c0b688871112164424f875b0fa31c2c21d87e310911d6e1d381f503f2028c14a815110f602cc43a458f874e07d40fc83c30792251c49e8591093e1c2c42487e30876028c14a815111d602cc453453b9102246c4948921123a07a42c8849f0e620dec29d925d0eb513be009807b10fe240c20784f90a5a05b448740c18dae0d5c1aa86d506a20d2c1ec801902be0e9c009807b00ea130c0f988a3009a1a1c0fa81f9066a0f0c1e480c1052a169c20789770a5a1f442c784ef113e05b4453458f83ea21fc43d888d028e07f46b385111abd03061d3801300f601d426181f30d0e0cd405180c30182228c009807b009a103c4bb852d0b1e1f4648f888b02da25322c7c58f113e229c0b688748b1f163c277887f10f6051c0fe87d092ef234c43c84ef112d1e960fb81f512ed1d0e39a82dd15f91b36346833f0d99123e0fa8153061d012e02585c10b9216ec22c894b03ee07e401c832f091e1d0c3d28d351ce625c4244835b0586410c47e817511e51e9615082a31a7e12246aa4743891e17c400c804b0b82) (ReplayFast.packedGroup 6 0x159459fc9570d16243a59ec1f1144a23f21b0c36115f92cee20992c085fb04ec34386990d3a05544ac890f114e0cdc1bd82fd207d2ce604480871c712cc62ad8edc965f162c07f4877914621da596c6d507ad2c9e1d192d0964b07d489949918dd61bb40db43518e6a1ccc4af41a9a46e06a44c8867b0e1a1a841a8838b0ce512be25784b1094a2cb255cc5c324152ab62598256930307940f5898084fb0e9413e49918e1a264494d83d6955332340228cb6932319ec38686a10da6187431e8453089a1c640f944ef93222ae4277496b81ae352a4b2c1d30a16228c0ba888092bb0bb433b467385da07c438f871b0cee177c36e46518a220c844904283850625bc4b280e512d506a67c2861d0e1a18fc25e867b0d4248dc1a881a90be60e9c328915b07520e0c0f8867312ba07cc369923a92bb174c55646518cf618740d485f3074e194235bc95d1d65194633d861d1f0a1c3431f84bd0d4216f455481f283531874386867b0d4206a437e86b70ca106a633d870d0d4206a435b928883532c9c1b39237070619ec38686a10c3a18fc1a881f10ce606a45924b279f0a48dc33d870d0d42187431f838306a20c3c593867304d12c9e25e92ad0ced2c9635b86dd0ba648ea591c57503e506a60d481a102b9194630e870d0c7e278c328924c87ef180429183f6963f2a0c58ec56f03e50c96193832503e1271e22289c714612c5622290130fba2c0252fc13314bd2c4e35d90fc961f00442e083fc96131a042734b0187b20f5425a863295e70d3c68c4aeba0fa11549144067812a07d435e912f00ce2fea412c6171049089601e822495a3188491686d1220d2b3e1508f35006a3caa566c0490c0a08aa564c5731a7517b6018801d1e2911c62bc809f208a10bc2f6847d08e2139427389fb0a8a168c0f94225a56a3b2c1124ac788fa11c43198a0b06e60f6206ac46b006e01fc30f8a31088a100406a9110830b1c341ea8f85030a18f2561c50d1e052af600a86949577008477140f983f202741b49059003606dc07c83b121652ae611a823f1ae12ac62e985d920392abe1ee80d91a7d2ab638c871d0dba0f2433b4aa78bee374234dc38f0d3518be3179103018226fc5534aa98aa60f5a0a0c13f02822432349c2f1049d18be349862e932330c44c88c248d271a4c5528aa78c6a0f62552c69921712426328872e8d2717ec33b863512121a4c34c83d8921317ec31a867707921c3448449dd846a08dc62d48758db221d462746d9846a08dc640462f8c5e1b6433f91828db318bc8c186790c6a1b641e189098dbe153c2a983d28e0717d46b246d98c6a242438a4693878a0f24381462f8c5e18d42f98693253a1b642a783d28d370d4434d831092db25b44ee4aa38baa177c2944a9f897a07ca54ec44d03e510a621b84289537008c6024a99887a07ca2b8c62915ba44ac77d84b50ae12a5e2359186952304cc8a1444382721e6c22185f10e9d2a3627c929e819f033c04d843508ea404a543c30d130e47cc97686a48e0b00ec3824a85a5b608bc89d89a89507139c272851f09ea07ca540c29108a23e120bbc51102ed24ce300893294ff0ef41e1836a94fb12d426180fe94f7172407d911294f315e47db45218ade148253ac4011e9929c6200912a88ef122423b484f94e2213c84d4a6f94e21b2484d40f7897203da268c50d09a129b62f48a6b845a082c1158223041129a62ad8ad294cf180c02291eb25b607c2532c04523d52986024908294bb180c12283250451296625f864094af186c80c844b05222fec2438a350c81294e19683bb062529463e68ee1149d29360978a5693130ffc7cb89889493022486147b98c02148c27384e307fe458c2dd8597225207ca3d9c36f0f721ecc1af49bd822240d44de4a4783e20f84870820c8acb0e0c2b24a3d8b7612cc0f94a3b82661ce22e0c5c104f528ce2a792649457101c86445718c5210d41e88571086528961dd83c5057d288e097820d04120bdc118814f1eaa4322427c5c11415110e008800f09f63ccc2f6843308860f5a2ebc5c50b9243c228ac1b7035e0e1c2d3444387a2139427085ed0a290fc604f85790bae213c3a7844307a20fc42704443887a110c1eb84f103e6147c23e83f6909f10f42f8884f09ce0dcc13d4a219f2611ac568907281ef03dc886465395de40642dd844b146241fc1ec854d0f0207ca112c2a32029088e11182250ca5284e302905284df0274136c621050e48b4137826d041a439c17189a894230d4c12a4a0f888a2eda505c3d507ae12cc3194065a0360192501d16702bd27ee0d790af036927e61e283c9062127de1b48ac48233046406449f389f642da3aec4fb1f9102d63ae80b493df0ffc8b1825693db04cc53c49eb85ca44624f3d26d0529279626180690251278625789ba88df128423749df81ea29ca120c61504821b3a4d6c5c3135927762ca83810385125e2dd849693b3119c044919093af0ecc39549d189ea0f624e6c63d22be19024e5c54703e50f061d183c0939316f42bf47e5a262280c3f249c1a042022c77646d185e2438a19fc33f0da126fe34c86de937b0e6c0ec49bb81ae0b4408946cd8a7a1b321abc3570aae3d2a035c06b032126e625d81f2822b12fc08a46db8aae0d5c36d44a9895219aa237c5b308dd26ce0f48543101126b61d492d48fcb12c43f244278966)) (q (ReplayFast.packedGroup 6 0x2abc48e42cf9232249c0fb81f503f22494127861305c638c46a78e63054223ca120c8bf116a090445e86131d1d09060fb81f50d2504860fb832f111e20740268121116222fc19d8539068222bc10882cf048238c445e8619098222d21a0c1f703f20b0c32b88bd03fb18547474121809a07dc0fc8175124e14e40fe812111e60ecc16182bf21fe191c32b82e5123a249442f861501b21f92090c341009a175400981f9052e0b3c1d0836d02421cbc1df8a1f124a18541208d4f0542398a090c0130bde17ac38f81f10cea048433284b500f10e8616783a106821ccc0f2849d0e6e1f0c3a6883913761b3c42f84c5124907f60f285d503ee07d40fc83bd07920f0c1a78a3f0e5e240c0fe88f2903b07dc197888f0bbe17540fa81f91e960ef41e483c3069e28fc39788bb03ca05d44798927120607f61d0881d11c607f46dd8d0f0542373240ec49d0be217bc0fc85eb13ce1144338863d124a1bb440e836f122d22ee0fb81f5116222bc4c282111b7608fc71848838026012c2ea801714fa21041d98882911f23240ba88ac9107220c23d8b2e910717c40fb81f90bd61cbc160874b0d892106009801701fa12e408345e19ff217823fac5ef096612dc31e45e18d5607dc19785eb0026012c8b1818b0b620c842f046b785ca0afa2f0c8b10bd6004c02591630316005c3288517089a0f5453e84c3096a34e442f80d91239012e42087f5156e012a2d8c6b71c46143c715404b802617ac3fa83fd0032062c1d385f103ee005c2f781f304ae1c642de87210e3a139c2f08877020e012c2d886b78a22145c70e45b183ee220c35b404b802e0e9c12b801303e61c8438e8877020e17bc2de85e1003217c427387190bd61fd41fe818b0b62012c35b850f1d4116c61d382570b620c8448e8017074e095c00981f30e421c7443b81070bde16f42f085eb0fea0ff488447f59082004c2d8818b074e07dc00b85ef0bd615543fa89ef03e6095c38c85bd0e421c742f08877020e223c458891d11e6039468a88bb0ca2145c69c48bb80963512447c175221222e2441c50f1c4521de00981f7002e07e416082c305ca03fa426c01303ee07d49244841831616c436347f580323f0448a82748d8f259443b45b183160e9c0fb81f9075e16c41e480c1068e0d2419787190e2e07cc16080130cee1b1c36d841500f51b6e0fb81f50db621d40fb81f90e0e1fd44268169117e210445e484d83ee224444788418c2a384a3fac2a313b91c1e457816910f91b6e0fb81f503f21c1c0b488bf115e1b6c45e470783ee07d40fc8891111e21f436dc6151b8e37fc1518db48d8f22b40b488788b630ebc968458d962e07ca2c3c9dd187208f46e3437b83ee07d41bd823d047e340a1cdc2a1054e38b21bdc1f703ea342c11a8d1686bb0d740fb85871a210d760fb82a1054e385217ec1f90b62382a08ec013002e047214cc1f703f20dec160418b91760e9c2f885eb0dc20a64497818b05fa1c6438d871725a224843628167111a155c1ab81f3002607dc00b81f906ba382c70a839b058223f41538d11023b047407e439b83ee38540fc8e0b0026005c090837b01fa267c47e435d9176059c446839b03ca004c00b81f9063616341ae812106f603f447e85b1a4fe34721aec1f91c7e2f0c0fb8f5f05820db447e835d053a3d922c6c01303ee005c0fc858d058223f410882a1054623545048d308b1b004c00b812106f623f407e82a10b0f0a8c698437b8242004c0fb801703f20b0c1718a7d00f10bf614c86e106f6255c4b886eb125e25641ba81f7065e248445d85f102ce223436d855713d21a1c09d82fd129a1a9c2c692d70e0e0704453437b83160a6400c801706f61bac0db437b8d8e07dc19789210be225642c3837b121d161e3638019002e06b4247c5f103ea0e3418787f50621062e247888d0316243c1a288a285bb07dc0fc82cf05ba23f444189548317123c44680c112ae1ccc1e483bd11760a64497839b03ee07e41b78587065e0d1c355871711aa0b0447e82cf0316185430c895521c624d22c3c48f11462232247c0c112ae0a642f881f70bd60d241a789210d8a243c4b886eb12b20dee351868b1c2e0b561908e9885331bb44ac82991682228c44682d501820d3c59f42d58dda256414c8b41114622343438b25121e1a2c53189568533259c45d83a90df2254c2d886ed12b2161c37082d512ae0304968892111460e7c446848f121e0dec19b8298891f006400b8383091e06ba16ac96711760ea437c89530b621bb44ac85870dc22d0c49088a3073e0cec44682d505320db41bd8381121e123c45342998e6207940fb81f90e0e210442687870f86076416580d105322cf216ac73103ca07dc0fc834f06a6243c46a837b0e0e210442687870f86076416782d501a223f438088ea96871bb44ac8731075207940fb81f9065e1d2c19483470d561c5c2b282c1066a0d2446a890f11fa22341bd83a1059e043c794496787521be44a986ed12b2161c2f881f703ea07e43708e0b16862d144ab8b4712421d2c19483470aca0cd41a488d5121e1a8c446837b1b96150c4b34b4783f2382c2f885eb06320c843628e42968b07e42f88019002e030496888a3111a39042ab89e9035e4b5c0aa86a6968707e470586ed12b217c42f58687168224844518321111a390c53186c4968307dc197874b0d76) (q (ReplayFast.packedGroup 6 0x257c30b89388657185430c8936857f07dc0fa8c410db2313a0feca730095070600c8017057d039643081fd01ca1c5c02583b5065612cc0e0432b8e2e0ed41ea84b50383070496840b3815e02cc44c42bf8dd61bb40da41fd8032005c0fe86eb0dda0cac0da40af815e02ac15f40af90a602bc450433990ce07ac19c4341859244244a4432b8bd617c407286c503fa0e541d383410656054422783d886bf114414682fe865717ac2f880e50d8a07f400c834103ea1a6c195815e868303042ef89be865717ac2f880e50d8a03042ef8f4b02aa104c1eb42cf8be217bc1db42bf90ca02ce4b180b310b107f607287d10e2e012c1da8013002e17bc3fa863d0c7e12fc4b9811e83830ed400981f7002e07e41e482c1023f040453940e58fa2012c1da85d52496047c1e485eb03ee17bc0fc80e501a20afc16740e5823e03040e0895f03fa0f0c1e485d50096492c32385f103f217ac07288ef13ce0b66051874881cb047c06081c112be07f402583b50baa492c195864705b2250c07284bb226224e41d084ad0f050b66057874883833fe408f81fd05b2208c3b6835f0812034424f85d50096492c0c5847b086e07ac0608351076a0cac1a083c30792191c2ef849d092a128c0518a0112920e6c2d981c0894710dc2f781f503f2273224fc3c3079207d40fc89551402028c057829511d512561d381f503f214e42a1853d12aa22344a68a010a12028c05680af02aa0a5444c440986be10dc02583b50baa492c08f83c90bd607dc2f781f9057e1ef4332435f85b2208c0fe81eb023e03041a8804b076a1754925832b06820f0c1e485df093a0e9c2f880190bde07e42f580e506be239c49e89e70a7218f43fe86eb09ce24fc2d68809108a160c284893a86bf208c3b688190fce191c24e85ef0bd612cc25d8665147e03441af83a1081223521d0c01303ee07d41d0435f87860f240fa81f905b6044408980a300b60a5447240e590461db440c87e703fa012c2ea924b023e191c2f5801322c612742f8801903ee17bc0fa827305ae0d7c25984bb0cca28fc0688113009a094431f86eb09ce039421dc93500b62352072c1f7065e07d412880e50813234423788cc876f065c0ca86fc85b307f402585d52496191c16c904f12a90b660fe804b076a1754925832b023e0f0c1e486470bbe17c40fc85eb0a720b641db840913ce115c8278940881323b447391310976184c47243b78c8e0b5c827849d002607dc2f781f50bd6250425984bb0cca252449b8a3f07ba03443b788d907430d4c03b825085b307f408f80c106a2012c2ea924b07860f2432382d9086e413c1cdc5ef128a256a1afc5ef247d0b6621b81eb093a17bc2d685850b9e1f8c91f8585093a17c40fc85eb209e23b44f380a3087507f608f80c106a2012c1da85d524960cac1e183c90c8e177c24e85f10bde07e42f5886b10de21c429c82d910b2279c22b863d10ca1bac43685ad0b0a07f441184a9100619a41db885b0c2628fc87f849f01a207020fec0c110e20d4424e89b310a20d241a981fd10ad0b664378647093a17bc2f5827305b2190433584b309762064332886710c61f9c51f80d108dd0cae262832a86831c3408f80c10bd6004c8b185f10d460d141a7834d110e3fe419d817511aa223402b898482eb0394464816d10f103960fb85b101ca05d219dc86b10be05b4428432b8bde17ac25c832b01e61992036c89f00da24a219cc91d129224ac485873505330e5c3d9421185be084419c8298865707dc2f781f90bd612e435b8664859f41fc332429980b620920fec85f10de1ab40fe41c192ea16143f4418b88f6004c00b85ef0bd604042628664823f1754025924b076a17ac00991630bbe005c539847b0dba04840f882b1023e0402090c04b1ff207dc1da832b03ea1b841e2836d06c6093c0908921125e255c46a833b072e1ccc16e818b06420d7c5d98f64831707dc0fa81751b7617dc718417583ea377411b8e8e824307dc2d880e5023b254473940e583ea194428b83211bc63a8c11b88c880db40fc2ca81c08097012c2ef8121018201b436e40db85c60b0206cc0d9115e036c42a40d981ca036442d406d82421aec38b871b018217ac009804b22c6062c0fb81f50d8e0d5c0268299023a0b3c039806d0d2605d445788b510aa22f429b8341117219241ee80db1a790d0639a82d103d6127400c801303ee005c2f781f90dc212cc16488b722ba1bac37c88c1116616441ba87091092212c3a687ab1012044c2548513092905d624e80170bde07942da817511e6249448c885f0e6a14dc06b89e10ece1d343f385cf0682247425982c9123645742c886eb12510d06324846e859f0474026849d0026223c12082cf02ea23cc492834100f2246425c85370c2e2474204879d09450d060fb80170bde07d426184b50976217c48e843101ae19243f28d15046e3432167c1f7002e17bc45888af04220b3c26184b50976215445c843110e50b3e45e81f91c1607dc45a86170736345a120c013098a130403c41218bd6004c0259163031617c40fb81f91106048438d87170d8a0b0c968834706921c1c443824102d222b436d84b7098a130445c834b10aa22d41ee80db1839090644388790fa21b6a090c8830bc217ac009804b22c6177c0c581f7065e1b1c09083531e9601cc036824102ea246442f82cf096e) (ReplayFast.packedGroup 6 0x39602585c5074e004c0fb801703f242d41d6874b065e0394132854703e61c5c26182c10201039602585c5074e2b8496081f2815f004c2f5847907f501b67388a1b1ba1015e0fa8315111a224443f88851126222434583dd1ce1012e02580af00ae01b41678187059a0ed41c8863b074e0a345808150815f012c53980e5074e0b340f981210a9a154c02b806d03ea0064057815d22c2012c0ed8195027e2bec397412181ca0e9c16681f30096004c2f583fd028e153c0ca812103b61cbc0258187002617ac1fe80af01ca0e9c16681f3028e153c09080f500ae0654237806d1ff217c40fa81c10caa05b4351850122c105b60098077049a07d47b78fcd073a127c4468409121d051e05780e5074e0b340f991030ab102be07283a7059a07cc2aa829e80db03941d382cd03e6004c2f5912302da03941d382cd03e6015c2f881f5015e15542a9854d00da04fc18a830f0e1e1a8209fc1f700ae012c09081db06523fe42f886a5027d02be0fb8057009605b409081db065203941d382cd03e617c42f580af14660f5a057c0e5074e0b340f99101015d04860c382cd01ca006400b84930afa27ea057c29f01ca0e9c16681f30ab2012c02b846f030e004c1da8a7313be01dc257812080db05b40c38ff901ca0e9c16681f300ae012c00c81f7002e07d4370815b02ba153c280819506222c9423783bb06da0e3c0da81e1147203d407d8655018e051c213806d06fe02bc251419580ae17c40fb85eb0e360ca4362416d81ca0e9c16681f3162e07f407283a7059a07cc289854d0aa6012c1da8057095a07c41658195032e061c2f881f70bd61b8407a80fb06521b143978655028e0d440f584e7068612c40b688eb125e23f41b8839704b60d82258c92111c6245c47989251246217c48f8371073216b42c184b11f31139e4408997168d128e25185b083d707ac273451380960ed402b84ad03e20b3c0c380e5074e0b340f9801303ee07d40fe80f5065201dc25785590d36144a257c3b50be207dc0fa85eb14661cbc32a84ae8a2703941d382cd03e600642ac815f02a2418c31781f700960ed402b81f103ea12be12884ae89cf07a442844af81ea03ec17a418781ca0e9c16681f32206061a256c395059d12a6009801705d60b8408044a3864233621bfc8a712b223ac1bf893c824304840f8406d827624a403686890c66247a0a3c927120224c4477825b168d04fe2f585f10d8a051c09f41878096015c0fe81db059a17ac2f881f706521b1439782b103e2004c1ff8120828f061c0a342b18026005c2f785eb05623f6224ac1f905560a9c70542f385e64a8a0a0c47b028221fa237c1f725190b362e5804a80af039402583a700ae0b342aa80f288772adc0f942cd80ae0a7e072804b074e2adc07941758696215c2d7887880af039402583a702ea015c14f81a880af05d4072804b074e015c14fc54d01e7172c0f9405780320a7c1a285eb0be2030436281f5062a05d40798ff907920ef4072804b074e057416781c70b961cbc53981f30c8e034436b83d9082a18d4095849f0676223424a895500ae1f9214fc17501e6039402583a70b9607cc14f80190a9a057c06083c3079207dc0fa83d9082a201c22a812b0b4e0b3443f88c7113a050427742cd83ee07d423d84ef11b6234c42b88970d1a02ac651429f82ea03941d3804b0b9607cc2a683c3079217c40fc85eb1152279a0bac0c10792039402583a703ee172c0f9855902ea0cbc38b8677053e070431982cc877330fc2fc8c82873b004c03d82dd90f223343c1885700b2319a166d07d16150a7e1e183c90be217bc0fc85eb0c7e18f422a89e6853317c44d7417581ca012c53980c101e6004c03d8ff9079207d43708359053e0c54343870d059e0a640ba812b01461c2c44b896d11b90a660fa80f301820d6414f83150e1a012c53985cb077a17ac2f886c50e5e191c0688ff907860f242f781f905310a7e02585cb018203941d381f30c66156214cc9df0caa0cec31f89e701461d2424f895482eb0ef42f585f101821b1400983fd0792005c080833b0a6205d425788d505ba12544aa843b1149051e4ab894d121e1a340a38d8c81e700641a385eb0be20304362834d1ff20ef4072804b074e172c3978a7303e62bec079854d0352057c09f818712ae2534487868d028a36320c3c16d124e240c48f868d028a364c28b8da8827f17ac2f886c5111a224443f888b11021a343568eab0a1e3af2079c04b0b960ef42f585f101820d1c362872f14e62bec0688647069a0cd41e181f703ea07e412883a120c603d407992c9027e2234448888510f621fc444888110fa1ccc35683dd08de0ddc1ce82cd17d21ed209fc1f903ea0f0c060804b0b960ef42f585f1068e1b1439783a114e607dc1289063259203cc07a80e5074e07cc2998afb01a2191c1a68ff9066a1b840f4813f0b6205b4493891911c623cc481891d0e660f742378377059a1fb43e1829f12961444724413f83d201341a6834701820cd44ab8921121e23ac47e873306ee0e7416683b905321df44978187032a04fc453449f94e62bec2f585f10d8a05d224ac9570c2a255223dc1470b1e222a204c1f703ea1bcc0c084ee876f10d435242bf83ea49d2059c875057e36dc11e8dfe815f02bc05988e6873701e47a5422584f2089206dc1f703f20ec406d432b8656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cb43f787710eea1d540c0814d029e079c0be80a5037206ec17b8337063a017c118823904162eb43e0419587ae13a43f787710fe21d54096828d19ee06546818181029a053c0528fe700bd0a361ea87ef0ee21fc43aa804d0022005408380ff05ca12fc08a812b225635bc5118db0849b004400a83d5032a041c07f82ad097e04ac8958d9683fb12fc83e812a832b350c8958c9082db44ac64341678fe23b3c018850f1e5a051e00f924e824300bc8ec40af85860b9483d82c680b307dc0fc83a505cd012e02585c3015e07f402c40e591c221ec0a288e8818f031c40f8689122502ae00980770f09016602585c3009601642a383a7015e17bc0f984bb0155031e348881e80b30f5c02c804b0a8a22ac38b85c30a5d0166025912500b102ae260864080b30e9c025805904ca0f540258059074e099425985c080b3016405583b310ed02fe2628a58815702bc02c8013002e041c06380bf01ca237c45788f911e6216c0f2839f0b6e129416b81d90f1a1e1c3a681110156226c0b3812111e20ddc19b8b7915f903960638059002e004c08380e482430e3415f40bf9666005c02c8013020e012c1d385eb059e02fc1fd814681cb04842fc80e482cf22bc479816710f904860fb81f503f2048468640e583ee07e40728d52818f2ccc00b80590026041c02583a70bd6056c0a383fb0b8602fe2a384c303e502be02c804b074e006400b80c7015e02fc0ca8547098605b20cac0c7015e030c1ea416d92fa07ca0a3d10901b623e2057c04b21f202ba09fc32b0f05048668282a31a05039669282a31a35036e1ae82fc81b3022c77240d7807a1962057c0af018e028c02c83a7002607dc00b81f90dc20b3c0f980d9097a45b425b84c1019203fc1c886710586036c09083bd0742287c059898111ba233c46d88cd11a2035c39885410ac102ce0fb81f9002e004c07f82c303ea02cc09f837b01ca305c11b8c1881af22b442b88c511ba233c46582d101ae0dd4255412181b2031c1d382cf03e6004c25b84c10bd60fec02585f10bde0a341d4871b0dfa15ec51b40db818219ca06cc2cf018e17bc22b863c818f01641d3801303ee005c2f781f90bd6048431c863b059e036406d80c703e61fd407f866507661c02063c0db024207e40fa863b028e18e402585450a92152c0d480c7059a27e496540c78026012c2a580770a92031a06dc1f503f20bac964829925960e2c0ca40d98242051c025801301b2036c08a90d90531036e06c8121028e0b3c02586c101b503660fc81210c7617c42f789791ef2036437e40db83ee07e400b8059002603fc1618121028e18e4025816d01b5051e02585470499036e06d801300f2005c07e813f05ba231446c864911a1036602581f903ea0484167829f25960efc39786c3028e016400983912592005c17080fd05d20b2c31c86e1034215f41e690d301b6004c03c801701fa17ac1fd83390682036432488c505bb0cac07242cf8b86012a14fc19502420e9c54e4299824218ec1d385f10bde0bac25f897b131e07ca063c299018d093602583a7097607062e181f2818f07dc0fa8251073a05d4063419583ea048431c804b003207dc2ef85450a92152c2a38161028206548b5824c832b004c0fa81f9109a01dc1e192c8824307e40fa812105da25ec965805912d1056e06c88b910ce035c47c413f81b2125447c41218bde02bc31e40b383ee07d405940e586f6308206dc01300f207dc0fa80db065621d46ff40db8026005c07e88ad10ae23143c1896a815f016400c80171321016602580590a8e17142ef827a80b3016402585c5074e21840f94059809617141d38013002e04fc02c854b03e629cc057852f0e2e036c17d810081b7004c09080db07920e6a056c3bf049d016602c80ad01ca07d40ac83150d3e0b3a072c13f07ad031e19583b8815b016409f80e5009617141d383b5015a06547e480c702b62b840f9415b86be0e841ac40c7876a17142a481470d7222ac4bb40ad815a04fc02585c5038102b61678059827e012c2e285f1002e016406480c7015a0c3c16e86a70c72050400c815b053d0b7602583a705b90c3e00b8059018e18ec06440ad802e016406380c9027e18ec02585c5074e02b416682dd8a8a11440f942cd8be200640fa815d0d420c5214fc29f0182433a14fc01300ee07dc0fa824d8f0a13bc1ce41fd80960e9c2f7870d03523e1431f8545153d016602c804b02db15240609178815b012c2a480c10b8a07d40b68315061e1a741dd8fc90d72051c455852680b3004c09f80770dc209340fe8785002601dc466887910ae225c02c829f015a230a14fc0ab180d02b631b863911ba233c2c883810ffe02b48c241fd802604fc03b81fc849b004c09f81eb80ee07ac0fec34b130907ae0fb801300ee07d412882dc83834b042f24195874e00640af84ad02a1061e16982df10b505b6060804b219e00640fa869d0d360b3c0ae413f809617141d3854703e612ec09f8265077e078425484c10195050623d81411139051e35c872e827f012c2e283a70a8e07cc25d84c104ca004c00b85ef027e14bc2088a7302020ec40a389ad0c79051e02585c50a563f242bd81f703ea094407285f10032005c2f786fd036a2a9425681f1028e0d640ac869f0629051e0aa818c827f012c1d382650026005c38b811f024307dc0fc83b10581) (ReplayFast.packedGroup 6 0x115e01d812f1e29114615081208887090c12281f0885718849034427813611144e38fb707b21e040678508884b17d473c441187ae4b9c1ea44058f921fcc95d44038a1a20a21fdc5c70e550fc60438b2a85f3012417c42e581123c52076c00f00f601d407682e5145d0fae09990c687bb119424d43cd813e15da1e0c4fb0cb50ee694a8a8d0a1629a21d8c57b23150e860258f38873b231400d40a98bbe17540548aa28187030c7ea439b812e041a1c7c4bf0249069e2a38528822b02840a58bb7090e2b1415b81a721de0454081438d812249da1c5c08705423ba439c43818e2618fa1bfc011002a111c77d912b06fe28644fe83eb2252102c240847d242e07ca1bfc0110842179c215898886fb42f42a6848503e50dee008834b002a0fec4998373242607ca1bcc40d0a320ff21bbc01f18810dd61a08f6886db111c5db4361890607ca1afcfab20990d7604580871a550d660108025180d0cfe01c833e8697103428e434186a644f2196c22f236646a41df832c867f00cc0168c18867304e4910406188b2018219bcec914750c0e0c987a7060606441eb432b847a40a2191c56303e50c7602585fd1f5d0c6e04482ab23c90c462a68592861f130431742fd8c3607cc22686710c790be62cb912905190bde024860505d7409c20782e70b820fea173d07f1f2d086e017821a85c3140458642dd810e46c2032c03100c903e62bd80f885b702542b842d7827211c2168c03b14990b3e1a28a52859b022421242cb807217720f6c48103d9029e2ea80a6857f011c41642af801e4a62152c1331e890446088820c818f13a4063429f82720fc214ec08714410a6614982a4851b01243bf414f825e053a133c0451fe9093601a90b083fb46b415741e7956206520f2c5790885076601c92108387021c7c941bb879e1d5a0c1c09b030506e62fe8fd283570114583408d8bfe02320cac599147905f62e5924a82f718048be416d940e42b20b3c5c30d89041683e845505221af408286d11efe0442038c4c300e2494a0a6ca151599044610483d907aa28a432286430c361b42032c407047a019479640df95a20f5202dc13500b501760088015020e03fc02e858b20050376551858880b71fc43ba812d0062143c02d81d302f606047678f2d249d034e200907c814b18b456e405b8062143c3f88ecf1fa2016a02fc4c302490176008801514fa401202dc05d032a016c3f88ecf0062143c796804d002200541ea805f0bfe0f9c6d08ec708d6365c0dd8cfe80bf0f5c274805d032a016c01887f9025a059c3a287f11d9e143c796805f2256029408880df011a034c0448a971b31034e6808ec719f9029689580a300ba065402d80310ff204b40b387450fe23b3c2878f2d009a0344576806102da3b1c126405f87aa0134008801500be041c07f84bf2005017e1eb84e90222037c0468cff01022a5c650405b80621fe409681670e8a1fc4767850f1e5a1fbc3b887750eaa13240088015030205f40bd8319073e265420083d707aa41f4274814d029e0cdc1bc805b045a08c402f810901a6029202dc1e51d9e00c47968755002200542ff92af07ce03742db81d90f0e016c02f8109014b029407f8c9080b70134118805b0e86089c0d590030e4a26da0d5c4bd097e26da0cac7f11d9e06aa0b6cd7f01163662088c0870116020c0b68cfc81bf33e404480811af244ac64b408d8022005433682b5166a189c11591b3078209c2030c011002a0af4083405d8fe23b3c8cf80310ff204b40b387450a1e1fc43ba875500221164046805d010a022c044845b08c2037c0ca818102fa05ec1cf81d90f121e343c38f370e9a06e420090c900c20b6c08841b983021fbc3b88011025a00541eb83d509d205340a781e7066e0de40e185cd15fa06e407f8d1083730b2c02681fc832b35cc6b5819519ed037e3f88ecf006200440968f77080206e41eb831b063a13a406f91f1243e488c0cac2b715c5037e3f787710fe23b243ba8755030205340a781e702f60de40ec87890f0e3cdc0e185cd15fa08e410982d100bd0176046845900621fe409681670e8a143c3f887751d9e06547bb840303720c7402e8267030205ec2db907080bb3b243ba80dd01be05ec02e821284cf1fc42878ecf1eee100413341b99d921dd40be805d15e9065622c80310ff204b40b387450a1e00440ca8d6f1ae6189456e8c95010602046b5881319ed06563f887750eaa00c4096818102fa05ec2db80dd032a11b420184a500c106561cf8750811b116401887f9025a059c3a287f11d9e143c79687ef0ee2209c3ba804d1d8e11ac234845f144e100420283d709d2065404681b90302053c0be817b066e0be41cf81d90f1620c43d7833f0d5e0c8a0dcc3d5002200546b781bb19ed02363f88ec9002204b400a8235256a084c14b829d020e33fc3f787710fe21d540c0814d00be0294088808d0ed106563f88ecf144e10041eb84e90a1e00c476387f9025a059c3a28f2d0fde1dc47648775032a06e41338181029a053c0f3817d02f60cdc1bc831d03b21e243c38f37011a070c95a85cd2349099e02683d50022005491191d50377041c07f912b087a400a0dcc7f11d9e289c20083d709d20f5420280310ff204b40b387450a1e013400880150146020c0dc9215244647c408380ff23aa10f41be826720a906e63f88ecf0062)) (q (ReplayFast.packedGroup 6 0x75600b89a28317172c2de814482ab012c0fc8438828b012c00c801703f206bc0db839506d5043e1d383b5021e07cc09fc019002e16f41d481b6821f0ed408783a700960eec38a80ad0032005c2e9813f0a8a13cc0aa90190afe05140db4155821e0ed409f8545074e012c1dd87150a02006400b8151035a05161d185aa827f174c1da810f00de04fc13d8558827f151c1d785aa821f0e9c08781df0b19043e1de806f021e3fa40878019002e05547be410f874e012c1dd87150be2006400b86a50f7e054c7be406f8182062c7c381f50d36043c34c813f074e062c0ea855303e60c3c06080ad002607dc0fc89330e46105c1ec863b08aa079c037814505860bd439381f083cf02b402580190026005c0fc815f00ea169c2c08a2f077e0dac94041d5874e154c0f980c1009600640fb801703ea07e43c2824f00e60efc1ec815f08aa0dac2d392808317043c34c83d682c3338428b8cf2828b02b4009801703ba03fa09fc10f0d3207d434d80c1074e00640fb8017072a0e240b081ad036a16fc0f985530aae1b4c0a0846f109a1e1427785c110f1043e02583a70032005c38a8395071206b40da85bf018f440c0f940c5818e031448640f5877e0f141b540e5809607e41c1836a818b031c40f868b129d02b602583a70be207dc2f580ad04ca12d407a832f0b6a1aac2ee86d503e6477c2aa854d24020ebc32a92d106a20cd41a38345018a232c46d88d311b221e446288c705a607a41cc836f021e1b32062c3a701ea17ac0fb832f0be202b413285b50bba1b541d792d10786012c25a81f30a9a0d143528715003215540af91df0caa48042f7813f0282054420a814501ca031431e414583ea07e42c38e0a827f0e9c07a81f7015a16d42ee83af25a212d40f9854d068a00642aa815f03ea105427740f5874e02b413285f10bd603d436285c70da903d605683a704ca012c07a8555151e16aa07ac3a7015a12d412b40ad87aa04fc0a280f506a6012c1d3801903ee005c0fa81f90966062c0f981950b9206bc1c380ad06d5062e55b80f4828b0f542ee80f5074e12cc21d413f81ea2adc09f8f4b031a16cc2ee8a0a827f03d455b83a70032004c00b8079097207cc2dd85c90bba06bc2d981d5031d03ee1a492d081eb07dc0fa80f501f6491c05580f481f71b2406085b30bba03d41a383bd028903d609f818b05f61b2407a80fb0182084496883ab108103ee36480190be204fc271818b0b6a17741d38595134103d60c581f705f6076c07d80f50652030421781ea827f062c2da85dd03ee0cbc17d801300f617ac36483fd08b20e9c00c833b03ce0fd42d781db065203042ca81f3085e156409f84e918e2461c63d41e78096079c1ea433b8bba17ac02583a70be2006400b8175097203d40f981b70afe121c88091de83170bec364818b01ea16aa108c3a70be200642cc8592831705d417d801300f61b2402583a70be2006400b81f50bd60cec2e780fd03b607742e686c50182211c8668647031607cc51986d314060c543798903118e241c4788211122117360ba801300f617344c288c88b9f0bec36480fb0b550bee17d86c90b9d16b688081f285f70bec25b80130bd61b241fe85b50bba195424c42fb8b8e0bec2d645cf94e616aa2d6c01300f617840ba8c6703d61b2402583a703e62c4c2d685cd0b9d1786364804b074e07dc0fc84b902520efc1e2874b06d617740f985ad0e55177600c80170b7617240db4145809617c479340e581ca265c47d814511e11656009807b096e12e42ca45cf9232232430b8924885f012c21786550cee0efc42345cd83ee235a2e0c1f703ea13bc46491fb03ee312c0c08d6c8b6b16cc59345af81f600642d783f48b67012c0fc8a7e8b5f012c07d876a885f004c00b84b7085d16b61d385f10bd628cc59686c48b57228c2d545a5807a3c3c77b45998be2006485d425b83ee07e43a591e081cb039414b825b132e24b40a2890483d7004c0f54595827e05d46334593a5ba07ca2c8c3a707ae0f642a389b88b1f17dc71e458b8bee3a422c2c68109ca178c5844583807a101c783812088e3171c23844a38bfe07dc25143e78b8e48ea0b9c03d0a22004400a8ecf0eea3b241f3845902e515de01b917a8ae309e456742638116098a2a4c2870221122627a83110a91087e244821e838b07143a9447387521cb21b0c625085a11cc1b0456b898228c21c9c61f143a3edc1c986408ac7187c94b456187aa0f6480b854d082d0e4e1c9859a885f131408042d7813e15e416b842e8a9f17442e985088a931804584801113dd150e2788541881a0f4a29ec3d70a6f04e429b84bb07a2103458e84e08a7331dc0c08d9684eb09d44ff45378b32167c270453189f604dc270452b89f219f426f4529841a439c8fe452783a6410a28ec447013e04e40f285148a270dfc96942d789020b5a273c4fb1f3512c633e908f0b4a3f0a257cc790302366a256c5db0bbe1424255c40b07ad12a61518460894b31646bd8d2303020a0a1f4c61f02d611140f78589085a0fa451844a38cfa40aa24fc5f5197d125627c81a8890b114c4e844838d021e6a23fc40f04a511ee0118025003a3092238c6bf21f90c8e2b5832288db1114236444988922a62236c47f17b1118619084611f3d11a619081d908c33f94359445f98a6306c1508c4a88b738f462981211c09) (ReplayFast.packedGroup 6 0x12ec25f80770f4a01e2025c0c100b1006605588ff030e216c05688f90032015c2ea849d0096039423988af02b623d42db89bc80b3015c00b806d015a031200cc01700ae1754056804b002607dc2f781f50bd6031c00c84bb097e01dc03c8353049e0efc17186650e59006600c80a3015617bc0fa81f9139a23da00cc437015a005c02b80c5086e030200bc0570fa21e1402b88610096015c2ea85eb015a02cc2f7866513ae177c2f8801303ea07e400b8f4b031a0d5c1e483c30b660d3c1a486c500320a5406584bb0152005c02b85df031a17c43cd401980ae175402583a70882412c8178844802f02b42f785eb0166199402b85d501b6444c12d8017130a1d6a00bc0190bd602b42f7866500ae1754889801703f20ecc02581f7144a0dac0db83a70be205d425d843100b201ea06dc0db0a76261406dc0570166034405685ef0bd61994323849d11b2215c16f80db02261db4411866a81b7215c46c80570bde07d40fc817509760b644e640b383ea07dc12880ab00ae175402580190026005c0599105073902ce06d80570baa02b402580b3220a03960568013002e047a06dc86100ad02ae02b80ad0026005c14b80ab10c20402063c057002607dc0fa84c1098a090403b83530d25031620984c68183217402b40ab852e036c02b80ad0bde17ac3e8866480f702b4025801903ee005c2f781f90bd6199451283b306d61c040db81ad05fe1672037c6b500de3ad42328ea480df11ac2338e9e80db1f4402b40598f3615fa02bc05900ae0e9c0368a7300de01ec0f9406f8ba647dc037407b962e015a036c3a700da015c0c481f3002e01ec00c80ab0b7a06ba055c3a700da015c0c480f280f70e9c0368057031207cc0e485cb00df012c00c801703f204fc2de83ec80db01bc02b85f10bd601b41ab86c5075e03ea036c0571f7e0ef42d9806c80df0e9c02b854b0381016602b80ad00960e9c00c8013002e01642a581f30b8a16e44b0839a80b3015c1d38019002e0164037855703e607743a0406f80ae17c40fb85eb00de1b141a4920c80df02b4009801700de01ec0ed810680f70ecc037c05900db012c00c8017151e1d0439540598bd617c402c85b50d8a02b40258013151e278c3b5839a80b3015c1d3855701ca07ca02bc1f703ea015c06080ab00b2093c02581f901e9016602b83a7018a16b402b80c10ba61b7405580e500da004c062807b015602b40378059146a05d40ad815c80df01b4055806f009617bc0fc8723018e0dac1c2863e818f004c062807b015602b41df83a3025202cc3ad40c580ae031406340e5815a012c00981dd073616f43b540c7874e154c0f980c1015a004c36e8933082d031602b855301560304037801300ea1b7c06283a9009617c400b81f906d603941e28387070a1a9c51783d10199031602b80c1074e154c0f9806d0dbe02ac03780ad0be2004c2f7839b022e046c4d4897b0d4e0f4432140ab8032005c05581b7074e03cc881805681570e9c02b85bd018d01b60ee8a7280af01bc05683a70be2004c0fb81f50bd602ac0878145075a0cbc19486ab07860d1c1a286a314e607740f98533028203142a2854d225201ec036805709de06042048913120e18640aa41418be21a8c05680130bd636340a085450a9a44a403d806d00ae0604204928318e505061d385f1003205040cb815109ca062c87c815e8317004c8d7415f815a004c2f583ff1ce23a1c635850f030222320aac0ad2506242c4898907068612843d44145821e172c087804b074e07cc54785f10bd643e4362410f8096006400b81f9021e06bc0db83870289043e08781258b120f2a087c0ab024a05542d5801903ee005c2da81ad021e43a20aac06f0156049400980ad0bd60ffc2f8801903ee005c0fa85ab0b6a0cbc3a581ad0f7607341d78311062a015c0f8834700f601b42778409030225fc941894680db07d418a80ad002617ac1ff88c7131a01b2092c1250be20064271804b074e16f477d857e824b00640fb80170b5616d40d6859d021f0ebc1e18328815701bc1d385f1003207d40878155032e02ac09286a102be280c1a285ab0b72272a092c0ab06220552055c10f02aa065c0e3806f015a17c400c8013002e17ac055807b024a03fc0ba815d02b628fc247815f0b12096c362886882bb07d460b85f7184104960568013024a400c1cd40ab821e05540cb81c700de02b42f88019002607d405582ef024e0e6c0ae85890d42057c1a68a0282bb06fc2d541558032055400b81b7076a172c0f0804b0032055400b81b70b960e9c0f98a8f0be217ac0ae86c50a8e09ea0aec10f039202b4025801902aa005c0db85cb076a1cb415881f1068a18cc0af4155821e072402581f9028b0ea41b5410f874e3f3408781f3028a0ea407241458032005c940410f803213fc0ae406f8096043c0c5872b074e07cc396815500de02b400c8017028a07540da839503ce28a40f481f1056207820f4c04b0be20d142c88f2683cf0e9c0258019021e055400b81d5036a0e5438a806f031617c41db41d583ce043c0c5804b074e07542bf41e780de043c0c583a703e6012c39585f10032245428d92b109e215620eac10f03160e9c4e381f2828b0554056804b074e17c400c8017028a06b41ca871503ce15fc80c81d50b520ac4170830703e1079e2f88019122a146c95884f30ab1))) (q (q (ReplayFast.packedGroup 6 0x11c00d4457812e15d40ee81ae882704c46c242e195721bf2100c2e1144d01a628d8069082608041028027026a40b422b420180d208041c6441380d204d4293806902720e9c2798069006a04b492a8f150f32152c2c782a1082640cc669454b825a3c543cc87450f9e17dc82c82971f3e3a3c33f92051e7e39b4884919e8a4f00940138c98890f143c846438d82720e9a07cc5f71cbd036607c8ff881af08d48de9058815744e40db40698a3613cc0558021004e009406b838d00d211040df80d9090e010c4c940d9838e0244150800108ca03642ad85271089121e7368237159e09cc22a9050888300942204069999e318c04881bf038e41f422a806901910e3612c8d85193230ac04881f51b06152c2b840d78042009c01285b70b6a16f42e08237071a024462981f51c6e11943ae84871c76390c28780d70e2e49fa2e0c38d1c7916f601283591982027482c81f5052e33342328cd3046e035c285850f1ff233422dace39199e0e361b49059108a16d41c645b79aea40b464c4527835e0d6c29345b58aea444a2d9c1311b1116be11a8c66815702ac28d45a78c3a3e1418284370cce2902055c5ad040217dc05543b1a2b62c147c240ab9d063fe407c8ff90a161a0c71e80ab0e2e14ac18e870d02ce39b438f871d12123b6421b875281570a847fc850b0af6022401a8e8b08ce02ac2d383b11cda1dec763816f1e8d169e2d3852a840317dc100867f0b5a083c2d78e3d039a292c140905907660b1a2d7c67f039a3a2c23380ab026236241c4852a840316b42fb820085bf17d4720420185be3a3c1008e3d06d2416432f852a866f0cdc7cf4201840239b418e852a85bf17dc74582df1c7a16a429542df81120b7a2d6c4f309dd08061508465080614343e480d7040246522d5c131152516a6386867b0c3a0da482c898f07661cba2d3cab922b516963339170866710dc79d83328b3b39b42c68e8a8b3339b47458e8d0bfa4912265c4670995165669785938bea34ca2c8c1d91d1d16362fe80128b1317e475b458789ce32622c0ce3d0f623a3a2b8c0351aea47bc6c445598512115483e806920ad155e3c981d88a9729443cc45458bea3ac206cc4650542036229dc5f71ca908161028203159d10962128e7c8a6717dc6cb41ff8f921e840e140d981b2489c0ff87d71d924bea295c5f91d191496207907c89df17dc73c44158bea334a1cfc5f908290e2e33f860102b909de09989c484bb1434934423384ba44aa055c2a3006a021c8db84ef246a0e2c39c91f5015609dc1cf881704663c2c8b8866f2099146e2fb8d2e8a2746ec82c8a4b0c760ecc4c545018bee392a279c445237513be043803505421d8a262c40100a512f62478de4897337042368dc8896711ec600801f1925128600e8cb0893f0e846ec449d9952008c6ad448f8bea37a2243c3210a2e1692239c4590ab62b0a237c03d1e0a401a22bc5f71af911062fb8cd288770e8474544398bf2398206dc0db09a110be11a8570884f09e477a44158bee3532209c02504f246da204c09b162a109a1f6c03914bd0f2e01a91b704020e2a1d5c51108c10df61be83aa876f17dc73643b5806a0e2a1d5d12b088e2b7412e919886fb02548958efb15ba19741be4121852e04821d3c5f71d050e7601f801a873717e47434399846a2aec92c439589ea0d821c4c50703510e1622a8184870713e47cd4347a52a0d1c546436f9d924ad21abc13116d10d4622a8af68693141c12983d9080210dc78943478a162cc21a1c4631e0213a439d433b808a063219ac179145a0a92194c51121a90c7e0168a5e862b118c16843118abe2a4a080ca9302020c02187c1330abe276217dc03314bd0bd6285855b16110bae01d8bce85c7009c22b42e1a036432216fc039026628ec16cd19d1d92080495a427f811609fc0ce42d3a2ca472a009c01315c90afe00985128563004c5d342958026408a13ec0130d950996009904684b7004c7d742578026497a0cfc013033d093e00982be8483004c806421180264aaa0fcc0130e9d07de0098ede83eb004c56041eb802649ea0f4c013231d079e009883683ab004c8cd41cd802646320e4c0131da9070600989f4837b004c0de41b3802606ca0dfc0130f59069e009831e832f004c522419580261faa0c8c0131f6106360098ed28037004c00d418b802617ca0c3c08b018d05d6231849a82cf004c815415f80860baa056c0ad016505760098f6682b72a243ca4155806a0b920a7c4e90351051685087ce8283041430d909e827f0c34129819109d904a618689870a0e1aa208fc7ef0ee2053a08dc6030d8a059c55181a704f5044e0099240821f3e0c3e5410188b245ca07dc09904d901ce186825300e613b207ac01d0e890396300840f00860392079c50f00c903961fe82e70a4a09ea06dcf551fc5032e0988511064248c479181d8818f3e947aa89f0818b091c020903104fa089a032c01f03020192060c181059502ce29f852b1f860de40ca83fe815b148c28f851909f212c425581f2815700d491e40a9825e48c2051cec708c62a2a03dc1311f5901e600992d280ef04c48eb406d88b22f5a02cc3d7086e10044cc405796060c02025c82f00ed00662a8854d00ed005e24f8cba8027004c00b8057009612ec25f8079097a02b42f785eb00b20b8c332801880b3015c0258013002e) (ReplayFast.packedGroup 6 0x58e03e840300c6058c33e8581025e12ac3cd8d8a895700d415584ab04263bcc11891f323f512ae233815a82c7018c2c0812f02c60c848fd8e9909ce17d425541638b02100c031807d041e0cbc22f87990eca3b8430982ab0be6132c0b1843707b2152482d89fd25d20b0c50b46139d2617d474545818806018c03e8089006a0b943cc87a308be0c8474a9029243208c49168e4288bf00d410a8217046248b493f421ba36e3c941da407d8bfa100c03e8379043608f674c85f51d1d086e201837900c6184c2fe8035064205040af845f0f320b9409784ab0bea363466b8c6b09f6042c11e83d70802086a255c4ab1b11117e190820f1f3e160456b845e8c2709bc20145f3811200d423391fe8bc704bc6ae4403880614fe28d8d068807093433e806301120f4c29f85f71bb2119c15583830f36193c61d84031ab914fe044867d1d16119c15583830f36193c63384031b110f4e12683798cfa17f429f837907a514ae0428c88849b178c2a1852a82df292412687d702de48e22f5cddd0bee3a3a2f1c5431bad138604280890116322a1e9c1b909c1072e22683d280c717ac03185e30c0a072c05685f5025e36322f1c5eb00c604bc6c481cb809218141bc815f109e13ec82d840b0396178a2f8c5e90f3517be0af84aa8bd7018c2f585e90f360e322f5c06302be0e34255c4fb20b6072c80484ab0bc720cc29e45378bee36b2031c53700c61814341804906f229bc20584e080c714dc30280630bc602b42c945e380c634ba2b6c5f518d5018e01980890a6e181400681d700c602b42b645e18bea3a6a2b6c089001a075c3028543202e17d463589a714de0504118840121ca335a2a1c5f50bee376a031c0490c0a15b44d3815f14de08c4633840100c6042c0de8cd289bf17d42fb8dca89131a0429186010912156c58484df002244a427a89ee89131d143ef85231526108c22c843707ee0f642a1840b091114de70985f51c2e02b427c8fc307ae0fbc29b45dd8bee384a2ecc5f50bee36e20e5c5d903950cde01c83368b9f04cc3fb45cd888a158a258c4f909610e4e222839286f718041bd42eb82660baa2e5c135108510f621e83d88b6b438c51845ad8d0227ca28ec5790a39135e34087b880e701cc8f9434b888a2cda17cc60505f10c16300834a85af187418240dd89ae037214fc29f05ad16660338a568b2339f433c8e7e86ab0d544d541858c3a0612270c13909c115b67098605015a14ac6eb449f893e36d227bc12f1ae910e621c8dc689c32c7c2b38a82893f17e471741cb8272072c27b448783e604e42b384e10b4627ea23cc12f1b1d11a60978d90880715b440a4397825e32621c6c12f1ad90dc61cb83710f6d09761d08ddc82e7025c2a5407580ea13cc0348dd281e7115483e83d9080213a412e407580d205cc03a40d988f23e5a03ac069242a01a4079807501b20e3400f80231bb230ec6558f9b01ca103c2748ddd030e05dc1558d06871b17f46ae815f060f007c61d407580d201d40b9c13b242901d607980d9060e000c287807508c6052639d814389d2461a03ac069242a143c000812d041e37641d08ddd065e14b403a840308ca1f2c780877702860b2a03ac321242a008c655801f1876143c008812d1a0e11a40b9811704621fc48bb807509a20d3c0a48b20860f01a46e842e38bea37ca079c06901e609de2798dd2830f00442da40f3830e03cc09680690072036413b8d07011203947cd8ddd09d2494213bc12d1a0e121c6e8418780720364079812d00d2061c6e880e51f36377427485111f4a05dc045829720b236fa0c3c069030e022c0428dbf205a32aa0c3c039025a01a439c827702e6118c24f8ddc82431e64090905881e703cc034921481e703cc0348c3a81e708f403480d901963774079838b1ba103660348dd480d70c1c03540d782720362034c06901ae0e32034c5f7030e16640348cd3031a14fc29541878bee16b42cc8683030e01a42e58c67046a0b8c3cd8d8885c70894745808305c61e642c845cb873a2af429545ad8bee166406c8e3c8b231c5c2c8459d886e2fda0c3c5f701ae3a0c0c3875d1b11061e06b8e8309e639e47368069004e04bc2d68e3d0116061c13c919d0b3916b629a80688b33035c1d343ab8bea3a1a0c3c1f719a5035e2d680690756035c1b490590bee0a5c562850f0072028c74540d7875616b406b85f70a1e00e4096924f1c7a009c0c343ab8bee166482c8e6d052e48141d58e8e8b3317dc2cc44698a2211a22ccc0390b5a035c096924f004e38f4736808b14761cfc7648ef90b9a172c2cc84eb257d173601c92b5054608d47cf8c6701ca3a3a2e5c43b1d1d171e62980e51c8517061448350870b18741c245af811602146634535808e14d206bc0d7004a170206bc0690b5e02641ce81330072035c2e0c5f709e601a42d784ef00721704669823503ee39b428785c70f32084c14b90248b8f1f3476389f71d15035e2d680851e2a17dc3cc80d718cd16be03485af004a00842fb85c199a6072463345af8b1e17dc099803909e601a4277808b14763b3c78a879909921704736850f1d8e3a2c03480970e2e0e742d785908b83022c023818d19a609e48ce8e8b0bfa2bec24687170b7b170c95345b7812e0e722dad1bf23450b6616c8738876309cc1ad83b08853118c21490008ae304cc28780c68a97)) (q (ReplayFast.packedGroup 6 0x41e95e80c38172374c27780b987f2117405c84bf02be17f420783d709d203940f380c31d1e0b0474540c382be079c021840f07aa005426b83d7003204d412c85fd0b3e13a4072820f0bea030c08b8a0d020e3a641608e928187030c1048249020a049a0f3c08b02be17f420783d5086e018c0728e891d0a0c8424f81e71a5912fe05c801508ba057c2fe85e90bce103c1ea83d701ca0fe4021804d097e09bc26b8e3d0b8e173c2fa8e450962390225fc45d00c609bc71d40b98086006c03f845d02be17f420783d5086e0fe405c84bf1d16273c24f8d2e897f010c00d807f02be17f420783d5086e0f5c0df89cf0bea12fc24f804b1a6512fe0258e928173117405c826f1c7902e622e815f0bfa103c1ea843701ca0fe4107826f139e38fc05c82c31a3a4a2493f831b0c12182c58c445d87f2018c072843908ba375c74780690b9e3a4222ec06307f21174072843900ea17dc6ee85cf1bbd117602181bf0036025c207824d07ae012c4fe43f98086018c20783f914de0f5c1ea80e502be384470984371c32179c2f485fd04de3814045845d002a04b426b85110bea05e470b84b11c3511760af8043037e273c25f43f985ee0a7a1d2c089010a3232160c2a302ed079e12c815f0bfa103c1eb83d50b3e10dc03180e5041e010c5068097033e273c26b8187020e153c208827b0aa20fe43c784590462408477887d6809f027402780198032079a083c09709fa10d422e81dd07f2041c5c182c107760e9487481b0897f057c2fe840f07aa10dc1eb8a6f00962cec25f8273041208341248af3024e20f225fc4bf0bea345c5598e2c897f38d45598d1a8097103c021847f09fa012c25f812707920bbc7f4878e89af177c25f81e6899b18044e944c78abe0402166c55f05990ffe04b806307fe03fc0ee92a68963167c27e8aad0e1a10d41fc85b905c1127e26580351dc20b9221cce830bee37521f7ce250bee36c21bcc5f51b9502ce05986de8683022c0428cb485c71d8470442df87920b0214fc5dd1b590a562ec849e80c70a5403140d9808e036213ac2df1c79072e26f843880c70a7c03140b3877a1cb2056c3411e95018e05680631a5502b6056837907dd02b613a80b300c639fc03180ad084a072c55e826c815b018c056832105c61e543cb8811105649fc73d864b0d62182473c40ad80c6383c30280ad084909d613a83ef80c61092171cef31ef6395a0e5c29f07de018c0e58df5099a02ca0e5c06307de37bc17186ab099237b40e543ef853e131c03480b300c604e425981cb815a13e494a84b10a32147c1f781cb03e5131e14f84c700c636c46f78605015a0b8a263c29f00c6131c2fb8e24898f018c30280ad096717dc2c444ab85c637ba244c12f1b090e0e1c1801f0046303a243c2850046005a23dc47b003e008c603447b9f5230aa183c307185600846ae4307804e0c1a031c0630d0604e47e4857b09e22a0c1fbc40b25810e0e650801d18650a1664a801d184d06f6259847b0042009c5ff41639c2e17d470941378bea3322031c0630167180429180b30d0204e426b918b09c6003c2b3856f09e2121c20583f708ee1cb48ef83bd0dbd018e0de806300860e0c20784e702be3e6c4fe85e70bfa13c402582f301864272031c1bd026e018c0a08163050a2ff400f8c86850b008c00e8c1483eb32340118cfa837b04dc0de840f20fa018c27381f51912008c67a41f583ea018a0dec13700c606f4142845f88be305c0138c1488bf008400f8cf4837b06f4010802517f906f660b801d191104de22f81bd08be010c09b840f1f36139c4fe84f1009612fc09380c3258511862f08e9088bf04dc0a080630806117c603802318561e6c33e856c88bf007400f81631931100e633801d19a50fce625801d196d0f4e33e84f9065f04e40034215842a304c0118c36842b007400f8ca482e305c410a8023181a17d46084215986217d461a4171803a007c0b8415b802e007462885f5189904de03183d3026e08546ec8ddd08ce0aac0ad8f9e842b07d40138021042a30ac142c4fb20b6412c2e591550a7904de09b8dad0c0a02b4126413780c607d40138021026e08561c1824c826f30ac6258137009206fa0fac027004a161c1ac41bd808606f20b8cca30bea327a03eccb3003a311a031c1710c0201f42018063041e132410a807f010a022c64691f91a3a0a140fa8483015a082410687c71fb90b963cc87a324310856031807d02e200e4244812d025e16b467d417180c6083c197807d08060b9410a8d351a620c8413782c31a3a0a8c2308a7302e22a8210ac40300c601f41728039020a34d46988c8d0642021478a87990f46085490c8231245a3472172c5fd00fa100c7f5867d0b2905be2fa8d2e80fb01f4266807d080612ac0448063006a05bc3ae8e9508f20b943cc87a32432035c721416f80c612ac03e84030eba1874341926d0642117c0978d8b025a1a0c044803508ce0aac0b78ef30ab61e643ca8fc109ca0b843b28ee11022147c1f983ef0bca03a4265864d021210dc33384c688bf00d4172879908bd09d67e184f9015a0f5c80484bb07de09d22a4c20b25d60832255c58d00f9037e310828701be48b431f82f1212d02e6021840f13fa20f400d84bf0172403a0b1c5f10bdd01f603e806302c612ac096812f2316156c0b785ad1b1512ae04480350911) (q (ReplayFast.packedGroup 6 0xcce2ed85df0a1105fe01d850f02fd0bc604182ea859b191c02542778116185211dc5110951042615382cc814f029c953405d8902049c15f805c8097001c0848063009637940318495091d0426084833304731f840614121888a0612084c1211a0e30ec01583070c12012c08484f31ba6119c82c82970c8a19d465541099a0e30ec0158dbf054e021c85087390e7a1f7c78587a1038609cc13b8467099619148268437021232aa10bcf8d07b105360248605029a0bc47f041218666085c61d8307009618ac9038dad09e6374c01780470c12375c03a818d1956021478a8120842f0ccc304804b0dc20cb441f8ba5174230ec1838dbf1ba636b4045802f05463c545e587990f464ad410b8ef5047208ec1b8436fa4e20932196c333065a012c61f927113350cb6199804b065a371c9388378865b012c199832d06de473c938870286df05cc199432d80961824199860506de011c00f838b065a285401682970716022c06c80471e2a1e8c12f82731efe10dc22a89c1200611641ff436f8c0a198493884aa85eb0acc82c404b800e012c0f6c0631ba1015e04e80630a39012e02580570666030c3168019081e07bc0f683d680af0c1c19982f5009618246ef836f008e37542af8c3b0c1210ac6d6802f01de32ac04280570c02173c6ee43318056191217ac3330096182417a8d5d1ba630ec68383311b5a0dcc655851f0f32043481443738c5a108219ec5bb0afd0cc6024860503de0afc198833d08fa29ec1b98569091607cc26e854086e711f40f7809d104214541b98b0e868f029483f84988097001c02583e9060e0d1a1f4c0b91ba10dbe6ea8ddf187645646834347868e012c3048dbf187636b4045802f0e7204341b7434786660124302804b0c1236fc6ea8ddf1876022c2af802d00ad0cce0038dd0824f103c0af8f9b03de0cca025c3471ba50066021809f03de103c15f83d707aa0064025812708220bbc2a8878e868f001c6e881ef013e1f740b5843505d90be61f48fb705f205aa17ac2f51ba50cce2f381ec85eb001c0c18dd0821f17cc623405989f20ccc7e140079bb2028c18a80d7021e028c18a856d05ea0d1c09c86810002000c02c81bd1676001c27a84f10a4207ca1a3c001000601641838d5d0046170465542f58002000c02c82f51bba0c1c6ae80231956024c09c8ad90a2e16b20dec67503790bd6000800300b2099407781bc821f0c5405180d70ada043c051831502720bd4289800900160d1a289c1390d0200ec28981bf0ab219d217ac0a30906178c18a80a301de118c09c803b05ea10a60428caa85eb295417a8a92821f15b40518315021e160c3268429001601642f144298b0614ac32684288b0704e404e8ad90c9614ac1a3c347049914ae0448d068a27144c23184190cde22545494513811214aa087c4630a2636b40878ddc8af304e42bc85848adb374c18a80a30c4215b228ec62d0af22014822915d0932175c28e45138c92028a057c62d0512112c81280af2181028e6ec80a30a25061e0c383d681470c546ea84d71ba600ec287868720b20a5c05145139baa0c542e385131ba6160c683864f806e02243274583862a171c2898dd308c602641ce8c3b0062193c0428cab20b20cec14b8dad0b06375a2e3c5c71ba9043e28b8321021e202a2e3c5c70d0f377c5488dd28b5b36b42d68d068cff007465645c7862a02842e380a12551171e2e391528ceb115483e8289204a27ac82b42c78c5a02841dd83c5058e4312322c0810c8919be33a866f0a56342233ac66d14aa118c68446739e9219c6274865a8cdf42340408cac8ae7118c1884449a1ae20342b984488cdb00dc2358a548383187c0e0466b813e46ec2be85148cd304cc6ea46099baa04c46ae43358a1e04cc2af8334862b37646df8609027217946e98609062a099468386678772093206ec0dd0a5e17140d743158a3218240458c3b006201641838d5d08c60c546ee8681025e2a4c44a8a54862b022c0188059062a3572304c5190c12375232fc7cf0fbe293a32ecdfb0bea37e2250c4a118891966022819e8ca314341a1464f826618d2214c7450f9e1f7c214464d806e00f4681464b806e00c460b405989f601641ec4649808a06ca322c01d100118de0428ca88c6b143c1a1462f854e042c07486199e7a3c2c3e487d7149d185e04589c1145a401a1efc08b08c6143439d84e909a21fc43f98ecf0fb22bc41ef4615810632b2304c08b0293118c28781488be7007c6b445f1803a12fa2f7c50d018d179620c851885db027c17645e18cfa1e6a2ecc09f00db404c0368fb68b8f156c7db45ad807a11ac1558a948aef11ac2bb459f813e111c0e387d510ba41e22cdc46b22e1135e00a84d68b1b1e842024589a2563bec2c3c40113b50bb67db83930b6a0bb41e2859b0695160677f84d08adb11147e180a1072615ac83b4567813e2c5229ec13108e73edc23990128a4704c401180c68a3f008c8e045199ba6146427384c9081114666e98dd5013e29e2273c09f134513962228fc289c7003c80989c71f2228c226fc09f09af10244d144bf8062101c4f8410982120bfa24fc19d0abe13a47a983d888bb141c45442c1811200ac02bc0571525079e042808b180905de04e8107826a006a061c063017239dc06181071c1e103c1eb815f01ca13a42fe8e7f04de39ec0bb82a31c71) (ReplayFast.packedGroup 6 0x23604982890c4241dc320405f806e1d143fc87cf1462187c222840107b213a4269855b157e10b202ac055060e017c1ac406b838e0244046829902da0a4c03581af037e165c4e4405f88aa41f4048813508ba071c0ca819713ca032202ac51b0042093402a837d00be0e9c0ea8b2908ca022401b834908ca022401b814508ca022401b83dd0abe16ac6c741459d3a3644286813114a902d604e829880bf017c1d38465011200dc2fb83491d22157c2d98a9280bf073c2d485f71d160f7c71e4055849a015427284ee80ab093402a8603038213ba02ac021049a0b6c01b805f0c3605142738e771cfe015415a82530fa61174200843704e2333c8d58e3904f202d43e240559cfe143402a8e39010e12fc73c40558cea015473c414598c6159c1a3405f85b60f6c0a282530fa6117402f8445199e318c73b910b059239fc085850d0e5226c20a2c037070a0d9473b8e7b1cfe0ad471c81450aed0d9604f85f706c90d1e631809f068d0e1601b809d0cea17dc1b28e771cf639fc15a925507090d967418e8f0a7a36221a3cc6518c630ac29e8c6c85b700dc1ed8b29068e06a41c481cf06ca39dc73f84e905b646d2160c7cf0ff20b021c2c50d0cd90d9622c8b3322150b6e09682b5013e0b6c2be8b330c520e1215ac4131ced09c604e8b35056a18e41388f1b06ca0fea1bec13907710d1e33d857d16660d1c0e783e686df020466243118e721cf476787d9149d08fe044846506210156203823f00aa333a1afc03708d60a9c1af81c2847f101c11f43478bfe18940c5423f847e038217fc50f097d0b068d58f5509a10abe2f3837c846708cc03c402180423744010804900c611c46e98dd506de377c2af80c31876181468382af02660b02157cc3b060e00740ca8caa837f172c93a904a804300841db406b8a0e094c825806b0b95068603882fe832f0f244fc8f56814b18b404a8447014a08cc56c807923320abc2dd81a1068e0ad44ea40218a36018c1d384cf0916065c24d8087009213e4010802b037e140227cc197093613e20cbc36f099e122c0318197074e13e4099802b01860d640438501898e13ba27cc0c3132506fe09681be899f146c03183a706de122c0cb80c30092181427c84cf18a638e4010855f058204c40ca8d74899f024c26780c30a7631a401085008a77030c0248993004217dc73c8a05025a456227cc58f01860d6402484f90a0301243028501134a39ec2af82c1026205dc6c545018186269463444f986b217dc73c8c6722b204c404e81071b11126e02482be89170dbc2c5447d811648aa0cbc46d0c0a065a070c02b01020382238c46d0c0a0dbc0cbc14d0c3e11140b58a1d032e158a210c09f020d0dbe210836f1ba110861b783b687bf187423382a7010e169c13981c315661e7c21b880f0b4a495a070c10b01c10e16335915d24c50de61668dd886ef0b341bb832c8467005456e8447046610ca0b3c5ff02cd0d2e33f8c3c865b0b346b142f5806600b460e42f38c3e333a177c08b0c6d0b5e34a824c8567186c0b384710cc9053e2fc85f71d81028e324805c802717fc009405d80ba0dbc02e82f5014503fe1c4824c81473ef405180ff029e01742ff92450735053e02e85ff248a197207fc0a31f7a14041cd805d008a06a400a8385030a13f4281844d03e62ab413581dd06c603fc96482f305ad028e7de805d014617fc922824c81473ef402e80a3056638dc71f84d71c72118c2fc9187029e3902159c0a3076e028c7de805d09ae073c09685f71cf23a2c1ef8e8e84d7187433d81a90e1a263c21a42679f9e089a051c0a31ba104061a5895d1439017602e843881f300ec210406188fa3a2202ec0610c0a3ef400a804505ee0174159903923520bbc1748aff034609aa02ec0f91f7a018417b826700ba157c09a83070202022c2c74101825a04042fb802d18cd01761338fbd00c20174277426781f23ef4030805d04ce0bdc0968659065a37c46e48d631882157c045802d003e040207ccfbd00c2099c2c58135059a380a02ec60501b201142408af900ba426c1bd85471fbd018607c83b701f201841598a0708123ef41bc84ef0abe143c01d8a91243e0d5c042902519a90de61598a071f7a3a5c740921b08c6009c4f68085204a336a07cc061140e13e2030c37901f2150420480611f7a122c86e83190a7604b42a8417f88b2126a030c0f90a8210247de90dd063204b42b684ef0116157c28783eb00c205fa2b6d0dd06320af400a80451d02486c01d808b004e17e42108e9b03aa3a72030c1d300c103e607c8379876e150207cc56d06f210242a0853b152203e22b6c379081215047de81350a1e00ec2b6808b0abe2a441ab921e8adb361401385130106333c247c45520fa161c1ec43798a82123c2a0848b081215047de8e812436022c01383788ad3020c28945419ba23ef420484f91bbe437418c812d0a82370c2a8c55f02fe074c03091528a83374c295c08b066913e627c8fbc8a3f00940138c9689f304d427c451d9c9e17d47254513807615c2280c0a31bc50cf68d0833c89f3028c02544dd825e00b40c0906e895717dc6d344a98bee362224cc5011b81123e2fb8ea6891717dc732447d8bf210ae0ea8e86884304bc28b82d11f124872207c12f1b0d0fa608b917686f33a5c23189ec8097012c6f343738ef202a21b8c0451ffd))))) (q (q (q (ReplayFast.packedGroup 6 0xba618291ed037207ca0e5c4df05d2072c1c3c0a504e90ba617481cb014a0ada174c1cb05d20ec41c343b599ca17d467443b1814a1184295842483970ec42c781ca8763137c0e583a703960ec41da84ef011609343e984370b160d2c2fb87df0e8e3a2c2138cd2876b117412643b18396186c12687d303d210dc277858b069605ee3ed8ef90bee01ac74740d982f6011c300830501b207ca1cac1f70392105a1c9c047020d0e1e0528128870b3ae42fa8eba86fb022c1bdc03d05ca118c3e68ee120b90dde31a8d5686df1514756430d9a9217d46a341299cda17d473840a58a0e261c12991f30fa60c34094863b01490ba617484450fa60b6a174c14106de083c06182e9065609d415b82c30186083c19f8377026617d40618e7d18d60dc466b43778586030c107833f026639e4201835886e300741ac436f841e030c174846086cb13841b78d208697157c77342b79d0e17d4741427780a210246ea81cb056e09dc28c834b04a610040ca8dd08697146406684bd08520cd215bc051039637f46fb813304ee37ac003850f056e409465980851c0217c49628c4684ef01440e58177808e05da0e5c0510812377c0e5825308020d2c13b8dc106ca371213bcdd508ba09dc129840106e2157c28c437186e20a946f04371866a37420e5cddf069619740e5851901160cd425e4365832a370a1b0c01d0ad10d5603982e8822b045457389c286970144195c047033d0ba64c391f304a20ba45084213841e49fc22d4035854200d432f8f110e8e084c7928f348423059c1084329807e0fa200cc12700310c8e02383fe863b018c25640e1803a0382171c34105c50c6e28f849c860307bc1bd41238246008217ad0a300410b0e043847c855700ec17a404b800e012a149c09706e109e601f91ae84bb027c2bc4251861a13b20f6d089004106f602e8db28147028c010405d80ba00820aac103094902962a9835480a3341c05280511ba90436015835880a301440108dac81d30a840448035246a2f2c8db87df076101460f680511ba101f60508b1480a301f41bc80ff00fa0de4028824d00fa0434129847f026610340aa80e91be10556563844881d330f46f7832b0f32117412e4051849a01f405c8089006a1f4c21b8155037a0aac23384cb06361f5c7858ec901d240a43068051187d06f6620801d08ba32ba0aac3230499043603e824d004204341bc87d308fe04cc0de8155088a11741a541bd888a370a0aac3010769043620c807d049a030c086815506ee117420c80c304f1055620c8154821b1064126807d0186008416180a50c12377c61d927f1bb21f4c129855f021a119c25d825115be125c56d407d849a0c741948293049a02941b0846d018606f431381e906c2001423680c301121f4c21b845d00fa1284288817886c3022401a83230c12377c1acc745068f1f7c3fc849e86471f4c21b8089006a0c8a149c5fd049a096c149832988da374a149c329014a182423680c3060e11b40aac0c3052600d40aa87450f321fe43ef83470abe373c62384511c010d1e41d842286530934194846d0186117413c432988da093414980350fa610dc191c1330e8a1f7c211855f1bbd09e613c8c3a8603043461d42ed88a614141ec40cd8c42033216dc46d05d90b5e83b839283db02946ea824d014a14640f682d70112119401b83490c110b5e0878ddc8533008c18841ed849a14640f680070c4607a412641ed853207b2138c08904e10a660ea80068527021c0448dc284bb32b41a591c0819b024c22a8ab505120f6406686430b460e1c38a41ed9bbe0f746ee40a583da029428c423f9d5217d47524001800a0004119c581235506562af82a482db021c2b84101888a0f641ea89c72152173205ac47300fe17ba035c133065101562df81e0809f28742b58100804301540278d07004201ac6e980a58272199a035c19500ab013c683806b1b7e021c6ea802100aa374c23280a5000a02d43398dde816b00840278d0700aa374c05280051baa001c087825c814b375405a8ddf0cd208fa02ac04f00aa02940208c3b060e00742cf8caa814b01540278021000e18941198cab003a008c61d816d1ab9015602a804f00d636fc6ea8021000e18946838037014a42841608ddd232e093213cc01d195502d60038b2904990296210860880d7013c6ea80b5008230ec6838021000e09e400e8cab014a374c80f806a814b013c05a8041187609e400e8cab00420f6c05242798042013c6ea850f0cd2341c13c908d1ba509e6010804f016a143c003800f166a09cc0208c3b1a0e00dc1ed80a5195602043af9203060108fe01b823e84e3119413841958042013c003844502ce271c1ec84f509b20d82087c465006e0652035c465000e000c28783eb00d6043a138c50f218d06fe0438512832b14343388f00816b008402780b5000d015600789a2809f06fc027805500820652027c04f004e12a20dfc441009d051659d814482db027c09a8ad8809f013c28d414582da05120d7cf7119a1065e099840e809f013c09c82d6809f01542738021009e2ce40cb83a7026213bc32d85f7049a141c6c44197806e1d142fb865f1cf1013e2738b3b00820f6c05a809d0c42442456c804f08aa0232027c12d24aa131402783d682db271c22283d906460e520a2c3cd09ca111408083d90b421c542e683c50b69) (ReplayFast.packedGroup 6 0x11ec0668cc1030634748e0879904250336053802508f6002c0c180cd010e020c64640cd88da00bc78a82e500ed029e0058063004a065c0538275004a11ec00580a70726033410d8594819b00bc78a82e5019a13341f38612819b018c230842506b20ada060c5f51b39002e05380250016033406080a7004a04bc165c2d31b1903060538275004a11ec00580a7005e0e4c78a82e503ae04a41c9823d004a0b2c06082d38bea3622060c02f0e721dd406042cba56e3a320ebc3a10c25036e73485ef1cfd03361e68445138e28c41ec92e50a11003623180db05a5002e0538101014e09d40068025091200940cb800b019a0dec0978d8b04fa11e495b8d88819b04bc6c1400d814e09d400680a7020101de10d8d30801b0e4c01280cd0bea362406685f51d22009401780a708f63c54172821b001a075c2ca8771144609cc3d1826106b603342fa828f1cf200bc2fa87450ff201dc30980971d0609f409c80ab03a613741908e8e819b00bc053802508f63c5417287390eea3a4c7388d8d019a060474382cb04fa3a6206dc43708dd01de2af8076814f009406d8063032e036c053830119820ee404280811c7220fc68e43b981b6029c18080631c7600946ba8fdb099a390a180c0a701b60c04043808b0106323441f8cce8603036c0538ad5005e009423d8f1505ca0fa41c58e94814f036c0318025032e029a08cc063032d029e06d80a71982046404280811c72060c68e411980c638ec012847b005e1d1478a87f90fbe1e64180846d03060462180ce45093e38e2053c0db00c6029c043808b0106333c6688c8d08da07ac66a823b19b1029e06d802508f600bc78a82e5014e11b410d81831a61029e01780db004a11ec78a82e504360f1418080a700c60ee2053c063004a011c1f485fd091a029c57d43e980c6362c7ed8e8487cf011c03185fd091a16f457d43c580c60ec41dccd371a5a0d64695430180c63a7473f83591d1107ae240830103d50ec620d80d8874b119c198439b804a065a1cccd291a5a17bc69a4393811647a21b2ccdb199a33442958cce860705f40d84277803e007464b40db805e009423d832b01b61c3424a8277198238dc71d82a90bde390c1d08185009e38fc21b82d31c7109de0d484fd0a06125401783650606334413b8c8d010e03a402f8cce860706a427e8503092a1c340178025010617b417283030bde0bf474a8719030a113421a4303805e00340eb830286cb1c340178ccd01063c541728e6f05fb1c7417e432b804a0c160968695032d036e012847b005e036c6608ccd0436323413b84c90587472434a427799a21024667808b06f617bc66a81d519b1036e1e9802508f600bc06d8e451c6e38ec15485ef1c86075471f85731c72187c13b42a980fe02141508e3881b7009423d802f01063c5417280db1d0a144c73740db805e009423d8083001a075c3a287f90f9e186c0f482a90586036c181cd8723b63a0a161c3611d110aa60128e6b1b063f6c73942a18c3e11141544277888a28c44e38417096a2efa12ec131185503fe6ba81311c7503c630f825c80d7155c035407981fe44bc03c901901e22fea101c0c318c505de0448085192103d601780f481ff166480c8bfb222e2bba075c2c306c9023e311871f0dd20f8431f4025804a1d74012806901d6014419580eb011e00940348389097903ae0bb802501d603fa0bbc26f0406083c0128177011e0cac0944203841e00940bb80ff0186133406380c3084a0e9413a823d032a071c2ca801d05420cdc15b41c798d617d46334195882a335a08cc2131a3903fe107802502ee023c09440fb89fe4022075cac71665031e22a82910d7a439c7bf80eb04a9023e04780ff0049023e0ca8025011e065407d820f004a05dc15b81950812083c0128177007a109413a81330a1e022c06381350b6e100c2fa80cd99ae0d84635408f826a071c22b808f0b6e18cc066408f811e113c08c41e598fe17d463d41cb8116020c6714195804a01a4028826f032a00940348051041e05dc2ca41958ace083c012806900a205dc0ca820f004a01a402881770849065601a827482ef19ec2838073150d053e2fa8c5c819b172c181904a804b009406684fb07ae100482d84bb086e120c2f08063029e03ec0bb81e5082e151c298855b025206540e58ee70fae3b3c382823c8397314c72192b71c7906566318e7f256e39e20bbc02504ca053e01284fb0bc2018c0a78129084a196c2ca414f83ca0092066c0250bc2093203ec08506690096012826f039500960e5807d004a13bc13b4025819a072c13b814f074e1f4c21b82530802141c0bb847f0406162c2af8195026617dc454803919be00940428eee84073a5c2af830482f7143c73741778fa610dc129840102f6162c2af81770bee39b40cac03d040505de09981770bee319c0ca8d2e860b17dc1528ea48407118c1f18ed7083905ee2fb8e8a829f053c0bd419581120e620a7c195019a09dc0e585f9029e080c182839f01320e4c5488e70860b17e42fb8ebe8407157c2fc85f71d7e29243ef8f112052080c1874195873609da066c277019a13ba0bdc4b304ed033613b817b019a0e9c1298401032a162a066c277073605ec01e81cb04ee17dc2fc80cd19e20094042857082f709dc1db824d039609dc1d3925b049e1f4c21b858b0abe11741d2817b0845)) (q (ReplayFast.packedGroup 6 0x17dc01280650d2a0a8a074c00d001614fa030c2050795003606380f109ae03a41db800d01d203c4063802500d201842fb85f9032205ea030c003004e361419a921a801b03a407880c71cd600f473b808b025a00946c380271e2a1e640068e85002203e403040e981e2031c0058dd51ba200940038d5d01d20db40a58cab0ab6020c01182ea81d3002c6ea80e900ea375a078c0c701e20edc0908241141e06ec04d806c83773a146328235044a194c66841218016009409081bb039a05ee012819702f6123c1c9417b807a01a48b282d90ff23a5c73d817b21a9073601e800b004a048473b8e850116065c16c41bb874e002c01281210bf217dc0c8c647004a065c0c8808b072603cc0e64191804a065c03481911cf214ac1f38e9c8323191c35581d5039a0cd474d4121860e072429340f1818e09640058dd51ba2009418a80f104820db40a583071956156c17840f18016031c12c8dd1062a00943048dd51ba6022c07483a11bba14342db8307187612fc6eb40e98016374c0458dd1066a377a067c445019e0f6206ac08b0601031e09c869500c9025600585e480cf01a400580250742012a032c00b049900fe0058d5d1ba230ec0328dd6806b025477d912b06fe07bc0c88ac90869002e074803f037600d401f87e1001500d601f8035004a019c6c18d75018e065c06a8d8b04ae048206ac03d004a3264041803f05ca3c54150840901aa07d203bc3a922b50166125805880cf019c01a820f018e03c403b81130c0e048601a807703521c3433d800b049648cc185871f043503c601280c7032e019c71b8cc11c8638ec01e8023055217ba033c03f006a095c090803f004a03c40cb80771c6e330471d802300cd03c6078803f807e084c0128d84842703a411e80c3042508f61378035004a00fc6c1800b049635d464c808506f62cec6c581d5018e01dc33d870d035209ac919830b06ce086a01fc26f041e02e401f41cd9cfe16440e68e7a807f00fc061800a842709bc00540e9841e02e201fc20f017200fa053c61d0e1a1af41488a810c7e092433b405987c2482410d403f84de00fc7348035007a38e466783930046016409885ef224239fc0ea8e7a80b339dc8e98694807f09bc01f80a71c6e132401a800b00ee092c59d8058814f00fc09884c9006a00f4005824b167603a40118085014e45942f787cf0fbe084c5278d31047a06a4135818507a22834134423d9c7e132403b4213806a106c0ea8e4300ee1c340d481d789fa0bf2074c00b167600d412584c9198201dc02cc26b04264b0c134403f84de00d401f83d31cd500fe0eb8023006a00fc195803d010a1d1411e8035092a38ec0748d2c807f00d40128305007a075c0428023006a1d14053803f03aa0164742403f83ae008c042800b007a1d1478a8799007e00d411e8495064108f602c80771c7501663ef87cf006a19f402c41d7806a0b0c66840c787a600d6137803480cf1024154805f1a3900d601a84df006a019c0a2800a806b031c01a81a18d7a0a4422a81a120f9031e107803505220d4406340b98d7a0a44063845520fa2bdc0d0407987921f1c2a4403584ea109401a80b9001500d601a837d025100d60eb8e6d00f2065401281d71b12008c045803d006a0e6c21d8e830bde3a3a01ac0350015075e094802507d201e40ca812f03ae008c01e808b22ca17d411e87cf05aa1c143089092806b00d41328d2e80f301dc03c800a87d317d46c64079825200d4132859480cf019c03c427784ee0fa461440c1825e03021f4c01f15350f9e01e85ee817f00f405f4399819a0e64617418f8bbe063a1e2d07f092101e68978078817f00bc62a407980f22fec35e82910c3e07dc05f410188da040205fc0bf24a50746222804f07b2074408843b98bea353a1d8c61f1fed085e10b83d4873303340118c0a83b7076c07e436588a6044213fc02f0262022c00f8edb04fd0d2e042834a823f13ac08f91c285a7008c16940c18182367a1a5c0230a250cde3c0857e8603020c66e42f3803e3032169c01f1811086e0f883e12585031e063814080ef01dc10d841905a633446668409191a065417982a1088a28c41ec80d5080213a466a800103d23362169c0250046360c6c38d89081233ec2fa82a1088a28c430f8d8d07b2035420084e91b1600040f48d8e843701dc1b280250046360c6c88d850a56361a03bc02505a6065c03b821b0812323203bc02505a6065c0418301007a3c54172821b00ee10241cc40778812187c03b81e90b290c06012819704361024694427f84fe1f7c2748fcb06950b4e1c9800b004a0e6c10d82d3007a3c543cc8301073200fc2898d8706433a2407cc09706423e7c14b80f886030b4c01e839307363c5417285131d0a3a0c2fa842a85a70e6c1c98e751cd639a42af812905a639bc0ea83ed1ce50b4e01c9120854716cc741423b9aee008c66140198032030a109cb3b051609a413541eb813e0a82005c00b18a6301c041802508f6084c0318c6503d608ec63482a3099a0cdc636423b95aa071a0f5c02500c6319412e8c53010631bc10d8c1b05a631a4180820303d608ec636430198de018c63281c70762173c63642d380c63194236820300720d62109c00b18a6009423d8c0718c215a463283d3038d033600f801d1939029e042800c801700940058063032e002c053846d004a) (ReplayFast.packedGroup 6 0x96615383a483f7011c68841f78e22085a0dac09b054106660fd82948127024c55a8559051211540cc801a835b0964171808703ee344202ac1b500aa06b2143c0071b5d09fe1de82de84f30d3c1a6827884cf38a412ac5f51c4d084653981b682df08140b781c11a5105be0b78290840b05bc69981df804201243028a6f03420294074841b05ce10341dd911b03e64b340dc8125824a0a320ecc16f1a6601dc938800883830f6c03b80091a5a08140b78d33004203a419386030382004410841c183b205bc6998021014a081403b8603038205dc0d08255245e006c0cb802903be0cd41bb4255840a05bc69980210c06003c074832704230ecc117420587b601dc0048d371a6234b469a817509ce34aa0ecc16f1a660084020824720623f5c35e81d883bf323c60f8d4106c234820bbc1a100fe05da0dcc1df036105de13680ea814f091430e844307c20e0203bc595004201dc1188177014e17fc80b84a31a5234bc6968c1b040233ea03bc211004217fc10281b90d7a05dc03b8209050e0a2c192822d06d6003c0088a730155084686d8020840b06e401086bd02ee01dc2ff8167041203a491690db14da0f84966800f002208141b58685015606d42b791128373008435e81770bfe0eec15d822904560eb41d1800f002202aa0bdcf5907c205ec1044177804202942ca40df804217fc0b38f5914da05ec15d83af045d029e0248a6f0372103405382ed08ee07cc2e18aaa814f034c699827f01be17d405340df80c634b2053c46d1a8600842ff9017184201dc6a881a1192205dc8f1837080ef01dc938859480ef09540048b290b29002669481cf00110166010867b0e1a029c02c8041048e20d40f683bf07660314133400980120c34010861d01d219ec38683bf00ee013c06f82110ab606141128d41054a348a004c61d004200241dc8d3301d219ec38683bf00ee013c06f82110ab606141128d451a4e0a96139859c80130aa40108009054a34ca004c5f50042143415f84e903423244161840114620f546a18437010a3ee480080091f1d0b0e010850d13b60afe0d083d9088a17d46488d43010a1cea154cd4b0b260084152c0e906ce0892151c3d1089a12c212dc05f04b50a461e98d3284ff04bc67d4201880e0802135cd1b0bea345a12ac4950b29092e005806900a1024604890828493082c106828f0885049e0938e06848300c42f7423d8e2e198a0ddc031037508de2a480790626095486d4225830a1134135421f869e0d4c105421b809a007c1424213999603846934205848a2c4452e8f5904520b3c10541f5859a36da0a2c145081107668f98182831f1a7c3784183a2ee44dc0c78a4282f7110c1f0830881df405c02e40c58aca0312074cb1107c20824106830b0885034e20d8a6f009206e420681f30b86087a05ac05d1b5501f693390d480d7002c028824f01d2373a02fc07d0bfa017c0358095801600360068dbe80d702d403e800b00be14640288095030605ec2fd8ac51bba01ac1b48dde80d7143409890d50fe23b3c7f1861100d502d603e800b1bae017e0bd8095026201f40c1803d0bfa17ec034805f0bee02d40068e551cc63994286855f06ae03cc2d740b58bee017c03e806902f602540c1803d0bf639e47488e8f0abe0f742868d2f06ae02140778cd280bf17dc1578cd302f617ec03e8183012a04c40138035016a398c08a805f1a9d02d60bd807d030602540988027007a02d204ac07d01a6025401284a881a701f401280d303b217dc15141d980163572069c17b030607d403e80250016357401281d9040a14cc286802521aa02143f88ecf0bee3f8c0698c9e840b01a425541d980d200946c8802503b2157c6c241d98a1a009426a87f11d9e3b247f1840107aa10dc0bc8d97046e07620fac5fb00fa00940058da50bee359a0c1c1830bfa0eda0c1c07d001617f46e8408187120a5202fc08100bd01f62ff8183052a01f40ebc1a90a061c340eb407d830617f42ff807d03df387c2fb8dae80fb05ec2ec817b03de17fc1028e330abe07d403e8cba840b05ec0f781830bfe17dc6de855f00fa329c0fad07d08020a920f7c1830bfe0fba0c1c5ff030607ac70741cd80fe09b41a041bb8056344a0d7c5f51ae1064670f85f51c41060e2fe85ff1c1a17fc0c880b9030506461aa8162830705ec2ff8d6d069632da0bdc5ff02d738440a5c00b0871049e0058dc100d2394a090c037214104660438fec822f021c0448e08822710cc88a843081f307ec051408d8512115483e808d0986415a07bc5f71c3d02be812844b20324304057811701ed03c60f782db0fba10d40b54035801a044c29280f9001a0094089811901e200d407440f9801a0094089811901d2002c02382bf01860c1c07c808b09dd044e0068239022603c401280e9001a018c0908131035e09742178cfa8243044c07480250a4e0f2c28d4113801a044c09380c2822700940068063032e00340c180e9004a149c1c980f981f200bc4c940f981e203a403485f71cf20d6474840f181d2003403183a6806b009407883cb0bee0094034839f1842354467f803504fe350a078c00b040a117a074c00b001a018c6ea8051004a0b346ae86091bb211b42fe8afb1ba6030c2858dd7011630ec76d87f921aa150c0898dde80cb00941664061825e30aa006c00b001a01440748061025a))) (q (q (ReplayFast.packedGroup 6 0x14c38c84348027000405183a1000e01a414a400f8002028c03183d3001e005c009827d00ce06640034017849609aa009c75d1f9213c42428ff90272018c04b81dd0a5e03741b185d502a20e5483e400f80c6035c37082a1024d0006005800100c60f4c0078e17002e0afa007c0011f9213c47fc857b02721d7434183d300c609bc30e8013039e192408282e10e262c2c181852906ce0a2c31d824903e2110c16283d5068a07b41138417001e17544fd401780023fe4285857b02721d74137800b09e602e413582e30366025c1328029071a01544f8840107aa113428a85c504f500261b08cbc8003002c00080090712058a004c0010c3a002402980170352096c0d384350e32181a02ac28504360a6200bc00100120154005826f09e602e4171800b1c2e383c00b803b032e002c12a86351c29005e01d81970016385c1d080170b6206bc01187450ff201ec708405580160642029c5db089a085c12d818480130fdc00484cd09e6030c00080b904de002c02a807700a6344404b80470a960a3411b8079077a0f0c13f812b259a03f40d182d480ef18740c283d503ee0712029c009099a000405c843700a606a421a828d0aea003c008817d0a29014e27980c3000202e40058237002e439c139805280ab002426684f30186000405c800b0c3a069c11b8079002e439c33b812b04e60b7c31e843708a601540298d1080ab107c1914053871a1d7c625400995aa0c7400483d92012114c0294009899a017c27980c3000202e456a831d00f204ac03b823707864b341de82b10a9e002413d805507f9002656a8001099a13cc061823700f209bc02f80b9063a04ac03b90e705be09cc1e192cd0016121c171861d0a9a0f44144863d00120d6c1c6833f1ff6381203bc48d0645002602f81b10caa0c8c5394001839e00040b380090092269c122808e80130004004871f02f500260008b290252073c000800916520ccc06684f300ed0156007801113f61bec02a40cd8bfe405c02281ab057a1584761845521e6048203bcb290a9e0ccc11e85ff202e073c03b81770342048c24980370e3e09240c980cd08ca071c30c8195021626c44b7816901cd033601b80a79cee0ad423d80da80a71c740f9400980020024121824504d2059c0e78053011f17fc047871f0cae3b0a029c00f0022011437a821080130f6422688a907ae17fc80b816715d229b44d390db001e004420b871f0ba605ec0f086f70155000627980090cf6109408181cf07b613cc0c482c904de041407581c1001219ec2f49017038e196c32f800100a6087c7a84001820606240e0800908ca186432d826f020a13cc075867b0bd2405c0e380310002074c073810b0329014e2328031086e0e3c76c8053003a042c3a2816512dd00060008011001e040c1ed80090bd2405c33d861d07aa153420b8333098205ec31e83670dde06da029c46500620f6c7898ed9080e143c0aa81608003040c137810509e6062407581c1001219ec2f49017038e00c45368245048609a40008437212e029c1dd813500a64b3418981b1041a156c13981970ebe0ed42328ed91526143c0664053801229b41218001212e029c0818189038213cc33d80530287196c2124053889a1c843194001801229b41188103039e09bc08284f3031203ac0e0867b0bd2405c0e383d907aa13a4200842502a61864232815d00a603840a1800119dd062608183db001217a480b867b020a01140d5819f14da06241ec83330ac10626022909721e604840534103820600242f490170cf6071a081c0090bd2405c33d81050206012453789a70802102c3688231048604ac053812103b2054c0ae80e119ad05760998e8682a7105407085f502663a0a0a1c02b042633cc15384671f2904d61dd83ad09b5048604b82b903b5040e004867b025102c60459260801302c41b382250c2602c41dd83bd077e0d9c0818fbd02a6048413781050c3a1fec0048225028617d4094865b02ba04d40f2415d8cb604d40aace5b057633aa0a1c0b107760ef41df836702063ef40a981210c3a1fec0048225020a09bc094814319de079415d8e5c82a7089408281cf106a0bd459d831302a606241448302828718743fd81031f7a00243278120826b119c0a1412189e602c41b382250849040e0e7861d01620d9c11283bf077a0eec0ae87fb020a09bc279812d026a0c4c96682c3106a08341058303086e11348798f6904e608742ad8575034a1244081800905060b6408180eb08461f7c0aa8ab3047e0e0c0904155820603ac13b815505d61472058c15d0c3a1fec08281cf04de13cc074817b04921f1c52383c3048a0d1487392cd05aa0b7c16d8011044e0a5c39785d1042e10dc212827506b6022c13187a3025202c430942df8e2218ec10b42db8c3a057416d81c507a90b6e0bd810502ba187407482490f8e291c1e192cd069e1fec0e7844d0e5e174c22b841105ea105a16cc4af0bea14e216aca3906050b0e10b83d90b2e3f1a15fc5f51c3d0a660118c0284d71a0c1e98e170f3606bc14a81a104d60f34707426b87a609ac044812f006e0a6400b41dd80c63f247fc81dd09e214ba15dc0310116118c31742a987a6018c09442a587a6058a151c5f51c2d0a8601a8e0c852300d46df40c9889e2174064428d8cf606a430e82a303090a263c08b2283bb04e42b781dd07e9) (ReplayFast.packedGroup 6 0x18b4279812306b6044c8ae843f0ab6435c25b863d0dfe015c21e84e9074e04c4372858a822702843168445022502ae14092790155048e6c48081001617dc19641218aca0f1a04ec3990ca20852040c081079e0482040c121013a0202090c0a304de0a7a083c407001d00460088fbc812300440484105802206b2055c0110155040e008852081fb004429a40f780220c5a074c0110675036e008839c81af004453040cd80221d62065c01115b103260088f56818b00440fc409380221e42047c01103910206008908280eb00440c6401b8022006a033c13305fd003e097800e80b70ef409a4053805e06ea01cc00b1c1d00b601883728053344400cc0110b6d005e0088172802b00a4124401386aa0a8a008c011002a004c01a8e3c802700540088013099204b47098e3d00ba005c73689a714de4af4118840118ce0064007808b010639e41bf8cd2803300449274017802613240088e1300ba005c3f8805b1d9e319c5138401019a0f5a00bc01307b6004470984c90032005c73c802d18ce00540088e3d0116004c0a38512805b004c26480111c262bac02e4019802600ec26480111c26017400a8e3d025a334c041801903fa3a2c31a808e803300446698013080629d40088013007604b400a8e3d0106473200ac0150022004c2648e13004a00b401c80191cd900e60168011094e375c00a8e13002600946c480270992144c04984d719a6021473c402d802200547098013004a36242538dd700d23a4426480db18ce032c74785f91d1a496c745802d1cda2a44047402d8022004c00a8e13004a36242538dd701b6319c2fc8e8d01962c6c7474015802613240624011802200e400984c9002a09b402e8536802317dc01c802d002236b401c80130992135c05c80011c1e073419a8e1a802300b403380530022004c264805d0c0603241189017038e08041b089d3028203da029c0670026132402e802d0a1e00ec0968075002217d40e3901715d6135c2ff83931cfa0d0c30940118026132402e8b1101ae0f6c00884d70002050407483930a2611ec123903103fa014c0c140758026132402e805b06c242fc27480751622035c26b88a90726020466c407591520652033c02d0026132402e850f025a135c71c80670c06274c80b8e4518a6016c86a40678026132426b8e3900ba04b4721810f04ea347400080e91c8a05fc149402d8bee00e40168e051b7e38dc2fa80671c8100b601c8013099200b403a84d71c1d01d6016807501fa004c2648a6f080201744d38231025a005417c8001040605041c9800e81fb004c264805d134e091400a85f505f2361406b8e7c80eb004c264802d09ae39a2016c5f700261324096808b00ea017401681030c06405c0648c61046203f40078fbb08023be41eb84e9033a000473a40fd8bee01d401681030c0603f2081c013099201740818f5901ae04a2081c08b020617fc0098e730a22132402e8419025a04a4000814101d239d40299109218d040e73980130a221324296805d002204b480b80c918c208c412292e301fa04ec007818106ea183c52d40fd8026132402e80111b0601e4094402d8116004c264805d257a00b403381c6805b00040968a6f0802004c264805d134e08c4007802d0c0a050407b801d098e486a07bc013099201740088c9900f2065203ac0391b5a383401c808b00ea01f60008e1a80eb00e41fc8c4b005a004c0968359007f02e41f9403980261324005807501ee17dc009850f07b600e4005812d00a214646ef833500fa00940428401007e061c65540f780162a9c07b800b0bee0144127802506f103de00580350bee36fa06dc235130503260088a6a802704e40b5805d002a09b47418013019239aa009c0c900ba004400982310412082c13980ad0bfe036c2fa86111d0e38ec742829d09ae00040a080e900a634b206dc05d002608c48f983aa8027017471d801302763d6406b85f50671035e039813e8027035c01d805d025a036c80b90310bfe180c1398d871d0a3a2414e87051a5a3b3c00992b919a1036e06b8c6501b6361a073c05d01bb00040a040db819204b4007808b0106472400b8e7681af0174200840707ae3194066c83515e640da064c0c900ba019e008860500f229bc205840d00ce106c06980e903e604141dd911b259a06e2064c05d002a0324066826d1cb50336064860502be079402e89a7046229bc200812d09ae3ab4045800f23a10326302815f00ba269c11881e514de100409685f5018a397426b8eb10116003c19c40c5894e0172056c207045a088c115408f89ae39e2040c4070062013409685ef046611ec27488a880f3405c12882530aaa02b203bc5c90b8a2aaa033ca6f081610343c0812480a70efc1de83bb00224b34090829320fe0f1419e812b0372031441a402994ca05ba00bc05d055e0054223912b0ac2032425a819b1a75004e41a824704f20ca2007c02d05364322006c0b903dd000600680010146004c2ee400d802600340078001014601446d78097008e041c0fa825b1339004e000802500d20b346ec8069049600044fb8290801b00041ed8013004a092c034804b13ee0f6c00640138026003c00080a30c3a0f6c14a825b0c0e069a009c38b0002028c1d08013002e012c03480f6802f004c1c58001014600940f740138002028c1d0800700d2020400981a9001e)) (q (ReplayFast.packedGroup 6 0x5402e806701e2071c00e819480cf005402e805901e211ea032c01501cd018e00a805d0196010412380b680c30fc40074059802a012e052805c808f003c0438b2b1e19010e00a8196807b0ac40a6402f80c2003a013c00f03fe15da012c0490189003e007808100160934017800f0bee010c04080250cf202ac01380590262496c0258047001a00f40348e911cf23a2c046808519a5016600a8e82808f003c040800b049a003c58d8042805f010c0078081001601440178015001e02040058051004a026406d80070c4e0e840f48dd5001e02040058059008e377a02cc00f0102002c02880c71ba5011e0078081001601440038ac506b6357461d8ddb09d6047c3478f308087003c04080250086003c040800b0bd5010e0218015001e052c0404043808e01640078043001a17dc6c4800f010200f4050853c80b3011c007808100d217dc74885cf09dd011e00a800f0102002c02882cd0c12031c6ec8dd313ee093c5628ddf001a0d6c2af850d14ed010e236804a805f03f40064023802e0142009c0ed044d003e00a8e3b002a38f4007800d005e002c00980431a2200dc0f58e0f022e17d42328e17069235ac07f80b90622008c65a4043801e003401780470086018c2738d211af2396401b850d00b1018e021802f001e003430180ad01e209dc289807f00da03aa02cc0f102ee148c6624047808e010c017800f001a05bc00a80ff006e02241888271021e03c413b901703fa180c02c8e66808f1064021802f001e00342fa816f1b0203c40bb80370cbe04c440d8cc880870e1c01740139c7a010c008802f0016004a021ce3d00860044017800b00323122021ce3d005e002c007800d0086007c00881b500ce02e41714043801600446b5402f802a003c2c7808f0169003e00a858f07b6003c05a805100ca12e4012804700ea37246e18d5b01d232a402f8afb05de04c40af850b187200bc07a83590ff201ac03d81d71bb5003e00780430092006c04b816e8087002c019c0171a21003e007804300360314048807f0016383c01981330bea385c00083551c36030c0314043801e00cc099800b0086078c70781170bea385c05c800106aa386c031c05506b1003e0248a6f257a269c200823100c603c400d807f006604cc13b87450ff21f7c03b800f01c2325a03cc9a7048a090c024860522360484542855c80ef006c03f80c518ae127c0008c5e80b70124302807700b60782031c049134e08c45378401257a1814099807900c603840a740638c0a018c0248079026d023e2c7809480cb00542c78065016902160428572801b005406b800d00ba07ba006c00d199a002c7068015001a02c40648e6b0146405c02681fd0c06023c7378d290002042473a40d58abe0c7a064c1eb1cd1028e630801503d639a4735801d0162003406a8001002239d4694802b014642841a340b7a2ee02dc818400d81e2002c00640b18016032470380f1002a03cc06481eb1c8e39240058e070162029411d80111a3e0004729855f061e0bec72681d51ca103ce064851c81df024c27340539a22014c85040d7806a03240058498809f1114027818f07b103261db808100163742047c08f0022006462540bf802a099a047c015006a023c05f801918b102fe00a808f0132036c632408f8192035c0478099017e036c63140bf8192035c0478099017e03bc06d800b187601a463740ef8a1a02642af8175004a036c12e8c6909aa2b143f9835b0dcd02fe06480d7011e026406d8c60811f00d405f808f18aa04cc07940bf806a002c05f8069003230e205fc0350016006462a80bf1872317c62b80250a1a157c0f38357185103a600580250635035e00c8c6c81930324049841901ae17dc28c40d7828a033e0058c4a8193051463340c7822a012a05ec3e107160d92035c00b00d6380a05dc36d196d02ce509823120160a5c198916f01c102b600a80ee814700540998e6a80e30e8470d406381d2269c537807101f6035c0248f59202e018c05680a31f8a03da051c159017a0f62031c20d01760322030c35f23720a7202bc0351c29008609e8020802b018402b83d3002a049c0cc406181f2005600081290146033c08086810c060cbc08184f109ea07cc226811105160a3c192806101a20114533913b0029018609482a90146033c0808681065e13d427883d30c06040c0f9844d07aa1004241803b04fa0004088828f05160c94059850b07ca1f243d0818b0c6209cc25a84c3028211ec063805700c605dc0b7910913e211a403084f7072e1224130810b15a61b8c4da40cf800204a40518141019d040600083d302520aa4051814102021094095847b025e01140bb812d02dd04be00081290552028c0a083d302021094095847b003601fc09681b302dd04b601d8465062211e416882ca82570f04324816e820304040e84129854a015c0318094824f00d49354125824a0bcc64f4125804600746184123802205ba059c0b30d89044e1c890d0819f0f4c1238041202e29b4301879b019e0cba078c0e9034103b615682b903e1033e1238041019620d43e382cf15e6471407692a4818f1a0430183b0815f00d46d640ab9e7e048a02bc0c70101012e040800b09e6028402b80f10095015e02b80a10c5a13cc8098475019e0b5a02bc0a109e603c4040820f058e02bc0508057208202ac4ea40578142) (q (ReplayFast.packedGroup 6 0xc0f580390116002c1aa867900aa0d649368e1a801b001c001800b0056344400b80088003003c002800701ca006400a800303d600e4045800b189a32ec00e8001002e386c0868d108013003c00a8007000607ac01c808b001a0524006801f0036002200fc0070006002c00281d502c500260078019002a001c00580030012313a00dc015000e000c0f580390016009c0038003001600a200cc0dd000d005600a8021000f003c01a8003052a000c00381f503aa0012003c00300a200140038019050d001e0288005000e006617680d8800f003400a800f0006001c70781bd000a14ac038400780a2026c58a4005800a003401181eb001e001400682390016000c01c8105000e0d540128e19189635b400f801901aa386a00cc00f0016000c56a8057051a0f7c0fd4007800600140058e17000e006c000801880370054005800304a9006600780030016386c1ec84e9001a041401c82390172044413981331e9206743f987f90f42006412f874501c600ca00cc00302b5001e007800b0006385c002800d020a00e421b85f5017e38c409980010a2205e470d40058006001c0058013000a009400c8d110036004c0058003004f09c403e4025802a0086001800b1c21006e0f580388027002c001838d0266002c0018355017d001e00a8669000d004601a800e800f014400c8005800a001c00a800f07b6000c01a80af1c22312c70c80310bde0b04045808300a602ec01c4007801e000c00880ae800b001c00280118016000c01f4005802a003c00580031c22312c70c82410116020c01c8589196d000e077800f002a01740168005001a000c106830b004a2c4407880410036022c008801302de009c32d86970041004600a800f0036022c020805d01e2017c00880268037005402e80f1000a00340248003206200b410482430462083415a803d0076143c01b805f2132088434f801b07ae01fc200802f13e100de00a8005001a0094024805d000640c41048231005a2c4407882b5007a143c106830b002605dc01b4041802a001402e8025000640c4106802d0cf2073c08d811122062b2c2268f18807b003c00a81cb009500de289802f85a6049461685f11935009e00a800500ba000c81882ab0092010c0068027013a0e0a013c015001e001402e800320620aac0248043001a082411887390c2e1d54231806f08ca308c5158d0080270114076822e800b0054016805d000608341858b11004a402c07681de80070054001800d004a402c02e8005005a2c4414780ec800b000c00681df0059000e0248043002a012402e802d1622048c0688059001e005409180370026020c001803d00be01941398049000a016c63e83830bdd004e00a800300ca01740168b11004a009c009801117f9004e020801302dd009e00a806500ba00f4301800300be09cc02480d1000a303c6768cf30082091c86f8835226e043c0278ce6800b0054007803700ba04640e1829d0f3e203c2cd860b024a0104123802e80070054007803d0c06017c0328049041e013401880030086001403f8083010e2aa400d4005802a0f6c024873d0e8a1f643e780ef014e01842318e850bde3a52001c0150062013401e860300be01941398049000600141cc801d003e0e0c10a80270ca2321c0498c9a807b009401e90dd02de003c02480ad00ca021c023847b0a25011e00a800f010e01240cb803b015a019413980250732011c85082970f9e1f7c1178229149e08c4271804a807b048c00780150092065c01d80ad00ca09cc068808709ce00f41cc82dd06223aba01ec00f010e01941398049080a00f4289405b802a017c3018c84809700547568d95020e31d2024c015009600b60078015004a0174008802d05ee032c80b8041048e40c4006807f00be05bc1138273052e00bc12f858d070900b600a801100ba0124078816f02e2018c006800100b600b408992cc80c7003c00a8087006e018c273806701820c42033c01506dd018e0df800e8093003c00a80630092003402e80f1032a071c1b082b680c7005402e801102de03c40128195038e03142128063142629bc0598231080201a2031c015001e01740788195002205bc00680df0576184a030c00f07c610041ea8437204239e42038c628027005402e824721be004a012c011004900f63d081c3070500b600a805d019a01e404f81b1066e16e42dd8aaa804b00b41028015005a009402e89a7046229bc200806300ce00f473b8061199d00f6007801500ce0174016803d00c6269c53782310802077c0ca825900d3054c0ae4067802a017401692bd03be071a031c01500ba0124048403d802a00b402e80490122005402e802d134e091412180490c0a00040348063007a3f8406980670d0901a666a80d30329019e17483270179018e00a802d00ba269c10c823114de100495e860505663a14634806182660382016c015005a017441a8345202e017c81890df048e0104006805900e6019489b8157009e050c0b74059802a017481882470082018c0c1402d80ce0c64016816f001e0054006803b010e15c415b402d801e0054006803b00ba0164021802d010e0184188873f0e721e8c3b987770eaa01ac6328d871cee288c05482730a2e04740e1806880d705b4007402d802a003c01d8d2d183633ec2b8850f06c20d740168a71191901a612b8e8480cf) (ReplayFast.packedGroup 1 0x11000617740008013000d00060008009000a001c0728003019d00060048001000e000c00582a3001e00340048005000e03943008019002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33437 : (runProg 6 (evenMask 217) (s33437,get4 s33437 0) p33437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h11 h25 h50 h66 h75 h77 h89 h98 h116 h118 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u50 Z896 50),Z4947,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1818,Z6717,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z7556 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4074,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 Z1125 118),Z5132,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2016,(R Z6870 u116 116),Z2016,Z2016⟩,⟨(R u113 Z2933 113),(R (R Z7711 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z349,Z4410,Z349,Z349⟩,⟨Z1333,Z5376,Z1333,Z1333⟩,⟨Z2178,Z7049,Z2178,Z2178⟩,Z3164⟩,⟨⟨(R u11 Z567 11),Z4768,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1535 32),Z6154,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2348,Z7235,Z2348,Z2348⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z4973,Z972,Z972⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6742 u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7602,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4154,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,Z5223,Z1160,Z1160⟩,⟨(R u48 Z2035 48),Z6913,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2993 u114 114),Z7774,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z398,Z4490,Z398,Z398⟩,⟨(R u11 Z1380 11),Z5592,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2227,Z7110,Z2227,Z2227⟩,(R u127 Z3253 127)⟩,⟨⟨(R u77 Z654 77),Z4818,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1580 32),(R (R Z6357 u25 25) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z7279 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1014,Z5004,Z1014,Z1014⟩,⟨Z1954,Z6802,Z1954,Z1954⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z7640 u25 25) u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z288,Z4246,Z288,Z288⟩,⟨Z1196,Z5289,Z1196,Z1196⟩,⟨(R u112 Z2073 112),(R (R Z6971 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u127 Z3042 127),(R Z7841 u116 116),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z472,Z4606,Z472,Z472⟩,⟨(R u32 Z1431 32),Z5974,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z7145,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3325⟩,⟨⟨(R Z694 u13 13),Z4909,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1646 96),(R (R Z6450 u25 25) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),Z7503,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3619⟩⟩,⟨⟨⟨Z163,Z4006,Z163,Z163⟩,⟨(R (R Z1067 u17 17) u53 53),Z5059,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1988,(R (R Z6830 u25 25) u89 89),Z1988,Z1988⟩,⟨Z2832,(R Z7675 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z317,Z4318,Z317,Z317⟩,⟨(R u96 Z1229 96),Z5337,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2131 u97 97),Z7005,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3105⟩,⟨⟨(R Z510 u66 66),Z4722,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1490 u13 13),(R (R Z6058 u25 25) u89 89),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2319 u13 13),(R Z7209 u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3384⟩,⟨⟨(R Z775 u75 75),Z4930,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1787 u33 33),Z6570,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2483 112),Z7531,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z932 u66 66) u114 114),Z4956,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1843,Z6723,Z1843,Z1843⟩,⟨(R u50 Z2639 50),Z7570,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R u1 Z207 1),Z4090,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u118 Z1131 118),Z5194,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2020,Z6887,Z2020,Z2020⟩,⟨Z2958,(R (R Z7716 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4434,Z353,Z353⟩,⟨Z1350,Z5390,Z1350,Z1350⟩,⟨Z2185,Z7087,Z2185,Z2185⟩,(R Z3182 u54 54)⟩,⟨⟨Z606,Z4772,Z606,Z606⟩,⟨(R u96 Z1549 96),Z6178,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7242 u25 25) u89 89) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3462⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z984,Z4979,Z984,Z984⟩,⟨Z1905,Z6752,Z1905,Z1905⟩,⟨(R u113 Z2724 113),Z7615,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z260,Z4170,Z260,Z260⟩,⟨Z1165,Z5239,Z1165,Z1165⟩,⟨(R u48 Z2044 48),Z6947,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),Z7791,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z404,Z4506,Z404,Z404⟩,⟨(R (R Z1407 u75 75) u89 89),Z5726,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2237 u75 75),(R (R Z7119 u25 25) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R u77 Z663 77),Z4853,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6370,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2390 112),Z7290,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5018,Z1027,Z1027⟩,⟨(R u118 Z1958 118),Z6806,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2797,Z7653,Z2797,Z2797⟩⟩,⟨⟨(R Z295 u66 66),Z4266,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1200,Z5298,Z1200,Z1200⟩,⟨Z2083,Z6979,Z2083,Z2083⟩,Z3054⟩,⟨⟨Z479,Z4634,Z479,Z479⟩,⟨(R u96 Z1445 96),Z5994,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),Z7155,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3331⟩,⟨⟨(R u77 Z703 77),Z4915,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1652 96),Z6466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z7508,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3645⟩⟩,⟨⟨⟨Z174,Z4022,Z174,Z174⟩,⟨Z1083,Z5065,Z1083,Z1083⟩,⟨Z1994,(R (R Z6835 u25 25) u89 89),Z1994,Z1994⟩,⟨(R Z2861 u54 54),(R (R Z7697 u25 25) u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z323,Z4342,Z323,Z323⟩,⟨(R u96 Z1238 96),Z5346,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z7013,Z2136,Z2136⟩,(R u127 Z3132 127)⟩,⟨⟨(R u11 Z519 11),Z4736,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u77 Z1512 77),(R Z6078 u116 116),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2330 77),Z7214,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3393⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4934,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z6593,Z1796,Z1796⟩,⟨(R u113 Z2512 113),Z7536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z4961,Z941,Z941⟩,⟨Z1851,Z6728,Z1851,Z1851⟩,⟨(R u50 Z2644 50),(R (R Z7581 u25 25) u89 89),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z4110,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R u118 Z1140 118),Z5198,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2024,(R Z6895 u116 116),Z2024,Z2024⟩,⟨Z2965,(R (R (R Z7722 u25 25) u89 89) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z377,Z4454,Z377,Z377⟩,⟨(R Z1355 u89 89),Z5405,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u11 Z2205 11),(R (R Z7096 u25 25) u89 89),(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u118 Z3192 118)⟩,⟨⟨(R Z616 u75 75),Z4778,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1559 96),Z6198,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),(R (R Z7247 u25 25) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z4992,Z989,Z989⟩,⟨(R Z1920 u97 97),(R Z6758 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 Z2769 118),(R Z7621 u116 116),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z265,Z4206,Z265,Z265⟩,⟨Z1184,Z5255,Z1184,Z1184⟩,⟨(R u48 Z2050 48),Z6957,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),Z7800,(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4542,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1411 u75 75),Z5879,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2241 u75 75),(R (R Z7124 u25 25) u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u77 Z667 77),Z4877,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨(R u96 Z1606 96),Z6402,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),Z7493,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3589⟩⟩,⟨⟨⟨Z153,Z3974,Z153,Z153⟩,⟨(R Z1038 u116 116),Z5030,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u118 Z1966 118),Z6815,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u127 Z2818 127),Z7658,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z300,Z4282,Z300,Z300⟩,⟨(R u32 Z1209 32),Z5317,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z6985 u25 25) u89 89),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3078⟩,⟨⟨Z492,Z4666,Z492,Z492⟩,⟨(R u96 Z1452 96),Z6014,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z7162 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨Z723,Z4922,Z723,Z723⟩,⟨(R u98 Z1749 98),(R (R Z6498 u25 25) u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2472 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3654⟩⟩,⟨⟨⟨Z186,Z4038,Z186,Z186⟩,⟨Z1094,Z5070,Z1094,Z1094⟩,⟨Z2004,(R Z6850 u116 116),Z2004,Z2004⟩,⟨(R u118 Z2869 118),(R (R Z7702 u25 25) u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z333,Z4370,Z333,Z333⟩,⟨(R u96 Z1245 96),Z5357,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2164 98),(R Z7024 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3138⟩,⟨⟨(R u11 Z525 11),Z4745,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u32 Z1521 32),Z6114,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R Z7221 u116 116),Z2335,Z2335⟩,Z3412⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4939,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1800,Z6622,Z1800,Z1800⟩,⟨(R u113 Z2519 113),Z7542,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z4969,Z967,Z967⟩,⟨Z1871,Z6735,Z1871,Z1871⟩,⟨Z2648,(R (R Z7586 u25 25) u89 89),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,Z5203,Z1151,Z1151⟩,⟨Z2028,(R (R Z6906 u25 25) u89 89),Z2028,Z2028⟩,⟨Z2984,(R (R Z7730 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z383,Z4474,Z383,Z383⟩,⟨Z1360,Z5548,Z1360,Z1360⟩,⟨Z2217,Z7103,Z2217,Z2217⟩,(R u127 Z3249 127)⟩,⟨⟨(R u77 Z650 77),Z4805,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1574 32),Z6218,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),Z7268,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3864,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨Z995,Z4996,Z995,Z995⟩,⟨(R Z1948 u54 54),Z6794,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2776 118),(R (R Z7635 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z277,Z4222,Z277,Z277⟩,⟨Z1191,Z5277,Z1191,Z1191⟩,⟨(R u112 Z2065 112),Z6963,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z3031 127),(R Z7819 u116 116),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4578,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u32 Z1418 32),Z5919,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),Z7138,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3319⟩,⟨⟨Z688,Z4904,Z688,Z688⟩,⟨(R u32 Z1642 32),Z6418,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z7498,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3615⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨Z1977,Z6822,Z1977,Z1977⟩,⟨Z2823,Z7665,Z2823,Z2823⟩⟩,⟨⟨Z309,Z4298,Z309,Z309⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,(R (R Z6990 u25 25) u89 89),Z2115,Z2115⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z504,Z4686,Z504,Z504⟩,⟨Z1463,Z6035,Z1463,Z1463⟩,⟨Z2292,Z7202,Z2292,Z2292⟩,Z3359⟩,⟨⟨(R Z748 u13 13),Z4926,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6518 u25 25) u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z7518 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3665⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1101,Z5080,Z1101,Z1101⟩,⟨Z2010,Z6860,Z2010,Z2010⟩,⟨(R u113 Z2921 113),(R (R (R Z7706 u25 25) u89 89) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,Z4390,Z343,Z343⟩,⟨Z1327,Z5365,Z1327,Z1327⟩,⟨(R u98 Z2170 98),Z7041,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u127 Z3147 127)⟩,⟨⟨(R u11 Z533 11),Z4754,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R u32 Z1531 32),(R (R Z6127 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2339 77),Z7230,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3430⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4943,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u97 97),Z6646,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7546 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u50 Z899 50),Z4948,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1825,Z6718,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z7563,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4078,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1126,Z5157,Z1126,Z1126⟩,⟨Z2017,(R Z6871 u116 116),Z2017,Z2017⟩,⟨(R u113 Z2936 113),(R (R (R Z7712 u25 25) u89 89) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z350,Z4422,Z350,Z350⟩,⟨Z1347,Z5377,Z1347,Z1347⟩,⟨(R u98 Z2179 98),Z7082,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3165⟩,⟨⟨(R u11 Z568 11),Z4769,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u96 Z1546 96),Z6158,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),(R (R Z7239 u25 25) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,Z4974,Z979,Z979⟩,⟨(R (R Z1896 u33 33) u53 53),Z6744,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2718 113),Z7603,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z4158,Z247,Z247⟩,⟨Z1161,Z5225,Z1161,Z1161⟩,⟨(R u48 Z2038 48),Z6914,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),(R Z7776 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z400,Z4494,Z400,Z400⟩,⟨(R Z1382 u25 25),Z5638,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2229,Z7111,Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R u77 Z656 77),Z4839,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1599 96),(R (R Z6358 u25 25) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),(R Z7280 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z5006,Z1016,Z1016⟩,⟨(R u98 Z1955 98),Z6803,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7641 u25 25) u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z289,Z4254,Z289,Z289⟩,⟨Z1197,Z5290,Z1197,Z1197⟩,⟨(R u112 Z2074 112),Z6973,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u127 Z3044 127)⟩,⟨⟨Z474,Z4610,Z474,Z474⟩,⟨(R u32 Z1432 32),Z5978,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R Z7146 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3326⟩,⟨⟨(R Z695 u13 13),Z4911,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1648 96),(R (R Z6451 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7504,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3620⟩⟩,⟨⟨⟨Z164,Z4010,Z164,Z164⟩,⟨(R (R Z1068 u17 17) u53 53),Z5060,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1989,(R (R Z6831 u25 25) u89 89),Z1989,Z1989⟩,⟨(R u127 Z2833 127),(R Z7676 u116 116),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z319,Z4322,Z319,Z319⟩,⟨(R u96 Z1232 96),Z5340,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2133 u97 97),Z7009,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3115⟩,⟨⟨(R u11 Z513 11),Z4733,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u77 Z1502 77),Z6066,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2326,Z7211,Z2326,Z2326⟩,Z3385⟩,⟨⟨Z777,Z4931,Z777,Z777⟩,⟨(R (R Z1788 u33 33) u51 51),Z6574,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z7532,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z933 u66 66) u114 114),Z4957,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1845 98),Z6724,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2640 50),(R Z7572 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨(R u1 Z213 1),Z4094,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u118 Z1134 118),Z5195,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2021,Z6889,Z2021,Z2021⟩,⟨Z2959,(R (R (R Z7719 u25 25) u89 89) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z354,Z4438,Z354,Z354⟩,⟨Z1351,Z5394,Z1351,Z1351⟩,⟨Z2189,(R Z7089 u116 116),Z2189,Z2189⟩,(R Z3184 u54 54)⟩,⟨⟨(R Z612 u75 75),Z4774,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1556 96),Z6182,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),(R (R Z7244 u25 25) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3855,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,Z4981,Z985,Z985⟩,⟨Z1911,(R (R Z6753 u25 25) u89 89),Z1911,Z1911⟩,⟨(R u113 Z2725 113),Z7616,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z261,Z4182,Z261,Z261⟩,⟨Z1167,Z5240,Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R (R Z6948 u25 25) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,Z7794,Z2999,Z2999⟩⟩,⟨⟨Z405,Z4522,Z405,Z405⟩,⟨(R Z1408 u89 89),Z5762,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2238 u75 75),(R (R Z7120 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u77 Z664 77),Z4860,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1603 96),(R Z6378 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z7489,Z2401,Z2401⟩,Z3564⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3878,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1029,Z5019,Z1029,Z1029⟩,⟨(R u118 Z1960 118),(R (R Z6807 u25 25) u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),(R Z7654 u116 116),(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩⟩,⟨⟨(R Z296 u66 66),Z4270,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1201,Z5299,Z1201,Z1201⟩,⟨Z2084,Z6980,Z2084,Z2084⟩,Z3061⟩,⟨⟨Z480,Z4642,Z480,Z480⟩,⟨(R u96 Z1446 96),Z5998,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z7159 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨(R u77 Z704 77),Z4916,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1653 96),(R Z6470 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7509,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3647⟩⟩,⟨⟨⟨Z176,Z4026,Z176,Z176⟩,⟨Z1089,Z5067,Z1089,Z1089⟩,⟨Z1996,(R (R Z6836 u25 25) u89 89),Z1996,Z1996⟩,⟨(R Z2864 u54 54),(R (R Z7698 u25 25) u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z326,Z4346,Z326,Z326⟩,⟨(R u96 Z1241 96),Z5353,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,(R Z7016 u116 116),Z2146,Z2146⟩,(R u127 Z3134 127)⟩,⟨⟨(R u11 Z521 11),Z4737,(R u11 Z521 11),(R u11 Z521 11)⟩,⟨(R Z1514 u89 89),Z6086,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2332,Z7215,Z2332,Z2332⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4935,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z6602,Z1797,Z1797⟩,⟨(R u113 Z2514 113),Z7538,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4962,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u98 Z1857 98),Z6729,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2645,(R (R (R Z7582 u25 25) u89 89) u116 116),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z4114,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u118 Z1141 118),Z5200,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2025,Z6903,Z2025,Z2025⟩,⟨Z2973,(R (R Z7727 u25 25) u89 89),Z2973,Z2973⟩⟩,⟨⟨Z378,Z4458,Z378,Z378⟩,⟨(R Z1356 u89 89),Z5422,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u11 Z2207 11),Z7098,(R u11 Z2207 11),(R u11 Z2207 11)⟩,(R u118 Z3193 118)⟩,⟨⟨Z617,Z4779,Z617,Z617⟩,⟨(R u96 Z1560 96),Z6202,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z7262,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3861,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z991,Z4993,Z991,Z991⟩,⟨(R Z1922 u97 97),Z6760,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 Z2770 118),(R Z7622 u116 116),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z267,Z4210,Z267,Z267⟩,⟨Z1186,Z5256,Z1186,Z1186⟩,⟨(R u112 Z2058 112),Z6958,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),Z7801,(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4558,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5883,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2242,(R (R Z7125 u25 25) u89 89),Z2242,Z2242⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u77 Z668 77),Z4880,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u127 (R u96 Z1607 96) 127),(R (R Z6405 u25 25) u89 89),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2406 48),Z7494,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3591⟩⟩,⟨⟨⟨Z154,Z3978,Z154,Z154⟩,⟨(R Z1039 u116 116),Z5031,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z6818 u25 25) u89 89),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2820,Z7659,Z2820,Z2820⟩⟩,⟨⟨Z302,Z4286,Z302,Z302⟩,⟨(R u32 Z1210 32),Z5319,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z6986 u25 25) u89 89) u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3081⟩,⟨⟨Z497,Z4674,Z497,Z497⟩,⟨(R u96 Z1456 96),Z6018,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z7167,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨Z724,Z4923,Z724,Z724⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z6502 u25 25) u89 89),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z7514 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3656⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,⟨Z1095,Z5071,Z1095,Z1095⟩,⟨Z2006,Z6853,Z2006,Z2006⟩,⟨(R u118 Z2870 118),(R (R Z7703 u25 25) u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z334,Z4374,Z334,Z334⟩,⟨(R u96 Z1247 96),Z5358,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2165,Z7032,Z2165,Z2165⟩,Z3141⟩,⟨⟨(R u11 Z530 11),Z4746,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨(R u32 Z1522 32),Z6118,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2336 77),Z7223,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4940,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1808,Z6626,Z1808,Z1808⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z7543,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3827,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z968,Z4970,Z968,Z968⟩,⟨Z1873,(R (R Z6737 u25 25) u89 89),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7587 u25 25) u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,Z5205,Z1154,Z1154⟩,⟨Z2029,Z6909,Z2029,Z2029⟩,⟨Z2985,(R (R Z7731 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z385,Z4478,Z385,Z385⟩,⟨(R u11 Z1368 11),Z5551,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨Z2218,Z7104,Z2218,Z2218⟩,(R u127 Z3250 127)⟩,⟨⟨(R u77 Z651 77),Z4807,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u32 Z1575 32),Z6222,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),Z7269,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3866,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨Z997,Z4997,Z997,Z997⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z6795 u25 25) u89 89),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2780 118),(R (R Z7636 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z281,Z4230,Z281,Z281⟩,⟨Z1192,Z5279,Z1192,Z1192⟩,⟨(R u112 Z2067 112),(R Z6965 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u127 Z3032 127),Z7827,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z459,Z4594,Z459,Z459⟩,⟨(R u32 Z1420 32),Z5954,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2249 48),(R Z7139 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3320⟩,⟨⟨Z689,Z4905,Z689,Z689⟩,⟨(R u96 Z1643 96),Z6422,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),Z7499,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3616⟩⟩,⟨⟨⟨Z160,Z3994,Z160,Z160⟩,⟨Z1044,Z5044,Z1044,Z1044⟩,⟨Z1978,(R Z6823 u116 116),Z1978,Z1978⟩,⟨Z2829,(R Z7667 u116 116),Z2829,Z2829⟩⟩,⟨⟨Z310,Z4302,Z310,Z310⟩,⟨(R u32 Z1218 32),Z5332,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2116,(R (R Z6991 u25 25) u89 89),Z2116,Z2116⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z506 u66 66),Z4694,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1466,Z6046,Z1466,Z1466⟩,⟨Z2295,Z7203,Z2295,Z2295⟩,Z3363⟩,⟨⟨(R u77 Z764 77),Z4927,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1765,(R (R Z6522 u25 25) u89 89),Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R (R Z7519 u25 25) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3666⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4062,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1103,Z5094,Z1103,Z1103⟩,⟨Z2013,(R Z6863 u116 116),Z2013,Z2013⟩,⟨(R u113 Z2924 113),(R (R Z7708 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z346,Z4394,Z346,Z346⟩,⟨(R Z1328 u25 25),Z5373,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u98 Z2171 98),(R (R Z7042 u25 25) u89 89),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3150⟩,⟨⟨(R u11 Z534 11),Z4756,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R u32 Z1532 32),Z6134,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2340 77),Z7231,(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3433⟩,⟨⟨Z883,Z4944,Z883,Z883⟩,⟨(R Z1814 u97 97),Z6706,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2612 113),Z7549,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u50 Z902 50),Z4949,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1827,Z6719,Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R (R Z7567 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4082,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1127,Z5178,Z1127,Z1127⟩,⟨Z2018,Z6879,Z2018,Z2018⟩,⟨(R Z2942 u89 89),(R (R Z7714 u25 25) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z351,Z4426,Z351,Z351⟩,⟨Z1348,Z5379,Z1348,Z1348⟩,⟨(R u98 Z2180 98),Z7083,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R Z3179 u54 54)⟩,⟨⟨(R u11 Z569 11),Z4770,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u96 Z1547 96),Z6162,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),(R (R Z7240 u25 25) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,Z4976,Z980,Z980⟩,⟨(R (R Z1897 u33 33) u53 53),Z6750,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R Z7606 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z249,Z4162,Z249,Z249⟩,⟨Z1162,Z5227,Z1162,Z1162⟩,⟨(R u48 Z2039 48),Z6915,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),(R Z7783 u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z401,Z4498,Z401,Z401⟩,⟨Z1395,Z5693,Z1395,Z1395⟩,⟨Z2232,Z7115,Z2232,Z2232⟩,(R u127 Z3255 127)⟩,⟨⟨(R u77 Z657 77),Z4840,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1600 96),(R (R Z6359 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),(R Z7281 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1017,Z5013,Z1017,Z1017⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6804,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7642 u25 25) u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z293,Z4258,Z293,Z293⟩,⟨Z1198,Z5292,Z1198,Z1198⟩,⟨(R u112 Z2076 112),Z6974,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3049⟩,⟨⟨Z475,Z4614,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5982,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z7150,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3327⟩,⟨⟨Z697,Z4912,Z697,Z697⟩,⟨(R u96 Z1649 96),Z6458,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z7505,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3642⟩⟩,⟨⟨⟨Z165,Z4014,Z165,Z165⟩,⟨Z1070,Z5061,Z1070,Z1070⟩,⟨Z1990,(R (R Z6832 u25 25) u89 89),Z1990,Z1990⟩,⟨Z2836,(R Z7677 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z320,Z4330,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5342,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2134 u97 97),(R Z7010 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u11 Z516 11),Z4734,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u77 Z1506 77),Z6070,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2327,Z7212,Z2327,Z2327⟩,Z3388⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4932,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6578 u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7533 u116 116),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3764,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z934 u66 66) u114 114),Z4958,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1846 98),(R Z6725 u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2641 50),(R (R Z7579 u25 25) u89 89),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨(R Z218 u13 13),Z4098,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u118 Z1137 118),Z5196,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2022,(R (R Z6890 u25 25) u89 89),Z2022,Z2022⟩,⟨Z2962,(R (R (R Z7720 u25 25) u89 89) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z359,Z4442,Z359,Z359⟩,⟨Z1353,Z5397,Z1353,Z1353⟩,⟨Z2203,Z7091,Z2203,Z2203⟩,(R u118 Z3189 118)⟩,⟨⟨(R Z613 u75 75),Z4775,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1557 96),Z6186,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),(R (R Z7245 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3464⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3856,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨Z986,Z4983,Z986,Z986⟩,⟨(R Z1918 u97 97),Z6756,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2726 113),(R Z7619 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z262,Z4190,Z262,Z262⟩,⟨Z1180,Z5252,Z1180,Z1180⟩,⟨(R u48 Z2047 48),Z6951,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3009,(R Z7797 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z406,Z4526,Z406,Z406⟩,⟨(R (R Z1409 u75 75) u89 89),Z5764,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2239 u75 75),(R (R Z7121 u25 25) u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R u77 Z665 77),Z4868,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u96 Z1604 96),(R Z6379 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R (R Z7490 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1036,Z5023,Z1036,Z1036⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z6812 u116 116),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7656,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z298 u66 66),Z4274,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1203 32),Z5300,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6983 u25 25) u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3075⟩,⟨⟨Z481,Z4650,Z481,Z481⟩,⟨(R u96 Z1450 96),Z6002,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z7160 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨(R u77 Z705 77),Z4917,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1655 96),Z6478,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2463 48),Z7510,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3649⟩⟩,⟨⟨⟨Z184,Z4030,Z184,Z184⟩,⟨Z1091,Z5068,Z1091,Z1091⟩,⟨Z2001,(R (R Z6837 u25 25) u89 89),Z2001,Z2001⟩,⟨Z2865,(R (R (R Z7699 u25 25) u89 89) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z329,Z4354,Z329,Z329⟩,⟨(R u96 Z1242 96),Z5355,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2158 u34 34),Z7018,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u127 Z3135 127)⟩,⟨⟨(R u11 Z522 11),Z4742,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1519,Z6098,Z1519,Z1519⟩,⟨Z2333,(R (R Z7216 u25 25) u89 89),Z2333,Z2333⟩,Z3397⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4937,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1798,(R Z6606 u116 116),Z1798,Z1798⟩,⟨(R u113 Z2515 113),Z7539,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z4966,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u98 Z1859 98),Z6731,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2646,(R (R Z7584 u25 25) u89 89),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z5201,Z1142,Z1142⟩,⟨Z2026,Z6904,Z2026,Z2026⟩,⟨Z2978,(R (R Z7728 u25 25) u89 89),Z2978,Z2978⟩⟩,⟨⟨Z379,Z4462,Z379,Z379⟩,⟨(R Z1357 u89 89),Z5473,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u11 Z2208 11),Z7099,(R u11 Z2208 11),(R u11 Z2208 11)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u77 Z647 77),Z4799,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1561 96),Z6206,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z7265,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,Z4994,Z992,Z992⟩,⟨(R Z1923 u97 97),Z6761,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 Z2774 118),Z7627,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z270,Z4214,Z270,Z270⟩,⟨Z1187,Z5262,Z1187,Z1187⟩,⟨(R u112 Z2061 112),Z6959,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u127 Z3026 127),(R Z7804 u116 116),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4566,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1413,Z5903,Z1413,Z1413⟩,⟨(R u48 Z2243 48),(R (R Z7126 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u77 Z669 77),Z4881,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6406 u25 25) u89 89),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2408 48),(R Z7495 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3613⟩⟩,⟨⟨⟨Z156,Z3982,Z156,Z156⟩,⟨(R Z1040 u116 116),Z5033,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6820,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u127 Z2821 127),(R Z7661 u116 116),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z306,Z4290,Z306,Z306⟩,⟨(R u32 Z1212 32),Z5327,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z6988 u25 25) u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3082⟩,⟨⟨Z498,Z4678,Z498,Z498⟩,⟨(R u96 Z1457 96),Z6030,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z7168,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3352⟩,⟨⟨(R u11 Z741 11),Z4924,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z6506 u25 25) u89 89),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),(R (R Z7515 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3660⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4050,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1098,Z5074,Z1098,Z1098⟩,⟨Z2007,Z6856,Z2007,Z2007⟩,⟨Z2876,(R (R Z7704 u25 25) u89 89),Z2876,Z2876⟩⟩,⟨⟨Z335,Z4378,Z335,Z335⟩,⟨Z1250,Z5360,Z1250,Z1250⟩,⟨(R u98 Z2167 98),Z7039,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u127 Z3143 127)⟩,⟨⟨(R u11 Z531 11),Z4747,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1523 32),Z6122,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2337 77),(R (R Z7227 u25 25) u89 89),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3424⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4941,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1809,(R Z6630 u116 116),Z1809,Z1809⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7544,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z4971,Z969,Z969⟩,⟨(R (R Z1892 u33 33) u53 53),Z6739,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7598,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z4138,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1155,Z5213,Z1155,Z1155⟩,⟨Z2030,Z6910,Z2030,Z2030⟩,⟨Z2988,(R (R Z7732 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z386,Z4482,Z386,Z386⟩,⟨(R u11 Z1377 11),Z5562,(R u11 Z1377 11),(R u11 Z1377 11)⟩,⟨Z2223,(R (R Z7107 u25 25) u89 89),Z2223,Z2223⟩,(R u127 Z3251 127)⟩,⟨⟨(R u77 Z652 77),Z4816,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1577 32),Z6226,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R Z7272 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4999,Z999,Z999⟩,⟨(R u98 Z1951 98),Z6798,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z7637 u25 25) u89 89) u116 116),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z282,Z4238,Z282,Z282⟩,⟨Z1193,Z5286,Z1193,Z1193⟩,⟨(R u112 Z2070 112),Z6967,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u127 Z3037 127),Z7830,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z470,Z4598,Z470,Z470⟩,⟨(R u32 Z1425 32),Z5958,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),Z7141,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3321⟩,⟨⟨(R Z692 u13 13),Z4906,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1644 96),(R Z6426 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7500,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3617⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,⟨(R Z1063 u17 17),Z5057,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1981,Z6826,Z1981,Z1981⟩,⟨(R u127 Z2830 127),Z7670,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z315,Z4306,Z315,Z315⟩,⟨(R u32 Z1219 32),Z5334,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,Z7001,Z2121,Z2121⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4702,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R Z1488 u25 25),Z6050,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2307,(R (R Z7204 u25 25) u89 89),Z2307,Z2307⟩,Z3372⟩,⟨⟨(R u77 Z765 77),Z4928,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1770,(R (R Z6526 u25 25) u89 89),Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R (R Z7520 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3668⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4066,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1116,Z5106,Z1116,Z1116⟩,⟨Z2014,Z6865,Z2014,Z2014⟩,⟨(R u113 Z2927 113),(R (R Z7709 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z347,Z4398,Z347,Z347⟩,⟨(R Z1330 u25 25),Z5374,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u98 Z2176 98),Z7045,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3156⟩,⟨⟨(R u11 Z536 11),Z4760,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u32 Z1533 32),Z6138,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2341 77),(R Z7232 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3437⟩,⟨⟨Z894,Z4945,Z894,Z894⟩,⟨(R Z1815 u97 97),Z6713,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2613 113),Z7551,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z920,Z4950,Z920,Z920⟩,⟨Z1828,(R (R Z6720 u25 25) u89 89),Z1828,Z1828⟩,⟨(R Z2626 u116 116),Z7569,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u1 Z206 1),Z4086,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u118 Z1128 118),Z5193,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2019,Z6884,Z2019,Z2019⟩,⟨Z2946,(R (R Z7715 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z352,Z4430,Z352,Z352⟩,⟨Z1349,Z5380,Z1349,Z1349⟩,⟨(R u98 Z2182 98),(R (R Z7084 u25 25) u89 89),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3181⟩,⟨⟨Z591,Z4771,Z591,Z591⟩,⟨(R u96 Z1548 96),Z6166,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),(R (R Z7241 u25 25) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3852,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,Z4977,Z983,Z983⟩,⟨Z1899,Z6751,Z1899,Z1899⟩,⟨(R u113 Z2720 113),(R Z7612 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z258,Z4166,Z258,Z258⟩,⟨Z1164,Z5235,Z1164,Z1164⟩,⟨(R u48 Z2041 48),Z6946,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2997 u114 114),(R Z7786 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z403,Z4502,Z403,Z403⟩,⟨Z1404,Z5695,Z1404,Z1404⟩,⟨Z2236,Z7116,Z2236,Z2236⟩,(R u127 Z3256 127)⟩,⟨⟨(R u77 Z660 77),Z4843,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1601 96),Z6366,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),(R Z7282 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,Z5015,Z1018,Z1018⟩,⟨(R u98 Z1957 98),Z6805,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2787,Z7652,Z2787,Z2787⟩⟩,⟨⟨(R Z294 u66 66),Z4262,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1199,Z5293,Z1199,Z1199⟩,⟨Z2079,(R Z6976 u116 116),Z2079,Z2079⟩,Z3052⟩,⟨⟨Z478,Z4626,Z478,Z478⟩,⟨(R u96 Z1444 96),(R (R Z5986 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R Z7152 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3328⟩,⟨⟨(R u77 Z702 77),Z4913,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1650 96),Z6462,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7506 u116 116),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3644⟩⟩,⟨⟨⟨Z173,Z4018,Z173,Z173⟩,⟨Z1072,Z5064,Z1072,Z1072⟩,⟨Z1993,(R (R (R Z6833 u25 25) u89 89) u116 116),Z1993,Z1993⟩,⟨Z2840,Z7687,Z2840,Z2840⟩⟩,⟨⟨Z322,Z4334,Z322,Z322⟩,⟨(R u96 Z1236 96),Z5344,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2135 u97 97),Z7012,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R (R (R Z3131 u53 53) u57 57) u63 63)⟩,⟨⟨(R u11 Z518 11),Z4735,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u77 Z1508 77),Z6074,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u77 Z2328 77),Z7213,(R u77 Z2328 77),(R u77 Z2328 77)⟩,Z3392⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4933,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6586,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2511 113),Z7535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z4960,Z936,Z936⟩,⟨(R u98 Z1848 98),Z6727,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 Z2642 50),(R (R Z7580 u25 25) u89 89),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨(R u65 Z221 65),Z4106,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1139 118),Z5197,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2023,Z6893,Z2023,Z2023⟩,⟨(R u50 Z2964 50),(R (R (R Z7721 u25 25) u89 89) u116 116),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z360,Z4446,Z360,Z360⟩,⟨(R Z1354 u89 89),Z5403,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u11 Z2204 11),Z7093,(R u11 Z2204 11),(R u11 Z2204 11)⟩,Z3191⟩,⟨⟨(R Z614 u75 75),Z4776,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1558 96),(R (R Z6190 u25 25) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R (R Z7246 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z4985,Z988,Z988⟩,⟨(R Z1919 u97 97),Z6757,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 Z2762 118),(R Z7620 u116 116),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z263,Z4198,Z263,Z263⟩,⟨Z1181,Z5254,Z1181,Z1181⟩,⟨(R u48 Z2048 48),Z6955,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u63 63),Z7799,(R (R (R Z3020 u51 51) u57 57) u63 63),(R (R (R Z3020 u51 51) u57 57) u63 63)⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4530,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5875,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),(R (R (R Z7122 u25 25) u89 89) u116 116),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u77 Z666 77),Z4870,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6390,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2403 48),Z7492,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3575⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,⟨(R Z1037 u116 116),Z5029,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u98 Z1963 98),Z6814,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),Z7657,(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩⟩,⟨⟨(R Z299 u66 66),Z4278,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1206 32),Z5301,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2105 u33 33),(R (R Z6984 u25 25) u89 89),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3077⟩,⟨⟨Z483,Z4662,Z483,Z483⟩,⟨(R u96 Z1451 96),(R Z6006 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z7161 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨(R u77 Z706 77),Z4921,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6486,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2471 48),Z7511,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3651⟩⟩,⟨⟨⟨Z185,Z4034,Z185,Z185⟩,⟨Z1093,Z5069,Z1093,Z1093⟩,⟨Z2002,(R (R Z6838 u25 25) u89 89),Z2002,Z2002⟩,⟨(R Z2866 u54 54),(R (R Z7701 u25 25) u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z332,Z4358,Z332,Z332⟩,⟨(R u96 Z1244 96),Z5356,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2162 u34 34),Z7019,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3137⟩,⟨⟨(R u11 Z524 11),Z4743,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u32 Z1520 32),Z6102,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2334 77),Z7219,(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3399⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4938,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1799,Z6614,Z1799,Z1799⟩,⟨(R u113 Z2517 113),(R Z7540 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4967,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1869 u116 116),Z6734,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2647,(R (R Z7585 u25 25) u89 89),Z2647,Z2647⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z4126,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1148,Z5202,Z1148,Z1148⟩,⟨Z2027,Z6905,Z2027,Z2027⟩,⟨Z2982,(R (R Z7729 u25 25) u89 89),Z2982,Z2982⟩⟩,⟨⟨Z380,Z4470,Z380,Z380⟩,⟨(R Z1358 u89 89),Z5543,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u11 Z2209 11),(R Z7101 u116 116),(R u11 Z2209 11),(R u11 Z2209 11)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u77 Z648 77),Z4801,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1573 32),(R Z6210 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),(R Z7266 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,Z4995,Z993,Z993⟩,⟨Z1924,Z6762,Z1924,Z1924⟩,⟨(R u118 Z2775 118),(R (R Z7634 u25 25) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z276,Z4218,Z276,Z276⟩,⟨Z1190,Z5269,Z1190,Z1190⟩,⟨(R u112 Z2064 112),(R (R Z6960 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z3030 127),(R Z7805 u116 116),(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4574,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1414 32),Z5907,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R (R Z7127 u25 25) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3317⟩,⟨⟨(R u77 Z670 77),Z4890,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u32 Z1639 32),Z6414,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2410 48),Z7497,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3614⟩⟩,⟨⟨⟨Z158,Z3986,Z158,Z158⟩,⟨(R Z1041 u116 116),Z5036,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u118 Z1970 118),Z6821,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u127 Z2822 127),Z7663,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z308,Z4294,Z308,Z308⟩,⟨(R u32 Z1215 32),Z5328,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z6989 u25 25) u89 89),Z2110,Z2110⟩,Z3094⟩,⟨⟨Z501,Z4682,Z501,Z501⟩,⟨(R u96 Z1458 96),Z6034,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z7169,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3353⟩,⟨⟨(R u11 Z742 11),Z4925,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R (R Z6510 u25 25) u89 89) u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),(R (R (R Z7516 u25 25) u89 89) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3663⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4054,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1100,Z5078,Z1100,Z1100⟩,⟨Z2009,(R Z6857 u116 116),Z2009,Z2009⟩,⟨(R (R Z2891 u116 116) u128 128),(R (R Z7705 u25 25) u89 89),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z336,Z4386,Z336,Z336⟩,⟨Z1307,Z5363,Z1307,Z1307⟩,⟨Z2169,Z7040,Z2169,Z2169⟩,(R u127 Z3144 127)⟩,⟨⟨(R u11 Z532 11),Z4751,(R u11 Z532 11),(R u11 Z532 11)⟩,⟨(R u32 Z1530 32),(R (R Z6126 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2338,Z7229,Z2338,Z2338⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4942,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u97 97),Z6642,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z7545,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,Z4972,Z970,Z970⟩,⟨(R Z1893 u33 33),Z6740,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7599 u116 116),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4142,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1159,Z5214,Z1159,Z1159⟩,⟨(R u48 Z2032 48),(R Z6911 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2991,(R Z7770 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z389,Z4486,Z389,Z389⟩,⟨(R u11 Z1379 11),Z5564,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2226,Z7109,Z2226,Z2226⟩,(R u127 Z3252 127)⟩,⟨⟨(R u77 Z653 77),Z4817,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1578 32),Z6350,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z7275,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3869,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z5002,Z1005,Z1005⟩,⟨(R u118 Z1953 118),(R Z6800 u116 116),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z7639 u25 25) u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z287,Z4242,Z287,Z287⟩,⟨Z1195,Z5288,Z1195,Z1195⟩,⟨(R u112 Z2071 112),Z6968,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 Z3038 127),(R Z7837 u116 116),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z471,Z4602,Z471,Z471⟩,⟨(R u32 Z1426 32),Z5962,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z7143,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3323⟩,⟨⟨(R Z693 u13 13),Z4907,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1645 96),Z6434,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R (R Z7501 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3618⟩⟩,⟨⟨⟨Z162,Z4002,Z162,Z162⟩,⟨(R (R Z1065 u17 17) u53 53),Z5058,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1983,Z6828,Z1983,Z1983⟩,⟨(R u127 Z2831 127),(R Z7674 u116 116),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z316,Z4314,Z316,Z316⟩,⟨(R u32 Z1221 32),Z5335,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2130 u97 97),(R Z7003 u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4710,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R Z1489 u13 13) u25 25),Z6054,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z2312,Z7208,Z2312,Z2312⟩,Z3375⟩,⟨⟨(R u77 Z766 77),Z4929,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6530 u25 25) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z7521 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3670⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,⟨(R Z1121 u54 54),Z5107,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2015,Z6866,Z2015,Z2015⟩,⟨(R u113 Z2930 113),(R (R Z7710 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z348,Z4406,Z348,Z348⟩,⟨(R Z1332 u25 25),Z5375,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨(R u98 Z2177 98),(R Z7047 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3158⟩,⟨⟨(R u11 Z538 11),Z4762,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u32 Z1534 32),Z6142,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,Z7234,Z2342,Z2342⟩,Z3452⟩,⟨⟨Z895,Z4946,Z895,Z895⟩,⟨(R Z1817 u97 97),Z6714,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2614 113),(R Z7553 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33437 ok33437)
