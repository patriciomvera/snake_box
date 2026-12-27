import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s20202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855419034664868462636) (lf 57349) (lf 57349)) (node (lf 10994520702001000833034) (lf 1107996569813041226) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16174948553) (lf 9002920925262728740900) (lf 16174948553) (lf 16174948553)) (lf 3219847)) (node (node (lf 900812294115631238) (lf 8855365006862502707272) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16308936851) (lf 93467883945996) (lf 16308936851) (lf 16308936851)) (lf 138003542139091) (lf 3342663)) (node (node (lf 82209907429036952849072140) (lf 88520081440780) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 9224281842053018107918) (lf 12685058205) (lf 12685058205)) (lf 958501) (lf 7600815242275805528080)) (node (node (lf 1302559) (lf 11007172644) (lf 1302559) (lf 1302559)) (node (lf 12101460473106039095304) (lf 7748524306153106620438) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69827109511255) (lf 9372026939125384740892))) (node (node (node (lf 1105927) (lf 9298086850338686091310) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 9076428662987640897544) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564368595) (lf 1098969576328986662) (lf 14564368595) (lf 14564368595)) (lf 3326217)) (node (node (lf 909820592747806859) (lf 8855419052257054507084) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1098981675520925860) (lf 7305676342096147333132) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14832853205) (lf 3342675)) (node (node (lf 46731190542357) (lf 141296773791758) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 14093533204) (lf 12819325087) (lf 12819325087)) (lf 66527500509225) (lf 7896107262643771342864)) (node (node (lf 270353) (lf 16510099574) (lf 270353) (lf 270353)) (node (lf 120410416439435) (lf 108862791794726) (lf 120410416439435) (lf 120410416439435)) (lf 113643749955258445145505848) (lf 9150512888952648220702))) (node (node (node (lf 11208351879) (lf 9371846809433940754486) (lf 11208351879) (lf 11208351879)) (node (lf 11879702695) (lf 93467615510536) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 1107996566927245386) (lf 119311441748167) (lf 119311441748167)) (lf 3359007)) (node (node (lf 774704907479523466) (lf 9372062999808240975958) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8120639543) (lf 747675606019375118) (lf 8120639543) (lf 8120639543)) (lf 6375989279) (lf 3309943)) (node (node (lf 100615985504407) (lf 1318932) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548449) (lf 909835981346619412) (lf 1548449) (lf 1548449)) (lf 139654084739278) (lf 7600770210677578252312)) (node (node (lf 1368103) (lf 1157518573862993958) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 134153707094086) (lf 44535523139655) (lf 44535523139655)) (lf 9372081034555501002938) (lf 9371765736944066543656))) (node (node (node (lf 79790579942186610048679940) (lf 9371873833230728282170) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288702993) (lf 78074720927756) (lf 3288702993) (lf 3288702993)) (lf 8120901657) (lf 3244331)) (node (node (lf 113811198697611) (lf 725157614459142152) (lf 113811198697611) (lf 113811198697611)) (node (lf 16845873339) (lf 137448483930126) (lf 16845873339) (lf 16845873339)) (lf 1827025) (lf 7600743184681767469072)) (node (node (lf 84628054252200188107210772) (lf 141303619682324) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1468216364308684806) (lf 90170020102166) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 2023667) (lf 7526983236581629083676)) (node (node (lf 1384489) (lf 1157540564364312618) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 7305658340891777351716) (lf 14966972559) (lf 14966972559)) (lf 17114816759) (lf 9371909852132142661672)))) (node (node (node (node (lf 155659) (lf 7896026214343152943150) (lf 155659) (lf 155659)) (node (lf 1342104577880973322) (lf 1157559258746617938) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1522263958689046546) (lf 1125990074984235044) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3318163)) (node (node (lf 1006739467) (lf 9150548940839411433544) (lf 1006739467) (lf 1006739467)) (node (lf 133053390700724) (lf 9396092940) (lf 133053390700724) (lf 133053390700724)) (lf 138003676356811) (lf 3539273)) (node (node (lf 7674638256168252850316) (lf 10805673996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 1125977980356329486) (lf 16980091037) (lf 16980091037)) (lf 16577781959) (lf 7600833256674315042832)) (node (node (lf 10551960966121102950414) (lf 11409825834) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 13490512009) (lf 9002956946363166375958) (lf 13490512009) (lf 13490512009)) (lf 1684412239320891446) (lf 7895963155152276619294))) (node (node (node (lf 4764803079) (lf 9150566940944269787182) (lf 4764803079) (lf 4764803079)) (node (lf 11611234445) (lf 639585920856735752) (lf 11611234445) (lf 11611234445)) (node (lf 16443482325) (lf 9002902914162754109482) (lf 16443482325) (lf 16443482325)) (lf 3490065)) (node (node (lf 42332338626565) (lf 9150666037728258162766) (lf 42332338626565) (lf 42332338626565)) (node (lf 65424633159703) (lf 9224137725765430362124) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3440993)) (node (node (lf 83418980840614172431630340) (lf 17248141326) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819226783) (lf 16778215444) (lf 12819226783) (lf 12819226783)) (lf 16980222125) (lf 9150512881256066826256)) (node (node (lf 1319057) (lf 747687708901818404) (lf 1319057) (lf 1319057)) (node (lf 119860593516682) (lf 134151559610406) (lf 119860593516682) (lf 119860593516682)) (lf 1153058410180837560) (lf 9371927861033094037534))) (node (node (node (lf 13356032135) (lf 9298140897932261146678) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 135249057988616) (lf 11745452199) (lf 11745452199)) (lf 118211661586583) (lf 3490079)) (node (node (lf 918828892453732493) (lf 9372026973210245202010) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639157) (lf 78072305057806) (lf 12416639157) (lf 12416639157)) (lf 17114587355) (lf 3449251)) (node (node (lf 118208171532435) (lf 141298384551956) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450145) (lf 1126008766681628692) (lf 1450145) (lf 1450145)) (lf 139653413453998) (lf 7600842268271616311320)) (node (node (lf 1324083581899038726) (lf 945847192018108454) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12322848423588720623630) (lf 13556842570) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 68727732084797) (lf 9150422822457658785832))) (node (node (node (lf 84122371432583) (lf 9371909862027747311674) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879702701) (lf 639588119879991308) (lf 11879702701) (lf 11879702701)) (lf 14564384921) (lf 3391797)) (node (node (lf 7600842263877932630150) (lf 10805641224) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126004373065261226) (lf 9002749776382260445198) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 2105565) (lf 6198808649475800924176)) (node (node (lf 972878685320454294) (lf 10805755926) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 113812943986823) (lf 111060741341206) (lf 113812943986823) (lf 113812943986823)) (lf 2007157) (lf 6420241642551826022428)) (node (node (lf 57727112241161) (lf 1107978977626996778) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465169) (lf 9002758795676143108132) (lf 5436465169) (lf 5436465169)) (lf 17114587327) (lf 9371927866530652176424)))) (node (node (node (node (lf 1204363) (lf 8855274920576303972398) (lf 1204363) (lf 1204363)) (node (lf 837765199746654346) (lf 141303753916520) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118211795902611) (lf 7748524314949199642662) (lf 118211795902611) (lf 118211795902611)) (lf 3449251)) (node (node (lf 5033287691) (lf 9150566955237920948296) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 6125057699778824273932) (lf 1482805) (lf 1482805)) (lf 1126021967399051474) (lf 3342667)) (node (node (lf 1543675923) (lf 747686058225090572) (lf 1543675923) (lf 1543675923)) (node (lf 8523341883) (lf 891795194289242132) (lf 8523341883) (lf 8523341883)) (lf 7584161865) (lf 9297942718657935556624)) (node (node (lf 122606218043535) (lf 13557309514) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663051) (lf 108862657576996) (lf 1663051) (lf 1663051)) (lf 9372063017957968363702) (lf 8043564129339985739806))) (node (node (node (lf 2617434119) (lf 9372062977818008420398) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 74773770174472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65427317907539) (lf 9002956957358282653738) (lf 65427317907539) (lf 65427317907539)) (lf 3277079)) (node (node (lf 42333143932933) (lf 9372026969911710318676) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819292311) (lf 909804097522712588) (lf 12819292311) (lf 12819292311)) (lf 14832738461) (lf 3285391)) (node (node (lf 47830836387863) (lf 765700456868823054) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 765703198936973332) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16913105068) (lf 9298140877041540218896)) (node (node (lf 2751766533) (lf 1157536165915082788) (lf 2751766533) (lf 2751766533)) (node (lf 1679563) (lf 115460130095146) (lf 1679563) (lf 1679563)) (lf 68727731871803) (lf 8043555127638289121320))) (node (node (node (lf 40134925950983) (lf 9372080996614564446262) (lf 40134925950983) (lf 40134925950983)) (node (lf 105015105872015) (lf 6272640657369000624136) (lf 105015105872015) (lf 105015105872015)) (lf 9076798002144061571270) (lf 3309861)) (node (node (lf 43432789811215) (lf 9298276037806919712880) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 675618016410648590) (lf 12416622745) (lf 12416622745)) (lf 14967038111) (lf 3219847)) (node (node (lf 7896026205551489900690) (lf 141300532297748) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 14295867593) (lf 1107996566926999572) (lf 14295867593) (lf 14295867593)) (lf 1974481) (lf 9150422813661565763608)) (node (node (lf 96218610196615) (lf 1098969579348983846) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027448463) (lf 134154512400466) (lf 14027448463) (lf 14027448463)) (lf 16980599029) (lf 8043681228427855724584))) (node (node (node (lf 110511187370119) (lf 9371927876426256826426) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686289) (lf 891789696731086860) (lf 11879686289) (lf 11879686289)) (lf 16711885001) (lf 3473729)) (node (node (lf 1187857) (lf 765700456466169864) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 9002758783581515202574) (lf 4094009373) (lf 4094009373)) (lf 1777825) (lf 6198817656675055681552)) (node (node (lf 10478164998020239958036) (lf 891801246972297238) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1035945575865450695) (lf 7305649325995941199894) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 136905641074869) (lf 9371765730346996776988)) (node (node (lf 92919941079177) (lf 141300532576326) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416017) (lf 7453250307880231714852) (lf 5436416017) (lf 5436416017)) (lf 1056893) (lf 9298275998224501112872)))) (node (node (node (node (lf 2483101701) (lf 8855337970971087274030) (lf 2483101701) (lf 2483101701)) (node (lf 102266259726474) (lf 6051162634893771505672) (lf 102266259726474) (lf 102266259726474)) (node (lf 1089990970819895442) (lf 909818391173873702) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 3383707)) (node (node (lf 13624254603) (lf 9372062992111659581512) (lf 13624254603) (lf 13624254603)) (node (lf 12685058213) (lf 747674510937079820) (lf 12685058213) (lf 12685058213)) (lf 6241869901) (lf 3195219)) (node (node (lf 14161207443) (lf 909815644810723340) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 11140382740) (lf 8523341871) (lf 8523341871)) (lf 7047028777) (lf 7600896307069098344464)) (node (node (lf 1318945) (lf 1319016) (lf 1318945) (lf 1318945)) (node (lf 1486237360290619402) (lf 134151425392676) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 66528440295513) (lf 9371783745845017919518))) (node (node (node (lf 10134560903) (lf 8043618185729653817398) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 675614717875765256) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003799) (lf 1098987168515031110) (lf 65426781003799) (lf 65426781003799)) (lf 3490073)) (node (node (lf 95118293049483) (lf 9298140915524447191126) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015642742935) (lf 1107962482066784268) (lf 105015642742935) (lf 105015642742935)) (lf 8523604059) (lf 3482023)) (node (node (lf 84023517546404981246148614) (lf 945844441963970574) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564833) (lf 891806189405683732) (lf 1564833) (lf 1564833)) (lf 16175128751) (lf 7895909108658213191704)) (node (node (lf 98967590600869) (lf 1157559255659610148) (lf 98967590600869) (lf 98967590600869)) (node (lf 1712333) (lf 137450362978346) (lf 1712333) (lf 1712333)) (lf 140204578857179) (lf 7379517376979811090472))) (node (node (node (lf 22541666230281) (lf 8043699252721969889338) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010555477762724118670) (lf 891787499989942280) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5973401673) (lf 3309863)) (node (node (lf 43433863667727) (lf 1319041) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 108861181181966) (lf 1531963) (lf 1531963)) (lf 1056861) (lf 3383707)) (node (node (lf 1253401) (lf 141301337702420) (lf 1253401) (lf 1253401)) (node (lf 1736908) (lf 134148204068884) (lf 1736908) (lf 1736908)) (lf 16443662547) (lf 9372026936926361485336)) (node (node (lf 819750800968704134) (lf 891806195512819754) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14966972619) (lf 135256305746036) (lf 14966972619) (lf 14966972619)) (lf 9445872513900345000124) (lf 8855364989270316662824))) (node (node (node (lf 110512261177481) (lf 9298276008120105762874) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550856885) (lf 82472767504396) (lf 12550856885) (lf 12550856885)) (lf 67626206978123) (lf 3211591)) (node (node (lf 26939175854089) (lf 88519813693448) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107373) (lf 891790798524825614) (lf 12685107373) (lf 12685107373)) (lf 1990887) (lf 7600770206279531741200)) (node (node (lf 120957017759884) (lf 1157540563022135318) (lf 120957017759884) (lf 120957017759884)) (node (lf 1035945575865442438) (lf 9076545764274534137878) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1117027414004367540) (lf 9371783744745506291740)) (node (node (lf 828759099802173604) (lf 945866983227408458) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14027448465) (lf 891802893152731172) (lf 14027448465) (lf 14027448465)) (lf 2105597) (lf 7527055302971760164908))))) (node (node (node (node (node (lf 155653) (lf 9371927868729675431980) (lf 155653) (lf 155653)) (node (lf 1342104577880981547) (lf 1157560357721391178) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14027399313) (lf 9076707901557701165092) (lf 14027399313) (lf 14027399313)) (lf 3227907)) (node (node (lf 900812294652502150) (lf 9150512912042392404040) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16308986039) (lf 108861046964236) (lf 16308986039) (lf 16308986039)) (lf 138003542139083) (lf 3408201)) (node (node (lf 82209907429036952849072136) (lf 141296639574028) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 945833994053369870) (lf 16980091061) (lf 16980091061)) (lf 2023655) (lf 8043537100045640073232)) (node (node (lf 34636696838159) (lf 17248321572) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101532535098593320968) (lf 909809595080851478) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 69827109511223) (lf 9372080982320913285148))) (node (node (node (lf 1006706695) (lf 9371873826633658515502) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059301) (lf 639585915219591176) (lf 103915460059301) (lf 103915460059301)) (node (lf 14832804051) (lf 1125991174495862822) (lf 14832804051) (lf 14832804051)) (lf 3408145)) (node (node (lf 1155085) (lf 9372081008709192351820) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7453250294686092181516) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 3473751)) (node (node (lf 46732801155093) (lf 725162012908371982) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 851988) (lf 12819292335) (lf 12819292335)) (lf 16980517069) (lf 9150485859658302554128)) (node (node (lf 1319071) (lf 17248993398) (lf 1319071) (lf 1319071)) (node (lf 119860593524939) (lf 111061815083046) (lf 119860593524939) (lf 119860593524939)) (lf 113643749955257345633878072) (lf 9298086841542593069086))) (node (node (node (lf 13355835527) (lf 9371900852629469298742) (lf 13355835527) (lf 13355835527)) (node (lf 11879702671) (lf 111059801817096) (lf 11879702671) (lf 11879702671)) (node (lf 119311441649815) (lf 9076897073632771997770) (lf 119311441649815) (lf 119311441649815)) (lf 3408159)) (node (node (lf 918820095555379338) (lf 9372081014206750490710) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639541) (lf 765690004797292558) (lf 8120639541) (lf 8120639541)) (lf 8523603999) (lf 3342711)) (node (node (lf 118208171548823) (lf 2105364) (lf 118208171548823) (lf 118208171548823)) (node (lf 2105533) (lf 108858631045140) (lf 2105533) (lf 2105533)) (lf 139654084739246) (lf 6346436649659320827928)) (node (node (lf 30239724216359) (lf 891803996489564198) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104534087) (lf 135253218738246) (lf 52232104534087) (lf 52232104534087)) (lf 1144052860663316666) (lf 7379535391378320605224))) (node (node (node (lf 79791760533807327459983364) (lf 8043744288718243676218) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670225) (lf 6051171644292049518604) (lf 3288670225) (lf 3288670225)) (lf 14564384981) (lf 3309867)) (node (node (lf 113811198697607) (lf 1157503178686709768) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819325099) (lf 6125057700878335901710) (lf 12819325099) (lf 12819325099)) (lf 2105567) (lf 7895891089861657165840)) (node (node (lf 84628054252200188107210760) (lf 135250735710228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1468220762355195910) (lf 91269531746326) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16846315731) (lf 7600770212876601507868)) (node (node (lf 22542605918217) (lf 93469293740074) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 7453232293481722200100) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204578889919) (lf 8855419032465845207080)))) (node (node (node (node (lf 1161938600137375748) (lf 9150404811357684154414) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102816082665643) (lf 1108000967859552338) (lf 102816082665643) (lf 102816082665643)) (node (lf 1522266157712302098) (lf 9224471005331995918372) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3326211)) (node (node (lf 2885787659) (lf 9298122893429356281928) (lf 2885787659) (lf 2885787659)) (node (lf 133053122248850) (lf 134149814779916) (lf 133053122248850) (lf 133053122248850)) (lf 138003407855819) (lf 3195211)) (node (node (lf 7674638256168252850312) (lf 17248124940) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9298010295745849426076) (lf 9076897040647423164430) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16577781927) (lf 7527055287578597376016)) (node (node (lf 10551960982613844549654) (lf 17248370730) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 14027399305) (lf 1098960780235964438) (lf 14027399305) (lf 14027399305)) (lf 1684415537855774774) (lf 9150341752166807830558))) (node (node (node (lf 1543626759) (lf 9371927869829187059758) (lf 1543626759) (lf 1543626759)) (node (lf 11879686309) (lf 675614712372822024) (lf 11879686309) (lf 11879686309)) (node (lf 1098999269854716114) (lf 9002920928561263624234) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3522833)) (node (node (lf 24740957921293) (lf 9372026966613175435342) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639143) (lf 7453376395475658784780) (lf 12416639143) (lf 12416639143)) (lf 16980353237) (lf 3473761)) (node (node (lf 1237015) (lf 738678859104550926) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 747687700647411732) (lf 17114325167) (lf 17114325167)) (lf 16913400012) (lf 9298086833846011674640)) (node (node (lf 1351717) (lf 765702107411333156) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 135251071254566) (lf 1679437) (lf 1679437)) (lf 2056315) (lf 9372026940224896368670))) (node (node (node (lf 1122313) (lf 9150666024534118629430) (lf 1122313) (lf 1122313)) (node (lf 105015105904783) (lf 6125057697579801018376) (lf 105015105904783) (lf 105015105904783)) (lf 135804116164759) (lf 3522847)) (node (node (lf 1171471) (lf 9298276025712291807322) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 1125977980355641358) (lf 12416639145) (lf 12416639145)) (lf 14967070879) (lf 3473785)) (node (node (lf 118209782145159) (lf 93469293232148) (lf 118209782145159) (lf 118209782145159)) (node (lf 2105521) (lf 945866977925742612) (lf 2105521) (lf 2105521)) (lf 1657395039200477232) (lf 9371765728147973521432)) (node (node (lf 1324087979945549830) (lf 1157540564095877158) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14027448523) (lf 134153975529546) (lf 14027448523) (lf 14027448523)) (lf 114852675792889672658288700) (lf 9297996775047603634216))) (node (node (node (lf 92918464454791) (lf 8855419042361449857082) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879702697) (lf 675616911396077580) (lf 11879702697) (lf 11879702697)) (lf 14564368585) (lf 3350935)) (node (node (lf 7600842271574581174410) (lf 738678858701897736) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8389107771) (lf 9076536752677232869390) (lf 8389107771) (lf 8389107771)) (lf 1810593) (lf 6420169578360718196752)) (node (node (lf 7969822190145161576584) (lf 17248206870) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 127008023060679) (lf 10067181590) (lf 127008023060679) (lf 127008023060679)) (lf 8389599349) (lf 7527055294175667142684)) (node (node (lf 57727112224777) (lf 1157562554597195818) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965261) (lf 9076545771971115532324) (lf 7583965261) (lf 7583965261)) (lf 9445881521099733975230) (lf 9150666016837537234984)))) (node (node (node (node (lf 9799024774) (lf 9150422825756193669166) (lf 9799024774) (lf 9799024774)) (node (lf 102266259734699) (lf 141304022384744) (lf 102266259734699) (lf 102266259734699)) (node (lf 120410819158163) (lf 891803992664358950) (lf 120410819158163) (lf 120410819158163)) (lf 3482023)) (node (node (lf 5033517067) (lf 9298239987019668127816) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 6272631652368769122316) (lf 64324987297813) (lf 64324987297813)) (lf 1126021967399051466) (lf 3457359)) (node (node (lf 5570207763) (lf 765700456734605324) (lf 5570207763) (lf 5570207763)) (node (lf 4228309039) (lf 82470351585300) (lf 4228309039) (lf 4228309039)) (lf 7584161833) (lf 9371729694952907980816)) (node (node (lf 999903581619609750) (lf 17248632906) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1486237360290627659) (lf 111061680865316) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 9372058511608756486326) (lf 8043618172535514284062))) (node (node (node (lf 4764917767) (lf 9372080992216517935150) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 1098953083653881864) (lf 1433647) (lf 1433647)) (node (lf 52232641470487) (lf 1107978974741200938) (lf 52232641470487) (lf 52232641470487)) (lf 3408153)) (node (node (lf 42334217805837) (lf 9372081013107238862932) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282290327) (lf 9076707888363561631756) (lf 12282290327) (lf 12282290327)) (lf 16980353181) (lf 3375473)) (node (node (lf 47832447000599) (lf 891801246435426318) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 909818389160312852) (lf 1564861) (lf 1564861)) (lf 138554572898476) (lf 9371927853336512643088)) (node (node (lf 3020201989) (lf 1157540563961659428) (lf 3020201989) (lf 3020201989)) (node (lf 13758980237) (lf 11409358890) (lf 13758980237) (lf 13758980237)) (lf 69827243499579) (lf 7379481348182792060968))) (node (node (node (lf 13745036271621) (lf 7896107285733515526202) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819226791) (lf 7453232278088559411208) (lf 12819226791) (lf 12819226791)) (lf 8191327264458147414166) (lf 3211559)) (node (node (lf 43433863553039) (lf 9372063014101892137072) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 90169483231246) (lf 16711622837) (lf 16711622837)) (lf 14966972575) (lf 3391869)) (node (node (lf 7896026202252887867526) (lf 111061479538708) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14228750536) (lf 1126010965704917012) (lf 14228750536) (lf 14228750536)) (lf 1974449) (lf 9371783742546483036184)) (node (node (lf 127004935774343) (lf 1157559255793827878) (lf 127004935774343) (lf 127004935774343)) (node (lf 122609439695047) (lf 16375513192) (lf 122609439695047) (lf 122609439695047)) (lf 16980599005) (lf 9150485872852442087464))) (node (node (node (lf 110512261111943) (lf 9150666026733141884986) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653521) (lf 76972793430028) (lf 11879653521) (lf 11879653521)) (lf 14564270233) (lf 3506497)) (node (node (lf 9346855575561) (lf 1157518571849728008) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 7453250295785603809294) (lf 8389107757) (lf 8389107757)) (lf 2105553) (lf 6346391609265000529936)) (node (node (lf 10478164998020239958028) (lf 1157533965952270358) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 963883583378350214) (lf 7453223278585886048278) (lf 963883583378350214) (lf 963883583378350214)) (lf 139104664330421) (lf 7527109337371195686940)) (node (node (lf 97318121808009) (lf 1157559257941311558) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965201) (lf 7748398213060121411620) (lf 7583965201) (lf 7583965201)) (lf 1056889) (lf 9372062974519473537064)))) (node (node (node (node (lf 1409392645) (lf 9150485876150976970798) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 6124949611188743929864) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113170) (lf 9002920926362240368678) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3178761)) (node (node (lf 11476787339) (lf 9372081006510169096264) (lf 11476787339) (lf 11476787339)) (node (lf 16443154597) (lf 9002758782482003574796) (lf 16443154597) (lf 16443154597)) (lf 6241869853) (lf 3227987)) (node (node (lf 1728659) (lf 88520082128908) (lf 1728659) (lf 1728659)) (node (lf 8523341855) (lf 11408850964) (lf 8523341855) (lf 8523341855)) (lf 66528037642313) (lf 8043618164838932889616)) (node (node (lf 270367) (lf 2105448) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 135250937036836) (lf 120410416455883) (lf 120410416455883)) (lf 66528440295481) (lf 9150485867354883948574))) (node (node (node (lf 11208302727) (lf 9297996782744185028662) (lf 11208302727) (lf 11208302727)) (node (lf 34637770711055) (lf 9002686722688942260232) (lf 34637770711055) (lf 34637770711055)) (node (lf 65427317907479) (lf 945866979402203210) (lf 65427317907479) (lf 65427317907479)) (lf 3375389)) (node (node (lf 112710479093899) (lf 9371927891819419615318) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 675618010907705358) (lf 135801968320663) (lf 135801968320663)) (lf 6376087583) (lf 3506545)) (node (node (lf 84023517546408279781031942) (lf 141296774479886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2105535) (lf 909820588183601172) (lf 2105535) (lf 2105535)) (lf 16174932143) (lf 6198817661073102192664)) (node (node (lf 11544101029) (lf 1125990077601628196) (lf 11544101029) (lf 11544101029)) (node (lf 1810637) (lf 111063962566726) (lf 1810637) (lf 1810637)) (lf 140204578660539) (lf 7896026211044618059816))) (node (node (node (lf 40133852274697) (lf 8043708259921224646714) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450033) (lf 9002902895471056437256) (lf 1450033) (lf 1450033)) (lf 8120901719) (lf 3326247)) (node (node (lf 113811198713999) (lf 93469293944874) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624059232299) (lf 115458251046926) (lf 67624059232299) (lf 67624059232299)) (lf 106390194915959185433296928) (lf 3506559)) (node (node (lf 13745439023113) (lf 10805379092) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 137447141605396) (lf 1630279) (lf 1630279)) (lf 2007283) (lf 9372080980121890029592)) (node (node (lf 1035923583082487942) (lf 1157533967294447658) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893197967) (lf 137455329034356) (lf 13893197967) (lf 13893197967)) (lf 2089087) (lf 9150512894450206359592))) (node (node (node (lf 110512261243017) (lf 9372062984415078187066) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282405011) (lf 6272568601973985820684) (lf 12282405011) (lf 12282405011)) (lf 67626341195851) (lf 3227975)) (node (node (lf 44531361882121) (lf 141296371826696) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 9002902898769591320590) (lf 12685107357) (lf 12685107357)) (lf 1982694) (lf 7895918111459421437968)) (node (node (lf 120958896832669) (lf 141297311350806) (lf 120958896832669) (lf 120958896832669)) (node (lf 1646665) (lf 9224119716864478986262) (lf 1646665) (lf 1646665)) (lf 1135041812513849524) (lf 8043708243428550230044)) (node (node (lf 828759099802173576) (lf 111061479784522) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432137) (lf 9002902910864219226148) (lf 14027432137) (lf 14027432137)) (lf 2105593) (lf 8043618180232095678508))))) (node (node (node (node (node (lf 90119) (lf 9372026947921477763116) (lf 90119) (lf 90119)) (node (lf 1342097980676988938) (lf 1157562556744679498) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1728595) (lf 945846088681275428) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 900812294652559497) (lf 8043744296414825070664) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16308986003) (lf 111060070252556) (lf 16308986003) (lf 16308986003)) (lf 122610245066955) (lf 3424585)) (node (node (lf 82209907429036952849055752) (lf 725162012774154252) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 1098956382189453326) (lf 12684992669) (lf 12684992669)) (lf 1892551) (lf 9150341744470226436112)) (node (node (lf 52228882882575) (lf 11141390374) (lf 52228882882575) (lf 52228882882575)) (node (lf 14027399367) (lf 9002920917566147346454) (lf 14027399367) (lf 14027399367)) (lf 66528440148023) (lf 6346436652957855711262))) (node (node (node (lf 1543577607) (lf 9150548926545760272430) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 6051171642093026263048) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416787) (lf 9224471006431507546150) (lf 16443416787) (lf 16443416787)) (lf 3440913)) (node (node (lf 15944059559947) (lf 9298140911126400680014) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772698647) (lf 9002776796880513089548) (lf 31339772698647) (lf 31339772698647)) (lf 16980353243) (lf 3318163)) (node (node (lf 46732801187861) (lf 1157507577135939598) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292319) (lf 16375513108) (lf 12819292319) (lf 12819292319)) (lf 16980517037) (lf 7600977371862391160848)) (node (node (lf 1319069) (lf 16778535034) (lf 1319069) (lf 1319069)) (node (lf 113263389532298) (lf 115459861659686) (lf 113263389532298) (lf 113263389532298)) (lf 9445854497302812229816) (lf 8043744273325080887326))) (node (node (node (lf 11208417415) (lf 8855401025763917086774) (lf 11208417415) (lf 11208417415)) (node (lf 105015105904807) (lf 9127657480) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609976631495) (lf 1098993765584797778) (lf 122609976631495) (lf 122609976631495)) (lf 3440927)) (node (node (lf 918828891648401546) (lf 9150666044325327929434) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639529) (lf 909805195020632078) (lf 8120639529) (lf 8120639529)) (lf 14967070935) (lf 3408249)) (node (node (lf 118207768879239) (lf 90170758299668) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515681) (lf 1098987168514752532) (lf 1515681) (lf 1515681)) (lf 131956832059566) (lf 6715371531134182948888)) (node (node (lf 10846928735012546469894) (lf 1157533967026012198) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 43435743043599) (lf 137452242026566) (lf 43435743043599) (lf 43435743043599)) (lf 1135045111048782010) (lf 8043618178033072422952))) (node (node (node (lf 79791760605864921497911300) (lf 8855401027962940342330) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 6272532573176966791180) (lf 7583703081) (lf 7583703081)) (lf 14564384969) (lf 3326251)) (node (node (lf 6420178585566483398790) (lf 88519813005320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16845889723) (lf 7305649321597894688782) (lf 16845889723) (lf 16845889723)) (lf 1826977) (lf 8043465042451602014224)) (node (node (lf 84628054252200188107194376) (lf 141303753916436) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468220762757849094) (lf 93468555034646) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 2056435) (lf 7895918118056491204636)) (node (node (lf 57727112241189) (lf 141298653528106) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465225) (lf 7748380198661611896868) (lf 5436465225) (lf 5436465225)) (lf 17114816735) (lf 9150566937645734903848)))) (node (node (node (node (lf 1138823) (lf 7600896323561772761134) (lf 1138823) (lf 1138823)) (node (lf 96218878664843) (lf 1157562557281550418) (lf 96218878664843) (lf 96218878664843)) (node (lf 1522266157846519826) (lf 765703203097755686) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3350935)) (node (node (lf 5033271307) (lf 9371909869724328706120) (lf 5033271307) (lf 5033271307)) (node (lf 133053390684306) (lf 135249326424076) (lf 133053390684306) (lf 133053390684306)) (lf 9224371956933029675210) (lf 3244363)) (node (node (lf 7674638256168252833928) (lf 738678858970333196) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 10066509844) (lf 4228341815) (lf 4228341815)) (lf 15503777959) (lf 7600842263873569800208)) (node (node (lf 10551960982613844549646) (lf 13288874054) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14564270217) (lf 91270471270436) (lf 14564270217) (lf 14564270217)) (lf 135805995245751) (lf 6420241643651337650206))) (node (node (node (lf 2617368583) (lf 9150666020136072118318) (lf 2617368583) (lf 2617368583)) (node (lf 12684992677) (lf 738665108095533064) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 9076707904856236048426) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 42333143965709) (lf 9372062995410194464846) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 891789699013197836) (lf 101717107859607) (lf 101717107859607)) (lf 14832803997) (lf 3514795)) (node (node (lf 17044108140563) (lf 747686058359308302) (lf 17044108140563) (lf 17044108140563)) (node (lf 516145) (lf 765702099425329172) (lf 516145) (lf 516145)) (lf 16913399980) (lf 9371873810140984098832)) (node (node (lf 24741763391493) (lf 1157533966891794468) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027432139) (lf 137450094542886) (lf 14027432139) (lf 14027432139)) (lf 69827377979483) (lf 9372080983420424912926))) (node (node (node (lf 40133315338247) (lf 9372026953419035902006) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819226795) (lf 6272631650169745866760) (lf 12819226795) (lf 12819226795)) (lf 135804653068487) (lf 3178789)) (node (node (lf 17043571204107) (lf 9372063002007264231514) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622839) (lf 7305586271203111387150) (lf 16711622839) (lf 16711622839)) (lf 14967038159) (lf 3506553)) (node (node (lf 6715326495144419672198) (lf 141298653020180) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2105505) (lf 111057654333460) (lf 2105505) (lf 2105505)) (lf 13577380161131920359472) (lf 7600896311467144855576)) (node (node (lf 1324087980348203014) (lf 91270270484518) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 114912858300559) (lf 135253487173706) (lf 114912858300559) (lf 114912858300559)) (lf 14020102025499227422780) (lf 7600959370658021179432))) (node (node (node (lf 110510650499207) (lf 9150566947541339553850) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879702673) (lf 738667307118788620) (lf 11879702673) (lf 11879702673)) (lf 16711885013) (lf 3375425)) (node (node (lf 7600842271574581174406) (lf 747686057956655112) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094074909) (lf 6272640660667535507470) (lf 4094074909) (lf 4094074909)) (lf 1777873) (lf 7600761199080276983824)) (node (node (lf 972878685320454280) (lf 747686058896179222) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 127007083520135) (lf 134150485868566) (lf 127007083520135) (lf 127007083520135)) (lf 68727597867093) (lf 7600842270470639566876)) (node (node (lf 97318121824421) (lf 909835987185123398) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448785) (lf 9224119724561060380708) (lf 5436448785) (lf 5436448785)) (lf 2105473) (lf 9298239969427482083368)))) (node (node (node (node (lf 872488965) (lf 9297996778346138517550) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 1157562559563251828) (lf 95669055742090) (lf 95669055742090)) (node (lf 1089990970954121427) (lf 9002902911963730853926) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3514795)) (node (node (lf 9597722763) (lf 9372026963314640552008) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950966136868) (lf 7453223273088327909388) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 1126020867820241098) (lf 3539279)) (node (node (lf 5570224147) (lf 1157518572118163468) (lf 5570224147) (lf 5570224147)) (node (lf 4228309023) (lf 1098960780235292692) (lf 4228309023) (lf 4228309023)) (lf 8121032777) (lf 8043591143241168617488)) (node (node (lf 999903581619609742) (lf 14094180434) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1486230763086635018) (lf 115459727441956) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 2039929) (lf 9150422816960100646942))) (node (node (node (lf 4765048839) (lf 9372026952319524274228) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 1107960283042840584) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426781003847) (lf 945864780378947654) (lf 65426781003847) (lf 65426781003847)) (lf 3424537)) (node (node (lf 95117487743115) (lf 8855419057754612645974) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388711) (lf 9224281840953506480140) (lf 16577388711) (lf 16577388711)) (lf 1826911) (lf 3408241)) (node (node (lf 47832447049751) (lf 909815644944941070) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564857) (lf 1107976775717404692) (lf 1564857) (lf 1564857)) (lf 17114734823) (lf 9372026932528314974224)) (node (node (lf 10773132750418941878276) (lf 90170758856740) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14832738507) (lf 134151828045866) (lf 14832738507) (lf 14832738507)) (lf 140204713140411) (lf 8855220874082240544808))) (node (node (node (lf 40133315338245) (lf 8855337977568157040698) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745419407) (lf 9002758780282980319240) (lf 11745419407) (lf 11745419407)) (lf 9076798002144061571222) (lf 3227943)) (node (node (lf 43432789794827) (lf 9372081028500401651824) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416524441) (lf 91268994875406) (lf 12416524441) (lf 12416524441)) (lf 778329) (lf 3416479)) (node (node (lf 7896026205551489900678) (lf 141300800765972) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1671368) (lf 115455700910100) (lf 1671368) (lf 1671368)) (lf 16577896691) (lf 9371873814539030609944)) (node (node (lf 100617059360903) (lf 1107976778603741222) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893198023) (lf 16509747304) (lf 13893198023) (lf 13893198023)) (lf 16980598973) (lf 9298059825442386935848))) (node (node (node (lf 92919001391241) (lf 9298239979323086733370) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686377) (lf 1098955282677137420) (lf 16174686377) (lf 16174686377)) (lf 1794139) (lf 3547567)) (node (node (lf 26939175854093) (lf 891801246032773128) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107741) (lf 765690008958222350) (lf 8389107741) (lf 8389107741)) (lf 1712289) (lf 7379409277394614468624)) (node (node (lf 85837127663781805736230924) (lf 909815645481811990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177416278150) (lf 7305658333195195957270) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1135043461982863572) (lf 8043618171436002656284)) (node (node (lf 101716168319113) (lf 1157560357452955718) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027448525) (lf 9002776810074652622884) (lf 14027448525) (lf 14027448525)) (lf 1056881) (lf 9372080988917983051816)))) (node (node (node (node (lf 2483134469) (lf 7600977388355065577518) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 630578721601978376) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 9076707902657212792870) (lf 1744981) (lf 1744981)) (lf 3211529)) (node (node (lf 13624270987) (lf 8043708269816829296716) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 9076545758776975998988) (lf 134702591025317) (lf 134702591025317)) (lf 6241755165) (lf 3277139)) (node (node (lf 15944596496403) (lf 141296640262156) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819325111) (lf 13288128532) (lf 12819325111) (lf 12819325111)) (lf 66528037642281) (lf 9297996761853464100880)) (node (node (lf 270365) (lf 16375881844) (lf 270365) (lf 270365)) (node (lf 113813212455051) (lf 137449960325156) (lf 113813212455051) (lf 113813212455051)) (lf 113643749955258445950943288) (lf 7600977379558972555294))) (node (node (node (lf 13355786375) (lf 8855337975369133785142) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510375) (lf 90169080578056) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426780905495) (lf 9002956974950468698186) (lf 65426780905495) (lf 65426780905495)) (lf 3391773)) (node (node (lf 112711552868493) (lf 9150666042126304673878) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651826838) (lf 9529622542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6376054815) (lf 3252619)) (node (node (lf 100615582834835) (lf 1157562552718147598) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548473) (lf 1098971775351734292) (lf 1548473) (lf 1548473)) (lf 17114652847) (lf 6420178589958019465240)) (node (node (lf 12080971941) (lf 1157562554194542628) (lf 12080971941) (lf 12080971941)) (node (lf 1679501) (lf 115462009143366) (lf 1679501) (lf 1679501)) (lf 1144052860663513306) (lf 8855256902879259574312))) (node (node (node (lf 40134926016521) (lf 8855364999165921312826) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719405) (lf 1098953083654569992) (lf 3288719405) (lf 3288719405)) (lf 8120901717) (lf 3162411)) (node (node (lf 96217938911371) (lf 725156514947497992) (lf 96217938911371) (lf 96217938911371)) (node (lf 67624193450027) (lf 9530310670) (lf 67624193450027) (lf 67624193450027)) (lf 1827037) (lf 5829855753602429288464)) (node (node (lf 48929945346069) (lf 17247830036) (lf 48929945346069) (lf 48929945346069)) (node (lf 47834058006599) (lf 1108019656671526932) (lf 47834058006599) (lf 47834058006599)) (lf 16846348531) (lf 6346391615862070296604)) (node (node (lf 1035927981128999046) (lf 909820594022334506) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14966972615) (lf 137455463252086) (lf 14966972615) (lf 14966972615)) (lf 69827243728959) (lf 8855401018067335692328))) (node (node (node (lf 756688309946753158) (lf 9372080998813587701818) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12550840467) (lf 90169349013516) (lf 12550840467) (lf 12550840467)) (lf 67626072694859) (lf 3260743)) (node (node (lf 82208726765350394861289480) (lf 725157614727577612) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091067) (lf 7748542316153569624078) (lf 16980091067) (lf 16980091067)) (lf 958569) (lf 6346436645261274316816)) (node (node (lf 990895282853224588) (lf 1157560354231730198) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 44535120453641) (lf 7453250300183650320406) (lf 44535120453641) (lf 44535120453641)) (lf 1135043461982617780) (lf 9371909845535072895004)) (node (node (lf 828759099802157192) (lf 141300801011786) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 16174948557) (lf 7748542328248197529636) (lf 16174948557) (lf 16174948557)) (lf 2105585) (lf 9371783753541599313964))))) (node (node (node (node (node (lf 155655) (lf 9372080991117006307372) (lf 155655) (lf 155655)) (node (lf 1342104577746755594) (lf 141301337882706) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1522266157846528083) (lf 9002956954059747770404) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3293443)) (node (node (lf 1138699) (lf 8855401035659521736776) (lf 1138699) (lf 1138699)) (node (lf 102266796671122) (lf 115458116829196) (lf 102266796671122) (lf 102266796671122)) (lf 138003676356819) (lf 3457353)) (node (node (lf 79724190736521) (lf 1157507577001721868) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 1107963581578412046) (lf 16980091053) (lf 16980091053)) (lf 1892519) (lf 6420241635954756255760)) (node (node (lf 10551816850933027094542) (lf 17248337958) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 14564270279) (lf 945838392099880982) (lf 14564270279) (lf 14564270279)) (lf 69826975031351) (lf 6715371534432717832222))) (node (node (node (lf 2617319431) (lf 9371909855430677545006) (lf 2617319431) (lf 2617319431)) (node (lf 11611234469) (lf 7305550239107557474312) (lf 11611234469) (lf 11611234469)) (node (lf 16443449557) (lf 891806191687614506) (lf 16443449557) (lf 16443449557)) (lf 3457297)) (node (node (lf 15944059559941) (lf 9371927887421373104206) (lf 15944059559941) (lf 15944059559941)) (node (lf 34638307581975) (lf 9076563773175485513740) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3408225)) (node (node (lf 83418980732527781374738436) (lf 10805690382) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114325175) (lf 16509747220) (lf 17114325175) (lf 17114325175)) (lf 16174915757) (lf 8043708236831480463376)) (node (node (lf 1319065) (lf 17249026170) (lf 1319065) (lf 1319065)) (node (lf 119860459298954) (lf 11140923430) (lf 119860459298954) (lf 119860459298954)) (lf 1153058410315055288) (lf 9298140884738121613342))) (node (node (node (lf 13355901063) (lf 9150548930943806783542) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 134149546344456) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609976631447) (lf 1126015363751673938) (lf 122609976631447) (lf 122609976631447)) (lf 3473695)) (node (node (lf 918828892453707914) (lf 9298239996915272777818) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639513) (lf 945833992576466958) (lf 8120639513) (lf 8120639513)) (lf 14967070927) (lf 3424633)) (node (node (lf 118209782161559) (lf 91270269943828) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105529) (lf 1107994367903711252) (lf 2105529) (lf 2105529)) (lf 139654084542638) (lf 7895963151853741735960)) (node (node (lf 1324087980348211239) (lf 909818394999078950) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12322848423588720623686) (lf 115462277578826) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 1144052310303523002) (lf 8855274917277769089064))) (node (node (node (lf 79791760605869319544422404) (lf 9298122885732774887482) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703057) (lf 7453124193896525578252) (lf 7583703057) (lf 7583703057)) (lf 16711885015) (lf 3391789)) (node (node (lf 7600770206283894702214) (lf 141296371138568) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16845856939) (lf 738668411193950222) (lf 16845856939) (lf 16845856939)) (lf 1810641) (lf 5829873768000938803216)) (node (node (lf 828750302635278472) (lf 141304022384660) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 118211393167559) (lf 108861718052886) (lf 118211393167559) (lf 118211393167559)) (lf 1990867) (lf 6346436651858344083484)) (node (node (lf 26940786663433) (lf 1157559256062263338) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965263) (lf 747687705076613156) (lf 7583965263) (lf 7583965263)) (lf 17114816703) (lf 9298140890235679752232)))) (node (node (node (node (lf 1204359) (lf 8043618181331607306286) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 141303619682408) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953392339) (lf 9076563787469136674854) (lf 120410953392339) (lf 120410953392339)) (lf 3416479)) (node (node (lf 2885804043) (lf 8855419050058031251528) (lf 2885804043) (lf 2885804043)) (node (lf 133053390700690) (lf 137448349712396) (lf 133053390700690) (lf 133053390700690)) (lf 999920078253867210) (lf 3293515)) (node (node (lf 1204243) (lf 1157515273583230988) (lf 1204243) (lf 1204243)) (node (lf 4228341791) (lf 765694402843820052) (lf 4228341791) (lf 4228341791)) (lf 8121098345) (lf 7895990169053459496976)) (node (node (lf 86441664369572614550765582) (lf 17248600134) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 972891882211819656) (lf 93469494558756) (lf 972891882211819656) (lf 972891882211819656)) (lf 135805189939383) (lf 7600842271570151194654))) (node (node (node (lf 4764852231) (lf 9372026949020989390894) (lf 4764852231) (lf 4764852231)) (node (lf 11611185293) (lf 891787497707831304) (lf 11611185293) (lf 11611185293)) (node (lf 48934106587159) (lf 945849387216158762) (lf 48934106587159) (lf 48934106587159)) (lf 3211543)) (node (node (lf 42334217707533) (lf 9372081009808703979598) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292327) (lf 9002902897670079692812) (lf 12819292327) (lf 12819292327)) (lf 16980353229) (lf 3539297)) (node (node (lf 30238650343447) (lf 1157516373229092878) (lf 30238650343447) (lf 30238650343447)) (node (lf 466993) (lf 909817289648668692) (lf 466993) (lf 466993)) (lf 16107798700) (lf 8043735258429244735504)) (node (node (lf 3020234789) (lf 909817295487451172) (lf 3020234789) (lf 3020234789)) (node (lf 14832738507) (lf 108863060230186) (lf 14832738507) (lf 14832738507)) (lf 69827377979451) (lf 6420241649148895789096))) (node (node (node (lf 40133852209159) (lf 9372062982216054931510) (lf 40133852209159) (lf 40133852209159)) (node (lf 11745452175) (lf 7453223270889304653832) (lf 11745452175) (lf 11745452175)) (lf 122609976533143) (lf 3195173)) (node (node (lf 25840603766799) (lf 9372081016405773746266) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 7453160223793056235534) (lf 12416622761) (lf 12416622761)) (lf 17114587351) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 108862456250388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9445588753034933305504) (lf 1098989367538040852) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13577380161131920359472) (lf 8855274908481676066840)) (node (node (lf 100617059377319) (lf 141298385092646) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448519) (lf 14093713490) (lf 14027448519) (lf 14027448519)) (lf 14020102025498824769596) (lf 7896107275837910876200))) (node (node (node (lf 92919001325703) (lf 9298140900131284402234) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686313) (lf 765688905285664780) (lf 11879686313) (lf 11879686313)) (lf 14564368537) (lf 3408193)) (node (node (lf 7600842271574514024582) (lf 1157516372826439688) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389107765) (lf 747675610448707598) (lf 8389107765) (lf 8389107765)) (lf 2105561) (lf 8043483056850111528976)) (node (node (lf 51131384569877) (lf 765700457405693974) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 135249997512726) (lf 127008023109831) (lf 127008023109831)) (lf 68727597867061) (lf 7896026204447548293148)) (node (node (lf 101716168335525) (lf 1157540566243360838) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965257) (lf 7305676355290286866468) (lf 7583965257) (lf 7583965257)) (lf 1056895) (lf 9372026945722454507560)))) (node (node (node (node (lf 1409359877) (lf 9371783754641110941742) (lf 1409359877) (lf 1409359877)) (node (lf 102266125508746) (lf 5534653800828964536328) (lf 102266125508746) (lf 102266125508746)) (node (lf 1089988771796639890) (lf 9076689888258703278118) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 3547567)) (node (node (lf 11476770955) (lf 9298276015816687157320) (lf 11476770955) (lf 11476770955)) (node (lf 12416622757) (lf 6272640659568023879692) (lf 12416622757) (lf 12416622757)) (lf 1126021967331868874) (lf 3162451)) (node (node (lf 1237139) (lf 891801246301208588) (lf 1237139) (lf 1237139)) (node (lf 4228243487) (lf 11006148628) (lf 4228243487) (lf 4228243487)) (lf 8121032745) (lf 7896026197850478526480)) (node (node (lf 8191210140627843072142) (lf 17248698450) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486237360156401674) (lf 11006705700) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 66528440393833) (lf 9297996769550045495326))) (node (node (node (lf 9597689991) (lf 9372080995515052818484) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743847) (lf 7305586267904576503816) (lf 34637770743847) (lf 34637770743847)) (node (lf 47834326425623) (lf 9002956972751445442630) (lf 47834326425623) (lf 47834326425623)) (lf 3473689)) (node (node (lf 112709673787531) (lf 9150566962934502342742) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577388695) (lf 1098955282677825548) (lf 16577388695) (lf 16577388695)) (lf 6376087639) (lf 3457393)) (node (node (lf 84023517438318590189256710) (lf 1157536164438687758) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564849) (lf 1125991174495322132) (lf 1564849) (lf 1564849)) (lf 16175128783) (lf 9372080975723843518480)) (node (node (lf 99517413531813) (lf 141298250874916) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980237) (lf 135251339690026) (lf 13758980237) (lf 13758980237)) (lf 139105067032763) (lf 9150368779262130241576))) (node (node (node (lf 40133852209157) (lf 9150485882748046737466) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226767) (lf 9002776794681489833992) (lf 12819226767) (lf 12819226767)) (lf 9076798002144061472918) (lf 3260711)) (node (node (lf 43433863536651) (lf 9372081032898448162936) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622825) (lf 93468018163726) (lf 16711622825) (lf 16711622825)) (lf 761937) (lf 3506557)) (node (node (lf 7896026205551422750854) (lf 115459526115348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1736904) (lf 1098993765584617492) (lf 1736904) (lf 1736904)) (lf 16846332147) (lf 9298140881439586730008)) (node (node (lf 127005875364007) (lf 1157562554328760358) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 16778215528) (lf 113813078204559) (lf 113813078204559)) (lf 16980549821) (lf 9371846801737359360040))) (node (node (node (lf 110511187435657) (lf 9372026955618059157562) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 1107962482066096140) (lf 16174686353) (lf 16174686353)) (lf 67626206978131) (lf 3162439)) (node (node (lf 44531361898509) (lf 909815644542287880) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685107381) (lf 7748524301755060109326) (lf 12685107381) (lf 12685107381)) (lf 9445732885817342951584) (lf 7526983229984559317008)) (node (node (lf 103364831715468) (lf 945844442500841494) (lf 103364831715468) (lf 103364831715468)) (node (lf 1035945575462789254) (lf 7748380190965030502422) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1135043461982863540) (lf 9297996768450533867548)) (node (node (lf 6789194545579406164104) (lf 1157562556476244038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027448521) (lf 9224137738959569895460) (lf 14027448521) (lf 14027448521)) (lf 2105599) (lf 6862972516317008347180)))) (node (node (node (node (lf 2483200005) (lf 8855364992568851546158) (lf 2483200005) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 9002641686692668473352) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 64327135158293) (lf 9076743931454231822374) (lf 64327135158293) (lf 64327135158293)) (lf 3293449)) (node (node (lf 13624500363) (lf 9371909871923351961676) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460773) (lf 9224119711366920847372) (lf 134702859460773) (lf 134702859460773)) (lf 8389369885) (lf 3293523)) (node (node (lf 29139004497941) (lf 88520215658510) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325103) (lf 13556596756) (lf 12819325103) (lf 12819325103)) (lf 62129453998121) (lf 9371783738148436525072)) (node (node (lf 270361) (lf 17248977012) (lf 270361) (lf 270361)) (node (lf 120410282221707) (lf 93469628776486) (lf 120410282221707) (lf 120410282221707)) (lf 113643749955258445950812216) (lf 8855364983772758523934))) (node (node (node (lf 10134610055) (lf 9150485880549023481910) (lf 10134610055) (lf 10134610055)) (node (lf 11879702699) (lf 91268592222216) (lf 11879702699) (lf 11879702699)) (node (lf 103366625961301253300994070) (lf 1098989367538286666) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3490077)) (node (node (lf 112711552966797) (lf 9372026971011221946454) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825655861) (lf 738668406630416398) (lf 3825655861) (lf 3825655861)) (lf 8523604047) (lf 3277175)) (node (node (lf 118207768879251) (lf 88520752545812) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548465) (lf 1125993373518610452) (lf 1548465) (lf 1548465)) (lf 15503843503) (lf 7379409281792660979736)) (node (node (lf 12081004709) (lf 765703206922960934) (lf 12081004709) (lf 12081004709)) (node (lf 1695823) (lf 13288407110) (lf 1695823) (lf 1695823)) (lf 1144052860663513274) (lf 9150404808059149271080))) (node (node (node (lf 40134926082057) (lf 9150512904345811009594) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 639588114242846732) (lf 3288719377) (lf 3288719377)) (lf 8120901705) (lf 3195179)) (node (node (lf 113810124955787) (lf 1157502079175065608) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685107371) (lf 134149948997646) (lf 12685107371) (lf 12685107371)) (lf 1827033) (lf 6198790635077291409424)) (node (node (lf 31337759285257) (lf 134151224066068) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027664488512367419398) (lf 1126034055449444372) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16577880275) (lf 7379409283991684235292)) (node (node (lf 1035927981531652230) (lf 945849391041364010) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165199) (lf 6272640672762163413028) (lf 13893165199) (lf 13893165199)) (lf 14093889002893308837950) (lf 9150548923247225389096))) (node (node (node (lf 900803498022609030) (lf 7896134315027861192776) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16308986037) (lf 91268860657676) (lf 16308986037) (lf 16308986037)) (lf 121510733439179) (lf 3293511)) (node (node (lf 82209907356971112272592904) (lf 1157503178955145228) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058221) (lf 909805197034340366) (lf 12685058221) (lf 12685058221)) (lf 860197) (lf 6420223621556246741008)) (node (node (lf 990895282853224588) (lf 1157562553255018518) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 57729259986953) (lf 9002776802378071228438) (lf 57729259986953) (lf 57729259986953)) (lf 2023543) (lf 8855419025868775440412)) (node (node (lf 1400875) (lf 1157559258209747018) (lf 1400875) (lf 1400875)) (node (lf 14027432081) (lf 909817291662245924) (lf 14027432081) (lf 14027432081)) (lf 3195139) (lf 8043708252224643252268))))))
set_option maxRecDepth 524288 in
private def p20202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc3c2d582e910ed353e2fc85f70bfa235417a849f033a17b427484e3062a05cc31d863f0c32185432086d70316172c25d85ab092623224c7c5f70bfa0d3468a85f911aa17ec46984ef09d2138c2b4856d116210ac2b3898f02ae106c15984931a9b18044c3498f8bee17f427984e308920f8c455892913260f144c740b98bf217f405c4d4b9a6e266a6a4c34d068e13bc0b440bb8f0202e605d80b90a651f0604e87c080bb147c02e4d398bfa17dc28382550a8505d617a817485df15bc1774d378bfa17dc69b851b1a7134de2fe85f71a6e2252671c34b068e338a678c51d19e1351e2fe85f90a59351604a8d148c27184c31346b38d661b6636c86409a87004c01b838e9a8311f44c94d3f82ca21340ba4d3d83e206f269dc10d0e6934e629087ee9a6f14743eb405d80ba23ea69ac05b11f534c62c288be9a5b17f42fd85f711a61d643f788950a42017c47d4cf180b223ea65ac03f02153246279834d0696032406380950215214627984ef06960d1c0398cf0909f31b4118484d8c7a1b5431948438c261ada420c5a30d0f0e0c36586b90d0d1f0602080128ee30d2c1a38cb48e9713bc1a6834702d234a42a7c11700250cbe08b8c8c817f17dc2fd884f0bfa17e42958d31017d0bbe17785ce817f34b42fe85f90a5614b42fb84e9069a0d0c421832f017e1dc2197cc910bee17ec42785fd109a17e442885ed09de0d341a3849f05ea173c69a86d3065e0b14163860f0f821d2c35a816d0a9e01ec1f78840908717dc2fd884f0bf2214427784e90ad215b421588429a6b0bd424f85a30b9e1b14699c6d50da534c622e845f10860d444204d2d8bf217ec6968d2f8ab23172696c5f70bf6213c2fc8c9110a215ac5074c918bee17ec42785fd192125964b2859712b934ae2d889a69a5313bc1a6834702d200e40b64d278136004a692c091072931b62ad8c6c9a47103434ec00b0d3a1ac43024d21891e16f268fc5030a8132962fe85f90bee150427c85be8d9f14141bc461b8d9e186a32dc65b194a0d8a68ec04706f1346e23e840a9a3317f42fc852a832b0c840ca45f384de338a25bc5f308b612dc26d4d178bee150a68ac33b09c60652689c22f0375344600882169a1f0c0468644ad86020694256817a9a1b06940bd4d0b81a6034439e4d098aae13ea683c67906c53416235842a99ef0fdc2638cff19ee13dc1cd8d0388d60d62680c4e309ca0d3a67fc4a109460d6267ec39b07c51d063a080cf0e9133ee337833099f313f45444cf787ee13dc1c383e299eb0da40094cf387660f8a05fc0bf02f918be368862e99e307ec024838e99df11c42d34ced848a0862675c2e50aca0abc1444ce985ca0abc673c565051d339614c81be921f09bc17f81b7121e24341a749bd84de0bfc0db8230937726ec4de834e99c706dc0fe4cdf88de337a670c50d09f5059e0d3816699bf11cc1ab4949928e25241a74cdd8346069c39d49c1937e27041a74cdb8092004a66cc1ef03791af635e862e99af0eac1cb4c6b872a31ac1034cd58a0e325a669c1a702d5334635e8652999f1a3434d4ccd87620e92665cc9b0819332628284fa88671584663442f886610bc26d4cc78a0613ea2f7c2e70431177e2f785de998b1b5431e4cc38bea1534338c3310d6e1ae43384cc1845e06fa65fc097044a030265dc56109f532c66358c6e995702641d980c298e331cc32f47c98cae18c635886308f8f13a4271811b09211f0e279834d069602f4084467f8bfa17ec3e487c30a361f1a300c5650c0213ea306c6a50cfd182663582088c0315944cd860103ca31c2300c503134632c465585f90bee15942de85fd0c12264c2458997086a183432f86010ca619e40e48cbb06c9183628189a30bf217dc2b285bd0c12264c2458997196210d42df82e7131632ac16c84750bfa32f449483db0a8e08cc10481c90012196c206860d0d4132f60478239041118262fc85f70aca16fc173898b19560b642de84750bfa024c3044c71930631b427e899e8c1331c42fe85f70cbe198c30086090ca61a3c0e48399197708cc1df8546997300dc0734cb7871e0d5a65ac013006e07ea64ec5fd0bf63272332c60d0cc932ce27e8a08996314144c74caf8cc632b600586078c12181a655c565006a32ac28289f109fa27cc63684ff135932ae01a85f90bee15942df82e7038217f41a5833b0a82150c12c83df131d318663083609953183432d4ca78cb60d94652c60d0d01328e205841d06b1212e2fe85fb0a3e14844254ca1881a327e64d8364993b147c29088bc993719e435ec6d10d311a3635e868c9933267c27e899a992f159427d4c9587660d62649c3b30a5532062fe85f9190118b6367862c9923143c4264c8f871e323601c8012991700e40fd4c898d4a1a7a643c39b06b13216105852c99071ac434e4c81844e14b263fc035039531f62fe85f9076214aa63dc07303f531e6009820f037d1936367864c98ef002c34686bd0c0531d6036810a98e7313c0e44c71840e086c29648318b0e20c2637c093072d31b62fd85f9053615da635c66318d31a943474c67937207945074c658732318e1b28c6198a61a2a62fc21b04093176212857498b7045c62cc03f0025315e04a801298ab198c1044c538da219e2330c6bd0cc1314632f8c4f8da2194a626c5fd0bee09242a14c4b806a0732624c50b0b21) (ReplayFast.packedGroup 6 0x21dc41780dd032903e61a6834709de05b402585f70bf617f4469845b0d4e188c2fc88d5093e06742f6807b112a0fc426d8103097a032c68a87aa81eb01ac2fe85f704c6098412f87ef100a20bc4de820d0e9502ee2fb85fd0cde17e446a82f5033a17ec46985ed028604fc0a381450f5602fc1608315066217dc2fe80b9106a190c0ce806b09e60d341a580bb0e6a04240658186817701ac2fe85f704c6098412f87ef100a20bc4de820d002502e633786430c6617e42fb85fd11aa0bd40ce806b0bf6234c2f684f3069a0d2c16180b90eb202ec26a845b08be22fc44a8d490286051c3d580bf062a0cc40c780cb02121cd407c85fd0bee13bc1a3832d04c603d43f7818f00f61eac0a18cd281f317dc2fe85fb11a602ec22f889508b622fc26a863301721d64161866f0c8617e446a82f5033a01ac2f689070286051c3d580bf062a0cc40c7826301f21fbc03d88de817717dc2fe85fb11a618cc05c8759058617e446a856f05221b14311819d0bda13bc1a683470b3e168c05d812502da34a40b488b1009604f4009817503121cd40e980ff0209074e2fe85f707e2074668c8351112903fe025806b0bfa17dc1a583430676098c130825f0fde2014417807b041a225411883f11a7a03fc0658258831301d403b8d3682eb0d341a385f70bfa17ec469863301721d642778169058617e446a856f0bda1b142cf866f0c860bd40ce806b09e60d2c07b88bf0286051c3d580bf062a061c19880cb01ea05d207bc6a70c8617e42fb85fd11aa127c0ce806b0bf6234c2f684f3069a0d2c2c280bf02821eac25e84db0312032c07b817582121cd209ec5f70bf617f409e88d2817717dc2fd85fd11a60b0c2fc88d50ade17b4362859f0b4618cc05c8759052202ec4b0413d827e04f445f8585017d02ee2fc85fb0afa0d341a384ef02da012c2bf86a70d0617dc2fe88d5093e067446985ed09c610944ac8d1906a2225469b80750e6a0fc426d838108620d6c22888be81730b0c0ce8461023e0582035c5f90bee17f446a85fb11a6028c05c8759033e118416381d3106a01ac0ba806d89d20d341a1817a80d717f42fb80b90eb207443d58131117e04ac2fc81d3106a01b403584ef09c6164422a811b002602ec08f894283a717dc2fe81d10f5601b403585fb11a602e43ac82c708c2028c2fc88d509de13a4271834d068616443208c6d0ab6074c00980950c2a05ec3c0849f05ea184409088b105e604ac098812f117e02fc22a840f04f223242e08d2b10ed0bce2fb85fd068613a41a6806b01721d6403685910c82074c009817b0f0202642b481d10f56028c6a780bf056625aa0e9c117023609ec0e982f3017d19064cf806d0b2217dc2fe85fb11a618d64cd8597134518664b289608b2317ec2fb850b056a15842c846158bfa17dc279834d06960d1c02581fd02161fbc02c87348c23067c69f42f38bee17ec2fe88d309de138c4be84551a61087e2fd85f91a5d074603581d10026138c1a6833b022e064a0bac781093e047c0ba884d02c107461a68d4480db01ac036854f0bfa17e42fb834d06960cec04b809503a2096468a882f0f56033c39a80b7016a14ca036c5f70bfa02e43ac896b00da074403580130bf223542fd88d309d20d341a181d3106a15bc10f8961023e05ec3c0421f817225ac2fb85fd0eb201b40e8806b0026074c2fd85f90aee17f42fb84ef09c60d1c19d85550ab20af422a861883a717f42fb84e3069a0cec13d80bf032604bc3d541d18bf217dc2fe88d509d2138c1a1833b012e025404c892f0c020ba4249893d10ee16c4464406d92d601ac2fb85fd01721d64271834d0676032c0cb87ab025e02fc0e88013012e262c036898683a317f42fb84e9069a0d0c13d883502f6250c08f878081fb17f42fb85050a8501b62fe85f706960cec065823904b220ba035c0fd0172263c2fb85fb0bfa234c279834d0696042c036806b1a9503f62fb85fd0e6a03f40e88073112a0fc4271803706760d3401c81970f5600ec01e804b01721d641a5834703f2074c12c882f019e087c49285030c81087e2fe85f703a200ec1a5833b006e1cd402580fd00e622541f8834703f2074c12c8d1683a706ac2fb85fd01721d640cf80a30bf223540ff8225100a0bcc130821f020a199c36a862283a303f42fe834b068e07ec0e881d31a2d172e2fb854081fb17dc2fe8735001e003405c8759033e028c3f7805904c6172c69686350c22189408280fd07d2032c4558cf50c2918d602c85f70bf617f446982c708c2067c27984ef0c6a058c095838f001e00342fe85f709c60d3419d8cf5008622ac471819701a21eaa2e5c5f70bfa1cd43f7826301721d6402c800d0bf6234c1638461033e028c2fc88d50bda13a41a68343006e00e401e803b010a172c08286250c2218d436381630c8215fc2cf856d11620d440bd80c28b9717dc2fe84f30b9533ce0cf8165020a18d43648624931f010c01b804109e613bc1a5834703f60e3c69646418bfa17dc27784e3068e0cec22b82bd0c3322fc09980be8c2b17dc2fe84f306960d3408587350b97138c1f488ab19e6346205ccd291a92045c6a4812b014617f42fb834d0026025c04a8099017234543c087ab131e353c05f8147117e12f42fc85f70bfa235417a849f033a17b41a1833b02e618ec31f86190c2a190436b818b0b96)) (q (ReplayFast.packedGroup 6 0x2e603b85f90bee0d342748347068605fc1508783023e20da038c95d05420a4c41b406f80d617e42fb826504ce1fd403c873680d317e42fb85fb11ae01ac2f6834d09de138c19d807111360fbc28d845f02c2012c01e8039032e1eb44f8897b02d61d6c034806f0e6e1fd413382c50a9a1adc35c86cb017216820b5c5f90bee17ec46b845f00d6146c1f785ed09de138c16381311186115c2bf86870b4102e62bf843d0171058603585f90bee17ec46b80711136146c1a684f309de0d2c1a3810b0e6e0584023816b1a6a1d6a0b0c06b0bf217dc2fd88d700e2226c28d84f309c624ec4f8816113fa0f8c1e288ae82c317dc2fc84f306960d34085873700d617ec46b80711136146c49d88fb01e60d541d9891c80e313cc277819506d20e3c0ca836900d617dc2fc81750e6e0fcc13381a10bf6235c2f6834d09de138c19d804b007201cc03881970fea1d6c3d6851d058a11842a686b70d721b2c31b85a102c615fc0b041958bee17e427984ef115e06540e18047071d070e2fc85f7115e06540ba8737069a13bc2718347067605ac0cb875b0f5a0344471805910a21fd20cac06b07ce17dc2fc81750e6e099c0d085fb11ae17b41a684e30676012c01c8073032e1fd43d6851d01a2153408186bb0d5a18a20bac34d09e60d2c63a4161826202e622b88c280ef0d34274834302f617e42fb85fb11ae01ac1a684f3069602e4694875b00ee05d40b0889b021a214439b818f99e21fd203bc5f90bee17ec46b878300d601dc0c3c187113505862fb85f9017234a43ad800d0f060d3427984ef069605d444d838f02c2010c08580c282eb17dc2fc8d290eb617ec46b82c70ad201ac2f6834d09e60d2c28d817512ba016c0ad8737196a25ea05cc5f70bf202e40c4c89b00d617e42fb85fb11ae061e28d899a817317dc2fc80b9106e1e0c2fd88d700d60d3427984ef068e01dc0b6838f0eb603f40b08c9119c61fd428e899a82c3087c2fd85f90bee13a42718351076622cc2ba81210aae25644b38955091a11f446740778bf217dc2fd88d700ee0b1416387f500f61d6a03bc3890096087c2b485f90bee17ec46b806b0bda13bc27180770eb611840c3851d0fea01e439b826707e606242cf857f08a2230c0c788a306a222cc090895902c225420c7c19d093a02b4082862b0c4e19d435c86af0c6e136c21d8162831301ac1f982670bf217dc2fd88d708c2067436386cd0d921ab43128639020a0594056812111460d4445941878bf217dc2fd88d700ee1d6c23083890096087c0ce856900d617b427784e312ba281c2d181210d8e1b3445986c90d5a0d4435486391146058c1f5849d025610bc22988c280ef0e24025821f033a15a42fc85f70bf6235c03585ed00ee01ec39b87f504ce0fcc28e8a0713e20584508859d0aaa1b1c2ba86c906a2189445180ad020905862fc85f709de138c2bf843508a2230a05cc5f90bee1e0c2b485fb11ae01ac2f6834d09de0d1c14882c30afa05843ad816d009605d405c889a82eb0fbc28d845f108105862fd85f90bee235c035811f0a1e257202ec7f500ba226a0a3c38903f90516224814e82870e241aa41418dae1ab431f413f8aaa13ea07ec13f0ab603f42fd85f90aee09f4009413f81fa04fc10b8227130613fc4cd413f827e17e42fb855b0b7e13a4271821f092104fe09f8c6d06860d2c11885f90bee242c4c589a71306087440388030b621ff209fc5f90bee155c2e040fd86960d0c07e809b109e351a09ec6170c9503f607e8d46824b17f42fc853281ff0e2404040fd81fe083407e40ff98fa028207dc5050a8101d60e189ce80d717f42fb84e9069a0d0c035807502fa1e0207cc38900fd02ee1d58d1880eb01d4095806b0bfa17e42fb84e3069a0cec0c987ab0176232425d890b01fe1d6409780bf01f2047c41a80fb134e09e42e140fb8bf217dc2fe88d50b62049207cc5f70bf617f446982c708c217e446a82f5093e067403585ed09e60d341a581710c7a183c31986a702ca136c02580fb1a7502ee03a812b0bee17f4277834d068e03e42fb85fd017622c4090894281ff01d40958d4881f305a43ac40bb8bee17f419d84e300ea04ac1a681930f5613bc098812f117e02fc20784550b1e163427d40758bf217dc2fe88d505ea127c2fd88d30bda0d1c1a180750c1e1b4c05d82ef0b9e20d42b482a0817702ec68c40f78236004a05dc5fd0bee17e446a85fb11a60bd403a860f0da6127c2f685cf0ada22c41a880ba81eb027c00940bb835601d430786690bf217dc2fe88d505ea17ec46980f5017620d42b782c3052903d62fe85f70bf6352c46940bb836e351a03ac5f70bfa067403585fb11a613cc1a6834b0c6601d43ac8461058e058c0b0804b02420434458873500b6074205cc3511a3101d6277834d068e05a4362806b0bee17ec2fe88d30bda13cc1a6834b017622fc22d80b90e6a04340c480750fde0b1448e80f70b4102e62fb85fb0bfa234c05d88bf017220d407a80ff058a03e43f740ff8bee17f405c8835017603fc45f412584f221da07fc66f033a17e42fb85fd11aa0bd42f680f506621a9c07c8d29069a0d1c277816d01e202043a585f70bf617f4469845b0bf2235424f819d0bda13cc27180ff0f5612f418b84db105e0fa468c88ab01c20e741c483e281ff17f42fb84e3069a050405f830d0626) (ReplayFast.packedGroup 6 0x148440c44118bf617dc03588c10a3a1f821f8c43d07d50fbe151828e87d70d941cec00b0cf21b442ff43818da2341a196c5fd0bf60cb4425883d0a3a20fa1b4c5110fa50cb62fe85fb0f7a1efc28d87b8862714140ba84f309de0cbc1c7430d8a0e0bce0ba834b068e0cbc0fd42ef8f76147442342c38fb21f6c28d87cc858317ec2fb8d370fe5051e2fd85f7028e0b042c1858110110b062fb85fb028e02fc2c28826852b329c0e642618a361f7a0e9c8b90b5e22ea0e1c4fd13fe13fc63689b0832f23443f68521112506560ba84f309de350a0c7c5f9017e20e42d6883a80bb16cc2d8805c82fb31b44dd416b82d605f20c4c09318d505f61a583430bfa17e40c4852c82eb13e42fe85f90bee05d42de818f032905d60be80cb02ea17f42fc81c3032e05920e1c1c3032a07461d883a2838717f42fc84e909c6124c0c7c39f0a5505f60c7817c832b06544c9417d82fa06542fe85f9126e065e1ce852a832b05d41c88165031f02542fe85f90a5a05d41a58343031308c46368c98830b13f450a417d8bfa17e40be81850a5a027404a817506960d0c1188c6d13fa061e27e89fe830b05f463e893682fb17f42fc817d0a59060e658820682fb086c0ba898b010e13e42fe85f90bee151c11982050a56198c1d586a50d1e31bc23a85bd02f905fe50684fd043e28520bec9a7133611f427e8997043e267a0bdc70b0e4a036437b4175813613cc04f85fd0bf217dc271850507c6151c106852c82df0344069879082d717f42fc83bd0a55059627984e302c614141f141638bfa17dc1a5833b0a8e15040b0c50704b1051e4058831104904966288202820b0fd467e410387f6128c27b40dd8806042205cc5730956176203dc1a502fd01de08d841a80e7119426683f709ed01be01f80e480d3196c0e5405d80ba032c2fc85f70bf6235c035834d09e613bc274834300d201cc459845d00ee146c28e889b0fea0e3c03c807b009601bc39b875b03420fcc08182c70c4e1ae431b8165024205ec3c1407792ba17dc2fc8073116601dc50780b900d2017427984ef083e281c1ab811b1a8501ce05c805d0bf217dc03980dd12ba004c01b803f1a5223ec4bd815b0eb5037603b84ef09d2046c2154073817201a402e80cb00ee17e42fb85fb11ae01ac27984ef09d2146c28e889b0fea0e3c1a8807300f2012c03788a300261cdc1f581a1020618ac33a86af0856104420988c3119e126425b40b980d2017406585f90bee17ec46b806b069a13cc27784e9068602540be8783033a266c28d851d11361fd41c78079009601bc03d87370eb60fcc16384610206189c35c863702ca048408f80b9116620dc1a881b7024901a62fc85f70bf6235c0358069030d01c6215835680db091c10c40698bee17e42fd88d700d601b428e87f5071201dc1a684ef09d20d0c034801102361d2c215810502f61d6c45981210f0501a61c483470bee17e42fd88d700d601b428e87f500ba010c1a684ef09d20d0c62b817d0f0605b4082875b0242047c4598069106d01b602e8043071217e42fb834b068e01b43fa81fb0a1a23ec02e85f90bee0d34277834712ba05b43ad815b12f6045c1598013029a03740ef406d80da017403b85f90bee17ec46b806b069a13cc274834b03c206ec038875b19e21cdc08680bd18ae0d6408d8d0480e30d34277834702d901b62fc85f70bf6235c035834b068e07f43fa851d00d90176038805d02c217e42fb85fb11ae01ac1a5834700da14740a387f480e301742fc85f70bf6235c035889b0a3601b603b8a0f136e17e42fb8347068601c2034c35119c6049202ec16100d201dc2fc85f7069a13cc27784e90696017439b810b02120e241ab8355085602dc07b405d82c201741c485f90bee062202ec5f90bee0d34277834702da1d6c02e806d11ce01643fa810580ee17e42fb85fb11ae0d2c1a386190b2207ea036c5f90bee028c082889b069a0d1c277816d0eb603c42fd88d700d601b40b7818e820b17dc2fc834d068e13bc0b6875b0bf6235c082806a80bb17dc2fc834d068e13bc0b6875b035601ac274834302fe05ac3c18121023e22cc41b8163015602b440388a3036e0d4402e41638bf217dc2fd88d700d60d1c19d88df020a016444d87f506a2243c092416189e60584277838f02c617dc2fc84f306960d340b0810b0e6e17ec46b806b1136146c49d88fb01e624720b5c90311ce03cc49041638bf217dc05184f306960d340b0810b0e6e17ec46b806b09de0d1c0b6875b020a0e3c44d410588c20fcc13381a10a36016c08283830c5619d434441618bf217dc2fd88d700d60d3427483430096266c28d851d11361fd4037807b00f21d6c39b819f058e11841f98161020a33cc314862b0c4e1ab433a86b90ce61abc31b816302d605ec0b7c0770bf217dc1a383430f06048408f88b3106e0d4415081b7019105ae2fc85f709c60cec1a6812b032e1eb42f684e9068623fc0bf8183030a1e0c198816f09b505862fb85f900d617ec46b899b0a36226c28e87f500f21cdc03d875b00de012c1a684e90686028c0b0816b02fe1e0c055811f100e06dc41b416b80d60fcc2fc85f70bf6235c3ad8461058e067c2f681650c721ab435d854a82c3028c03585f70bf217ec46b899b0a36226c28e87f500f61d6c1a5834703f202e403b85f90bee17ec46b85910c31))) (q (q (ReplayFast.packedGroup 6 0x3192034c03500d10bce2af84fa80db026c03642c18ac613ea132c02f18c9074e302800a832f159c27d4175813603ba0b5c4fd09fe32044dc416580ea17dc2fe854309e61504271824f0ad9051e21e8364817f1e84067872880eb01d408d80bf09f217f42fc834b068e0cec2838503032e07e415e828b036e14b205fc50713361414132816b0196140c0b283e700ea046c1a5833b04ca05ac065825902ea13e41a684f3068e0d0c68a82e9051e0af40a380bf0582074c197810a858327ac11c89d683a702fc2fd843b03a6146c28f82f283a710ec16085fb0bf2074c2be430d8c06002a177c3b307490996283826484fb00ec009426584ca273c224807484cb18040b584070a0609f428289f5142214fc1898265078a31f450141d383a614742d787d484fb01d413e8c81136e140410f8a0e84fb01d408d8601080e1414281853f02ea13e4189830d04fa0f1c177828e878f12f42034369881e0d5a196c5970b1109f60b580cb080e14fc03a860106260b0413284bf0a061414186812b069a345408d840502ea13e42fd84e909c60da420d85870b02124c1968391074a09f410b87c308260d741f28459078e10fc34986b90d4509f603a811b02d6032c0ba84f90bf617e41a684f3069609e42bb8c8d0216104c1ae827c88271e6c068872284cb17f413284130a42147444044138bfa17ec454851f11050c3616084ef09c60d1c19d8457057a0c341b4431380ea046c282850302ea13e427784e909c60c4c22b841b082e124c1a883a4882307a40e544078a0a15ba1f3c07509f217e42fb848b0b790c4635886be861b161c19642f38f16033c38242ef8296004a03ac50500e90b16023854e80eb141c03a42c381a6036437d40bf8bf602fa132c5fd0bf60b0a0e9c5fb093a19fa0cbc17506960d1c64681fa82c708a410b414782ea13cc2778c8e80eb140c03a40bf882610bc3db851b0f6501d64d180bf02d6032c27784e308a205940b183bf032e0c4c03a82a305e6051c13282c5047200b40e686530da2197c0e981bb02d60bae11c808f18bd074e2fe85f903a614b2162c9c5086a272a132c9e1086a276a0a3c36902d627c44e78265052901d6189834b067605ac0658259028e0c34132832d08be01d2132c9e50472273a0cbc0bf09de138c228834706760af46a6845d09f2098414787c7032e269a130c33b06860ba20e9c5fd0bf20d2c1a18c93046102fe64084ef09c611440ba84f90bf617e4274834b068e0cec2b782330a7e07e405f821705ce12441d4826505460af413c83130aee074c28989c513e227dc4d689f30aaa07942cb87e483a705ac0e9826113e2273c16289fc83a7138c274849103a6269a132c34d02d6032c68a84e306960d1c0fc84ef08a2099408b81511a52055a132c45d02d609944e7897b13fa0aa44f882c5878a0a52132c5fb0822126417784e309d212442fd84310b06155445b40bf86960d1c0b580cb067615bc0fc853f046613bc271845102ea13e42fd85f909d2086c1058ca5017e0a8c15e811706260a34148845b08ea12341d287c304ca0b1417589c513e227dc4d682c103ca160433f85af0fe10bae1a5834703f217ec1ae8435141a281c4e589b30876079428d87da858b0d2c1a381f902d613e42fd85f904c227c44e78a07136e00bc0e686590ca61a94368869f0c9e10342038003083a06d42ba850118cd09961a5834703f217ec13282eb086a27144f882c513590bae1a5834703f217ec50389cb13660b1616081e509a909962fe85fb0bf217dc43f888d110e222c44487cf10a61c841f3851d058a099418882eb0342330a22dc17507520d2c1a381f90bf6116c2998513138a27c44fb89ad058215540f285810fc914ce0cb82611425116e1a5834703f205ac22d8513138a27c44fb89ad0aaa14ca22dc19710fe27dc1e28a04817f05d427c828f0f8e045c1d4845b017e269a22dc4310aaa065c22d85870a9a27c2218c9d7055225fa130c5fb08623274130457d8f36206c06787228adf138c0b580cb0bfa17dc27985470adb31f41f1445f8bf60b042c1858708bd01d62fd85f70ada0b0403a87d68adb160c2c3888882d7141c0b545559a82265a2a6c5fb0bee01ac466851d0fd1063e27484e3092502fe0c7805d0bf202fc0c785af109105ae282816a832b17f42fc806b118e16bc435416b82d613e42fc85f7032a0b9c2df419582d6065449444bd8bfa17e464243698bf60da4218427d89fa27ca0e9c5f90bee223444285ad111506562818194832f17e42fb81d300ba21a42d68866832b06540ba824f043209f427c85f90bf615dc64c4195897a065427184e90922065c4d3453383ca1f42289c435132d065e0ba8771032d12f627c811b097a106c2fe85f709d2138c127854707b6124a25ec11b02ea138c2778c5908ad065e2fd899b058212f42d68369032d12f64cd85fb097a0da6287851306d1074e2fc85f703a6218a26ac5810fa512f62fe85fb111e231429087e2882717f42fd8412896f002c3038658893b147442b4295806a0a5224cc5fd0bf622f42c1884488bf32743ef445d88b627bc21c897288b710d421e8978886317f4218444989fa087c4e9443b858217f42fd81970b5e19fc439852110a9065e2fe85fb0bf2065a218c7dd193a221a160c5fb0bee01ac69b82c10a3e2262217c51d0a3e206a209c82d0f6a) (ReplayFast.packedGroup 6 0x12a420c4481818e030c138810a80bb017431f441380ba16a2203c05d0901040e02e810280e70174039439580ba33da1a7c05d09ed0d2e02e834e868f00bc1b04343902a205c2d6880e86770f2409ec18d027a1a52160c3d7075109863b2812f0e71083606880cf00d5070e083807e833710f41548068832b1e1c3dd81310e89063e159814c830f025c0624185809207720bfcc83081505f62d6879882d7027c10b4165813e086207fc37b01c70f140178c611a490386024837681b708940dd4075807607c4041405d98fa070c02e80e10cfe182202ec07500ba17f42fd834b068e320420381f90a32145428887ea80eb036c0cd83df127603844f28407139e00b4640834b068e07e44db8091077e19bc11985fd0bf2346429683ab0f8601d43458c4f039219cc01e80fe81c3066c1df866f046617f42fc8d1901c614b206dc0db01c2066a07ec1f10375038e10d83ab00d5038663e84f309c634e41f140db82ca01741bd866f046617f42fc834b068e0d0c19d825903363464071852d077e038406d83ab043601ac4f2841313820ef41bf8035122a23cc04680810026078408781c90c92253203acc7d072a27f202ec99b00ba01d465d40bb877e0a5202ecc7d0bf217dc27484e301fa101402e80bb0aae348205dc0bb00ba05f427e816a82fb024c33782330bfa17e42fb84fd0a5a14ac10d83ab040a198c6348c6f08ea16f42ab899e80d7024c035405d80ba061402e834b068e0d0c19d84ff02f903f602e817f017603f4659866f046617f42fc85f70aae351c29585bf0b7a086c10583ab08ea278463780930bb103f603a82c08177017463e8a050d12061a035c5d90729017605d81ff0b5631f40c7826100d601740ca850f0d1d01762fe85fb0bf201742d688750a1e21e2035c5ab017607fc1308c7d031e1a4c03540bb817619bc34f816501fa351c1068cf5033503f634f866f0bfa17e46428c7d0b56063c007869f190205941a5834702c603f428e840703f114762fe85fb0bf21a8c02e85ad10ea21e428e87ca8d4717e40ca868f0a3a1f9c2d787c48d1f17ec2fc8635919616bc43640fd81fa1a3c31a899e8d3f13f4304c60913cd1a4e287868f8bf617dc466805d10f5182603a821f8ab613ea05dc4fd09fe1a7c05d821f137232044f340bb8d1e1a4c33782330126182405d469f89fa13fc34985ab18fa13a4271848d0d4611f434f8a088d4717f42fd88910a1e223a34fcc6d13651a4e63e81c28d1f17ec2fc85f70d1e143c44b85af11311a3e2fe85f900d616bc44940bb8bfa17e4347850f00d602ec449468f8bf617e42fb8897113202ee2d680bb18dd1a2603a8d088d0f00f41bb46858452025c10a41c3838627f2341c093072919fe28084fd0cfe26da0b5c16b13cd19fe64089e4897f12fc340467983e219e2177c09905dd19e601d81da8ceb022c10246738ce623ec0f288ee8ce7078c0f589ce8cdf01d42fe8d16859b0b34224466d8942124a335c09d002519a602481de8ccf0e1c1ab465b873a0d8232bc26d0219194e0138031146d183e307867a8c9f34cc67d464b995e081a2bec0250af9167610d859c8a9b15341034649803612da320c19301dd18fe17f8269069d18f628283748c73265c4ca834e8ae7155c2b985c48c6f0e240fd458b8aca0a642c5463388de05a2315c21b0b3a072a314c3110cad189e14d81bc8a9700bc2a546258062072a311c1131645188621a85c08c3f044c2c6c0270b19187616781fa8c330a6c14545d98bb21a4230bc11b051d17361e785cc8c2b0dec1b1461182360a322a5c3c50a95183e33082068c170eac1ac460786ae0dec2e0454b8a960d82302c42506ad15f6088857c890f07e403e44818902121c27b4603884a0d62300c563083517fe012801703a517d601483628be3107c20445ed8d3a10222f5c2a9006207322ecc6650409173e1c483568b9b0e141ba433189aa0cc228bc3110a2d172e1df8c648b8708e401681cc8b8300d41b145a986ae0d5423184a909ed169e1bd85a5883a0d5a1f7c2d907dd168e2b28cc88b4308e4102459f86fe0d8a2cec1e10375164601783c518c60e522c7c1390c62074a2c6c0170015162e170828c853b0a7466c458787fe042a2c2c507048207b40ed457d802e32b22b7c03306c515b621a843916e1155612a81da8a9b086c0df454b872a14ce1bd83ab06a90e061c0845c8a3700bc28d4521871200f403f451f8aca045c147451b878a0d9222fc4db1086117a28bc58b081a176c23a85c6828f00cc0a341a19a161d020b9c19d02e505c60ce81708203068408045138be2173a277c5f10b99136e2fa854a89ab1ab4324400b8cd6002a25fc66b0c4112f6352861e893b1b2434244998da2187222fc6ab09b50cc633983308017182c005445d8bfe002a0cdc5fd00ea172a0c5c19b031506360cd818c820b131c08240b98bf202e222dc5fb19dd03760d480dc821b06a4086410b8352042a084c1a9021105e60d2817882ef06940bb41938346064a0b6c1a702d905a60d3816888b317ec2d444498bf6169a21fc5fb0b4910ee2fb85ea886317e42ec4163812e058a217c09f0751104e0b289da880f141c62643e78cda0cc21f2c5170b110f1e28283df00860de2189c095020e0312003c43508fa0c4c002800707320d36667840c862710d423e831300123282189c43508fa)) (q (ReplayFast.packedGroup 6 0x14fc4074141834a1dd42cc87fb0a4a149c4378859093e0bd405681408b3306943ba86e505e202ac291886f093e0506289814102e511de05c89a50ab61c6c38e872f097216b423b873109f613c41a28503133211242cc4477834a26941a2834106920ce424d84770eee1c7c31c45998a06268405c88d90332069c2ee87510e9e166422f45dd930a02e40ff87710346269446c84f1068a06641a483390a0a140c4d084490bba1ccc12c80cb0ee61e54439818d04ce0fcc359c6b309b51dce27884e503320d04230858108be219443a871f08a11cce408873310251dc605c89a511b213c41a2819906820d2419c82330f7e08e42a38543124e0f7c2818771131a26842248991000e18e438f887910ea1cce230845e8e6326140d481a30e661cc411c892701d61cde29b84fa8e6714e427d4731902a149429186e50fed1cbe46c84f1068a068c0cc81a5034e1e643bc87530976126c27d8503089221ec230845f10ee14dc29c88610f7e205a22fc26707e6117a38ec9a50172156c1a2834106920ce42d9871d0c7211f44c884fb06720d041a283490c7213c427281a9034a1414281898d08a2268421a877d19560ec448480ad113d1c764d285b10b661c6c4c2855b068a0d041a486110e3e0a6c4c0899903f207943fa471b8ab61c5628384fa8ddf02641db83a68dcb086c0d481a50192242405780ab0ee502e64d281a9068213ac05c871d0862156c1a089a5035202e438e834506920ce4372871f051a18e4008847d0f162642372c34109d626940d480b90e3a10c414d81219302047e27f8998817306944d281a90682069c37786e50e361ccc2d78731023e02e4090872e823f069c0d486e5034a1bbc38a811f12811c7e08d86110172106238ec71d0b6216b438f471d8e3a16cc39b47718352068c1198770869b0d341cb47a986fe26620bec17d0b6216bc3d4417d82fa1e4a3dfc2330352068c1df87be824304844a047bf81d6034c49347bd8b2e26623ddcd3309dd1ee61d982ef074e1b541ca83548f6f0b2415e47b5886a17c23d9c69f006a1a041b047ab85be344414645a1811e1682168c2d108de05b23cdc4d1032515c6169857108b109c6138810c884f109c214834e8f170ec41d3469f806a002a343c3a707ea0ea2337c5570ba21712300c22f19820ef42ecc52f0b53176429844e387121a1a1cdc31d037e19bc0de417f87ea158c27185630c0216a420c41458d3e14fc0b24009999a131c1d3400589d613940a28405091e1e6c0a284750f160efc3d5841d07360024002835506f60d840bf867c8f57321c3c5405986f601623cdc98d0f160e6c36a879b0f43249c04489088f3706a40d2808701851e462f08d1e8f17021c6664787829a054402384508e8b00fc07341878352068c65c4145830e05143a2890901121e0449347838352069c03e47818352068c127877187b603aa3acc1a90346010c1eb80e68e970dec03f4187830e05123a2c145035206944c4808b195624223a0c1a9034a03020c3c1a9034a32aa0a2c145030e1ce639c8093012224c239cc9dd011e24d20c3c14503521ce449a8089030e246239cc145011a024447e820b8352061e1de8186828b082c0d481a5010e030c0a289908c7706a40d280c28bf31ce431d420b8416265404380f6828b023448441198346069c08c814484170eac0438475008200dc021803f0e76082c1c9c24f0431082e39d83450352068c0d28349000a021c4c8808d12d224244c288e9131a030465f820b03ee260407581e3077e17e434583928e772644049898885e7140c17947398126022c48c463b922602344ee417182e2062c36c863a8e6b07a44da40598352069c0f08059010a2372394c2cf05920772076c2ff060614c2075c0eb001a03b2371c6fb025e1b8a392c2c903791c8e01c81568e430ecc1aa470b88d6118c1bb4281850206fa382c22d04560d2a36bc30301711b5604e83d70749155602085070aa91b4e1ed83a48573011415c81de8da310dc20446cd84e206ea03ac507007607c407e86790b0a06f4129807500b90376201810a80eb00ec03a82d1037901d603e80dd00e91b2e238846d06ad1b26191831d02c91aee04f86b7037e06ec10b82f70d751b1e04f86bf0d3d1b1603984cd06ae118c1a746bf86b20e9c1aa846b098e12841fb834e8207131408146b9842e08540dd81bf0d6e0bdc35c46bb82d6085435cc31f04d60d2a35bc1bf059e06ea358c1f503791abe11280db059e06fa356c00f007e180420c846308ad16f602485bc8d5703cc03246a983e21a92353c0410a0e09540ef46a583760bfc0de46a380920de234fc09f07491a5623e840c8d27119c22c46698a1a19a2347c15b00cd1a26183834a8cff122c30042298a0e1522081c4650205061e11481868ce70ebc1c3834e8cdf0b2c324c26f05f20d2a31fc401071d18260ec831d0431091e02082468bfb06a40d3803b0bf9063e0d181a7031d17f60f8807c848f091c07245fb811e002a2fcc1a3034e314c62783650c4a04cc09a873a8bef159c20b45d98606148c05c8358895f14b42978303095e10c22dec50d06e916a6231855d899a0d3a28ec48b074d14562b2828c8a230c8426581928a1f0a6c14444b7896e072a182c3051a1913de233844882ab0464225855f082d05460a8800f02a913ce2ae8cc689d30ef41aa44e38946) (q (ReplayFast.packedGroup 6 0x7c407e81dd037a09a41918729069519b615481ca8c6b1ca402e4629804a1a3a2efc29f037d05260a485de8c2f045c5b345a9805a16a2308c11716c1052600783df049e0f1c0a4817485f7046c56d417785f605da304c4d101cd16a665685a88bff322436045f7804a28a22efc00f00220f7c0a083c7049e03bc190879a8bbb14440ba4265878a09922edc11b178d172608d8a868b6711cc64d854a8b63107c2a545ad811232b20e1c46b08de070a0dcc1fb037116a633185a08aab07c42aa4599993e10222b7c437199611ca0fec43506c5041e0ed81df059607f2040c107001e020216ac2e7042d02060e182d50101059e0b3807c896310dc019836483270ca40c94473886e15ba155c2ab03bd05a612481de82cf059c0b484730101030606080c5096234322c8c34b1a0213c42294587898e19b2063c0c10b0e031a22cc2d308b10c0618082ff0b220cfc18082ff021603022cbc3230635164606383ff0181160e18e834a860b0c140624581863a0c7c33445718b6e0bf4218455d87521a1c2ae456b863e077a2a6c3e3098e133403b4541823615022a5c1150da1150615a828a84530acc114453b82360a2a28ec4a109520e9a289c0310552072c314832c82b30564033417f891614740bf83a88a1f040c1d444db89be124226bc0910a95135602186ac898702643dc44b982261ed203ac5fd00e9125e1c28672892b1afc1d2447b822217fa23cc0910b21099e1fa826688ef0b2c3924009876200220c1c09303051186122860887e70fcc26d40778ace01da0c7c117031d091e04d824688bf156c287443f806a07220b1c11702c50fe623685708233011c08c4397813a1d621c9c50d0d45038628680e08687046c2fb431b8ace185a18cc5670c210c5e2ad829b0a1e0b642a642dd844e06fa16ac2d502d10b6e1fc8108858f0ec40a1426787ee0d52114c1170515084e24b84dd092907fe12081de82fb10f41b141638ac20adc14541618ab615e208fc26904b103e612780ea8173089c109406d80da19bc4ce84fd133101b6036811f130901b605c898900da139419c843308760d140d484f50692069c124850704520594109821907c6089c00681db01f207f208fc0b91312047c493814181360e4a08fc4e5067210cc21d80b91312058c48489a509ea032c0be8991023e07fc0a08505131a0f8c1e2816083ff264406581c102c624242728345035213d41a4823304260864113800d0a0a26040fc8783133226341f181e511d20f1407987008283264423c847b0196236427884e5068a06a40cc84f5034e1414224898d07c60f140a085b3101a217c3a687190a72118422f885c828306a40cc81a710461cb43aa88ad0a72118422f88aa823f26940be899106720d141a08349023e11f40cb8638823f02e44c4811f0466050208fc17d132200b405c898902c62424044843309ca0ce421d811f1302089c0df81bb03c2072432c8c6907320e5c1df83ab0b5215020bec0b9131205be04f878a82c306a40d28727114e216c3bd85af015602b445287ff0a5222720a0c213044e048205cc4e5067202e40b08140817302e44d284f109ca0d141a084eb067210c44ce8433134210ec21f89990b2e18d446640b9868213ac0b78431017105be272833908ee058621d813f8a0604fa05cc4e5067205840be80b882c305844d284e5067205bc0bec433087505be0be899d11b213c41a2816f08b2097c0d18199034e099c16e82db0b621d6c3d688d70976033c0ff818c84cf097c0d18199034e1e643a9887d10f612ec0678317031a17240ffc2c7066105f60d1899d09e20d142ed85b3097216b41a187970632033c0c684d50db6177c2bf843f063505be1a185b1106505861a084eb02fa05042188161134a07fc2d985af09e20d140b78459119505be1a084eb02fa05042188161134a02e40ff85b3034e16bc3ab82db05ba23640cc82c702de231c13383f30ce2136a0b7c1a3068213ac0be8141086205844d280b903fe16cc2d787a7133a14ec452899901a2165c0b789a083ff26742788345086610fc0ff85b10ad623320ffc9a10f7a235a0b0c17d02820d04275843102c221f4219899d09e20d1421f81fe82c326940be8141133a0d04275843109e20d1421989a1087e0c6c2d6816087db0f6c1d4431b8f7a21e20ffc56b10f505f62728339087614f465d416f8afe068c4d2834109d6176c0a0843102fa0b742d7816f0f4d05f60d1857f0f260c6c0b7c4c3031a135436d85de82c321bc2b5886c8283156c23b80b9134a13ec0a081a302c205bc27883450a0e14142818985131a26842248239105620a42c08583052905860d1834503520d041a48339124e03ac1df85050a060f6c4c689a113322644003863909fe184414d8980828326940ff80b90ad211dc27d814105b60b740be816101960fb426184c10a7e229a0b0c349067205820bec1a3134a13c4272834506820d2419c817d0f4e1c7c31c85050a0626344d08451086a1e921f6c539028206940c686431a6633142cc84d707da0fcc28988a1118e1dfc2948173015620022ccc18d0c8e210c2cc84db1191166626a86db0c8e210c4d284f109ca0d141a085af0bbe1414281844909b6231c462871f0b02114445a44db84ce136a0a0c1a30f2621c4261831b028221ac13383f30b321acc0c6459983461e4c06880cf10b6) (ReplayFast.packedGroup 6 0x13ac19c87a5091e158c27d8503057a068410182d90425080e3d28475043606a40d18183040e0eac3318c6907320efc07585390a5616dc10941a192de23c44f1877113d104c602c80370f8a1efc27884e5068a13d427583490f4a159427d850303f60e3c26a80718c4e01c208fc0590352068c07280e70a7e038e64b87a4817708cc05d40bf80b21f140d481a313da271c05f80e3046603ac07283bf006e1cec47b897512a604442c686810962051c4fc82f31401038e02c87c513da271c05f897513ba038c32f8663189e10fc0f089530e7606a40d3857d11ee00dc03e40e38436081410d800500da0b6410140bf93ba086c0d481a300de1d1411983bf00d6197c39d820480d700d40d181a718a6313c1b28c4b085a19c202dc757091d016602c893500b6271c11c87390436081402c893500b6271c11c87c513da00bc19c811f0cbe314c62785c3087e0784035848d11ed01ae0d481a3034e021403e837b00720d8c4ba8133026a1cf202cc7c50672047c27284f507c6016c4938059078a263202cc21b01c6016405f806a80b304b40d381a30342086c1d5863b015a244448b80350b4208e432f8c53189e0d8402c843e825b068c0d2876d019e1d8a071c1a90e1a02fe11c898480b71f1427284f507c60ce408f8739068a06a40d181a506820d240d389dd1382276449883c50d6a016c37c86e1017e030c1d580e308f234941bd842d02621a2c4b78c4f02a20a8c63f81e100be021447840bf93b20f140d281a90dda069c37081a30df208d411d84f109ea244c05f817b01620d541bd838f0f66043c0968013007225ba05fc9e3034a06a437688db09e213941a281a303320ce429485270e56151c2a282f5093e140c21d844913d216ac05f84ef0b36193a02dc6b5078a13940d181a50672069c0d080cf0ec6016c48980ad0f3a14a429387a30a8e15141f9879e80b70f1401a81a9034a069c06183ab01c611e4692837b00b61a2c4788c4f00fe021401c81e112de04cc0e546b5878a06a40d181a5034e1d24386878f0d6a030c1d580e308f20dec02d813111e225bc3ddc03900fd1ad60d4870d034a1db42728339122602b440e85290a4e20842a38545103e0fce17a849f0a060fcc21d86b50b561eea0e2c65f189e07123e2c5a30f491f0e0fd81bc891b07a44fd436d89ca13ac036851509190dae0d181a706d60db408b814e8f7f0d041a482310f7e13a436684fb0f86141427884f5071d1f0e0d481a501861b3427d800d068a0d240d3807d0a0e07e23d2c4e509d6124c3d247bf86920d041de82308da30efc0c3420f89ca13ac10786d08f5b1eb44a04783868a0d240fc87828e8b06a40d1874483d707ac0f489a88f7b243427f891a8f73139427584fb192e159c24847b78eae142465d47b5847210fa3d6c11112d11e9e0fd86268f4b01b41a0833905d11e6e3cd8799127d1e6e3cc811312ed1e6608a811112ad1b36272834109d60ce42b28567091a0ba403646cb8ac20a2a349c26f03f519ae01b866a8c33156c30c44a9895210aa344c1ef052e06f22c9c4e7071d15060de81bf03da1a2227bc6cb0891058614d816083e707cc3668084864b159c08d83210649119e0de8649037d0fe62b3811b08ce15041fc829b0d260d0a233c44909ee11b420b44598ac231242c9846708b108a602282288f2f09cc0864795807e054a3c9c03902991dfe5dd8bbd08fa2f123bec26d0a8d084604b822504211dee0f981ba8957156c14d84aa8b5b00b42d6477987720d523bbc43908111696286850e8a9716942a547758a96169c23947738116006c22e477183d20dfc0cd45838592160a337c553095d13262e8866f0b7e1324250848e8573094c15c475b857601140ee41498136052400947598ab60a32114c229056613e40ee423f849a08fa391cb9d172a11f45c9455d813e0b8c676451d84ea06ea225c56702361062168c51d0ab9055608d815508960adc0b1872305a205422c9c561056a142c2c9475786361edc18c44db8942136c215475599fe1242109c31b051e15941094325864a0a3a3a9c22319c908860f682208a77159c29d407b896601ea110c221037512ae1cd828c88e315640078103082d10c62ab857b0aea11c416984488253056c00b8128860f14bc2958307095610c23a8c559084a105a2aec4630ab90ebe2508463098a0d3a081c75106ad01ce08183af00e60ea23a8c359020610623a7c09914f9118601d846084cb024413244d58ac61352287c03b0a1d0e5e04e83968c53005c31441698a0e05a22a0c55f0a81063e022818e847f08fc1a5474d87aa18f2399c3d50d9d1cc61df83a28e5f045c5b1472d805a2b32393c3bf0b311c0601a840919360d8a354c5570e01118635485fd03e203f41108460833f0aa42e1419d833a067c0934125837a06fc0f0821b024a0722230c46106951c9608b8b6a8e3f2c5c4a086a28e3b09cc085471985363302372c5770d621b92380c5d10af517ee01685fa8dcb11b422446db804a056c09c4411804e1042368c48f00d91afe11381ba8d73022c53346b389d61242062c011045e344c03c80c48d5b024c1cc46a38022089c35c468f822e2c3a09dc13b03a519c615181508b53023c2d44631822e2dba09dc6310275143e2fe8670872f0e5c1eb850f0da91a1e08b8b688cf30a8c18b4673844a06fa338c6a90cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x144c481a9034603ac1df8349068a07dc4c0821d015a23a40f18984815b01b416c81a9034a1d9c37e80ad0312264203ec0ab014617e40a58059000a01b416c812b068a068c0d283490672069c03e80af11c224ac498818f002a087412c81f7125a081c0f180270cc619743d887850ece1d0c3d78cad0c9a12ec24d8237023a06d41768170815f01f40a580ab00b2001409583450352068c0cc81a506820d2419c81a7031e09640fb80af11b6270447889ab03c603cc38186e90dbe1bc437f86fd09360bc425d825d047605c40c5815f066102be1a4814b068a01f40c781f7067209640bd80ab00b206a40f589a911d608e407980af0dfd07ae0d481a3034a08740f588ed04721c1c3c68769015a08320f5c1a9040613fc11c89cc80fb052c1a281a90692069c01c807d031e07e20bdc14b01560bd2035c3c5047232f4035865e829702ac02c81bf0376045c002806d0346069c0a582790299052e1a28349008a322a055c0ab001a00143c540bf815e07ac4e640ab822e063c002806d0346069c0a682790a9e02641d880ab017e0d241a0823100da0ce417483a3192e14dc29740bf868a0d243e140ab800a01b41d883a3077e068c0d38117029a0a8c0a7842d01a2063c05582d909e213940d4818700fa0dec1b38451089610940a580bf06d2276205fc0bf068e27544e689d10cfa0c44196414b925a084c49940bb938608d447640af83c61cd2055c1a9034602aa002c1a9034602ec00280ab807e02741ed80e6800b02ec08b818f03460d0419c80af02aa159c24582e9051e0db4055800d0072052c00240ab924e02bc08b836d031e02ec245856706720d04174828f05460d2412c801301320e7c1d089890b861954330890905d602aa002c3390682122c174831906861b5c272843b069209644c4856706720d0424582e9051e0a8c493848b000a08e42e186550cc20a5465e8909134a06a447480f30e2216bc38940af815e05ec0d381a3022e10b40a7804702a20adc4d0843513190a5662f8740840703cc10e870682f70d141a08349067218e2057c1a709e213940d18117015e0a8c219878681a7078c0da40af886602ec0d481a519560d2419c818f04b2001423a80af127224b447e891f0226006c6918027006a238449987b906d6061a057c0bb022e13c427281a3034e02bc101814f002611443dc839f06d60d52067c113128102be0d384f109ca068c08b87870176063c23a83bf0742004c1978021008e052c05780d3052a08e406789de81a706a41b289d8819f0a5465082390226252a057c34506820d2419c89c91292270c0898ca0815706a40d181a5015e05ec06787f901561daa067c0cf01a61e7205dc4e509d602ec247431b8226006c69140bb9322262408c898d06da068c0d38117063600fc0a682a3029e103c216800508ea06a401a80bb0b9603aa05dc23318961964306860680df00fc0d481a300de02ec073436d831e261218dc11900b2063c27a83490672153412c8927130a046423a81a9034a08e41b6831b18de0eac05780c9122d0c6e3458691189e19942e18cbd05460b6418d436d800a11d41e2839900d61a2a1b4c9c300b7016c65e4365922e23d411c80f30e1d06860d089c685eb26bc27f89fa85e7239400a8900846b0dfc4e642138352068c0d380390f26053c03e82a3085a02fa101c00d1999061e0d481a70f75060e62985f482630ec41aa412d8352069c05f807c81b3005c00d88dc81a3068c0d381828167006c00540af8352068c09680af01a202cc37980d90e0d03460d481a3034a1bac06c86e6815f068c0d280af01a202b43ae412d826202b409641318352069438480b30dd9038e21b843d1415016602c850701c5049600b811f8932117202cc1310f7e1f1402c800d0022069c0d4818700fa06dc101879b06da0b64043821b042625c44ec89c3129e00c409282070472198c4998cad012a047a109c7c500b2003400881310f7e069c0d4818700fa06dc101807f06f6078410989771392066c2198a0a8427061c3df8059034e00340d4807d02621f1400881b704061e6c1b682d900fe0dec043821b042600d411a896f127e049410382390cc6248c65680950036241211ac437017e0a8c366828a842726fc4b6860f08e5080e27884e50346069c0a7816308a106861e2892c830f1efc3e2813109e213d42758187085632da0cbc345069207ea0c3c34506921e9a0c1c2b7029904c64c881970f7e140c02c87c503060a8c09889848307065c3df85030ace0164008800d0f8a086c27884e50352068c27a81a7029a0a2c1478457036e0b6420d807d08ea0e3c1aa89890756060a098c345002200340d18339034e0af40a7898d085a13c40d484f5034e02fc0de807d04f20e3c1b4806c817f0d140d48349034e07840fd874b00d1016e62885c280b31f1427884e50352068c0d3805900b600fc03787450a7e045c0a6814f056e065c228405b8f4a02fc19c834106920d144a487c5138626fc02c873b0436159427d896d0066140c4ea843d00b60b64103865f0cc6314c2be83650da223b202dc4e509d60ce402d806c817f1f1402c873b043613942758339017e27644b887a50aca253c0988663040e0b64036848f198e1d5a098c1a9034615f447a8037030e039429f84fa823f006c48b40bf823e04c402c8037001e02fc39d84e5068a) (ReplayFast.packedGroup 6 0x86219805b131a00840278033000a014c3d6838106f604c2028c43300b626340278033034a06a402b8cab00a213c400284e508ae014c0368799132a01a40e9837b1906152a036c11b0cfd015e02b805b0866014c02780050352068c02887ad134226344c8843d00660fac656845d077e0f1432c8c53124e01b412a80ea80db013c01981a90346069c0be814706f60efc07582330bd602ec01b807e80d3014c027803301c60e0202dc50509f601a427884eb0ab615942b3842b00da01f413f828518f2012402d4069834e06a42908433000a13c42728345069201a422a80a903ee029c0578085009d02a605481a7035214841a4850d0092092408340a789ca00142788455034e06a4290834506920ce415e81f7014e02be05f88f911d6079447640a980d2168c03e40a7809e068c0d38194810b021409a813319b9021602781a3034e1d1c097878880fb0d0419c807c80d301a408d8567000a13941a2834109d60ce404282a10ea2109427d8ce10f6e10641b782e90926027c66640858ace10cc002834506720212034c567086600141a28341067201a422584250542021629d8ce1057901a62b3843309f613c41a28567089200141a083390a1a1edc15e85b70a763174150405192121e8404580511311016e1a2834918f206f463d835680b32644048892680a706940d480531956015e1de805880a700141a281a906820d2419c81a700b6015c02985910a42021202bc05b1212015c05340539212006c05380530152030a02dc9090036029c02781a9034e02144ad85210bfa13f402d894712be1094301835707620dec03481e1033604fc4b140a78f7a006c00e8944810b036417940578036005447285fd034e06a4290894f009e001427884e5068a0ce44ab8453086e015c0428433057902160d481a50ede029c38b4057809e06a40d181a5034e04d413080a70dc5015620e85b280a7014c48088e501620d5c1aa804f0352069c29085fd015e021403f81e1006e0154212895b128e257c02b85130866258a02bc94f009e10b421e835d12c6015c2af8105083502c60d481a3034a1bd4053875e80af06a40d181a50ec6029c37c4055834e06a4290804f000a13c42728453019e030a029c1a3034e015c02980550e7d02a600d801501520d4405840cf929e10dc4ab40b1885a013c0d481a7068623944ab8521086e253a054c1a90346069405886e701521d82058c1a9034602c405386f6818706a40d181a50df6029c3b240af8352069c007807e80b306a40d280c90186025c02c40ad886e348a055c09d0da5028e21c8d2280fb0ba40364071995a3152036c06d09ca1aca037c249042901ae0178cac80d306ec35f805880a3026c02840578352068c0d386f500ae1b72028c1a90346014401b824f01c901460d481a3048e04841a4834503f61afa027c00512d101362b282e7051d00860028969087a2682002c02106f6061c47480210352069c0258005009e014402680690dbd00160c7898500d600140f081e3130200841bd84f109d601c2035c021023201aa002c021000a01ae3d4898c800b00144ca802106f6045c0d181a7008e053c0a6842d0546072c32c8c8900d611d403682e7134a11f43a6899080d72654067840c80d3063c0cb4065823e0192010c069124e008402381171a4e0012034c1a3034e045c0108047029a0a8c0a7842d01a204640378069031e032c01187a1130a26544d0894100d6033c30f8d230d421b0c23a84090b1201b420e841f0b2a0a0c13c857913390086010898c80df082c0024069804226340d381a3022e011c0a68119000a139427580f50026123c107806d04f223a40df8047031e1e0a02dc9170036253a010c18f022e068c0d38985004223a401c8793029e0a8c216812c8043063c4c28035022e068c0d38021085a05440a782a3001a00fc493805b0cb218341b083bf078a33344c8405b831e016c4c24021822e068c0d3806905460084006814c80d3063c4c2803506c61a04654805b88222662010c18f130a016c493803506c619dc326861b00d600844ca82a30a760a4403e890901e601940f4899880b7045c00281a3034e00fc04d806f05460532010c02106b6045c0c7800509e213940d481a3034a069c20284510f0e053c151803f00722614474892700d6268421a862100d21a040f18ca91302312c65f82c30f42033c3d94021822e068c0d382b70f2623a40d18155068a0d041a483390c72045c02d836d0cee193462980d1007e00840068163052201ac03e87a1019e117203ec06b000a06a40d28cbf0e82260410d80d280d700140d481a5002a00644848cbf1301016e27284eb000a068c0aa8117056e158414782e70922069c0a8842d01a200fc010818f06be17041df842f034100160c7898500fa01ac04a80050346045c03681a7001a053415182d91312016c493407d80fa2422035c18f00fa02ac02c8117000a01b416c82c50e82245c4888919122601ac62c88fc80fb01f40c780a3034e00fc0a5834503520d2424340a38346069c055811700fa00fc0a682a3014617e40a5800500da0b640568233131202bc47688eb0412197c62781c703ca23e2057c14b015e26a427f89cc815f262405682330296068c0d380ab022e01f401f814d0546028c2fc800500da0b644c08027043a078c0e28200815b02ac03e814b00b2)) (q (ReplayFast.packedGroup 6 0x356018866c819b011c10440a58052167a03ec09d00f901e628285cc80df0f7c1384063894a15c2030c5070571017e20180790e390146014810f0d32314c21b859f0c5e01440c0813702b62c8a028c029086e1a64629861500be141c02f805100c200a4350810f050a002c037805f00a2018a037c0d700de0352030c0290d42043c142800b0d32314c21b859f0d2e18b43178499001e00440ad8139026e0a8c0c1837b06ae13a420e81270a0e07740f0806101e2033405280e714d1014634c8c5300a1035e047809301160a5206acac30122022459d872114dd01be007801102d2092403781db0556038c10c4063801e004412a80ee80bf1a6462984b100521a840878285001610dc34c862f0932003c1df805f011a024c04883c10786035406b815b027204dc18a818d0c86191c36c8cc50c2604f41bd862900c6098c080413d82b61a5c316800f021e00441ab8355083a049c094819d057e0bb40b984d907ce04f40738ad4827b096c02582a081af2cc406b8ac081ab1a646298029001e043c2e0837b057a0d5c15282a7083a035458d8abd01af093c0ba40d58d2e18b434c8c4f0c5e12640ad81270252067409b82ed031a190c36c8cc502e613641f381e70392097c030405f877e00a4350810f050a002c21b86990c5e314c09e85c106fa0af4153805f056e056c09b84c10675017e627862f01aa035c09b805f03910ade34c843718a617041bd82b6857b313c317813900be189209ec0290d42043c142800b086e2c6434c862f093200a4087815b027204dc26080d5027a0f241be83e900c504f618a813c856f012c1aa800f00222af458f80ef01ce1c841d6865685430ffc274810c852b2b143908a5e850b1a6421b801718a600a42cf8b2285071334267854885030cfc686414b806a052a13fc4ff1439063e0c7827f182e10dc60f427f887210f460841c787161de20cdc27f0336149c1ac405d863e01720cdc5d1033610c41ab419b8d52155c2e8857504fe0bfc1698281015e178c2df819b038d0a0613f8269038d09fe2ab84fb0ba2155c140827f0b7d0a0635482f70aae17442ba852d05a60b942a980ae84ff174429a852c80ff0e341ab846f00fd09e624583a284ef0ec468181308147045405140c989d20ef4660822f1a260d6403c84ad0191031627483bd018903a6127809b042a016c0744271808618f20ffc2390b4200b4638419580b606543cb414d856607fc0a680ae8327039c0c980e884db10d465042618022055212ec491074504161d680b08013002404e8105079a33320bec03302f909660ff81df0e52066a123c445084602c2120c4f90af1062e01f8c5682c70f740c540e181c2058c2de423f886a10220a3c4f903ba06f40ed8147037505c606481710a6108ee08d8004846f0af40f680ae846b0cdc15781fa839f073c1958689048202bc17c819b037d073e1958689048202bc14c823506561a2412080af053208dc0e7828701ea0a0211bc68904821a9405742358512073c3524231852e017210bc60d18d2135a109c11107e1075e2b281d6841f0274160411f85ee047a106c11508b9082e26680be8413113c1e98372838f140c0e341d785ce05961468165051d0756008807d017505ae37782ef098e0edc098826706b211ac67f80b082cb0b240b2816b0d920172041c0830c660d5a0a3c1d503ae051a101c2270d7e085c10a81bf0d6e09ac0cd41eb8a0a07ac68e8387089e02c2100c3b1015507e627e8b8881db03b40df40fb890616e4058840101f507de5dd8099150507ae0238374825f01dc097844a81bb09b406e41c78bc2150a0e2c2e50b8e0c9c14741a987aa029c2828423084202a4058800d088a1cca0d3c4650161038e18e80e2800b001430c41a58d06024c63b41a384ee1df20d0c30f0319016e1ff805a82f3129c0bc414d83be0ca419981ff0e52066c147855b03ba05340ab8469054207c40b6419b85ee0c7c05741998ad6038a0c2c0490a1a076c0c281bd0376051e1918146817733343c580bb0261034e06982230442157434480ae825b1094096419787ee02c20cac40306a9063e5ba8b79086a2dda0c5c3cf0161062610e801d195e19d20c3c42907760d620bfc4cb09a201da0bdcc9505de1074393417189660c246864163899a0d541fa80be82bf105c2c3841a82ab156421281038206105a07fc35906ae0eac07f414b994e10fa002c0050955040e0028102828f001431a4135800a08fa099c0050a8104be00282d0825b00142384121800a0eba08fc0050b050476002846680e700140394119800a1a8a083c00502fd0416002842681f3001426140f5800a1c12079c0050735038e002864881b3001436240d3800a1aea068c0050d8d033e00284968187001424a405d800a017205fc005082502f60028406817700141ca40b1800a0d3a057c005069502a600280a7074a0ea41a883af06e1029e1c283ad06a902160028043013a0dcc1d783a880fb0f5c666406d88fa0d32034c09d07d9016e05e827080b308ac28e4009813a002202bc02f073a0d1a029cc2509fa308a028c3bf0961013e2858cba80430ec41ac400580b6263402784e509d601440108493086613c4002805b08ae01dc3cc87a500a606a40d1803301c626944d08991132a11f40038d23077e03e402c4021834a06a4655890900421e8404587811311) (q (ReplayFast.packedGroup 6 0x9fe00c827e83cf140427f8c38835f08742d440a38062028a0c9c02d0b5206bc0f34105805a079a039c0730209062e008878a82b313fc57c4077891601dc225846307620adc0c94137816e097c177804d058a056401a8b950e460ca4003843515a604dc127868514fa2c5c046831a826f097c19482ef172a01340ac835b026e045c05b8b8f0126097c177804d02b20ca41628b95000e2b4c21a835b0e4600d458b81370226062c1968d22858b0b145ce415982b2085627f833a8137026c1278214867714145df43398a06141c5d543298a062e6a176c5030a0a2f0a146cc690d5905662828b90809b097c026815909fe08f2132c113163108f62838ba682b3013412f85071719013602684ff016e097c1778339009a08f417384f902d2056211ec4ff172213cc176404d8672013408b82d1021e0bbc12f84f9016e2e5c5e78bbf16461c9400f823d17660b9c1a0423d886e0a32026c33905de097c05b826509fe2f3c5df850317aa10d419482e7009a05041518add047a19f4311833a8653140c5ea8435006a2ecc04981e5033610741948b2284cb0ce45c88b9705de2e5412f80b70a062e6c21a82ed05ce14540a08ad309fa03fc1328b9908ea15ca176cb95172e2e3c0498159173610d401a819b162e107408987010bda0dec00d82ec868305a40f2433b89f2320c28b43398a0a097a177c33909fe0bba19ccb9701ee079219bc4fd17510cc6283850517410cb600d8a7c865714041508bc08653044c00f85ec864f02340498a80863b00d40148a3e862b10d434a42858082315a09bc405050a02dc5c88b8f173a1c8c2b68b61012601b60368533026d0c465ec850117350c3e2ad8ce0861310e434a42ff89fe2eca17ecb2309fa2c9217bcb6b09fa2db217acbb305e713f45da40ad806602b2178c1e5172d0bbe5cb811b02aa0562096c12d0a350bb62748a7c85d712fc31442db81261a7468d42d383022e52168c031006a2d9a12fc25f043e0792167c1150eed0a36049826084bf2e5c10f8158843313fc5ea41e589fe14045e94175807a05d20c0c4ff179d056627e8b9882930794544412d88ea10b403b412789fe2e3205bcbc9029204fc0968bcd030202dc0ac81f1024e290a0acc6270301054e0a981e102b1053e34b862d01c502de096813f016d02fe2848389007a02fa086c509001e02fe1bb85cd089a02fa05bc181051a2f345d1825f016e2da421c82a9163e2f240868bcb065a17fc164410d822a0a6c31386b103c213dc06a81610cb2107410c40b783020a3412f8bcd1746101408b8039065e00140438bcb163e044c20f80df177610d401a87010bda0dec00d835504aa2a1405b807e81bf00e41c485cf02860954221807f08de043405b81f3029e037c16d428d979a0604146812c859b169c310428d94862e8c12f80050c4e2c7c34381e1022610e415486db0f920352130c5ed0b4e0e0212fc12d030208ec5e3412d84be2f2a02ec1f1007603f402e81d881ef04b413080f683032f2427f8b92829313f45e541338a7603cc18c41278afe1a24025855b0536049c08785db0d0e10e427b81610aee10740998409055e014422f85811775049e14d855b0c32060409382b302920bf414642c9822617c20cbc38d032d035e17382d501ae0a220bec37b02f90a9e1538a98834f13140d342c589fe2f5a161c21d03fd08c62cb823085830f74367407b861201ea0cec3a30796067215fc40102610af604c80ba848f137426f842a8153108c05480b1074e0adc008841a82cb159c08d8164821b00f41b94105884a156420a40cd888a110408280cd088a1104082824706b103361c28354813b029c021809d041e0f5c36a8397010a131417780cd0b9e04320cbc38b0161064e082842304f2065c1aa407384c2180c0398604821b064c0868657066e190215cc4750e61048601083b1014e04841d1836702610ade26284cd07450aae39b852a854b1b54251820e819b011c1eb80cd075a0a941b942a789fa2a6a152c44301610a86212819a852b14bc07a8323064e151a12ec1150db61af42f841a99952199410941838036007400a8a2c815312140c1400d876203ec05483d5074a0e8c0068733098a09742508020820b0ed408240fb83520082054c3d503aa03ec0068107008e0ea42418489074a0a5405880a90ccd0a5628284ed07fa0fec3c8845506e107460898b1a81f70f5466480fb03a10a160898115161903ee1ea850506ea1ccc232848901f502a628283d5001a02a2138c033022232b2131c1ed03de02ba004c09d076209dc3c5835919fe0024215425f89fa2f2212dc4fd176509561ab84a906a9064633d869b0ee903be04e80ab00d20f6c25180ef0322124211ec4350a3508de11e823585be02ba097c09f025d08666448776842732f41f785c28417044c21a8209883e17b2003c3c5000d03be01f80ee80b7027c03480ab07b605041278511042a016c07541e7811e08e4639845c83b7107401041c5802e292a0cec3d9016106362fb8ad08313003c00883790c12064a0c1c47f016106062bb857b08da0b320bac4e307121734105837482e7022c0c441698992066a0adc033042505261658236810b0f5c042413d856a116209cc043029104de08a856e825317640df4127866a08d2080c5650389039e34483f881c7044409440758aaa01d206bc2cf0be5) (ReplayFast.packedGroup 6 0xc34629868d09ad0a06140830509010d4e21b83a082e307f42d3823e80bf017c0b8434b81261ae20f5c4ff1611058e0b181ea86930564572402b8056009451342d594b613f452c420b8126082a0f3c15503cd07e60f382d482f307e45c34177985e13f4618407b80f605dc0bc85c48653022c13642bb812601b2056c01f0159007600e801f14dd09e661484fd184d09b6019827884c314045af40f18a0e097a032c0f100c905160458144834f10d40d3424581ea14ba0f4c09303d107166828358824304841ea8392810b0e242e780a7010906a60e28b2a81ff107407f412d83520524340812c82a7011415d8153065101b621b811508fa01b2120c6810d22135a105c08d1525069604981a50a66196a0f4c08b1529072e1ab845b0481069e00a83a082f710d413040558e4232541bd805482e700441d44165993608fa04fc01b0415018e5c88063074e2ff45f1803517fe10cc6018435165e0594154809f0cb21b041f281ca82cb13f46008b2f17fa10cc6018435006a2dcc0b2837b06fe13a45278a9503d20cba0b2cbfd165e044c21a803503fa1c0433e841d1906066c391840c813f3224306811302e5018e031809f08660ec45f580ab02d62cac21a8ae3152200bc0b2409f813e018a06ac51901a9027e01a809f0866069c1008435157e044c0bd812f14c607a604380ca834f080457541658112032a04fc433013d04be3c5826d1999027e01a809f010e2e6c21a874f162e032e089801b04c1018e5cb806317ca0e941a4406380c62e542b3811b02060ec40e380a880c7018c1a58b950196080456940cb8236159c10984bd02d6060c01a8a3d14fa0dfc0f486aa813f032c05d4063972a04bc23f81650236159c04f8063084a1d4412281a707620d4a031c06307620aac666434b97e603dc1a543a9801202ea1d3cbff09fa03dc60043a58762180a1d0c02906fe0e021cfcd1b073b11f420e8cd706b10e6e27e8b7e87330cc412f439789fa2c8a1cac093011a2a5a16fc689055e0b7a1c6c093016d0b1e1a482c687172f5c27e8bda870b02240478a80870702240478a9686f3310c27e8c4083ab13fc0ea4377970a13f45c1432d8ace332213fc37906ed060e196818304fd0df61be8a25003e288a1bec019002e2afa1bcc0170036285a1bbca2b002a29aa1baca4709fa29121b9c3731442006c51a4373802a005c53b436986d20dbc00d8371943a13f450f436f946213f45194369802a005c1b4436d947e005453f436b96b613f45af436994ea13f4539436789fa2b721a8c1bd0d2606fa15ec2bd162504162d4859d0209033e1a880ce86cb140427f8b8a86330a6413142df844202bc14c82df06310d8e0468091012629921afc337174d0d7627e8b0a86a313f427f8ae8869f13f451d434b89fa13fc5fa4275844e0b7435f861d04ea12ba1a4c4fd09fe2fa206bc56501ad02a621080a8829b045c0a6434387620c1a056c115015908c61188318848b0eb41ac4237848a08da195c3b10a610ca6285875a85d706ac026414d808a0532067c0cf15cd0b1e5f3850118410b161de84e906b20dec20e809c8103003c04042bd89fa2c5204ac09518b50ae66648aac8387044c589408183860202146c11b022e2e0213cc115086e098202dc2eb08e5013602d804c847313f4514420d89fa2bea0ffc4ff146107de5a2813f168d07562808c3e836713fc5a141b1803e03ea0d7ccd101a9067610b8212831713f461e416f986a13f461b4169836606c40ff414b89e62d420a4c28d0425051627f8ab082570e2427440738a0201ca083caaf09fa2ab207dc4ff1591033e2808b04819b155c0b4407389fe311202dc05b00e6016c2b1848b0836106423183b104f202a41fb813080e7122c0c5405b80e6016c5ca4073819a01cc245806880e70af402d80730255033602d818080e7060424580cd00e60d1a066c56309160e4411c80cf0b92106c08383b1085a03340fb8279077e05240a540cf8ac6122c07d80cf021e106c20c846308460ec40ce40fb81f60caa095c05b0256122c0b782fe825705145d8409d886a1c0202dc16b058a016c04e8a7c81d30e0c24e8644813b016c074809d00362c5a074c05b03a90276074805b15a617ec34086a100b6027464b81730651027602d809d01d2016c5698b9100b629f42b281af025607560898b16835f0b1c53e412b8b5a0754109409d813a2e42074c05b028a2e3a02dc2c5025500fe02d803f01d104ae1a2812a833f13fc591412b835e04ac0cf820d057202241a1419f803a067a1a3c50115bd083600e812b006a2b5c044800b0d021a840b981d789e62eda0d7c4ff1511067e0d78342825700340958a8315b22d9c168801d011205141068baf189e067c1768c96825704ac00681d6868b13fc311434389fe2b720ebca8315b2185c00e81d7043a16a40898b1c83af075c5d7434181162982074c3db01d202aa16ac2d517f10cee0068bee865b060c50c801714d90b1e163818286372a4c00d8b2c85ab13f45fd42138cb2198c109426d877e11d4136428189020a0408542cd821e075a162c40500110ae600e869f013e1a841d8878b08ea328a0a2c09f0aca325c17382d50bde0514294853d0b7d033e11c80ce856f13fc57a42a589120672107c2b9081505ce166823e819f00d40b9409d841e122415283d70daa010c04e80cf06e5)))) (q (q (ReplayFast.packedGroup 6 0xb8c12680b8807b00240e082748063025c3a982250ce61abc06d80c104e602bc17182110496031c08584e71a1d00b666f816c801301fc025816b00122c6c025802d00720024219800d018604c41d8808706f60d6420e84db07460efc13c8113013a1ecc00d8aa6805b02f4004c04b02d601fc025803901be00f417e804b006200e417c8105006a00b4004820c820b044c01c84330012041c082800b041a05c41a5413389fa2c1a083c01b1516006c20f84fd020e2ae4098837b02c904a60478340821b28bc00a8a70821300d432940eb838a0d52074c01b002e0dc2042c173000900c6018807f8096001400880c28063012c0b5804b0072037c018803d807a029c1c480850b9e095403f846f03e60422018c0df009600e40188131076200241bd8359025205bc26d821b07460efc1b0867b0cc2168456d4031806a00c4184828d0cd5037e025800d00720cfc02540bf852e1ac2025c1c1009602fc06f8baf01ab189c14d81bf04de156c06a800481bf0bd405fc04b01d2037c05f80b681ab03ac2bb85290286032205fc29b037e156c06a80bf0c02189c0f08005022e15a40868b49162206bc0fb410d8c4e03540fa8bc5000a045c1688005021e04fc27b8161083a0e4c16d40c9853603241a840df816e043402581330072045c19780df074d04ce0748133164a0e5c099c38b013e0dd2086c6010219027e013809e821b02dc08680e9026604ee2828174826704cc1b5809306de053c013813a829f045415e413b827613f41638a7482770b1c5394133871604cc0138031069d04ce0898093013e04cc50f801b062104ce089841f09fa0b6c00d8a1c821b012c1d34103883e0b6a074c04b01d202a2075c2d70c6e043427b40e9853606fc2ad803901aa2ef405fc0bf0286173c29486e481ab189c14d81bf04de07040fd80c9866a11dc0dc845e80971804025409f8226024c00b861f02c5012e05b8039013e00140258bb10636045c06480d500362cfc036868e81ab00e404f800500962ec418d811704da2d92064caa900da29ea025c0b7013e0c6c002811701aa012c59482bb1619012e06a862703c2001408b810f0192012c53c40d580722c8431381e1000a043c01c8a87019300d400d8773195a313c331867918fd027e04f82f4817b00e40bb409f816e02a417e809f0866044c04980351516006c0bd8bd8813f10cc20f8113012600d467c801b013e0b6c5ee40a980722f4401c836280ef107c0a785b0809701b45474039807208ec1968bc100720cb4193403982660a5c14c803901d60f3401cc23b007201dc05b804b176a04b405e8ade809700e403b80b7017a096c09683668073159c11d80a901920c6c01a8133052e0a642b3811b02061084211823b0382012c5928a8b17a6006c219817f02be2f6405781c7016200e45b68111087a09c41c0865901a9012e05b80c9063604cc14b82990ace046c0818421084608ec0e0843302fe02bc0af804b038e02c425a8cf904b604b401c8397003603a201cc039064a046c22382b102ad03a627e803516d62f5408882a9087a056c1e5813b0b1e0e041e081a102ba03a20afc13305320a5c11d817f015e159c08d81030dae1084211832d076e0ee4058815f03f606ec2f485270a8e0c7c118417f845619ba075c2e7048502f609982970532159c08d81030842108c05e855107720f441228295067902f608d80b1017a05fc1f085e5020203ac05743cd82660a5c14c823b0ace089c27d84af00b214e405782e301710ede1aa863f0a55057e081842301b2057a121c1350171068e05780f50ef503ae12181a301d5032606483b6867b0b9414741b985d20cf4174829903710f2e08882710c961964315425784ae0f842f4854682c70b6c348841d0c16058a1e4cb3900362a821c9c01b1505052e2d583930036052a1e1cb4100362aaa1a7c34f14710cfe1d8827702620d642c9842a85f3021c061c3b1018506e619f82f903710c2601a83c2846b0b8c11a41af835e0c221e1c02d15ed081e07a81ba809b013410343b783820ed61de822f1a261adc297805903f50ebe27e8bc0874f0c9c5e0438597a20d8e27e8bce86bb13f45ec434b86ba2c1a194c03500621cb2193c4fd177d062e0c58c3a841b083457c431b864e02da163c0150621081e1b183a715e5058e23e8c6e808f011c282807902c61c2c33340638382018a0d4c015065103fe1c6820681230e1456b401d803a0c6a026c08f069500ae019802a80472b4c1778b95009a03c407f802317c2141468482c6804703c407f804d17c22fb40068be301221414595811302ea292c0d48023062103fe02680ff17210c4600586910d420e7a07fc00d026d01361778b95009a03c41d78311027e2fac595811301fd0ebe1888391026d052623e814886230d6c1d7404d81e20b1c026843301e20d6c177806306220ed427e8c05000e30221dacc07000e302a1d7c0f100c504b61e2811b0ace04b211bc31f046e0ba215fc3a501530ec41ac8307057e02a20b2c003000205940fe434387620d641aa82770c7e0d0a097c12f010e05ea1d6c21f14b90c2608a83088753087c1a342a589fe2efa0cbc2a5032d03fe1e2802f086a03fc2cc420f82aa0d1a065c4370195015e017800b0d4204c41d8837b06b2015c20e820e82e31a043508170874f02245514393956613cc55a430588ba) (ReplayFast.packedGroup 6 0x5ac544803f0a06000c010804b0226007c0038053186600dc00d8b0680a700fc00180210096044c00f8035025d012e001804b0a0a067c031404b8006067c0384021842a141400180011721006e04480568013304c27f8be0800708f40018507024d000e00180b70042021400483b104ee0c1c29b842b095233fc1d1400989f2006c00485070006306427e80151835006e1988003007e140c283801b183a30645298b33086a029433e8c83009608fc20e84b90336306a025c1131665006e198803f0a06141c0b5801b15322a7450d8435014a19f464182650a06141c0b58a9d03b608fa00dc16b066200fc283801b0116099419c831d06da05ea00dc331007e140c283801b02260b34598401b82d60ec406880ab181a303c5288aed0706069a004c3b1026209dc0cb84830ba60aac1d140038a0e141401f80030012012c60980150035012e00185070a06141401f804b0a0e2e9c02984fd14a9014e281850700520dfc5d581fd0cfa320c5d484b91631012e004823d0722001414d86270022043c08b81bf06a2063c10d82cb05ae117c06b816105b2107420486990d36314c33080a501fe2942004c0090096002402983b504ea0e5402c404b9826006e27e8c148013001408c80c88007141c2828ba10a0e00fc001804b00120e5400d805980b208f200dca9f166e006c1368b7b022e0014029405980da13f439780051751000e2838009000600fc21a8507072213e400a82a701860234087807b018e0b942f385c708ea33fc1a683ab01d5000e2838503007e2cd40048a9d00360234136800316f100fe2838ba500020b4a01bc24f0282016401f83db00d203bc01b85dc80b302ac1ed8069049e026c2dd85270a8d00e60898017020500665c3811116a9001e035800700e600e40958019068a017c0c984ff05d60d1c5148b091592016404f8afe80bf00040b4837c8033010c62b809501f200641c480810b9d00661c680190a0213fc087850500de0f7c03e818906f6009c0f180648033006400f81fe807301cc0358007027613fc28080010306141403e81e30072017c16183a880bf0d6c03f403983c6009c282800d09fe14041ad806f078e0dec216805f00fe00e410f8b58807308740898cad0ee617b43288499007206d203fc4ff0a022adc2ad82b880fb14141d64073800e01ac28084ff0a0a0cb410f8c4480d7001c038800100fa008a003c00700fe01ac03980010046031427f8b2302262f3a039c5670002008c17582be80d70004011815900d600d4000802300e613fc2198b03159205ac583811314d2022c0bd40738362008a035c00100460e941a34007800201fc01182eb000e046c08b838d065202741c681170236043c000802305d601ac0628b0115fa2b3c5628097015901ae0878001004601ac10b83c50cb2198c0d287b5035a1682035c1170236000401182eb00d6007c5638acb00da2aea035c10f061a1a3417d80a915c1001e03f800700e601ac000802303660004011801f0326044c5de40738002079c011406b80020d22003c07f0146001c0478001004613fc0498afe800f00040118007014e031427f82eb00d6044c5a9819d0ab60982035c2eb188d001e0008023017a031403585610ab601cc089850116ba001c5a740c582d2064a035c16909fe084c03580c5019a2d341e28148819b06745a540c58226067461d40bd8002008c07d80350002008c00f84ff1606044c34f869115fe02a61ce82da814f000401182eb03d5028e0008023014604b40aa81d4814700041078022813b1dfc5de80010c2e2c7412f801f01460bb204cc063026d01fe033843300fe08040c082a5033e00d41c6801f02261a7c0b88218812f11f405b407f840201c6000813680c700041c8806280cf0004177405f800207a4049814480b302641d98c95014e10a414040398246019a016cd13045e0ef402f84e88013344c11783b5077a13a4189805e800300e40048565002a00041738097044e046405c8ce703760b2c09a4015810a159414d85d10aee033417281bd05ae0472001c0bf022e01fc2c581a2800300242b2803900020ec40b980eb017a33fc2e9810101ea0caa000c2f501520004004856500723324061810f022e031403d838d018e0b942f385c70b7e11d467f848f048e131c1ac83ab0a52148c0dd854704ae07841198329039219646548c69195a31bc0a58171078500060e083b5015210cc0048565199200041d3810f071a332408b81090006002c350845d18a605ec3ba8630800704241b98003055209fa000c0090aca33240548433017a027400485651992005400083a6802b044c17e4001871a0004656865902f600242c5856506f206941df801519ce0a8c25b81cd03c208cc0dd80f50bce16fc2928546802b0b641728071015e03d411980590a5a16d42a3400183820ed40048565005a162c664800106e6000c15182a919ce09fc17280af01ea01640dd852d048a09ac2e985b50772151c06c879502a2134c1f1400386e603a4086800302e232a41b78411002a29ca063c0bf034603d417082990baa0c2a061c0bf0aca162c0d182e50bce040467385bf19fe0c8c2478247098e0d642918546817b0a5c23b828a813b00d401382d4812f0a6411187aa80ff0b94158851e807b13f45ab4009807a0a6c16e8008807b002401e804b844e02fc0df82990346)) (q (ReplayFast.packedGroup 6 0xec0f8807500da0142005c68900d1000e02e800705fe000c0318bf280072ecc00e80010006019400e800b002a13f40028c2b005a01d4025401580720072005c00b000a0072005c391003a006c00484fd001a2cf40168035005e090408980b31549000e0e8800b000e000a005cbb3003a002c00a803f09fa01c200ac0670039003e0028ba8801700740008b1b002e2e7c5d9801b00120dfc014805b009e0104019806b07421174216849900162df40078c2c8017002c34886a1073e005200ec2ff00be008200dc00705fe0d6c012802100460cec021803717e22cb400e80030416044c0ba8a4d004e0c4402c801a804b00140008337006214340c2806103de00141cd805305660534012403180de16940248013010e29040188b1a80e3001452b406f80022e7a030c18503de07b4024850d0b02018412c811c80d303d403883190375014e1598299004901360d58052801301a402680f10011013600283a680731a2401c804d00f901b60b380b501f9007e00383b1026209dc1c784e104ce007c3aa83a280bb017c02e40698002001c001821f03f1019e0008065800a0cda018c0f1030a03840f0837b0061018e0028176803b000400e400781ee159c38a8063000e0d7a031c06301ee2ed427e806317650106043801300820192016c05b0059018e033805c80c3047c079405d80c201bc02e406181e201761af800500a5003e007815280b7003c1424055801e336a028c00f04f9013e00787c0809b003c2c54039801e33a201bc00f18ad004e0078012806704541a9403182220152015c06301e100960078286800b003c002401583ae2ee2008c4fd174d003e00780150ab6004408b8364801f003c3088011809e00442ad80158236000c27d400f8232003a008c011001e079408c8b98802313f4008843317a900465e9800f002200541788001017e11845d34015804a003c00880150a02080c51e4025801e140438f4015804a10e4007810f083e0974164807305521a5c028862d01c60a4c00a80b7073202340188a88802b003c5cb80d3174d003e087804f002a03c4030805d1a7a01a421c802b17662c8c522800f004a2f4c039838d011605ac544402b809e01a400a80f100ba06f40f08d3d021e003c015841d06ae0dec27e8a47176a2c9402d805517820e3404580f9151500ae027806100d2003c00a811b01e2017469e82cf190613f41ba8bb5164a11ec0b9838c801f003c00a8037055e046c0788689066601746758039046e077c19080330ab601a40de81bf1a7a0184026804f021e004427b81cb0aee05cc38c841d0a520c6c0ca82cf06aa039434d8c8306f600ac33081d302ca0c5c1e44069802a045c5b584fd0e362db202ec01501e2045c14d82f7002a03c414d829100c21a24007804f022e10e402e8bd31646107c16486990d2e314c31680e3148a16940f8808302fa2efa02ec01501e20a6c179801501e21a2413d829900ba0a6c027800f00d206ec0c281d9043608cc128800d011e08143308191075d01a600a80f10d1209ec14c805d0536013c087801103c207c40db84fd148e2c9402d8bc101c219a41bd825101ba01a402a4061801e0054078804d009e2edc5ea8631164e018414d835c80d30304094406197aa043c69e81bd1492078402d8bc301c20dec02a838d011603e4546405d801e098c05781bb04d2076202ac025024a18a2019c30f002b017c5cf8015009e017c08b8b1916c62e84019805500ba032c53f4055822e017c5b18015009e01545d1838d00c1015602a8ba080c3005402f8ba1009e045c5b1806100da2eb2030c11b00b1005602f8ba7023613fc27e8b8d002a2ea2027c05f009e046c5d24037806e03c2027c71b02360e12026c04f056a013202fc00100a5017602f8a7e803f139c1dc801f01d5005600a80d4809f1a242858561056a1b2c0de8289001e06640df404d8536142c09e81cf03bd011e01d81f1028e1a2408b82b3045201741474039855e117a01ac02d010e080c026400d801a1c6c106804f0e362b7c09980390e362b7c27e80f119820034283850f05ba01c40308079006900e638d8adf007213f403c8b0280731c6c56f80f10a0e143c11c843501e20a4438d8adf0a0e143c01484fd1592044c03b807315a2021c0318203060202ec026403595f228a45348b0315ea06a4568400d81e200d456f8047001a0cb466a85070a1e01bc27e8b03161228a457f8af5031a00e45644047808e0eec034407980f201ec00080f7019d01f6131820680f301e41b38ade80f303c408d807905be186203cc07900fa01ec0008007056e008a03ec11b0ab203c430c829b01ce0abc3ac85770bae0ba202dc37f00b501ee07b8af109fa2bba03cc36705422b7a037c68900de088411a4073802e0822038c1bd037e08b4131406f849202e2035c02902f501a6031822d01d90196094809080c701142c28061015e0ab4283806104c6077202fc08b173d01660018c9680a70bbc001825e809700341a1403f8a1e03c201bc29d01ea06ec0df829f04c500d60c3829d0a0e03840248079070e161405882c10506094c07a85df015d00860788bde803f000c684401b8002008c09c806b17ed000e00180010036141404c401b89fe006c001803f0096008428180b7003e0bac0898035006e002c3508bd5062a2f5a01bc08d17aa0b14544401b89fe) (q (ReplayFast.packedGroup 2 0xd6c017801b02f2007c00e8305002e044401e401d800e062a00dc003005e023c13682bd0226015c18283768017002c353401381e2004c116802a802703c40df8013060600aa009c05d008a002c009832b0d4e028200cc0550242028200ac01501e1002e07882af0015005e0038019022a070a00ac0470d12) (ReplayFast.packedGroup 1 0x2680050006000400780050006000400840058006017c5c6400381e2001400a805d001603c40168013001a0da400180190011000e0018007011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20202 : (runProg 6 (evenMask 217) (s20202,get4 s20202 0) p20202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h13 h50 h66 h74 h77 h89 h98 h116 h118 h119
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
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
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s20202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5499,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1063 u17 17),Z6622,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u112 Z2073 112),Z7543,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3320⟩,⟨⟨(R Z190 u66 66),Z5764,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u89 Z1290 89),(R (R Z6934 u13 13) u77 77),(R u89 Z1290 89),(R u89 Z1290 89)⟩,Z2327,Z3651⟩,⟨⟨Z377,(R Z6034 u74 74),Z377,Z377⟩,⟨(R u96 Z1557 96),Z7151,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 (R u49 Z2531 49) 50),Z4791⟩,⟨⟨Z724,(R (R Z6294 u13 13) u77 77),Z724,Z724⟩,⟨(R Z1840 u34 34),Z7363,(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z3005,Z5189⟩⟩,⟨⟨⟨Z88,Z5564,Z88,Z88⟩,⟨Z1122,Z6729,Z1122,Z1122⟩,⟨(R u98 Z2164 98),(R Z7620 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3359⟩,⟨⟨(R Z244 u77 77),Z5807,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1359 u74 74),Z6973,(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2375 112),Z3706⟩,⟨⟨Z472,(R Z6104 u74 74),Z472,Z472⟩,⟨(R u96 Z1601 96),(R (R (R Z7195 u13 13) u74 74) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2648,Z4862⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6342 u13 13) u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1912,(R (R Z7414 u13 13) u77 77),Z1912,Z1912⟩,Z3077,Z5289⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1181 119),(R (R Z6781 u13 13) u77 77),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2217,(R Z7806 u116 116),Z2217,Z2217⟩,Z3460⟩,⟨⟨(R Z294 u66 66),Z5861,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1420 32),(R Z7040 u74 74),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2410 48),Z3856⟩,⟨⟨Z544,(R (R (R Z6174 u13 13) u74 74) u77 77),Z544,Z544⟩,⟨(R u96 Z1650 96),(R Z7257 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u119 (R Z2834 u117 117) 119),Z4929⟩,⟨⟨Z936,Z6404,Z936,Z936⟩,⟨Z1978,(R (R Z7458 u13 13) u77 77),Z1978,Z1978⟩,Z3154,Z5362⟩⟩,⟨⟨⟨Z162,Z5731,Z162,Z162⟩,⟨(R u32 Z1215 32),(R (R Z6886 u13 13) u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2261 48),Z3521⟩,⟨⟨Z342,Z5958,Z342,Z342⟩,⟨(R u89 Z1499 89),(R (R Z7081 u13 13) u77 77),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2474 112),Z4743⟩,⟨⟨Z588,(R Z6224 u74 74),Z588,Z588⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7293 u13 13) u77 77),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u113 (R u89 Z2934 89) 113),Z5064⟩,⟨⟨Z989,Z6468,Z989,Z989⟩,⟨(R u119 Z2023 119),Z7492,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 Z3248 119),Z5407⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5526,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z6644,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7556 u116 116),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3326⟩,⟨⟨(R u1 Z195 1),Z5776,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R (R (R Z6940 u13 13) u77 77) u116 116),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,Z2335,Z3660⟩,⟨⟨Z403,(R (R Z6042 u13 13) u77 77),Z403,Z403⟩,⟨(R u96 Z1561 96),(R Z7162 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2615 113),Z4805⟩,⟨⟨(R Z746 u13 13),(R (R Z6302 u13 13) u77 77),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u98 Z1848 98),Z7380,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z3023 u51 51) u57 57),Z5202⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u118 Z1131 118),(R Z6742 u116 116),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u98 Z2179 98),Z7657,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3397⟩,⟨⟨Z260,Z5832,Z260,Z260⟩,⟨Z1380,Z6981,Z1380,Z1380⟩,(R u112 Z2385 112),Z3760⟩,⟨⟨Z483,(R (R Z6112 u13 13) u77 77),Z483,Z483⟩,⟨(R u96 Z1606 96),(R (R (R Z7201 u13 13) u74 74) u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2780 118),Z4880⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6350,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7420 u13 13) u77 77),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R Z3104 u116 116),Z5306⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5700,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1187 119),(R (R Z6791 u13 13) u77 77),(R u119 Z1187 119),(R u119 Z1187 119)⟩,Z2230,Z3465⟩,⟨⟨(R Z299 u66 66),Z5865,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),(R (R Z7047 u74 74) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2430 112),Z3861⟩,⟨⟨Z551,(R Z6184 u74 74),Z551,Z551⟩,⟨(R u96 Z1655 96),(R Z7264 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u119 (R Z2839 u117 117) 119),Z4971⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6422,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z2001 u55 55),(R (R (R Z7462 u13 13) u77 77) u116 116),(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z3165,Z5370⟩⟩,⟨⟨⟨Z172,Z5742,Z172,Z172⟩,⟨(R u96 Z1229 96),(R Z6895 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2275 112),Z3564⟩,⟨⟨Z349,(R (R Z5970 u13 13) u77 77),Z349,Z349⟩,⟨(R Z1516 u77 77),Z7092,(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u112 Z2479 112),Z4752⟩,⟨⟨(R Z614 u74 74),(R (R Z6234 u13 13) u77 77),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1798,(R (R Z7299 u13 13) u77 77),Z1798,Z1798⟩,Z2946,Z5088⟩,⟨⟨Z999,Z6486,Z999,Z999⟩,⟨(R u48 Z2039 48),Z7498,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u119 Z3257 119),Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5538,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1089 u81 81),(R Z6668 u116 116),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2113,Z7598,Z2113,Z2113⟩,Z3333⟩,⟨⟨(R u1 Z207 1),Z5780,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1307,Z6946,Z1307,Z1307⟩,(R Z2344 u77 77),Z3670⟩,⟨⟨(R u1 Z408 1),Z6050,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1576 32),(R Z7179 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u50 Z2640 50),Z4824⟩,⟨⟨Z768,(R (R Z6318 u13 13) u77 77),Z768,Z768⟩,⟨Z1871,(R (R Z7402 u13 13) u77 77),Z1871,Z1871⟩,Z3047,Z5230⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5585,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R (R Z6758 u74 74) u116 116),Z1142,Z1142⟩,⟨Z2201,Z7670,Z2201,Z2201⟩,Z3427⟩,⟨⟨Z265,Z5849,Z265,Z265⟩,⟨(R u89 Z1398 89),(R Z7010 u116 116),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2389 112),Z3823⟩,⟨⟨Z519,Z6122,Z519,Z519⟩,⟨(R u32 Z1642 32),(R Z7215 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4896⟩,⟨⟨(R u50 Z899 50),Z6372,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R (R Z7427 u13 13) u77 77),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,Z3115,Z5322⟩⟩,⟨⟨⟨Z151,Z5707,Z151,Z151⟩,⟨Z1191,Z6806,Z1191,Z1191⟩,Z2236,Z3495⟩,⟨⟨Z309,Z5869,Z309,Z309⟩,⟨(R u96 Z1451 96),(R Z7062 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2434 112),Z3868⟩,⟨⟨Z561,(R Z6200 u74 74),Z561,Z561⟩,⟨(R u98 Z1749 98),(R Z7270 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u119 (R u118 Z2869 118) 119),Z5009⟩,⟨⟨Z968,Z6438,Z968,Z968⟩,⟨(R u119 Z2013 119),(R (R Z7471 u13 13) u77 77),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R u118 Z3189 118),Z5377⟩⟩,⟨⟨⟨Z176,Z5746,Z176,Z176⟩,⟨(R u96 Z1241 96),(R Z6908 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2285 112),Z3617⟩,⟨⟨Z353,Z5982,Z353,Z353⟩,⟨(R u32 Z1533 32),Z7104,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2483 112),Z4768⟩,⟨⟨(R Z694 u13 13),Z6258,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1812 u97 97),Z7311,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2988,Z5137⟩,⟨⟨Z1018,(R Z6580 u116 116),Z1018,Z1018⟩,⟨(R u48 Z2048 48),Z7504,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1094 u81 81) u117 117),Z6717,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z2134 u97 97),(R Z7606 u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3341⟩,⟨⟨(R u65 Z227 65),Z5787,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1338 89),(R Z6965 u116 116),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2350 48),Z3699⟩,⟨⟨(R u65 Z447 65),Z6070,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1581 32),(R (R (R Z7189 u13 13) u74 74) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u50 Z2644 50),Z4851⟩,⟨⟨Z777,(R (R (R Z6326 u13 13) u77 77) u116 116),Z777,Z777⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7408 u13 13) u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3060,Z5267⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,(R Z6773 u116 116),Z1160,Z1160⟩,⟨Z2205,(R Z7784 u116 116),Z2205,Z2205⟩,Z3437⟩,⟨⟨Z281,Z5855,Z281,Z281⟩,⟨Z1403,(R Z7025 u116 116),Z1403,Z1403⟩,(R u48 Z2404 48),Z3830⟩,⟨⟨Z536,Z6142,Z536,Z536⟩,⟨(R u96 Z1646 96),(R Z7229 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 Z2820 119),Z4915⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6392,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R Z7433 u13 13) u77 77),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,Z3143,Z5353⟩⟩,⟨⟨⟨Z158,Z5720,Z158,Z158⟩,⟨Z1195,(R Z6850 u116 116),Z1195,Z1195⟩,(R u48 Z2247 48),Z3505⟩,⟨⟨Z320,(R (R Z5895 u13 13) u77 77),Z320,Z320⟩,⟨Z1466,(R (R Z7073 u13 13) u77 77),Z1466,Z1466⟩,(R u48 Z2463 48),Z3881⟩,⟨⟨Z565,(R Z6208 u74 74),Z565,Z565⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z7280 u74 74) u116 116),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2927 113),Z5053⟩,⟨⟨(R Z983 u81 81),Z6458,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u119 Z2017 119),(R (R Z7486 u13 13) u77 77),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3207,Z5393⟩⟩,⟨⟨⟨Z186,Z5750,Z186,Z186⟩,⟨(R u89 Z1281 89),(R (R Z6917 u13 13) u77 77),(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2303,Z3644⟩,⟨⟨Z359,(R Z6006 u116 116),Z359,Z359⟩,⟨(R u96 Z1547 96),(R Z7139 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2512 113),Z4776⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6268,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R Z1817 u97 97),Z7330,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2996 u114 114),Z5147⟩,⟨⟨(R Z1037 u116 116),Z6602,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u112 Z2065 112),(R Z7533 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5502,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z6624,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u112 Z2074 112),Z7544,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3321⟩,⟨⟨(R Z191 u66 66),Z5765,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u89 Z1293 89),(R (R Z6937 u13 13) u77 77),(R u89 Z1293 89),(R u89 Z1293 89)⟩,Z2329,Z3653⟩,⟨⟨Z378,(R Z6036 u74 74),Z378,Z378⟩,⟨(R u96 Z1558 96),(R Z7152 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u119 (R u113 Z2612 113) 119),Z4794⟩,⟨⟨Z741,(R (R Z6296 u13 13) u77 77),Z741,Z741⟩,⟨(R Z1844 u34 34),(R Z7371 u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z3006,Z5192⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5565,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1126,(R Z6731 u74 74),Z1126,Z1126⟩,⟨(R u98 Z2167 98),(R Z7622 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3393⟩,⟨⟨Z247,Z5816,Z247,Z247⟩,⟨Z1360,Z6974,Z1360,Z1360⟩,(R u112 Z2376 112),Z3721⟩,⟨⟨Z475,Z6106,Z475,Z475⟩,⟨(R u96 Z1603 96),(R (R (R (R Z7196 u13 13) u74 74) u77 77) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u118 Z2774 118),Z4865⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6344 u13 13) u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7415 u13 13) u77 77),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3078,Z5290⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1184 119),(R (R Z6785 u13 13) u77 77),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2224,Z7815,Z2224,Z2224⟩,Z3462⟩,⟨⟨(R Z295 u66 66),Z5862,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),(R Z7041 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2411 48),Z3857⟩,⟨⟨Z545,(R (R (R Z6176 u13 13) u74 74) u77 77),Z545,Z545⟩,⟨(R u96 Z1651 96),(R (R Z7259 u74 74) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 (R Z2835 u117 117) 119),Z4937⟩,⟨⟨Z941,Z6414,Z941,Z941⟩,⟨Z1988,(R (R Z7459 u13 13) u77 77),Z1988,Z1988⟩,(R Z3155 u117 117),Z5363⟩⟩,⟨⟨⟨Z163,Z5738,Z163,Z163⟩,⟨(R u32 Z1218 32),Z6887,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2269 112),Z3524⟩,⟨⟨Z345,Z5960,Z345,Z345⟩,⟨(R u89 Z1503 89),Z7082,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2475 112),Z4745⟩,⟨⟨Z590,(R Z6226 u74 74),Z590,Z590⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7294 u13 13) u77 77),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u113 Z2936 113),Z5065⟩,⟨⟨Z992,(R Z6470 u116 116),Z992,Z992⟩,⟨Z2025,Z7493,Z2025,Z2025⟩,Z3250,Z5408⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5529,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1070,Z6646,Z1070,Z1070⟩,⟨(R (R Z2108 u33 33) u57 57),Z7565,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3327⟩,⟨⟨(R u1 Z200 1),Z5777,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R (R Z6943 u13 13) u77 77),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,Z2338,Z3663⟩,⟨⟨Z404,(R (R Z6044 u13 13) u77 77),Z404,Z404⟩,⟨Z1570,Z7170,Z1570,Z1570⟩,(R u113 Z2616 113),Z4817⟩,⟨⟨(R Z747 u13 13),(R (R Z6304 u13 13) u77 77),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u98 Z1857 98),(R Z7385 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R Z3025 u51 51) u57 57),Z5205⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5580,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u118 Z1134 118),(R Z6748 u74 74),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2185 u74 74),Z7664,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3399⟩,⟨⟨Z261,Z5834,Z261,Z261⟩,⟨(R u89 Z1388 89),Z7001,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2386 112),Z3761⟩,⟨⟨Z512,Z6114,Z512,Z512⟩,⟨(R u96 Z1607 96),(R Z7202 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4881⟩,⟨⟨Z883,Z6354,Z883,Z883⟩,⟨Z1924,(R (R Z7421 u13 13) u77 77),Z1924,Z1924⟩,Z3105,Z5309⟩⟩,⟨⟨⟨Z141,Z5702,Z141,Z141⟩,⟨Z1188,Z6793,Z1188,Z1188⟩,Z2231,Z3467⟩,⟨⟨Z300,Z5866,Z300,Z300⟩,⟨(R u96 Z1444 96),(R Z7052 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2431 112),Z3862⟩,⟨⟨Z558,(R Z6186 u74 74),Z558,Z558⟩,⟨(R u96 Z1656 96),(R Z7265 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2864 u54 54) u55 55),Z5001⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z6424,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u119 Z2006 119),(R (R Z7465 u13 13) u77 77),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3181,Z5371⟩⟩,⟨⟨⟨Z173,Z5743,Z173,Z173⟩,⟨(R u96 Z1232 96),(R Z6901 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2279 112),Z3613⟩,⟨⟨Z350,Z5974,Z350,Z350⟩,⟨(R u32 Z1523 32),Z7093,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2480 112),Z4754⟩,⟨⟨Z616,(R (R Z6236 u13 13) u77 77),Z616,Z616⟩,⟨Z1799,(R (R (R Z7301 u13 13) u77 77) u116 116),Z1799,Z1799⟩,(R u50 Z2957 50),Z5106⟩,⟨⟨Z1005,Z6492,Z1005,Z1005⟩,⟨(R u48 Z2044 48),Z7499,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3260,Z5412⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5539,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z1090 u81 81) u117 117),(R Z6672 u116 116),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2116,(R Z7599 u116 116),Z2116,Z2116⟩,Z3335⟩,⟨⟨(R u1 Z213 1),Z5784,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1327,Z6947,Z1327,Z1327⟩,(R Z2345 u77 77),Z3684⟩,⟨⟨(R u1 Z415 1),Z6054,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1577 32),(R (R Z7182 u74 74) u116 116),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u50 Z2641 50),Z4825⟩,⟨⟨(R Z773 u77 77),(R (R Z6320 u13 13) u77 77),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7403 u13 13) u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3051,Z5263⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5586,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,(R Z6761 u74 74),Z1148,Z1148⟩,⟨Z2202,(R Z7676 u116 116),Z2202,Z2202⟩,Z3433⟩,⟨⟨Z267,Z5852,Z267,Z267⟩,⟨(R u89 Z1400 89),Z7014,(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2390 112),Z3826⟩,⟨⟨Z522,Z6134,Z522,Z522⟩,⟨(R u96 Z1643 96),(R Z7219 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R Z2786 u114 114) 118),Z4897⟩,⟨⟨(R u50 Z902 50),Z6376,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u98 Z1957 98),(R (R (R Z7428 u13 13) u77 77) u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3121,Z5330⟩⟩,⟨⟨⟨Z152,Z5711,Z152,Z152⟩,⟨(R u119 Z1192 119),Z6810,(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2237,Z3500⟩,⟨⟨Z310,Z5870,Z310,Z310⟩,⟨(R u96 Z1452 96),(R (R Z7068 u13 13) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2436 112),Z3874⟩,⟨⟨Z562,(R Z6202 u74 74),Z562,Z562⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7271 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u119 (R u118 Z2870 118) 119),Z5011⟩,⟨⟨Z972,Z6440,Z972,Z972⟩,⟨Z2014,(R (R (R Z7476 u13 13) u77 77) u116 116),Z2014,Z2014⟩,(R u118 Z3192 118),Z5379⟩⟩,⟨⟨⟨Z177,Z5747,Z177,Z177⟩,⟨(R u96 Z1244 96),(R (R Z6911 u74 74) u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2286 112),Z3618⟩,⟨⟨Z354,Z5984,Z354,Z354⟩,⟨(R u32 Z1534 32),Z7110,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2484 112),Z4769⟩,⟨⟨(R Z695 u13 13),Z6260,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R Z1813 u97 97),Z7312,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2991,Z5139⟩,⟨⟨Z1027,Z6592,Z1027,Z1027⟩,⟨(R u48 Z2050 48),Z7505,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z6718,Z1095,Z1095⟩,⟨(R Z2135 u97 97),Z7609,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3351⟩,⟨⟨(R u65 Z232 65),Z5788,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1342 89),Z6968,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2352 48),Z3701⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R Z6078 u116 116),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1582 32),(R (R (R Z7190 u13 13) u74 74) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2645,Z4854⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R (R Z7409 u13 13) u77 77),Z1899,Z1899⟩,Z3061,Z5274⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5661,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1165,Z6776,Z1165,Z1165⟩,⟨Z2208,(R Z7797 u116 116),Z2208,Z2208⟩,Z3451⟩,⟨⟨Z282,Z5856,Z282,Z282⟩,⟨Z1406,(R Z7037 u74 74),Z1406,Z1406⟩,(R u48 Z2405 48),Z3831⟩,⟨⟨Z538,(R Z6148 u116 116),Z538,Z538⟩,⟨(R u96 Z1647 96),(R Z7230 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 Z2823 119),Z4921⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6398,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R (R Z7453 u13 13) u77 77),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,Z3147,Z5357⟩⟩,⟨⟨⟨Z159,Z5727,Z159,Z159⟩,⟨Z1201,Z6853,Z1201,Z1201⟩,(R u48 Z2248 48),Z3506⟩,⟨⟨Z336,Z5907,Z336,Z336⟩,⟨Z1475,(R (R Z7075 u13 13) u77 77),Z1475,Z1475⟩,(R u48 Z2471 48),Z3885⟩,⟨⟨Z567,(R (R Z6210 u74 74) u116 116),Z567,Z567⟩,⟨Z1765,(R (R Z7282 u74 74) u116 116),Z1765,Z1765⟩,(R u113 (R u89 Z2928 89) 113),Z5056⟩,⟨⟨(R Z985 u81 81),Z6460,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u119 Z2019 119),(R (R Z7487 u13 13) u77 77),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3211,Z5394⟩⟩,⟨⟨⟨Z187,Z5751,Z187,Z187⟩,⟨(R u89 Z1283 89),Z6920,(R u89 Z1283 89),(R u89 Z1283 89)⟩,Z2309,Z3645⟩,⟨⟨Z366,(R Z6008 u116 116),Z366,Z366⟩,⟨(R u96 Z1548 96),Z7142,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z4778⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z6272 u116 116),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1818,Z7331,Z1818,Z1818⟩,(R Z2997 u114 114),Z5167⟩,⟨⟨(R Z1040 u116 116),(R Z6606 u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2067 112),Z7536,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z6628,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2083,(R Z7546 u116 116),Z2083,Z2083⟩,Z3323⟩,⟨⟨(R Z193 u66 66),Z5774,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1299 89),(R (R Z6938 u13 13) u77 77),(R u89 Z1299 89),(R u89 Z1299 89)⟩,Z2332,Z3654⟩,⟨⟨Z379,Z6038,Z379,Z379⟩,⟨(R u96 Z1559 96),(R Z7160 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u119 (R u113 Z2613 113) 119),Z4796⟩,⟨⟨Z742,(R (R Z6298 u13 13) u77 77),Z742,Z742⟩,⟨(R u98 Z1845 98),Z7374,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3009,Z5193⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5574,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,Z6734,Z1127,Z1127⟩,⟨(R u98 Z2170 98),Z7631,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3394⟩,⟨⟨Z249,Z5830,Z249,Z249⟩,⟨Z1368,Z6979,Z1368,Z1368⟩,(R u112 Z2377 112),Z3756⟩,⟨⟨Z478,Z6108,Z478,Z478⟩,⟨(R u96 Z1604 96),(R (R (R Z7199 u13 13) u74 74) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u118 Z2775 118),Z4868⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6346 u13 13) u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7416 u13 13) u77 77),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3101,Z5298⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1185,(R (R (R Z6787 u13 13) u77 77) u116 116),Z1185,Z1185⟩,⟨Z2226,(R Z7820 u116 116),Z2226,Z2226⟩,Z3463⟩,⟨⟨(R Z296 u66 66),Z5863,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1431 32),(R Z7045 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2428 112),Z3859⟩,⟨⟨Z547,(R Z6178 u74 74),Z547,Z547⟩,⟨(R u96 Z1653 96),(R Z7262 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 (R Z2836 u117 117) 119),Z4940⟩,⟨⟨(R Z957 u17 17),Z6416,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1990,(R (R Z7460 u13 13) u77 77),Z1990,Z1990⟩,(R Z3156 u117 117),Z5368⟩⟩,⟨⟨⟨Z164,Z5739,Z164,Z164⟩,⟨(R u32 Z1219 32),Z6889,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2273 112),Z3525⟩,⟨⟨Z347,(R Z5962 u74 74),Z347,Z347⟩,⟨(R u89 Z1505 89),Z7086,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2476 112),Z4746⟩,⟨⟨Z591,(R Z6228 u74 74),Z591,Z591⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7295 u13 13) u77 77),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u113 (R u89 Z2937 89) 113),Z5067⟩,⟨⟨Z993,(R Z6472 u116 116),Z993,Z993⟩,⟨(R u48 Z2035 48),Z7494,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u119 Z3251 119),Z5409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5534,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,Z6652,Z1071,Z1071⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7572 u116 116),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3328⟩,⟨⟨(R u1 Z201 1),Z5778,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R (R Z6944 u13 13) u77 77),(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,Z2342,Z3665⟩,⟨⟨Z405,Z6046,Z405,Z405⟩,⟨(R u32 Z1573 32),(R (R (R Z7173 u13 13) u74 74) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2617 113),Z4818⟩,⟨⟨(R Z748 u13 13),(R (R Z6314 u13 13) u77 77),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u98 Z1859 98),(R (R Z7398 u13 13) u77 77),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z3041,Z5208⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5581,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 Z1139 118),(R Z6750 u74 74),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2189,Z7665,Z2189,Z2189⟩,Z3412⟩,⟨⟨Z262,Z5836,Z262,Z262⟩,⟨Z1394,(R Z7003 u116 116),Z1394,Z1394⟩,(R u112 Z2387 112),Z3763⟩,⟨⟨Z513,Z6118,Z513,Z513⟩,⟨(R u32 Z1629 32),(R Z7203 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4882⟩,⟨⟨Z895,Z6368,Z895,Z895⟩,⟨(R u98 Z1951 98),(R (R Z7422 u13 13) u77 77),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3108,Z5312⟩⟩,⟨⟨⟨Z148,Z5704,Z148,Z148⟩,⟨(R u119 Z1189 119),Z6794,(R u119 Z1189 119),(R u119 Z1189 119)⟩,Z2232,Z3488⟩,⟨⟨Z302,Z5867,Z302,Z302⟩,⟨(R u96 Z1446 96),Z7059,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2432 112),Z3863⟩,⟨⟨Z559,(R Z6188 u74 74),Z559,Z559⟩,⟨(R u96 Z1657 96),(R (R Z7266 u74 74) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2865 u55 55),Z5004⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6426 u116 116),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2007,(R (R Z7466 u13 13) u77 77),Z2007,Z2007⟩,(R Z3182 u54 54),Z5374⟩⟩,⟨⟨⟨Z174,Z5744,Z174,Z174⟩,⟨(R u96 Z1235 96),(R Z6903 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2280 112),Z3614⟩,⟨⟨Z351,Z5978,Z351,Z351⟩,⟨(R u32 Z1531 32),Z7095,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2481 112),Z4760⟩,⟨⟨(R Z617 u74 74),Z6242,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1801,(R (R Z7304 u13 13) u77 77),Z1801,Z1801⟩,Z2958,Z5107⟩,⟨⟨Z1016,Z6570,Z1016,Z1016⟩,⟨(R u48 Z2045 48),Z7500,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3264,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1091 u81 81) u117 117),Z6708,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R Z2130 u97 97),Z7602,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3337⟩,⟨⟨(R u65 Z221 65),Z5785,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1329 u25 25),Z6951,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R Z2346 u77 77),Z3688⟩,⟨⟨(R u1 Z421 1),Z6056,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1578 32),(R Z7185 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u50 Z2642 50),Z4833⟩,⟨⟨(R Z774 u77 77),(R (R Z6322 u13 13) u77 77),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7404 u13 13) u77 77),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3052,Z5265⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R Z6762 u74 74),Z1154,Z1154⟩,⟨Z2203,(R Z7776 u116 116),Z2203,Z2203⟩,Z3434⟩,⟨⟨Z276,Z5853,Z276,Z276⟩,⟨(R u89 Z1401 89),Z7015,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2401,Z3827⟩,⟨⟨Z531,Z6138,Z531,Z531⟩,⟨(R u96 Z1644 96),(R Z7225 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 Z2818 119),Z4900⟩,⟨⟨(R Z904 u17 17),(R Z6378 u116 116),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u118 Z1958 118),(R (R Z7431 u13 13) u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3135,Z5336⟩⟩,⟨⟨⟨Z154,Z5713,Z154,Z154⟩,⟨(R u119 Z1193 119),Z6815,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2238,Z3501⟩,⟨⟨Z315,Z5871,Z315,Z315⟩,⟨(R u96 Z1456 96),(R (R Z7069 u13 13) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2457 48),Z3875⟩,⟨⟨Z563,(R Z6204 u74 74),Z563,Z563⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z7272 u74 74) u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2921 113),Z5035⟩,⟨⟨Z979,Z6442,Z979,Z979⟩,⟨(R u119 Z2015 119),(R (R (R Z7477 u13 13) u77 77) u116 116),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u118 Z3193 118),Z5380⟩⟩,⟨⟨⟨Z184,Z5748,Z184,Z184⟩,⟨(R u96 Z1245 96),(R Z6914 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2295,Z3620⟩,⟨⟨Z356,Z5994,Z356,Z356⟩,⟨(R u32 Z1535 32),(R Z7112 u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2485 112),Z4774⟩,⟨⟨Z697,Z6262,Z697,Z697⟩,⟨(R Z1814 u97 97),Z7323,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R Z2993 u114 114),Z5143⟩,⟨⟨Z1029,Z6596,Z1029,Z1029⟩,⟨(R u112 Z2058 112),Z7509,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5551,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R Z6725 u116 116),Z1101,Z1101⟩,⟨Z2136,Z7610,Z2136,Z2136⟩,Z3352⟩,⟨⟨(R u65 Z233 65),Z5791,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z6969,Z1348,Z1348⟩,(R u48 Z2363 48),Z3703⟩,⟨⟨Z460,(R Z6080 u116 116),Z460,Z460⟩,⟨(R u96 Z1599 96),(R (R (R Z7193 u13 13) u74 74) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2646,Z4857⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6338 u13 13) u77 77),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1901,(R (R Z7410 u13 13) u77 77),Z1901,Z1901⟩,Z3074,Z5277⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1175,(R (R Z6779 u13 13) u77 77),Z1175,Z1175⟩,⟨Z2209,Z7800,Z2209,Z2209⟩,Z3452⟩,⟨⟨Z289,Z5857,Z289,Z289⟩,⟨Z1411,(R (R (R Z7038 u13 13) u74 74) u77 77),Z1411,Z1411⟩,(R u48 Z2408 48),Z3854⟩,⟨⟨Z541,Z6168,Z541,Z541⟩,⟨(R u96 Z1648 96),(R Z7235 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 Z2831 119),Z4923⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6400,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R (R Z7454 u13 13) u77 77),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R Z3152 u117 117),Z5359⟩⟩,⟨⟨⟨Z160,Z5728,Z160,Z160⟩,⟨(R u32 Z1203 32),(R Z6871 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2254 48),Z3517⟩,⟨⟨Z340,Z5954,Z340,Z340⟩,⟨Z1481,(R (R (R Z7076 u13 13) u77 77) u116 116),Z1481,Z1481⟩,(R u112 Z2472 112),Z4734⟩,⟨⟨Z569,(R (R Z6212 u74 74) u116 116),Z569,Z569⟩,⟨Z1770,(R Z7290 u74 74),Z1770,Z1770⟩,(R u113 Z2930 113),Z5058⟩,⟨⟨(R Z986 u81 81),Z6462,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u119 Z2020 119),(R (R Z7488 u13 13) u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,Z3224,Z5404⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5752,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u89 Z1286 89),(R (R Z6932 u13 13) u77 77),(R u89 Z1286 89),(R u89 Z1286 89)⟩,Z2312,Z3647⟩,⟨⟨Z374,Z6030,Z374,Z374⟩,⟨(R u96 Z1549 96),Z7145,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u50 (R u49 Z2524 49) 50),Z4784⟩,⟨⟨(R Z721 u77 77),Z6288,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1825,Z7335,Z1825,Z1825⟩,(R Z2998 u114 114),Z5182⟩,⟨⟨(R Z1041 u116 116),(R Z6608 u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u112 Z2070 112),Z7539,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5508,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1067 u17 17) u53 53),(R Z6632 u116 116),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7549,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3325⟩,⟨⟨Z194,Z5775,Z194,Z194⟩,⟨(R u89 (R Z1301 u81 81) 89),(R (R Z6939 u13 13) u77 77),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,Z2333,Z3656⟩,⟨⟨Z380,Z6040,Z380,Z380⟩,⟨(R u96 Z1560 96),(R Z7161 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u119 (R u113 Z2614 113) 119),Z4799⟩,⟨⟨(R Z745 u13 13),(R (R Z6300 u13 13) u77 77),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u98 Z1846 98),(R Z7377 u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3018,Z5196⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5576,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u118 Z1128 118),Z6739,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u98 Z2176 98),(R Z7654 u116 116),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3395⟩,⟨⟨Z258,Z5831,Z258,Z258⟩,⟨Z1377,Z6980,Z1377,Z1377⟩,(R u112 Z2378 112),Z3759⟩,⟨⟨Z481,(R (R Z6110 u13 13) u77 77),Z481,Z481⟩,⟨(R u96 Z1605 96),(R (R (R Z7200 u13 13) u74 74) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 Z2776 118),Z4878⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6348 u13 13) u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R (R Z7417 u13 13) u77 77) u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R Z3103 u116 116),Z5305⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5695,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,(R (R Z6790 u13 13) u77 77),Z1186,Z1186⟩,⟨Z2228,(R Z7822 u116 116),Z2228,Z2228⟩,Z3464⟩,⟨⟨(R Z298 u66 66),Z5864,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1432 32),(R Z7046 u74 74),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2429 112),Z3860⟩,⟨⟨Z548,(R Z6182 u74 74),Z548,Z548⟩,⟨(R u96 Z1654 96),(R Z7263 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 (R Z2837 u117 117) 119),Z4946⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6418,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1998 u55 55),(R (R Z7461 u13 13) u77 77),(R Z1998 u55 55),(R Z1998 u55 55)⟩,(R Z3157 u117 117),Z5369⟩⟩,⟨⟨⟨Z165,Z5741,Z165,Z165⟩,⟨(R u32 Z1221 32),Z6893,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2274 112),Z3528⟩,⟨⟨Z348,(R Z5964 u74 74),Z348,Z348⟩,⟨(R u89 Z1510 89),(R Z7089 u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u112 Z2478 112),Z4751⟩,⟨⟨(R Z612 u74 74),(R Z6232 u74 74),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1796,(R (R Z7298 u13 13) u77 77),Z1796,Z1796⟩,(R u113 (R u89 Z2939 89) 113),Z5073⟩,⟨⟨Z995,Z6484,Z995,Z995⟩,⟨(R u48 Z2038 48),(R Z7495 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u119 Z3252 119),Z5410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5537,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z6664 u116 116),Z1076,Z1076⟩,⟨Z2110,Z7576,Z2110,Z2110⟩,Z3331⟩,⟨⟨(R u1 Z206 1),Z5779,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u89 (R Z1306 u81 81) 89),(R (R Z6945 u13 13) u77 77),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,(R Z2343 u77 77),Z3668⟩,⟨⟨Z406,Z6048,Z406,Z406⟩,⟨(R u32 Z1575 32),(R Z7176 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u50 Z2639 50),Z4820⟩,⟨⟨Z749,(R (R Z6316 u13 13) u77 77),Z749,Z749⟩,⟨(R Z1869 u116 116),(R (R Z7399 u13 13) u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3045,Z5227⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5583,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u118 Z1140 118),(R Z6755 u74 74),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2193,(R Z7667 u116 116),Z2193,Z2193⟩,Z3424⟩,⟨⟨Z263,Z5837,Z263,Z263⟩,⟨(R u89 Z1397 89),Z7006,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2388 112),Z3764⟩,⟨⟨Z518,Z6120,Z518,Z518⟩,⟨(R u32 Z1636 32),(R Z7207 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4884⟩,⟨⟨(R u50 Z896 50),Z6370,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u98 Z1955 98),(R (R Z7425 u13 13) u77 77),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3109,Z5313⟩⟩,⟨⟨⟨Z150,Z5706,Z150,Z150⟩,⟨(R u119 Z1190 119),Z6798,(R u119 Z1190 119),(R u119 Z1190 119)⟩,Z2233,Z3489⟩,⟨⟨Z308,Z5868,Z308,Z308⟩,⟨(R u96 Z1450 96),Z7060,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2433 112),Z3866⟩,⟨⟨Z560,(R Z6198 u74 74),Z560,Z560⟩,⟨(R u96 Z1658 96),(R Z7269 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2866 u54 54),Z5008⟩,⟨⟨Z967,(R Z6428 u116 116),Z967,Z967⟩,⟨(R u119 Z2009 119),(R (R (R Z7468 u13 13) u77 77) u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z3184 u54 54),Z5376⟩⟩,⟨⟨⟨Z175,Z5745,Z175,Z175⟩,⟨(R u96 Z1238 96),(R Z6905 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2281 112),Z3615⟩,⟨⟨Z352,Z5980,Z352,Z352⟩,⟨(R u32 Z1532 32),(R Z7101 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2482 112),Z4763⟩,⟨⟨Z690,Z6246,Z690,Z690⟩,⟨Z1808,(R (R Z7305 u13 13) u77 77),Z1808,Z1808⟩,Z2959,Z5132⟩,⟨⟨Z1017,Z6576,Z1017,Z1017⟩,⟨(R u48 Z2047 48),Z7503,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5541,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1093 u81 81) u117 117),Z6715,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z2133 u97 97),Z7603,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3339⟩,⟨⟨(R u65 Z226 65),Z5786,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1335 89),Z6959,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R Z2347 u77 77),Z3697⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z6066,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1580 32),(R (R (R Z7188 u13 13) u74 74) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u50 Z2643 50),Z4843⟩,⟨⟨Z775,(R (R Z6324 u13 13) u77 77),Z775,Z775⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7405 u13 13) u77 77) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3054,Z5266⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1159,Z6770,Z1159,Z1159⟩,⟨Z2204,Z7779,Z2204,Z2204⟩,Z3436⟩,⟨⟨Z277,Z5854,Z277,Z277⟩,⟨(R u89 Z1402 89),(R Z7024 u116 116),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u48 Z2402 48),Z3829⟩,⟨⟨Z534,Z6140,Z534,Z534⟩,⟨(R u96 Z1645 96),(R Z7226 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u119 Z2819 119),Z4903⟩,⟨⟨Z920,(R Z6380 u116 116),Z920,Z920⟩,⟨(R u118 Z1960 118),(R (R Z7432 u13 13) u77 77),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3141,Z5337⟩⟩,⟨⟨⟨Z156,Z5714,Z156,Z156⟩,⟨(R u119 Z1194 119),Z6826,(R u119 Z1194 119),(R u119 Z1194 119)⟩,Z2240,Z3503⟩,⟨⟨Z316,Z5872,Z316,Z316⟩,⟨(R u96 Z1457 96),(R (R Z7070 u13 13) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2462 48),Z3878⟩,⟨⟨Z564,(R Z6206 u74 74),Z564,Z564⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7275 u74 74),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2924 113),Z5049⟩,⟨⟨Z980,Z6448,Z980,Z980⟩,⟨Z2016,(R (R (R Z7478 u13 13) u77 77) u116 116),Z2016,Z2016⟩,(R u118 Z3202 118),Z5381⟩⟩,⟨⟨⟨Z185,Z5749,Z185,Z185⟩,⟨(R u96 Z1247 96),(R Z6915 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2301,Z3642⟩,⟨⟨Z357,Z5998,Z357,Z357⟩,⟨(R u96 Z1546 96),Z7138,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2487 112),Z4775⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z6266,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R Z1815 u97 97),Z7325,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2994 u114 114),Z5146⟩,⟨⟨Z1036,Z6600,Z1036,Z1036⟩,⟨(R u112 Z2061 112),Z7511,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5562,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,Z6728,Z1116,Z1116⟩,⟨Z2146,Z7616,Z2146,Z2146⟩,Z3357⟩,⟨⟨(R u65 Z239 65),Z5806,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1351,Z6970,Z1351,Z1351⟩,(R u48 Z2364 48),Z3704⟩,⟨⟨Z471,(R Z6102 u74 74),Z471,Z471⟩,⟨(R u96 Z1600 96),(R (R (R Z7194 u13 13) u74 74) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2647,Z4858⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6340 u13 13) u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1906,(R (R Z7411 u13 13) u77 77),Z1906,Z1906⟩,Z3075,Z5288⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5669,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u119 Z1178 119),(R (R Z6780 u13 13) u77 77),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2211,(R Z7805 u116 116),Z2211,Z2211⟩,Z3456⟩,⟨⟨Z293,Z5859,Z293,Z293⟩,⟨(R u32 Z1414 32),(R Z7039 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2409 48),Z3855⟩,⟨⟨Z542,(R Z6170 u74 74),Z542,Z542⟩,⟨(R u96 Z1649 96),(R Z7237 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 Z2832 119),Z4927⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6402,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1977,(R (R (R Z7455 u13 13) u77 77) u116 116),Z1977,Z1977⟩,(R Z3153 u117 117),Z5360⟩⟩,⟨⟨⟨Z161,Z5729,Z161,Z161⟩,⟨(R u32 Z1209 32),(R Z6884 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2259 48),Z3519⟩,⟨⟨Z341,Z5956,Z341,Z341⟩,⟨(R u89 Z1497 89),(R (R Z7079 u13 13) u77 77),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2473 112),Z4735⟩,⟨⟨Z579,(R Z6222 u74 74),Z579,Z579⟩,⟨(R Z1787 u33 33),(R Z7291 u74 74),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2933 113),Z5063⟩,⟨⟨(R Z988 u81 81),Z6466,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u119 Z2022 119),Z7489,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3236 u55 55),Z5405⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5762,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u89 Z1287 89),(R (R Z6933 u13 13) u77 77),(R u89 Z1287 89),(R u89 Z1287 89)⟩,Z2326,Z3649⟩,⟨⟨Z375,Z6032,Z375,Z375⟩,⟨(R u96 Z1556 96),(R Z7146 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u50 (R u49 Z2526 49) 50),Z4785⟩,⟨⟨(R Z723 u74 74),Z6292,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1828,Z7340,Z1828,Z1828⟩,Z2999,Z5183⟩,⟨⟨Z1042,Z6620,Z1042,Z1042⟩,⟨(R u112 Z2071 112),(R Z7540 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3319,Z5483⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20202 ok20202)
