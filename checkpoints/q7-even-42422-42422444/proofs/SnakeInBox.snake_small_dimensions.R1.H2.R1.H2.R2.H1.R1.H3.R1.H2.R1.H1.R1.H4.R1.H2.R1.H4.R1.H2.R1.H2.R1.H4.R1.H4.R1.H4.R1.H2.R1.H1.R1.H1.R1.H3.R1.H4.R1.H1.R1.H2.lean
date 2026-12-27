import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s41641 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3547567) (lf 9224254827052323602458) (lf 1138821)) (node (lf 12550774923) (lf 8043537106642709839900) (lf 9224444021117626990696) (lf 12550774923)) (node (lf 12101532535098593321030) (lf 9372081032898448162936) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 761945) (lf 7453286323483111211020) (lf 761945) (lf 761945))) (node (node (lf 6346382602072256233604) (lf 3195205) (lf 7748542328248197529636) (lf 6346382602072256233604)) (node (lf 102816619602099) (lf 7527109338470707314718) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 10805739540) (lf 131405532717255) (lf 131405532717255)) (node (lf 1958123) (lf 6567779558648170446862) (lf 1958123) (lf 1958123))) (node (node (lf 14429905055) (lf 3162487) (lf 134151559610406) (lf 14429905055)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206597) (lf 891820489163980868) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641205941) (lf 9003083042754686468110) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12819095695) (lf 981902379597906006) (lf 9003083072441500418116) (lf 12819095695)) (node (lf 12819325111) (lf 9150548933142830039098) (lf 12819325111) (lf 12819325111)) (node (lf 67626072629275) (lf 17248993398) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445885018) (lf 9076689878363098628116) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 581671) (lf 3473689) (lf 9224317877447106904090) (lf 581671)) (node (lf 12684992677) (lf 8855247889082935050268) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 891801246301208588) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105561) (lf 9002902897670079692812) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431691) (lf 3260747) (lf 134151425392676) (lf 113809185431691)) (node (lf 101716973740181) (lf 8043744273325080887326) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 1157552657918656538) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090799) (lf 91268994875406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50029859676187) (lf 3309947) (lf 9076689894855773044786) (lf 50029859676187)) (node (lf 1531963) (lf 9371765743541136310324) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822150) (lf 945864778902454305) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 69826975031351) (lf 6125057704176870785044) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 160532187643941) (lf 7379409277394614468624) (lf 9002956972751445442630) (lf 160532187643941)) (node (lf 1564857) (lf 9371909869724328706120) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 7748272099076415275020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 8781695095570539806740) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597722763) (lf 3162407) (lf 7453232293481722200100) (lf 9597722763)) (node (lf 16040452263) (lf 9371846795140289593372) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 1157533965415399438) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 134149814779916) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090458612408332) (lf 3318163) (lf 9076599816266155704358) (lf 10035389090458612408332)) (node (lf 9002857885867424759972) (lf 9150422822457658785832) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1157522971909570598) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 8781532962685419290638) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 981871590655615114) (lf 878288799225069596) (lf 134152364916786) (lf 981871590655615114)) (node (lf 16845856923) (lf 9371783759039157452854) (lf 16845856923) (lf 16845856923)) (node (lf 5973401685) (lf 1044946171204288545) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 7748380189865518874644) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1368103) (lf 9371873810140984098832) (lf 8781596046065551425610) (lf 1368103)) (node (lf 1630403) (lf 9150548944137946316878) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 9002677717688710758412) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227999) (lf 7453223280784909303834) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1207006484530167821) (lf 3309875) (lf 7305793448880598712356) (lf 1207006484530167821)) (node (lf 11879702701) (lf 7379454321087469649950) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989720716) (lf 738678859507204116) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905372803273) (lf 9002677718788222386190) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516339658901) (lf 3309929) (lf 7748542329347709157414) (lf 99516339658901)) (node (lf 135802102669479) (lf 9371927866530652176424) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369429) (lf 1157555957258895398) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007157) (lf 9002920913168100835342) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730837) (lf 954870335466537012) (lf 8781560013969997512772) (lf 121508719730837)) (node (lf 16980091067) (lf 9298239977124063477814) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 1157555960211685458) (lf 14564368537) (lf 14564368537)) (node (lf 136905641107641) (lf 9224173758960495902740) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11342766245) (lf 6198817663272125448220) (lf 9224480033421971603530) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 9372081013107238862932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054815) (lf 8781388846397831544844) (lf 6376054815) (lf 6376054815)) (node (lf 1056889) (lf 9002758790178584969242) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1155205) (lf 3375377) (lf 108861986488346) (lf 1155205)) (node (lf 15772115083) (lf 9371720694350722990108) (lf 15772115083) (lf 15772115083)) (node (lf 128106595147973) (lf 141302814277665) (lf 128106595147973) (lf 128106595147973)) (node (lf 729121) (lf 9002812825677532119052) (lf 729121) (lf 729121))) (node (node (lf 7527046286980976582788) (lf 3342661) (lf 9002920925262728740900) (lf 7527046286980976582788)) (node (lf 1089973376620331187) (lf 8043618172535514284062) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131405532717199) (lf 1157559254585868308) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 7748371179367729233934) (lf 1957999) (lf 1957999))) (node (node (lf 117659959279768) (lf 3309943) (lf 9224471006431507546150) (lf 117659959279768)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 8117540287063797563540) (lf 1157552660737228868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664330421) (lf 9224480000436622770190) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270367) (lf 7379382255796850196496) (lf 9224471022924181962820) (lf 270367)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439131) (lf 1157560360137310318) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067163867) (lf 111060607123476) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 11342651525) (lf 3244315) (lf 9224416956638909235226) (lf 11342651525)) (node (lf 103915460010125) (lf 9371765730346996776988) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979623499) (lf 1157559254048997388) (lf 58829979623499) (lf 58829979623499)) (node (lf 9445732885817342951584) (lf 8560199054298754662412) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 3457357) (lf 9076870031144286797860) (lf 113810124955787)) (node (lf 134702859460787) (lf 9371927861033094037534) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436448841) (lf 1157555956453589018) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485263) (lf 7453286324582622838798) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1270064574955225115) (lf 3473789) (lf 111062620389426) (lf 1270064574955225115)) (node (lf 11585104751533025091610) (lf 9150503893848021368884) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384967) (lf 1157552660871446598) (lf 14564384967) (lf 14564384967)) (node (lf 1684415537855774774) (lf 7453223277486374420500) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 125905692598437) (lf 7379472327789397770256) (lf 9076843028238220197958) (lf 125905692598437)) (node (lf 1548473) (lf 9372062992111659581512) (lf 1548473) (lf 1548473)) (node (lf 9224362949183415074970) (lf 9002650696090946486284) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025499227619388) (lf 134150351650836) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 10403045515) (lf 3326247) (lf 8781397866791225835556) (lf 10403045515)) (node (lf 105015105872015) (lf 8043735265026314502172) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 1157536164438687758) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 9224443970540092112908) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3473761) (lf 7748515307749944885286) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 9371846801737359360040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 50033618231379) (lf 891803990382395425) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464106941382832) (lf 7453376396575170412558) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1286173) (lf 878304192522305566) (lf 9224443991430813040690) (lf 1286173)) (node (lf 4094124077) (lf 9150503894947532996662) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 13557309514) (lf 5973385289) (lf 5973385289)) (node (lf 66528306077753) (lf 9002758786880050085908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100067236446375) (lf 6862891440528599253016) (lf 127556905664586) (lf 100067236446375)) (node (lf 46734412161093) (lf 9150566958536455831630) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 6125012663782550487052) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889967) (lf 8781388854094412939290) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 95118293049483) (lf 3359031) (lf 107763145932836) (lf 95118293049483)) (node (lf 11879686313) (lf 6862972508620426952734) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 801729254290505748) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117024664621449416) (lf 6125012664882062114830) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 99516339626117) (lf 3285391) (lf 9076707902657212792870) (lf 99516339626117)) (node (lf 135802505322675) (lf 9372062974519473537064) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327672045637) (lf 1157560355305472038) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 115458251046926) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414157133615939724) (lf 1135014320561684532) (lf 8560235113882099269700) (lf 8117414157133615939724)) (node (lf 12684992669) (lf 9372080996614564446262) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1157560358258262098) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 8560172037099036901396) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416524455) (lf 6715326497336932417564) (lf 9224416987425234813010) (lf 12416524455)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 6567788564747913576460) (lf 14967070935) (lf 14967070935)) (node (lf 2105593) (lf 7305712378589747757082) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 10000375941) (lf 3490065) (lf 9224263834251578359834) (lf 10000375941)) (node (lf 128655344107658) (lf 7527055294175667142684) (lf 128655344107658) (lf 128655344107658)) (node (lf 14564270279) (lf 725160913262510092) (lf 14564270279) (lf 14564270279)) (node (lf 1827025) (lf 107761535320076) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3375433) (lf 115459727441956) (lf 25840603766799)) (node (lf 1482805) (lf 9371783745845017919518) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 738678859909857306) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574799) (lf 9076536752677232869390) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1261056277933719577) (lf 3449251) (lf 7748515314347014651954) (lf 1261056277933719577)) (node (lf 16711622839) (lf 8043708253324154880046) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834291348) (lf 1098986069003108385) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040563618382004) (lf 7305604288900155785236) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1319071) (lf 6862891436130552741904) (lf 111063962566726) (lf 1319071)) (node (lf 17114325167) (lf 9371864833728054919240) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 5460875833932270125068) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578660539) (lf 9224281845351552991252) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13490135185) (lf 3391773) (lf 137449289236506) (lf 13490135185)) (node (lf 11142112670088899641358) (lf 8043618171436002656284) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486246157188972619) (lf 1157509776159227918) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1876163) (lf 115458116829196) (lf 1876163) (lf 1876163))) (node (node (lf 927828394321764490) (lf 3227987) (lf 7231925408891845099558) (lf 927828394321764490)) (node (lf 101716973625493) (lf 9371756729744811786280) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965201) (lf 1125988427864424474) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374702) (lf 9002812826777043746830) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 120407194837147) (lf 3383707) (lf 9224281861844227407922) (lf 120407194837147)) (node (lf 16845873339) (lf 9298113875234985246772) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 1157555959406379078) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 8781388850795878055956) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413499013) (lf 8043564121643404345360) (lf 135253218738246) (lf 99517413499013)) (node (lf 1515697) (lf 9298239989218691383372) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 6124985642184786214924) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 9076870022348193775636) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13624369291) (lf 3522857) (lf 7231925407792333471780) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 8855419025868775440412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 10805690382) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500509225) (lf 6567707501054132387854) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 29139004497941) (lf 3162467) (lf 9002893904764476096550) (lf 29139004497941)) (node (lf 34638307680295) (lf 7896134297435675148328) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505596499) (lf 909818394999078950) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662547) (lf 8781541969884674048014) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537051025421) (lf 1116999921246863400) (lf 108864805060676) (lf 33537051025421)) (node (lf 4094074909) (lf 9371873831031705026614) (lf 4094074909) (lf 4094074909)) (node (lf 5973286937) (lf 1107996569813041226) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 7305712375291212873748) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1384489) (lf 7379409281792660979736) (lf 130855440597066) (lf 1384489)) (node (lf 178126521466949) (lf 9298239990318203011150) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832738461) (lf 9076491715581447454732) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388927) (lf 6567788572444494970906) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 95117487743109) (lf 3375425) (lf 9224254832549881741348) (lf 95117487743109)) (node (lf 16174686377) (lf 7822230222052832739358) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929432590) (lf 1157532866306408468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117024664621220008) (lf 7748326143371455447054) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 810733705035423876) (lf 3457393) (lf 8781596026274342125606) (lf 810733705035423876)) (node (lf 12819292327) (lf 8043618180232095678508) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530389) (lf 1157536166854606898) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028083) (lf 9224317870850037137422) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 52228882915343) (lf 981891933633462330) (lf 9224317900536851087428) (lf 52228882915343)) (node (lf 4228341807) (lf 8043699252721969889338) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 1157555961688080488) (lf 52232909905995) (lf 52232909905995)) (node (lf 69827377979483) (lf 9076680871163843870740) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 128104984289445) (lf 7822131141761518780444) (lf 137453047332946) (lf 128104984289445)) (node (lf 1468220762757857351) (lf 9372081014206750490710) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038159) (lf 7748380185467472363532) (lf 14967038159) (lf 14967038159)) (node (lf 3252619) (lf 8781451904489196240922) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 13221666949) (lf 3293461) (lf 8560235090792355086362) (lf 13221666949)) (node (lf 1351112876781576204) (lf 7527082315773431414812) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14564270277) (lf 747686058225090572) (lf 14564270277) (lf 14564270277)) (node (lf 1810641) (lf 7748524300655548481548) (lf 1810641) (lf 1810641))) (node (node (lf 5301985295) (lf 3539273) (lf 9224317882944665042980) (lf 5301985295)) (node (lf 64324987297813) (lf 8043699237328807100446) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297806) (lf 882794047985975322) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324271) (lf 7305658328797149446158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1777817) (lf 3187075) (lf 7453376416366379712562) (lf 1777817)) (node (lf 12416524441) (lf 8855401021365870575662) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470535) (lf 909835981346619425) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 8781343814799604269076) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 8043483056850111528976) (lf 9224281872839343685702) (lf 1351717)) (node (lf 1056831) (lf 8855392028460266979400) (lf 1056831) (lf 1056831)) (node (lf 138003407855819) (lf 6567680478356856487948) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501002938) (lf 9002956945263654748180) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 109961364504708) (lf 3195173) (lf 9224480007033692536858) (lf 109961364504708)) (node (lf 16040468655) (lf 9371783744745506291740) (lf 16040468655) (lf 16040468655)) (node (lf 8043708269824413548682) (lf 1157522970298957838) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 133056612303042) (lf 127552744914956) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 1187857) (lf 3391829) (lf 8560090982201348735014) (lf 1187857)) (node (lf 134702859460773) (lf 9371765736944066543656) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 1098968479837356068) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323209264) (lf 7453367389375915655182) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 102815008776331) (lf 878296495538143256) (lf 9076743938051301589042) (lf 102815008776331)) (node (lf 16845889723) (lf 9372026952319524274228) (lf 16845889723) (lf 16845889723)) (node (lf 14967038151) (lf 1126008769299300422) (lf 14967038151) (lf 14967038151)) (node (lf 1144050661371822294) (lf 6567788569145960087572) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1026919682631073957) (lf 9150485859658302554128) (lf 9224471024023693590598) (lf 1026919682631073957)) (node (lf 2105521) (lf 9372081008709192351820) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 7748299120674179547148) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606779068) (lf 6125057707475405668378) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 42333143965709) (lf 3359023) (lf 97867541135396) (lf 42333143965709)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 1157560353694859278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803301) (lf 7748299121773691174926) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1243022086335823893) (lf 3309923) (lf 7748524314949199642662) (lf 1243022086335823893)) (node (lf 101717107957927) (lf 9371873823335123632168) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771796639938) (lf 1157552658723962918) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16577880243) (lf 7748542316153569624078) (lf 16577880243) (lf 16577880243))) (node (node (lf 121506572230805) (lf 878300895061114926) (lf 9224263857341322543172) (lf 121506572230805)) (node (lf 8389107741) (lf 9298122883533751631926) (lf 8389107741) (lf 8389107741)) (node (lf 16711885015) (lf 1157552661676752978) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456473) (lf 97866467393556) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10920940896786848227366) (lf 9371765728147973521432) (lf 9076870052035007725642) (lf 10920940896786848227366)) (node (lf 125908377215173) (lf 9371927890719907987540) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604059) (lf 7453223273088327909388) (lf 8523604059) (lf 8523604059)) (node (lf 9445881518900173848766) (lf 7748380193164053757978) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 95118293049477) (lf 3506497) (lf 8781541981979301953572) (lf 95118293049477)) (node (lf 1378133375436881971) (lf 8043600158137004769310) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405666967751) (lf 945837291111456788) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960523) (lf 9002704740385986658318) (lf 7449960523) (lf 7449960523))) (node (node (lf 954862087519248516) (lf 3178869) (lf 127554489745446) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 9371900847131911159852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 17248436274) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 130851414065166) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10671579279) (lf 981897981551394894) (lf 9224416979728653418564) (lf 10671579279)) (node (lf 8523341879) (lf 9371873833230728282170) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195803) (lf 17248927854) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731871803) (lf 8560181044298291658772) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15637881001) (lf 9150296715071022415900) (lf 9076897078030818508882) (lf 15637881001)) (node (lf 117661167575234) (lf 9372081016405773746266) (lf 117661167575234) (lf 117661167575234)) (node (lf 14966972575) (lf 9002758782482003574796) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 7305793443383040573466) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1597573) (lf 3178765) (lf 7453376403172240179226) (lf 1597573)) (node (lf 15772115117) (lf 9371702679952213475356) (lf 134156391448686) (lf 15772115117)) (node (lf 12101532535098593321028) (lf 88520216551438) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 761937) (lf 7748434228663000907788) (lf 761937) (lf 761937))) (node (node (lf 7526974222789667537028) (lf 3227973) (lf 8560199067492894195748) (lf 7526974222789667537028)) (node (lf 133602945179827) (lf 7600896314765679738910) (lf 133602945179827) (lf 133602945179827)) (node (lf 113813078204559) (lf 17248190484) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 7231862345302922264590) (lf 16846250187) (lf 16846250187))) (node (node (lf 12215107736) (lf 3211639) (lf 135251071254566) (lf 12215107736)) (node (lf 8120639541) (lf 9150404811357684154414) (lf 8120639541) (lf 8120639541)) (node (lf 121510330671253) (lf 909834887673495620) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641074869) (lf 9224443971639603740686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14966579343) (lf 1144031966183538774) (lf 9076870048736472842308) (lf 14966579343)) (node (lf 12819325103) (lf 9298122885732774887482) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357895706) (lf 16778535034) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946297033705294348346) (lf 9224263830953043476500) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 10268844165) (lf 3490073) (lf 127553684439066) (lf 10268844165)) (node (lf 11611185293) (lf 9371756723147742019612) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 945844441829752844) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 9076689873965052117004) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 3293515) (lf 135250937036836) (lf 96217938927759)) (node (lf 134702591025331) (lf 8855419026968287068190) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465225) (lf 10805788698) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735759) (lf 9002758783581515202574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738724379) (lf 3391869) (lf 9224263847445717893170) (lf 50031738724379)) (node (lf 67624059232283) (lf 8043618184630142189620) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311441748167) (lf 945864784204152902) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537923154006) (lf 6567779561946705330196) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 160532187676709) (lf 7526983229984559317008) (lf 9224317901636362715206) (lf 160532187676709)) (node (lf 1564849) (lf 9150666034429723279432) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 8559928838321111941132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084829) (lf 9076843000750429503508) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 10403029131) (lf 3211559) (lf 7748380198661611896868) (lf 10403029131)) (node (lf 12819226767) (lf 8043699236229295472668) (lf 12819226767) (lf 12819226767)) (node (lf 44535388921869) (lf 909805195020738574) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443547813) (lf 135249326424076) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956877) (lf 3375457) (lf 9224173768856100552742) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 7600959370658021179432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027399313) (lf 882796790993436705) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 9002893891570336563214) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 981886983952629915) (lf 878304192388087836) (lf 137450899849266) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 8855337975369133785142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 1044946175029739594) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 8560036929110215540756) (lf 2039929) (lf 2039929))) (node (node (lf 3691323431) (lf 9372026932528314974224) (lf 9002956974950468698186) (lf 3691323431)) (node (lf 1663171) (lf 9298122896727891165262) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 9076464693983683182604) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 7748371185964799000602) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 86321394720907) (lf 3326259) (lf 7453367401470543560740) (lf 86321394720907)) (node (lf 11879702697) (lf 8043537107742221467678) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 1157515274120101908) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 9076464695083194810382) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516071190661) (lf 3211631) (lf 111061815083046) (lf 99516071190661)) (node (lf 16577405111) (lf 9150666016837537234984) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158341) (lf 1098969579348983846) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 9076707889463073259534) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6936696433977169445004) (lf 981891933230809140) (lf 9002920942854914785348) (lf 6936696433977169445004)) (node (lf 12685058221) (lf 9372026953419035902006) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1098993765584617505) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812360920) (lf 7305793440084505690132) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104447402149) (lf 6346391615862070296604) (lf 127557442535506) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 9150566962934502342742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604047) (lf 9002749775282748817420) (lf 8523604047) (lf 8523604047)) (node (lf 1056881) (lf 9076545766473557393434) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1220741) (lf 3408145) (lf 8781541976481743814682) (lf 1220741)) (node (lf 102266259734666) (lf 6715398554930970476572) (lf 102266259734666) (lf 102266259734666)) (node (lf 13490512069) (lf 2105377) (lf 13490512069) (lf 13490512069)) (node (lf 106390194915959185433296928) (lf 9224173754562449391628) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1171471) (lf 3162439) (lf 9076707901557701165092) (lf 1171471)) (node (lf 133053122248883) (lf 8855274911780210950174) (lf 133053122248883) (lf 133053122248883)) (node (lf 131406606491847) (lf 1107974028952256532) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574827) (lf 90169483231246) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14362787998) (lf 3375481) (lf 9224480013630762303526) (lf 14362787998)) (node (lf 12416639157) (lf 9371783754641110941742) (lf 12416639157) (lf 12416639157)) (node (lf 9003002018649834406036) (lf 13154656324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705544077493) (lf 6051225691885624573972) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 270365) (lf 5829873768000938803216) (lf 9224480030123436720196) (lf 270365)) (node (lf 12819292319) (lf 9298140900131284402234) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 1157562559160598638) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578857147) (lf 8781559987581718446100) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 13490135173) (lf 3277083) (lf 130852219371546) (lf 13490135173)) (node (lf 846773498580074636) (lf 7600896313666168111132) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1486237360290627659) (lf 1125988426924900364) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2900074) (lf 111060070252556) (lf 2900074) (lf 2900074))) (node (node (lf 113811198697611) (lf 3539279) (lf 9224443983734231646244) (lf 113811198697611)) (node (lf 99517816152213) (lf 9372080983420424912926) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965261) (lf 1157559254988521498) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485231) (lf 7748434229762512535566) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1270064576834273307) (lf 3506557) (lf 8781560004074392862770) (lf 1270064576834273307)) (node (lf 12685107379) (lf 9371864822732938641460) (lf 12685107379) (lf 12685107379)) (node (lf 16577667287) (lf 13288874054) (lf 16577667287) (lf 16577667287)) (node (lf 140204444672215) (lf 7748371182666264117268) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517145063557) (lf 7600833256674315042832) (lf 9224416980828165046342) (lf 99517145063557)) (node (lf 1548465) (lf 9372081006510169096264) (lf 1548465) (lf 1548465)) (node (lf 9224371956382669815962) (lf 9076437672385918910476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 135249863294996) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1171595) (lf 3424553) (lf 9002758795676143108132) (lf 1171595)) (node (lf 131404458746023) (lf 9371900838335818137628) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249052440094493458500) (lf 945844441963970574) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642313) (lf 5682263785514463297550) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 3490145) (lf 8560172046994641551398) (lf 14026940557)) (node (lf 1499191) (lf 8855355982071061905448) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 891803996489564198) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153054011328954544) (lf 7748524301755060109326) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 15944730714125) (lf 981891931754414110) (lf 7453376426261984362564) (lf 15944730714125)) (node (lf 4094124061) (lf 9371864823832450269238) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 17248632906) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950943320) (lf 9076545763175022510100) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11678318759) (lf 7379400274593406222360) (lf 8781695125257353756746) (lf 11678318759)) (node (lf 1459212463857270853) (lf 9298140911126400680014) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353237) (lf 6567734521552385032204) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889951) (lf 9002749782979330211866) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 112710479093899) (lf 3359035) (lf 8781532974780047196196) (lf 112710479093899)) (node (lf 11879686289) (lf 7379481342685233922078) (lf 11879686289) (lf 11879686289)) (node (lf 61029271330887) (lf 1157522970701611028) (lf 61029271330887) (lf 61029271330887)) (node (lf 1117024664621449384) (lf 6567734522651896659982) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 117108525670533) (lf 3309935) (lf 9224281855247157641254) (lf 117108525670533)) (node (lf 12282388647) (lf 9372080988917983051816) (lf 12282388647) (lf 12282388647)) (node (lf 64327135043605) (lf 1125991177113255974) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407239156768820) (lf 8781596013080202592270) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8117414157133615890572) (lf 963877534855512118) (lf 115461874925636) (lf 8117414157133615890572)) (node (lf 16980091053) (lf 8043681238323460374586) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 1126015366369067090) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854496202495295672) (lf 107762072190996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128105521160359) (lf 6862900449926877265948) (lf 130855977467986) (lf 128105521160359)) (node (lf 5302198343) (lf 9298239994716249522262) (lf 5302198343) (lf 5302198343)) (node (lf 14967070927) (lf 7231871351402665394188) (lf 14967070927) (lf 14967070927)) (node (lf 2105585) (lf 7748434236359582302234) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 11074117765) (lf 3522833) (lf 111061009776666) (lf 11074117765)) (node (lf 128655344124042) (lf 7600842270470639566876) (lf 128655344124042) (lf 128655344124042)) (node (lf 15638012103) (lf 725164211797442572) (lf 15638012103) (lf 15638012103)) (node (lf 2105567) (lf 8781532961585907662860) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3424585) (lf 8781596025174830497828) (lf 43432789811215)) (node (lf 29140480991253) (lf 8043681222930297585694) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297862) (lf 747686059164614682) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574767) (lf 9224110705267177717774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573028833030774804) (lf 3473785) (lf 107764085456946) (lf 10330573028833030774804)) (node (lf 12416622761) (lf 8855364992568851546158) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 1098986072023400516) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 7748326146669990330388) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1319069) (lf 7379400270195359711248) (lf 8781560015069509140550) (lf 1319069)) (node (lf 17114325151) (lf 8855365006862502707272) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 5682236762817187397644) (lf 122610245066907) (lf 122610245066907)) (node (lf 138005018534075) (lf 8560235087493820203028) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13490266257) (lf 3490077) (lf 9224443978236673507354) (lf 13490266257)) (node (lf 91277957943850287122137102) (lf 8855274910680699322396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410416455883) (lf 738678859104550926) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 8781596011980690964492) (lf 1990891) (lf 1990891))) (node (node (lf 927837190414786698) (lf 3277139) (lf 7305712385186817523750) (lf 927837190414786698)) (node (lf 134702591025317) (lf 7379517376979811090472) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027448525) (lf 1157562553523453978) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317913600174) (lf 9076599803072016171022) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 102814874558603) (lf 3506559) (lf 115460666966066) (lf 102814874558603)) (node (lf 12819325107) (lf 9371900851529957670964) (lf 12819325107) (lf 12819325107)) (node (lf 14430134471) (lf 1098987171535028294) (lf 14430134471) (lf 14430134471)) (node (lf 140204310421687) (lf 9002749779680795328532) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 9371765723749927010320) (lf 137452242026566) (lf 125906229502117)) (node (lf 1515681) (lf 9372026965513663807564) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 6567707499954620760076) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 9224443974938138624020) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1663115) (lf 3391789) (lf 7305712384087305895972) (lf 1663115)) (node (lf 3288719377) (lf 9150566931048665137180) (lf 3288719377) (lf 3288719377)) (node (lf 112713566560397) (lf 17248141326) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621361844068098120) (lf 7231790287708884205582) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 46731190542357) (lf 3195235) (lf 9076680881059448520742) (lf 46731190542357)) (node (lf 65425170161715) (lf 8043708250025619996712) (lf 65425170161715) (lf 65425170161715)) (node (lf 120410953392339) (lf 1157536166049300518) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 9002902898769591320590) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127537679366701088780) (lf 954870334929666092) (lf 8781541999571487998020) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 9150539923744552026166) (lf 8389107765) (lf 8389107765)) (node (lf 8120901657) (lf 1157560357721391178) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 7453286327881157722132) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26940786663461) (lf 8043492068447412797464) (lf 134153975529546) (lf 26940786663461)) (node (lf 117111747322053) (lf 9372062995410194464846) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353181) (lf 6125057699778824273932) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106302) (lf 7231871359099246788634) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 95118293082253) (lf 3408193) (lf 7453376408669798318116) (lf 95118293082253)) (node (lf 16174686353) (lf 8043591150937750011934) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300615) (lf 891801246838079508) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052578913616040) (lf 8559982882616152113166) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 954848893111279748) (lf 3482023) (lf 9002956955159259398182) (lf 954848893111279748)) (node (lf 135802505322663) (lf 7527172396562072010796) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206611) (lf 1157540564901183538) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 127552879132686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 52231030431771) (lf 954875284275494988) (lf 127556503011396) (lf 52231030431771)) (node (lf 4228341791) (lf 7896134307331279798330) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195859) (lf 1157559260223012968) (lf 67626341195859) (lf 67626341195859)) (node (lf 69827377979451) (lf 9224254823753788719124) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12416524453) (lf 7895918118056491204636) (lf 9003083080138081812562) (lf 12416524453)) (node (lf 118211393167559) (lf 9150666044325327929434) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 8560036924712169029644) (lf 17114587351) (lf 17114587351)) (node (lf 3285391) (lf 9002812833374113513498) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13221798021) (lf 3326229) (lf 115459056353306) (lf 13221798021)) (node (lf 11068316686594672459788) (lf 7600869292068403839004) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 15638012101) (lf 801729253753634828) (lf 15638012101) (lf 15638012101)) (node (lf 2105565) (lf 8560181039900245147660) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3162443) (lf 127554355527716) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 8043708244528061857822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8781650092566125265038) (lf 891801247240732698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666798638) (lf 7453232281387094294542) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12416393365) (lf 3219847) (lf 108863597101106) (lf 12416393365)) (node (lf 16711622825) (lf 9150666020136072118318) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907539) (lf 909835987185123398) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 9002704743684521541652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 9371648630159615164432) (lf 8560235114981610897478) (lf 29140078370853)) (node (lf 466993) (lf 9150539933640156676168) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 7231763265011608305676) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372081034554964132026) (lf 9076743921558627172372) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 109962438246532) (lf 3260709) (lf 6567788577942053109796) (lf 109962438246532)) (node (lf 131403519221927) (lf 7527172387765978988572) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634004080183119200394) (lf 882794047180668942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443580645) (lf 8781695091172493295628) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389081661512728588) (lf 3424597) (lf 97867675353126) (lf 10035389081661512728588)) (node (lf 134702859460757) (lf 7379535391378320605224) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 1157559255659610148) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161132323012656) (lf 7748515294555805351950) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 120407194820747) (lf 878300893584719896) (lf 9224317890641246437426) (lf 120407194820747)) (node (lf 12550824091) (lf 9372062981116543303732) (lf 12550824091) (lf 12550824091)) (node (lf 16577716439) (lf 1157562556476244038) (lf 16577716439) (lf 16577716439)) (node (lf 1144050661371822262) (lf 7231871355800711905300) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1026915284316102788) (lf 7600977371862391160848) (lf 9224480031222948347974) (lf 1026915284316102788)) (node (lf 2105505) (lf 9150539936938691559502) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 8559955859918876213260) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204125884) (lf 6567779565245240213530) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 42334217707533) (lf 3162419) (lf 8781451909986754379812) (lf 42334217707533)) (node (lf 3288670225) (lf 9372062967922403770396) (lf 3288670225) (lf 3288670225)) (node (lf 936861435992506508) (lf 1125988427059118094) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136904835899593) (lf 8559955861018387841038) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1243039680132481045) (lf 3342691) (lf 108862791794726) (lf 1243039680132481045)) (node (lf 12416639155) (lf 9150539916047970631720) (lf 12416639155) (lf 12416639155)) (node (lf 1089990970819895490) (lf 11141390374) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16846315731) (lf 8560199055398266290190) (lf 16846315731) (lf 16846315731))) (node (node (lf 121506572230797) (lf 878304193998700596) (lf 7748542345840383574084) (lf 121506572230797)) (node (lf 12685107381) (lf 9150566945342316298294) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 14094180434) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456441) (lf 8781451901190661357588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10920940896786848227364) (lf 8043618169236979400728) (lf 9224444004624952574026) (lf 10920940896786848227364)) (node (lf 125907571875973) (lf 9150666041026793046100) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087583) (lf 7748371178268217606156) (lf 6376087583) (lf 6376087583)) (node (lf 2105473) (lf 8560036932408750424090) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112710479093893) (lf 3522881) (lf 9002902910864219226148) (lf 112710479093893)) (node (lf 168228903354419) (lf 9150404802561591132190) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858267791) (lf 1157540562887917588) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255266891) (lf 9076491716680959082510) (lf 8255266891) (lf 8255266891))) (node (node (lf 12282224793) (lf 3277173) (lf 8781695105466144456742) (lf 12282224793)) (node (lf 1515577) (lf 9298140892434703007788) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 1157555958064201778) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 134149948997646) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12819095707) (lf 1135020368882270286) (lf 130855037943876) (lf 12819095707)) (node (lf 4228243487) (lf 8043735281518988918842) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694859) (lf 16375881844) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630683) (lf 108861583835156) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 8560118009301034123428) (lf 9297870667660967264284) (lf 9224471030620763357266) (lf 8560118009301034123428)) (node (lf 117661570228418) (lf 9298276037806919712880) (lf 117661570228418) (lf 117661570228418)) (node (lf 17114587295) (lf 9224119711366920847372) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 7453367395972985421850) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1597579) (lf 3260685) (lf 7748524308352129875994) (lf 1597579)) (node (lf 12550791307) (lf 7379472334386467536924) (lf 137454926381166) (lf 12550791307)) (node (lf 114912455614661) (lf 88520619204628) (lf 114912455614661) (lf 114912455614661)) (node (lf 729169) (lf 97865930522636) (lf 729169) (lf 729169))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 111061680865316) (lf 7527046280383705464964)) (node (lf 133603213631667) (lf 7822257243650597011486) (lf 133603213631667) (lf 133603213631667)) (node (lf 131406606491851) (lf 1098959680723755028) (lf 131406606491851) (lf 131406606491851)) (node (lf 2056427) (lf 7305649321597894688782) (lf 2056427) (lf 2056427))) (node (node (lf 14362591384) (lf 3252619) (lf 137450094542886) (lf 14362591384)) (node (lf 3825541145) (lf 9371765740242601426990) (lf 3825541145) (lf 3825541145)) (node (lf 134704470204565) (lf 945863679390810145) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 9076897040647423164430) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140627843104910) (lf 1144046259834699888) (lf 9224444001326417690692) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9371909862027747311674) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 17249026170) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306040904549089338) (lf 7748542319452104507412) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 11342585989) (lf 3522841) (lf 9003056027753991962650) (lf 11342585989)) (node (lf 12684992653) (lf 6863008536317934354460) (lf 12684992653) (lf 12684992653)) (node (lf 50033081294923) (lf 1157552656979132428) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 9224263826554996965388) (lf 2105553) (lf 2105553))) (node (node (lf 113811198713999) (lf 3342667) (lf 137449960325156) (lf 113811198713999)) (node (lf 103915996995749) (lf 9150566932148176764958) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965263) (lf 17248239642) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735727) (lf 7231925395697705566222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50031738740763) (lf 3416479) (lf 7748542335944778924082) (lf 50031738740763)) (node (lf 67624193450011) (lf 7822320306140008218676) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384979) (lf 945864782056669254) (lf 14564384979) (lf 14564384979)) (node (lf 1684415537923153974) (lf 7231862348601457147924) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 127556637229126) (lf 99517413531813)) (node (lf 1564833) (lf 9298239987019668127816) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675162) (lf 78074720927756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 9224416953340374351892) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1155211) (lf 3260711) (lf 8560036937906308562980) (lf 1155211)) (node (lf 16040583343) (lf 9371864809538799108124) (lf 16040583343) (lf 16040583343)) (node (lf 51132458688581) (lf 909815644944941070) (lf 51132458688581) (lf 51132458688581)) (node (lf 15369543845) (lf 137448349712396) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456911) (lf 3408225) (lf 7305793449980110340134) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 7822320299542938452008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948497) (lf 882796797234806822) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731804368) (lf 9076680867865308987406) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 981886983818403978) (lf 954870333855924252) (lf 9003083062545895768114) (lf 981886983818403978)) (node (lf 1548349) (lf 9150485880549023481910) (lf 1548349) (lf 1548349)) (node (lf 8120901719) (lf 1044946172882255946) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 91269397528596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1324087980348211239) (lf 9372080975723843518480) (lf 9076743951245441122378) (lf 1324087980348211239)) (node (lf 1728707) (lf 9371909873022863589454) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 9224038646573628030988) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186097745982) (lf 8560027925209495666714) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 95117487743115) (lf 3391797) (lf 7748515306650433257508) (lf 95117487743115)) (node (lf 11879702673) (lf 6862963501421172195358) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556295) (lf 747686058761961492) (lf 61028197556295) (lf 61028197556295)) (node (lf 132506789159081) (lf 9224038647673139658766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235077) (lf 3244399) (lf 8781559997477323096102) (lf 117108257235077)) (node (lf 105015642841255) (lf 9298239969427482083368) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734814781461) (lf 1157559255793827878) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 9224281842053018107918) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117288054694580748428) (lf 1080971125033140276) (lf 9076707919149887209540) (lf 8117288054694580748428)) (node (lf 12685058205) (lf 9298276005921082507318) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 1157559258746617938) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360888) (lf 7453367392674450538516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879653543) (lf 6420178592157042720796) (lf 8781695129655400267858) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 9298140915524447191126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6375989279) (lf 9076536751577721241612) (lf 6375989279) (lf 6375989279)) (node (lf 2105599) (lf 9224119719063502241818) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1351813) (lf 3440913) (lf 9002902905366661087258) (lf 1351813)) (node (lf 128655344124076) (lf 6862972507520915324956) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027399367) (lf 137449759055994) (lf 14027399367) (lf 14027399367)) (node (lf 1827037) (lf 7305793435686459179020) (lf 1827037) (lf 1827037))) (node (node (lf 2080514063) (lf 3211591) (lf 9224281854147646013476) (lf 2080514063)) (node (lf 133053390684339) (lf 9150422816960100646942) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609439662223) (lf 1157560354097512468) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856929871) (lf 8781388847497343172622) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1253401) (lf 3408249) (lf 7305793456577180106802) (lf 1253401)) (node (lf 12416639145) (lf 7600959373956556062766) (lf 12416639145) (lf 12416639145)) (node (lf 9002984002601856041108) (lf 17248583748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298276040563618513108) (lf 6125012668180596998164) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270361) (lf 6420169578360718196752) (lf 7748542346939895201862) (lf 270361)) (node (lf 17114325175) (lf 9371927876426256826426) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139035) (lf 1126035157578367094) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578791643) (lf 9002920916466635718676) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 13490266245) (lf 3293467) (lf 134150754304026) (lf 13490266245)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1433647) (lf 1433647)) (node (lf 1486246156383649867) (lf 725160913396727822) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1925349) (lf 9002920912068589207564) (lf 1925349) (lf 1925349))) (node (node (lf 113811198828687) (lf 3162451) (lf 9076897052742051069988) (lf 113811198828687)) (node (lf 134702322573477) (lf 9371720700947792756776) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965257) (lf 1107974029354909722) (lf 7583965257) (lf 7583965257)) (node (lf 140203773255855) (lf 97866064740366) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1270064576834289691) (lf 3539325) (lf 9002920932959310135346) (lf 1270064576834289691)) (node (lf 138001394393267) (lf 8855364995867386429492) (lf 138001394393267) (lf 138001394393267)) (node (lf 122609976631495) (lf 17248600134) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 8560027921910960783380) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 9371720687753653223440) (lf 130855172161606) (lf 125906229469349)) (node (lf 1548449) (lf 9371900864724097204300) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 9224011624975863758860) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227422780) (lf 137448886583316) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13624270987) (lf 3457321) (lf 9076545771971115532324) (lf 13624270987)) (node (lf 131403384938639) (lf 8043744272225569259548) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458444) (lf 1157540562485264398) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66528037642281) (lf 6051198666989325418510) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 107763280150566) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 9298077839840896450600) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823237144659) (lf 891803994342080550) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577896691) (lf 8560181040999756775438) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537051025429) (lf 954870334661230632) (lf 7748524331441874059332) (lf 33537051025429)) (node (lf 8389107771) (lf 7896134305132256542774) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 1071967772794011722) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943288) (lf 9224119715764967358484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12215189671) (lf 8043483061248158040088) (lf 9076843030437243453514) (lf 12215189671)) (node (lf 178125984563269) (lf 9371927887421373104206) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832803997) (lf 7305604284502109274124) (lf 14832803997) (lf 14832803997)) (node (lf 140204578824415) (lf 9076536759274302636058) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 112711552835723) (lf 3522875) (lf 9002893903664964468772) (lf 112711552835723)) (node (lf 16174686381) (lf 8043564129339985739806) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 882786895388745748) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080992018976014504) (lf 7231817309306648477710) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117110136348821) (lf 3408241) (lf 8560235097389424853030) (lf 117110136348821)) (node (lf 135801968418983) (lf 7527055302971760164908) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 1157562554328760358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039931916340) (lf 9002956941965119864846) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1302559) (lf 981891933365026870) (lf 8781596042767016542276) (lf 1302559)) (node (lf 16980091037) (lf 8855337977568157040698) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978123) (lf 1157562557281550418) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 8781532965983954173972) (lf 2056315) (lf 2056315))) (node (node (lf 15637749927) (lf 7379409283991684235292) (lf 134154512400466) (lf 15637749927)) (node (lf 5839069255) (lf 9298276023513268551766) (lf 5839069255) (lf 5839069255)) (node (lf 17114587355) (lf 7305658327697637818380) (lf 17114587355) (lf 17114587355)) (node (lf 3187075) (lf 8560090975604278968346) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 13221601413) (lf 3178773) (lf 9076707896060143026202) (lf 13221601413)) (node (lf 1417261) (lf 8043564128240474112028) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 738678858970333196) (lf 128107132035269) (lf 128107132035269)) (node (lf 1826977) (lf 9224254819355742208012) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3457353) (lf 9002956954059747770404) (lf 43433863553039)) (node (lf 64324987412517) (lf 9150485867354883948574) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 1157516374034399258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856700463) (lf 6567788565847425204238) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253525) (lf 3506553) (lf 9002893911361545863218) (lf 1253525)) (node (lf 12416622745) (lf 9150512897748741242926) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 1157560357318737988) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298262528114529304756) (lf 8559982885914686996500) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1319065) (lf 7600761199080276983824) (lf 9002920943954426413126) (lf 1319065)) (node (lf 516153) (lf 9150512912042392404040) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 6051171644292049518604) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501134042) (lf 115458653700116) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 13490266265) (lf 3359007) (lf 9076897047244492931098) (lf 13490266265)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 120410282221707) (lf 747686058359308302) (lf 120410282221707) (lf 120410282221707)) (node (lf 1925315) (lf 9002956940865608237068) (lf 1925315) (lf 1925315))) (node (node (lf 927837191354318991) (lf 3293523) (lf 7453286337776762372134) (lf 927837191354318991)) (node (lf 134702591025301) (lf 8855256902879259574312) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027448521) (lf 1157552658589745188) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788145326) (lf 9224173755661961019406) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120407060603019) (lf 3539327) (lf 8781596032871411892274) (lf 120407060603019)) (node (lf 138001528610995) (lf 9150548929844295155764) (lf 138001528610995) (lf 138001528610995)) (node (lf 16577650899) (lf 1107994370789785670) (lf 16577650899) (lf 16577650899)) (node (lf 135805995245751) (lf 9076536755975767752724) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905692565637) (lf 8043618164838932889616) (lf 9003083073541012045894) (lf 125905692565637)) (node (lf 2105529) (lf 9298276018015710412876) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 7305577262904345001996) (lf 6241820749) (lf 6241820749)) (node (lf 139105067049149) (lf 9224470996535902896148) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1155085) (lf 3457325) (lf 7453286336677250744356) (lf 1155085)) (node (lf 3288703017) (lf 9298140883638609985564) (lf 3288703017) (lf 3288703017)) (node (lf 121509793849485) (lf 1157555955648282638) (lf 121509793849485) (lf 121509793849485)) (node (lf 1621361844068098088) (lf 7305577264003856629774) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 46732801155093) (lf 3228003) (lf 9224254833649393369126) (lf 46732801155093)) (node (lf 65424633258023) (lf 8855364989270316662824) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 945847192018108454) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846348531) (lf 9076689875064563744782) (lf 16846348531) (lf 16846348531))) (node (node (lf 85837127663781805736230924) (lf 981891932693938220) (lf 9002902928456405270596) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 9371900852629469298742) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1126010968322555978) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554793) (lf 7748434233061047418900) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 7379481339386699038744) (lf 137452510462026) (lf 31338833174565)) (node (lf 125907840344261) (lf 9372081009808703979598) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 6567779557548658819084) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099733975230) (lf 7305658335394219212826) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112710479126669) (lf 3440961) (lf 7748524313849688014884) (lf 112710479126669)) (node (lf 1466419) (lf 6863008537417445982238) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 1157533965818052628) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925227) (lf 84671925010446) (lf 1925227) (lf 1925227))) (node (node (lf 954862087519273109) (lf 3506545) (lf 9076743931454231822374) (lf 954862087519273109)) (node (lf 16577454263) (lf 9371846803936382615596) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785941) (lf 1157552659529269298) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576181) (lf 8781695092272004923406) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613844549658) (lf 981896882039767116) (lf 8781695121958818873412) (lf 10551960982613844549658)) (node (lf 8523341883) (lf 8043708259921224646714) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 1157560359734657128) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732002907) (lf 7453376399873705295892) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 15637749925) (lf 8043492070646436053020) (lf 9076870056433054236754) (lf 15637749925)) (node (lf 963883583378350274) (lf 9298239996915272777818) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967038111) (lf 91268860657676) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 9076599809669085937690) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 319503) (lf 3408153) (lf 9002956948562189631514) (lf 319503)) (node (lf 11879686309) (lf 7822230220953321111580) (lf 11879686309) (lf 11879686309)) (node (lf 15638077641) (lf 1157522970164740108) (lf 15638077641) (lf 15638077641)) (node (lf 1810593) (lf 108861046964236) (lf 1810593) (lf 1810593))) (node (node (lf 87420906365067) (lf 3195211) (lf 8781695104366632828964) (lf 87420906365067)) (node (lf 93091568025198314593222676) (lf 9371873817837565493278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781650092016033906830) (lf 1157536165243994138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538449985582) (lf 7748380186566983991310) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269787) (lf 3244411) (lf 8781541989675883348018) (lf 1269787)) (node (lf 16711622809) (lf 9372080992216517935150) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 909835985037639750) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511223) (lf 9076491719979493965844) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1315079681447624741) (lf 6346391609265000529936) (lf 115462009143366) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 9371900862525073948744) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 7305550241306580729868) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 9224317874148572020756) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 109962438312068) (lf 3309861) (lf 7231871364596804927524) (lf 109962438312068)) (node (lf 12819226791) (lf 7822320292945868685340) (lf 12819226791) (lf 12819226791)) (node (lf 8634058123378647646346) (lf 1157532865903755278) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638241477) (lf 9076842996352382992396) (lf 15638241477) (lf 15638241477))) (node (node (lf 82209907429036952849072140) (lf 3359063) (lf 8781451911086266007590) (lf 82209907429036952849072140)) (node (lf 134702322458773) (lf 8043618178033072422952) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 1125990077601628196) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 8560172033800502018062) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120409073901723) (lf 954870333587488792) (lf 127555295051826) (lf 120409073901723)) (node (lf 16845856947) (lf 9372080995515052818484) (lf 16845856947) (lf 16845856947)) (node (lf 16577650887) (lf 945866983227408458) (lf 16577650887) (lf 16577650887)) (node (lf 1117028513516011702) (lf 7305658332095684329492) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1026919682362613892) (lf 9371864802941729341456) (lf 8560235117180634153034) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 8043744299713359953998) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 81373255860236) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 7231862351899992031258) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42334217805837) (lf 3195187) (lf 9076599815166644076580) (lf 42334217805837)) (node (lf 7583703081) (lf 9372080982320913285148) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769868) (lf 1157562552718147598) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136904835899561) (lf 81373390077966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1243039680132513813) (lf 3178857) (lf 8781541983078813581350) (lf 1243039680132513813)) (node (lf 135802102669491) (lf 9371900844932887904296) (lf 135802102669491) (lf 135802102669491)) (node (lf 1089990970954113218) (lf 17248337958) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 111060204470286) (lf 16846315699) (lf 16846315699))) (node (node (lf 103914386137229) (lf 900827139937992756) (lf 8560199085085080240196) (lf 103914386137229)) (node (lf 12685107373) (lf 9371927874227233570870) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 17248698450) (lf 14564368585) (lf 14564368585)) (node (lf 136905775325369) (lf 9002812830075578630164) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 97318121824421) (lf 9371864807339775852568) (lf 9076897073632771997770) (lf 97318121824421)) (node (lf 117111747289221) (lf 9372026969911710318676) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 8560027917512914272268) (lf 6376054863) (lf 6376054863)) (node (lf 1056895) (lf 91269800181786) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112711552835717) (lf 3547567) (lf 9076689887159191650340) (lf 112711552835717)) (node (lf 168229171789875) (lf 9371765731446508404766) (lf 168229171789875) (lf 168229171789875)) (node (lf 131405666967695) (lf 1044923634168954900) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846282987) (lf 9224065669270903930894) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429708441) (lf 3309941) (lf 9224416963235979001894) (lf 14429708441)) (node (lf 3825655833) (lf 9150666019036560490540) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 1157559256599134258) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 135249460641806) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966579355) (lf 1144027568137027662) (lf 134153572876356) (lf 14966579355)) (node (lf 8523341871) (lf 9298113878533520130106) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 17248977012) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 8781541973183208931348) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 12550791341) (lf 9371657643955939688476) (lf 9224480037820018114642) (lf 12550791341)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 778329) (lf 7231925394598193938444) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 7748515301152875118618) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 13020250244) (lf 3326221) (lf 8560181047596826542106) (lf 13020250244)) (node (lf 15772115119) (lf 8043555121041219354652) (lf 9224480053213180903534) (lf 15772115119)) (node (lf 119310502125765) (lf 141301337702433) (lf 119310502125765) (lf 119310502125765)) (node (lf 1056857) (lf 8781451896792614846476) (lf 1056857) (lf 1056857))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 8781559996377811468324) (lf 7527046286980775231620)) (node (lf 102266796671155) (lf 7896044219945569435678) (lf 102266796671155) (lf 102266796671155)) (node (lf 122609439694991) (lf 1098966829697499156) (lf 122609439694991) (lf 122609439694991)) (node (lf 1925323) (lf 7453223274187839537166) (lf 1925323) (lf 1925323))) (node (node (lf 14362787992) (lf 3277175) (lf 9224443984833743274022) (lf 14362787992)) (node (lf 8120639529) (lf 8043618181331607306286) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 1157540566109143108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461493) (lf 9224470993237368012814) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1318945) (lf 1144052856904466556) (lf 9076897070334237114436) (lf 1318945)) (node (lf 17114325179) (lf 8855419042361449857082) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 1157559260625666158) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140459) (lf 8560199058696801173524) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 13490069637) (lf 3195163) (lf 9076843004048964386842) (lf 13490069637)) (node (lf 97318390243469) (lf 9150404801462079504412) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829174317131) (lf 17248124940) (lf 58829174317131) (lf 58829174317131)) (node (lf 1712289) (lf 7748542315054057996300) (lf 1712289) (lf 1712289))) (node (node (lf 96217938911371) (lf 3391821) (lf 9003083054849314373668) (lf 96217938911371)) (node (lf 103915996995733) (lf 9298140884738121613342) (lf 103915996995733) (lf 103915996995733)) (node (lf 5436465169) (lf 1071945232335880218) (lf 5436465169) (lf 5436465169)) (node (lf 132507191861423) (lf 7305712371992677990414) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1270046982769180699) (lf 3441021) (lf 8560199075189475590194) (lf 1270046982769180699)) (node (lf 67623924949019) (lf 8855355988668131672116) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415303) (lf 1157540566243360838) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684412239320891446) (lf 7305649324896429572116) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 95119098552453) (lf 6420241635954756255760) (lf 8781695123058330501190) (lf 95119098552453)) (node (lf 2105535) (lf 9372026963314640552008) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 8781289767206029213708) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 130851816718356) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 13624254603) (lf 3309863) (lf 91270471270436) (lf 13624254603)) (node (lf 16040452239) (lf 8043708243428550230044) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 909805198712061966) (lf 42336231399437) (lf 42336231399437)) (node (lf 1099005867796758692) (lf 9003083041655174840332) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14026940559) (lf 3440993) (lf 7453367402570055188518) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 9298059825442386935848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 882796795087323174) (lf 1728595) (lf 1728595)) (node (lf 1153054011731607728) (lf 9224254820455253835790) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 981886983952621706) (lf 981891931620196380) (lf 9076870038840868192306) (lf 981886983952621706)) (node (lf 4094124085) (lf 9371846809433940754486) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 1157552661139882058) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077785) (lf 8781397857995132813332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 100617059377319) (lf 5829873772398985314328) (lf 9224317903835385970762) (lf 100617059377319)) (node (lf 1613893) (lf 8855419053356566134862) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711701987074490430) (lf 90170288537626) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 112709673787531) (lf 3424565) (lf 8560172045895129923620) (lf 112709673787531)) (node (lf 16174686383) (lf 8043555122140730982430) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 1157516373631746068) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835670185) (lf 6051225688587089690638) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136316053) (lf 3260783) (lf 9002920926362240368678) (lf 117110136316053)) (node (lf 12819292339) (lf 9372026945722454507560) (lf 12819292339) (lf 12819292339)) (node (lf 64327135158293) (lf 1107976778603741222) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 8560235084195285319694) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8117414157133615939732) (lf 1116999922052169780) (lf 9224281871739832057924) (lf 8117414157133615939732)) (node (lf 16980091061) (lf 9372062982216054931510) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 1108000967859552338) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812229816) (lf 7748515297854340235284) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104984289447) (lf 6641539521041959993372) (lf 9003056058540317540434) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 9371927891819419615318) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523603999) (lf 9224110704167666089996) (lf 8523603999) (lf 8523603999)) (node (lf 2105597) (lf 7231925402294775332890) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1613957) (lf 3457297) (lf 9076689881661633511450) (lf 1613957)) (node (lf 128654538801290) (lf 7379481341585722294300) (lf 128654538801290) (lf 128654538801290)) (node (lf 128107668906183) (lf 725157614727577612) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827033) (lf 7453367388276404027404) (lf 1827033) (lf 1827033))) (node (node (lf 3154255887) (lf 3293511) (lf 8560235096289913225252) (lf 3154255887)) (node (lf 133053390700723) (lf 9297996769550045495326) (lf 133053390700723) (lf 133053390700723)) (node (lf 131405532684431) (lf 1125988427461771284) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856929839) (lf 9002749776382260445198) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10330573028833030774804) (lf 3424633) (lf 7453367409167124955186) (lf 10330573028833030774804)) (node (lf 12416639129) (lf 7896134300734210031662) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 1157555959272161348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513076) (lf 6567734525950431543316) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270353) (lf 6641530507245635469328) (lf 8560199086184591867974) (lf 270353)) (node (lf 12819226783) (lf 9150666026733141884986) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 1157562559697469558) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578791611) (lf 9076707892761608142868) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 11342651537) (lf 3326235) (lf 135250265948186) (lf 11342651537)) (node (lf 61026049777679) (lf 7896044218846057807900) (lf 61026049777679) (lf 61026049777679)) (node (lf 1486246157188956235) (lf 725164211931660302) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1990885) (lf 9076707888363561631756) (lf 1990885) (lf 1990885))) (node (node (lf 783713206245908618) (lf 3195219) (lf 9224471005331995918372) (lf 783713206245908618)) (node (lf 134702322573461) (lf 9150368779262130241576) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436416017) (lf 1157560354500165658) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374734) (lf 8781451897892126474254) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 87421711769739) (lf 3359103) (lf 9076707909254282559538) (lf 87421711769739)) (node (lf 12685107355) (lf 8855392017465150701620) (lf 12685107355) (lf 12685107355)) (node (lf 14967038163) (lf 1071965573770756166) (lf 14967038163) (lf 14967038163)) (node (lf 136905775308983) (lf 90169885884436) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125905424130181) (lf 7527055287578597376016) (lf 134153707094086) (lf 125905424130181)) (node (lf 2105533) (lf 9150666036628746534988) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 6051198665889813790732) (lf 6241869901) (lf 6241869901)) (node (lf 14020102025498824769596) (lf 9003083046053221351444) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1269899) (lf 3506473) (lf 9224119724561060380708) (lf 1269899)) (node (lf 131404458745999) (lf 9150548916650155622428) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 1157552657113350158) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 6124985643284297842702) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3539297) (lf 8781532975879558823974) (lf 1220629)) (node (lf 65424767508531) (lf 9371864816135868874792) (lf 65424767508531) (lf 65424767508531)) (node (lf 185823505580115) (lf 1157533967026012198) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846332147) (lf 108861181181966) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237069845) (lf 981891932425502760) (lf 8560181070686570725444) (lf 51129237069845)) (node (lf 4094074925) (lf 9150512902146787754038) (lf 4094074925) (lf 4094074925)) (node (lf 8120901705) (lf 1157555959674814538) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 7231925398996240449556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12215238823) (lf 6862900447727854010392) (lf 9224416983027188301898) (lf 12215238823)) (node (lf 178126521434181) (lf 9150666037728258162766) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353229) (lf 84671790792716) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824383) (lf 9224110711864247484442) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 86321394720901) (lf 3350935) (lf 9076680879959936892964) (lf 86321394720901)) (node (lf 11879653521) (lf 6862999530218191224862) (lf 11879653521) (lf 11879653521)) (node (lf 61028197523471) (lf 882794047583322132) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117020815994978472) (lf 7305604285601620901902) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117110136283269) (lf 3441009) (lf 115459861659686) (lf 117110136283269)) (node (lf 16577388723) (lf 9371765739143089799212) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771155) (lf 1157533967831318578) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675407238955171892) (lf 9076743918260092289038) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 34636696870927) (lf 1144021519950659638) (lf 9076743947946906239044) (lf 34636696870927)) (node (lf 4228341815) (lf 9150485882748046737466) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 17248878696) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979499) (lf 9002893894868871446548) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 11879653541) (lf 7600770212876601507868) (lf 135254024044626) (lf 11879653541)) (node (lf 5839118407) (lf 9372062999808240975958) (lf 5839118407) (lf 5839118407)) (node (lf 14967070879) (lf 7453232280287582666764) (lf 14967070879) (lf 14967070879)) (node (lf 3219847) (lf 97866870046746) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 11074183301) (lf 3277077) (lf 9224281848650087874586) (lf 11074183301)) (node (lf 33538124849165) (lf 6862999529118679597084) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 1157515273583230988) (lf 14027399365) (lf 14027399365)) (node (lf 1810649) (lf 7453376395475658784780) (lf 1810649) (lf 1810649))) (node (node (lf 5301854223) (lf 3490121) (lf 9076743930354720194596) (lf 5301854223)) (node (lf 64324987412501) (lf 7600977379558972555294) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781587041621250719886) (lf 1157522971104264218) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826438324303) (lf 7231871352502177021966) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1515673) (lf 3539321) (lf 9224254840246463135794) (lf 1515673)) (node (lf 16711622837) (lf 9371873826633658515502) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254343) (lf 1126007669787672644) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040562678857908) (lf 84672327663636) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319057) (lf 7822122127965194256400) (lf 9076707920249398837318) (lf 1319057)) (node (lf 516145) (lf 9371873840927309676616) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 6124958620587021942796) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034555501134010) (lf 8781596016378737475604) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 92369178460292) (lf 3178789) (lf 9224470999834437779482) (lf 92369178460292)) (node (lf 11879702671) (lf 9297996768450533867548) (lf 11879702671) (lf 11879702671)) (node (lf 120410416439435) (lf 1157516373229092878) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990851) (lf 9224317869750525509644) (lf 1990851) (lf 1990851))) (node (node (lf 927837191354310794) (lf 3342675) (lf 7748434242956652068902) (lf 927837191354310794)) (node (lf 103915996881045) (lf 9150404808059149271080) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948559) (lf 17248321572) (lf 16174948559) (lf 16174948559)) (node (lf 1144045712696787118) (lf 7305793436785970806798) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 120409073885339) (lf 878294296514854936) (lf 9002956961756329164850) (lf 120409073885339)) (node (lf 12819325083) (lf 9298122882434240004148) (lf 12819325083) (lf 12819325083)) (node (lf 135804653068487) (lf 1157560357452955718) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 9224110708565712601108) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 810742502202318980) (lf 7527172381168909221904) (lf 9224444002425929318470) (lf 810742502202318980)) (node (lf 1450145) (lf 9372062994310682837068) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 7453151215494289850380) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975676) (lf 9224480003735157653524) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 24740957921293) (lf 3506477) (lf 7748434241857140441124) (lf 24740957921293)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 990906280989769924) (lf 1157559254183215118) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1621361843598065704) (lf 7453151216593801478158) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 46732801187861) (lf 3260771) (lf 7453376409769309945894) (lf 46732801187861)) (node (lf 11437512784544570728498) (lf 9150512894450206359592) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 981902380739748034) (lf 1157540564095877158) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16577880275) (lf 9224263827654508593166) (lf 16577880275) (lf 16577880275))) (node (node (lf 86322065875085) (lf 1116999921515298860) (lf 9076689904751377694788) (lf 86322065875085)) (node (lf 8389107757) (lf 8855401025763917086774) (lf 8389107757) (lf 8389107757)) (node (lf 14564384969) (lf 1157562556744679498) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554777) (lf 8560090972305744085012) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112241189) (lf 7379517368183718068248) (lf 9003083075740035301450) (lf 57727112241189)) (node (lf 112713432342661) (lf 9371909876321398472788) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087631) (lf 7305649320498383061004) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099197104318) (lf 7453232287984164061210) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 108862657576996) (lf 112711552868493)) (node (lf 32439284441139) (lf 7379517371482252951582) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 909815645347594260) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255299691) (lf 8781343811501069385742) (lf 8255299691) (lf 8255299691))) (node (node (lf 954862087250813060) (lf 3539313) (lf 9224317884044176670758) (lf 954862087250813060)) (node (lf 16577388711) (lf 9371864818334892130348) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 11946696754) (lf 134704470319301) (lf 134704470319301)) (node (lf 134706483601589) (lf 9003056021156922195982) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613844549646) (lf 1144026468625399884) (lf 9076843027138708570180) (lf 10551960982613844549646)) (node (lf 4228309023) (lf 9298086856935755857978) (lf 4228309023) (lf 4228309023)) (node (lf 52232909840411) (lf 1157562558757945448) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732002875) (lf 7748524305053594992660) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 15637815465) (lf 8855148809891132719132) (lf 9224444009022999085138) (lf 15637815465)) (node (lf 113263121064130) (lf 9372063002007264231514) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587343) (lf 8781397853597086302220) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 9224173762259030786074) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 581647) (lf 3424537) (lf 9076743924857162055706) (lf 581647)) (node (lf 11879686285) (lf 8043591149838238384156) (lf 11879686285) (lf 11879686285)) (node (lf 15638143177) (lf 882794047046451212) (lf 15638143177) (lf 15638143177)) (node (lf 1777873) (lf 8781541968785162420236) (lf 1777873) (lf 1777873))) (node (node (lf 96216999387275) (lf 3244363) (lf 130852890460196) (lf 96216999387275)) (node (lf 101716973740197) (lf 8043735266125826129950) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 1157540563290570778) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 8560036925811680657422) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 32437673631771) (lf 3277179) (lf 9002902918560800620594) (lf 32437673631771)) (node (lf 9150418326558640242840) (lf 9150404814656219037748) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65427317907527) (lf 1157536168196784198) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 9224065672569438814228) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 160531650773029) (lf 6862900443329807499280) (lf 8781596043866528170054) (lf 160531650773029)) (node (lf 1564861) (lf 8855401035659521736776) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 7453124193896525578252) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372076526007534436538) (lf 127553281785876) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 109962438312080) (lf 3326245) (lf 7305658340891777351716) (lf 109962438312080)) (node (lf 11745419407) (lf 8043681221830785957916) (lf 11745419407) (lf 11745419407)) (node (lf 8634058124478159274122) (lf 891801246435426318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638241445) (lf 130851279847436) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090458612408334) (lf 3391835) (lf 9002812839971183280166) (lf 10035389090458612408334)) (node (lf 6936804533563976614036) (lf 8855274917277769089064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 1157562554194542628) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161131920359472) (lf 107761669537806) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 837756402579759242) (lf 981891931351760920) (lf 130853829984306) (lf 837756402579759242)) (node (lf 138001260109979) (lf 8043618185729653817398) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076798002144061571270) (lf 1157540566511796298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371592886) (lf 7453232284685629177876) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1026919682631049348) (lf 8043708236831480463376) (lf 115462277578826) (lf 1026919682631049348)) (node (lf 1614019) (lf 8855401038958056620110) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 8781316788803793485836) (lf 8389369885) (lf 8389369885)) (node (lf 69827243729007) (lf 7305649328194964455450) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1207006483456327693) (lf 3277107) (lf 9224173767756588924964) (lf 1207006483456327693)) (node (lf 7583703057) (lf 6862945487022662680606) (lf 7583703057) (lf 7583703057)) (node (lf 990904631520952460) (lf 725164212334313492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108474212521) (lf 8781316789903305113614) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321931657349) (lf 3211625) (lf 9002902911963730853926) (lf 86321931657349)) (node (lf 12416639143) (lf 9371909852132142661672) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 1071947981584711718) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 8781559984283183562766) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 927848737702264884) (lf 111063828348996) (lf 121506572181645)) (node (lf 12685107357) (lf 9150666024534118629430) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 1071972170840522834) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238713) (lf 9076599806370551054356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101716168335525) (lf 9372080980121890029592) (lf 9224471026222716846154) (lf 101716168335525)) (node (lf 125907840311429) (lf 9372062998708729348180) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604055) (lf 90169349013516) (lf 8523604055) (lf 8523604055)) (node (lf 1056893) (lf 8781397861293667696666) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 9224263839749136498724) (lf 112711552966797)) (node (lf 168229171806259) (lf 7379535385880762466334) (lf 168229171806259) (lf 168229171806259)) (node (lf 122609439695047) (lf 1157552657516003348) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819))) (node (node (lf 14429905049) (lf 3342709) (lf 130853024677926) (lf 14429905049)) (node (lf 8120639543) (lf 9372026947921477763116) (lf 8120639543) (lf 8120639543)) (node (lf 119311307415701) (lf 1157560356110778418) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641205973) (lf 137448483930126) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 122606218076303) (lf 1117009268907638868) (lf 137452107808836) (lf 122606218076303)) (node (lf 8523341855) (lf 8043744288718243676218) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694811) (lf 16510099574) (lf 67626072694811) (lf 67626072694811)) (node (lf 67627146502203) (lf 9002902902068126203924) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 11745468555) (lf 7379454319987958022172) (lf 134155988795496) (lf 11745468555)) (node (lf 57729259987013) (lf 9372081028500401651824) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 7305712370893166362636) (lf 778321) (lf 778321)) (node (lf 3514795) (lf 107762474844186) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p41641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a497c60b0f8624bc461530d83260d7c1c083bca6174bf42d153098d9e18e2983c043000d4bde1df84b50bd64c0c97b8629086615741f346cb8fd6130436553058fd61b2a981c5c10b860f9a980c43309294bfe34086b090e721cc1ce52f7896a4bdc31452fd89ae136436d85a6a5f70efc1f252e9a5d20e7297cc6cd0e754bde2038494a5eb0f0400352f38db20a32978c637000d4bbe40088cea5db1fec48748b9924a22e2465c7ff1196182a42ac85511e624a2975c39d0f8e4ba6438892f926224ba973d0990afa4232972c92510c94b8e09692e1916220a64828828a5bf18f41f252dd8a0a0b0219ac33505ca4b6e36e828e982f199c3b54c15982e30541de4cbf8d06115a65eccbd197e0ef296cc6d50c714b5e3428638a5ab0694969c36305814b461b1826907794b3e322845698cf319463383bca59b0ac40ef81bca5730efc95c52cb8dba18e2964c89f116124864608920a58f1a0431c52c587861a1c21f52c38f921d02960c685258121ae498886aa5830cf410952bf8cfa18e21fac3c107e91f1e3ee87c6a57b1f7c2df839d02aa21cc4928830a5771f8c35e839d11e223cc43b52b989f2136a95bc92511d94ad645892b3920a2472958c6430c714abe36c8638917b24c445e52ad857a06fa955c8d30c554aa6312861b000e003c004846095830ee41d7801b002a08aa55fc62507760ee403b80cc95771fac3f48ac11576192c55f52298dae48a2447c8c1111d4a963f486210c361b8428884eb173549fe23192469a1f05b409647f78fee22225b0c7e70fca1b745aec33d0f2d21263fb884896b714cc0854845908a19f43f587e50d62091c91c4b53801e001a581c017000d289e3f587e90c9e19445af489f920a227a422c7e70fca1a14422879b0f2a18bc31b86cf0daa1b6c36e8a2719f2186c3108507074e07041da82f9064235746be8d810fd21f9493482d510c21fd445a8b531a19289e6ae8321144e22d43fa88611b0249a467c4a27944e29ee93f8cf8944f0c8468783a703820ed417c8d81144e13346be8cf90fd61f9c13f885d0fde240c39487270dc649443458b60944f0ebc0e0861b07764a94029843d087e114c0b48a7b144e329253dc7e90fca2d6c38d8b5c944f1fac3f483b9074e1324954871b16be289c3498121160629ec0568250a5531f945aa92a787ba001a952c7e5254a49c438d8b5d1a9615f465252a58a26189430992a50925343e0e083a7076a0be467d8d611b0e362416a827f10ba21843f787f5120622d468792a71ac236243f587e90fce18843098727099a1d143718d7116b219a4204853ea54f144c28e8d31254b102c1fc4d0f9ac2361c3f487e50c42186c2838d0f16a7138c2668b530e362d52951c4e325014a860d0922d8fee20fa422c6850c36184c91685a325420f0c42286390dba33e2950c685108a1f9c3f2862f0f2e0cf467c529f8786005422983e6a53b1fb441b81a2a537138c94cc4cf252f0f4494ad2331159205648c8814a527052c095529181de001a947c51309a14a3628e927aa5171b94371928984fa49e42675287918222d2942c3c709c6141c5ef5275a4ea18aa940c62b099e49d646b8d2791d222ca422d22d0c36184c2d1868524ea1b3c36a8793108a359494080211a4d4a066b081c1074e0f0c1dc9281086e120c1288212a50335a416a81c104ea0e9c1da82f907ee49c43a284131ab149c63f587e90fca2d9c5af8691169d21166be861b0c26168c93f81c104ea0e9c1da82f90ad249c43f9884503820ee41d38053042608b412881c50042074494084cf116a1fd4430827b05220a543178cb7250700340de52818786138c6968d0d0906102c1fb52718fd21f9c42f88b304f649c4267527f85aa360293ec019000d10d621a8006a4eb48b430d86130b4615a434287e90fce1f943cb832124ea0b2c16a873b1b0149ee268827f24f322d44608860a4eb1fa43f2827f10c21fd445a8d5d09a249d42898738a4ef075c0d0527584fe21843fa88b509a2144c1e18d810a3a34b41fd848324730074629522d8ad21a140e087e70fca0ed41d383c50db616643cb8321067a48a417c8cf9245a48e40108d1ea47348e433c8d78a47348e421892731b12119469b527385aa4946315925104fd49c637386e916c949be310861b002e006c288526d800e08040df526b82960372620c01d00423102934c2d504fd499e46b862aa4cb0a5492c92638346498642d925f923220da92ed25924b7494431552558fd21f9c1da83af0e1e495415f5259852a09f2401c9191005495e90a889ea4ab1fa43f384fb0e19494e315827d24a3235c927c8e910bd4936220923ca4971c7c5e952498fd21f9c156870ea48f48e421852458c56119446c923f0861490e2179241a46a0f3291fc8c1114548f691c842ea4771fb443f83ce955f1fac3f487e515d22b8c3498aaea4731fc444f5237885e0f4491ac89b2467246443f52318fd21f942988738a45f010406180b2a45b1894309853307f20fec083810b093202a4915c02b000d48a63f487e5244f14d439c522582960182911c00924430104003521f91a6487648d888ca43732a46a7857d1ac11fc63f8921991aa18aa90bc53309b9485648288d49087246c42152138fd61f9412086b0a42312b412e864f0d79483e1dc83b5241b071c0fd520b8c4a1884904c3f30841) (ReplayFast.packedGroup 6 0x1f9c5dc87eb17661f6c4ee8b910a9e12b4325821b15ee06940d48b2b07c61b941a983030ea624343fc8865053a033c99c92b78fd21f9c310861b0e1e1c44368850890a71fac3f486691add086e12c835704361afc95b885293bb4ddc02a81990fca1f9c5dc87eb176600cc4de818f04be12c4060880b0ff2214c4ee8b2b034a2bdc1ab821a93bb1f9401a89dd006626f43f48bb70fce2ee437287e526ee004c4bb861b07760ebc97280cf01a229149c0d30702cd4b963f487e5176e154c18187e717720d4c0c7819925c94dde0cc87e90fca2edc3f38bb90fd62ecc30d83bb075e4ddc325864d17222b3c01989bd2702063c9c181a516560d4c9c3816b148a0c0c01a89dd0aa60344972c113053a4b9440e53878fd21f945db83030fce2ee41a987eb17661934567864b1722033c14e88650ff2207401a89dd270b154c08952138d02484a9c1d3810fca1fa45db87eb17664ddc3258b910c9a2b3c01989bd0c360eec1d78af7184e35f402b8643148a05ac15e8017037d4e063f287e9176e1fac5d993770c962e443268acf006626f43f38bb90c360eec1d786e50dc62cac5d681a503562bdc9a48a4501da05aa9bfc9130ea54df631f87eb0fd2078c335537b99ba0be49bcc2d501dd4dde3f48d6f0c7e1fac0fa866aa6eb1b94595485f90be22cc13d871f09994dce99483d0a6e3234431545458a8a1d4a92bc62b24ae10b29b7c3cd26db4cec0cf53338fd21f945db87e717720ed41d786e10dca1b8c5958bad0592033c07680e7148a27740c585bf06b205542a9830926654dae418892510394da63fe88f0a6cf0194003536387720ebc9b181b126cb002411553638c4a0eec1dc800726be069401d8065009603329afc3b9075e4d5e022822aa693052410a80570112309a5b3c7eb0fd219ac01a866896c71fac3f48d7319762d560fa8670968f1fa43f2873a95df1d4c2018ab992261c5e47988948e231c5c317871093b3004c003496f8012001a35cc3b9076a07ec339c00d000d03be3f587e90fca1f6c310861b16c62d9c35c8b47095a153c3258b5515724d244ec818d061203bc57782590d7e23bc3fd881f1126044c9af840281df1f9455c8b550fd62d8c3f48b670d722d1c32587e716d225bc1dc83b5075e4d5c3728b211ade19cc164822b01de4d8602280068ce71fac3f481b3034a19ca9afc3c726ab033c2885349957235f49aa8ab916aa1f943f48b670fce2da44b786210c360ed41d786e51642039c288934905862b0436f800704020a3a9aacab916aa1f943f58b630fd22d9c35c8b470c961f9c5b486210c360ed41d78d6f1afa1b9459080e70a220b2431e800f03ea06ea55cc7eb0fd21ae455c935496ab1f9c3f28b690fd22d9c5aa86e326af1ae49aa8b4b1af94d563f287eb16c61ae45a387e916ce4d4e3258d6e96971fac3f48ab98c7619a253ec7e90fce0ed41d786410e2e1c341f386d30032006c15f4a298022001a4d9c047000d1ae63f287eb16c61fa45b386b90c9a2ae49a99355006a00cc01689d9136606342a984b114fa2d2c9ab87e512de186c1dd83af184e01645149359a65a05a253ec7e50fd62d8c3f48b670d72193455c8033136600d44ec802d26aa4d4c4b786250c360eec1d7935908c211741e983d5184e29f4577805714524d760b4935b80a2001a53ec7e50fd62d8c3f48b670c9a2ae43f383b9075e08ac53e81a50e2d4d663f287eb16c612c43f48b670aa606349abc05516a3030440687fb103e044235cc7e50fd22d9c3f58b630fce2da43ed8d6f0826106c9a986b911de1fec487935516a22d54371854b0ea52d463f287e916ce4d546b7841308361fac5b193530d7223bc3fd884b1a5a2d442a989d9006a2ae401081d8a6ab0c1c1848ab9006a27625a8cd6f0826106c3f287eb16c64d4c35c88ef0ff6243c40f8c0b0fd22d9c3f38b690fb6188430d87530dc21b942888b210222039c4ec46b98fca1fac5b187db0c4a186c30986bf0d7212ac25284b10d122d2c5a889b308c2030c24d535384ba097c55c803313654d4612f84b101814d3e2c08d3ea69b0634089534b84be12c435f53498fca1fa45b387e716d2188430d86e10dc6142c5aa5347924a248a9a2c4ed117224329a1d33f07a14d063f487eb0cd54a76315929d11a14cfe444922d03454cf60108c66a67720f441fc8c1110d1fde41f87f707a14ce63348d7290cf219c488892694fb1f9c3f28b690fd22d9c5aa86e314f94cde4008824a66b00b40034c8d991a1d1463f533390621fe440e8112a65f0f34994c62b10fe32ae48c88d09683002c0034b05822a040a53ecc290fca25bc312861b07760ee41d7932f195605a45149329000e012c62b930f019a29f44d9811f00ae02445a08aef03fa2c12994d32f195630a43f2861b075e0eec0b48a2902964ca2997c7e512de0ed41d7932f1912013c003800d19760b24590829319fa4cc619d82868fff20cc3ff892b0f5d4cbe00587e512de4cb60278006a6570ebc1d3884506854ca60058c88a6371b6c98d53278dba0cfc14753259a7611946c552498c861b4c92453238092051a990c1790281490e2239242a63f337498ec0211a594c6e3f387e50f2a167442253198a664c4298bc049000d4c5614c81a2a6271f942fb8628826b171c09a816882730e1409c8184a6230f041fd530f874e184c0c241338266)) (q (ReplayFast.packedGroup 6 0xa40034bd7991a32225d6c7e90fca0bb436c873a974f2084426c8f310991fbe0c687ee973b1fa43f292f896731fa43f384f70da21c3257ac911103d2b9e65d8c89052633f243ac87507392ac61dd804126ed26f6004936093071fac3f292fe921b063408980c111a3207c488880c81db2f740768b38917700243f587e5130a4d82434c93110d1222e48a887f919a208a433c3ff1a2a1474683485f809a001a407c2f70e7505561ac81548ffb0c0c3a947fb8fd61f943fd864b15cd1fee3f587e5137a2e9a3fac51911851fb630d83bb075e4d7407946f78ffa203a28cc931106911ae3f387e50fd230045f0854b0956302c06787db0c4a188468683c91756108432493330cbe2bac12e83070d7e23bc3fd881f02260af608a89de8537008466e40e780320f9a053c0cf04361fac3f487e70fca1f6c31286210dc2243400580e70e220a4415e829b0dee18ec6868c0b196e35bc0538d2d08420ffc5ce8ba9174e2eac2da854b095619340d088370fda222c235937515e911ae12c83570f5e248c49387f90ff6231447688bb0c161aec276846b0a320fc2053c6f70c5e039c14d80a70fe714cc26c47ef82264dac0aa40a78dee18bc31680e705361f9c3f48711055e0a443f28d5d19f2029c39c873b0a260b2c13d88610fea22d426885690f2a2eb46c240a799f2002c57b8d81022a03cc003877f0a26029c165827b0e5221743bac91b1205029e1dd81cf0206029c3ba46f781ce0a6c3f387e90e220abc15e8291121a002c10d87eb0fca1c3431986cd0d9e1b4457b8d811b0a32dc522811501e6001c37b8aad0efe482c3578d790cee18ac46888d30fda1fbc41b8903034207440e6851305961ca23bfc3bb262204140548775825e4c3a37bcd0d0fca189431086130a7e2edc5eb84210792487a14dc7e90fce18c431b870c81cf1f94310861309be13ec07383c10c622d2c6968d5d19f24cec29f8d810a3a260a073c86701ce0a6c48686f704351c7e19392508def13ec26f800b1a1a357467c8ab1148a35bc99d8d81022a001c3f986cf0dee36140788aad07fa0f3c43f87ed10b622b446884cd099e18ac289877f0eea1c7c13f47f3a67636043f587e90fce1f949bd870f0c7232dc14886750c56234446b87ed0fe620dc43f885f03420f3c3278bfca6771fa43f387e50d9a1ce439d870f0a260b2c1488b47899a49e413d4ab189f6137c3858d5d0016186c1dd83af000e04540788aad07fa0f3c43f87ed115a234426684cf0c56144c21481051a9604bc0238168955b18941dd83b907ee00e403180a10199221e3f487e52675219e14d86d3055e0d3e175828a8537002c37080cf04361fa43f387e50fb60ee41da888704ea49241578b4b26ea18ec0fd8d6f19ba32dc0eb8ae915d62ac455685bb069e0c0c3d788670535221e44380e726922d1c57b538389324c429bdc7e90fce0af4321870ea6ef010c9875375a6be001a9a4c7e90fca0ed41d382f90d9a4cee29e873881cf2434312862101ce108431d9333948a4c7a564c53f05f2214e08a810681cf243400587e90fce039c429864324922b3c38781e1110f1b3457b4853921a039c27d87eb0fd21f941dc83b510a618bc31d8d0d1a5a35bc1ff8ba71752487c326873b15920bdc0fd4853921a1fa43f3870f0d9a487c6868d2d07fe214a073c4fb09be002c15e80e7007a07441488d0d1a5a357465b81a1106e20f43f687f5115a221c26692dd87da0f3a486c3bf1219487e30986210a7e1f945d08bb79a5a357428e8d80975b15fc2bd8ca51a96014421e4b4b8fd21f9c36982af0e1d2cae99d83ce95ef33e46c083b5074e4dea573c65115cd2b3e32181bc937b1934564471f8fd21f9c3f28c010e3e2fc24bbc7e90fce1c3c076870c921b141453e421b84361fa43f28bb70fce2ee41da83af137a243416093751af924364bb81d115ee24324bbc21b196e24343f289770fd22edc3f38bb9159e2eb43718d7d0e2229f45a582911a1a0ff497283cc959f26f467c821b196e24343f287e9176e1f9c5dc84df159e34341e8933910fe0a4437282930fda35f4641885b115a18ec38784fb0d9a1b3c6ae8d811b0a1334267871f0ef209fa567c9bd19f2086c65b87e90fca2edc3f38bb9159e2cac37282931afa14146414acf876a0ebc96e82be937b086c65b89bd00aa2b3c48687e512ee1fa43f393331afa18ec369870f0e1a0a4426f921f03a24ce4686934188360f8a99cc3d125cb4cec0d0521f921a086c4de8055266635f457bc63b268129163f587e903da19aa4decacf04361f944bb861b07760ee41d7822b15ee487c4de934926b2291290fc7e507722b3c4bb862507762ece0668b918096001a567c90d04361f943f587e90c360eec1dc83af001208ac57b8c27001605ac5228057137a277601280270ce120064008812921b086c1dc83af121a08ac00487e5043624349af8977000d24363f289770fd22edc3f58bb30c360eec1d78af71ade192c3268b91159e00cc01689bd269229149ac829d808a021210dc7e50fd22edc3f58bb326ee004c10d8acf0c9a0a740dd863f1add21961f8921f0c550a763f487e5176e1fac5d9821b159e19346b787e9053a06cc3f5821b0cd50a763f487e5176e1fac5d9821b159e19349bb80130fce2ee459581bd0dca190c31f8d7284374ddc009805503321f944bb87e9176e) (q (ReplayFast.packedGroup 6 0x1f6c0188035138a2bac12f84b10c9a3564694854b1aea1d34366890f0e1a24441e9880d17720164060454b8fce1f9431086130e32147429f8bf082a712b4325854f15dd02263f387e5130e190c2a5800901124dd458040898fca1f9c2a5800900da261c1dd861b075e4e042a586430c76002410a86410c4a186c0448457008e02043f387e514ba054c3858b3d00da1fa460080ed0fe62eac3258cb518fe066c0688aeb005e277a3f9c6430c761f9c3f287e9180203b4019815315d61c2c3268b3d033632d2044c2150fce1f943f48c0101da02246b7864b0c9a2eac0198aea8a97190403687e70fca0eec30d83af26ee28e40b58b011772309c02e8a5c82a71f9c3f4863b0c821f9460080ed0c4a18844cd862f02a61f9c3f289870fe5054e31d864100da1f9c3f287e9180203b431286210c3614245f080a70c9619345d58aeb084200d401989df138a00b412f80ed09621f9c3f287e918020c242a5806d130e0eec30d83af0362015448680d327022972053cc7f1a1213946ac406d8fce1f944c386250c36029c036862d0c5e19045548457002226ca036c06d1696002c49181530da249520a9ca09148a2d2c03682590c42184c1da83a702a61b345644153941219243f387e5130e029c4198a39042e015406787e90c36184c4188977008e2ac40338a5d0b462aac4e2815317f128263f387e500da20cc12c87e9180203b43128621133710849a98baa906701b412c87e70fca1fa431086131406141438686cd0a7e2edc5f8406d80da029c312861b10661414230483380da4ddc3f487e70fca0eec312861b0c260ee41d783a70e1a1b444198053009e012c10081ff0b4605a4066818513fa2c744e28aab012230c2071c0e3000d20ce3f387e5130e2d02418c70f25221c32405c6cd0fff18ec31c406d814e01b400887f882a703b4258825f031e1f9c3f287db0c4a184c2d9812102a632744198831119a249447a880b0d7a02f43448469011612645ea47f98fce1f944c3800687bb024c5554259814e06c402a83c1042e0f74023806b00ce09643ff87f89247190c95647ff814e1fac3f486250c3618ec334840908ad1fe66b787e70fca1fa460080a701da189430d864b1756102c22b42598dc203b43f287ff1412266c12c8357031e12c45ce89230ff2202c06047ff819e1b843ed815583160d640aa43dd878228a40d841558b7e1ffc0aa4217808628a20d8c3c114b206c4053927d147106c60d8821714b20f043f286250c360eec1dc83af02d60f7410d8c27135a03340bc80070fca26b400780231482296e299810487bb28e43f487e7076a0ebc52d800707ba006c15f871094b719043f487e70da64a9c3864a4b8782003c9bd4a419aba320c3f286210c36142468684e51496017457c4a398c4a186c2304a038c822ce20d8ca5907822d040d8410f831a0c242a9810f11161d4a4e1c6cd0c7106c69bb8a590782270c0d88006930b102c01e41b18362006c95b47af8da618e210bc3c1075e0e9c51c8a4106864924369861b075e0eec0b486e101da1fa43f387e50fb6080c548821b014e12ac5ff8c27196e296c52e8a09130a085c2dd82591336280c3d74a4194720f043678a9114812aa6312861b269218e2520c6cf0eda1b841e080a7040603b410d84ab0c360ebc1dd81690fd21f9c3f287db17fe309c52d8a5d141226142dd87a704b2266c501c9230ff223b435f864d0c96280c0198a409523189430d845d08c21a1c52bc6410c71080e9bb82030c7128e630d83af077605a452c87e70fca4dac9ae93330c66084c9c392ff13fa32cc5548a5d14ae1de451c49fd9522295c51c812513f94bfe1e086250c360eec98780ad25fe0fdc22c83d7000d2aa652c936b26ba4e1c3f286250c360eec22e92ff261e3294548caa9152204845c653878c360ebc1dd8169014e2ffc3f387e514ba295c51c87791b094cce9b5935d0c360ebc1dd81690fca1894999868708ba029c6528bff1b0a352c2c08a56a6f7102c1f1533394b24cca9bbc3b9075e190c115536b8fce1f9436786850f2d4d7652c861b0c26169c2d286870da24cce9998210a6931904230533b878218e2612cc251942052c63f533387824ac44e152ff87821fa43f386250c36120c21c843f0c5a18cc1fb870d25f30f4c230521787821b4490b4a598096013c52c80530c4a0ee41dd80cd0c360ebc0b487e508ba086c0538bff184e26144cd4bff994a309c0a58c82973b1f9c3f28a5d0fb6186c30987af0f5216c43b685a714ad29661dc83af14b22e741154bfd881600ea554c123023e2aa25ced24926922e7457b4a5980a6184c31281ff130612641e083f70396102c312861b08b2029c4e181a9034a4ada4e1c3b9075e08aa4d6c985133601744d6498580b2016c50443e58782102c1f248bb881600e2076c3af1176186c1dd87e50fd6270c52c816b01da029c0058169130a1894003805108b903b66be83af1176186c1dd87e50fd6270c52c816b0fce2ffc3f48bfd0dc61b940764aff89a614224e1c7e50fd622ec30d8625138611744c292f89387270c45d87eb0fca0ee41d7821b04562bfc02e8c2693871f943f588bb130a189430d89c308ba4be602992a8a43f029c2844bb380a6001a4e1c21b001a22ec61388bb0fd61f944c2862507760ee402c8bb3138532ee32283e4991b154c184811097bb) (ReplayFast.packedGroup 6 0xc0e03687e70fca0eec30d83b5075e033c0b582c914ba034459e41d98fce1f943f48c0106061d34181825d088a106c03a87e50fce11ac4e2818f03b2233440880c10c0a23dc43e885111e223cc48988230fd230043ed860315d600d40fa89df0aa6044c3a980cf08d9181607687db0d7d180e02a87e70fca189430d83b9075e076c0cc846104562ee402d8b0083b31f943f3846b138a0c0c222841b00ea09743f48c0101da1f6c42788f50d7a1a2427481c103da2bac18381d888d70c0c222841b0fce1f943f48c01077618941dc8027019a00cc0188aeb13be0c1c30186050fca1f9c5dc806d01da35f4686846b0a96320a302c7e50fce180c5dc87e91802154c02a806d130e188430d8511019e001c031806514ba2c042de83550fdd180e3f387e5130e1296033800680eb01b43f387e50fd2300407683bb0c4a188430d83b90c0a180c25884ab138a2ee40668033006201dc03a805515d6277c5808a5d060e0d543f780d30e951116181825d01da1f9c3f287db0776189431086130772313c2108d290d2a111435e84b1094a12ac4e28bd5177203342298494888b0c0c0368d7304ba1f9c3f287e918020ed41d788f111ee23cc43e8851088a277c01a8aeb060e076c0cc81150fe731fc1648299167911164108c090fce1f943f48c8d1801097607687e70fca097412f8aeb00662712181c06d0fce1f943f48c0101da1f6c5d584ad0a9e11144ef8115060635cc6278d2918fe152c2018897119a23d434a86bd2422097c575802f13891a563f387e50c4a184c344846f09362f522a5c06d0fce1f94310861b078e13ac34a43038fca1f9c22289df022a1fa46008bab0a9e03b4256806d0fd61f6c1da83af0ce207b40fa802f0592271459e825f060613a434486bd0cd223c431e88f308da4dfa274c6250c260ee41d3854a888b1f9c3f287e918022eac2a780ed095a261c3f587db021a0634184811110462094466887d122a22643a98403078e111433881f508da002c01c87f3000d11b603687e70fca1fa460086210c360ed41d782c90a222cf43738be0888b1f9c3f287e918021f6c1848bab0a9e06340888823119a24543a8871901da12b4412887d113210044678987077618943108613074e313c222860b09d211b428f8aab17aa2fc40c28495093614fc028859b0cfe20ce954843c89d3313c3f387e50c4a188430985e50bc2176c0b88bd517e22fe465084950b3614fa222c0ed0fce1f945d584ad0fd230042a7818d06120444412887d1132100c1e387db1046233448a8753021a01b44c383bb0c4a188430d83b909d22f84288800b0072001c0668067008e2ee42228d46906335f465b829919051fce31283b907760114066474b819e1a562888be08a97126c12881748a8b094458e41758fce1f945ea80ed163a1a543f387e517aa1fac58e86b5012a3152053c8cd1021022612f84b1017901b60538649011201b437087e70fca1fa460087eb0fb60eec30d83af0a9605d43f9816b14ba20c44ef83090aa61d4c4878911101a1d2c0c580ed0fce1f941dc83af138a00dc12f84b103ea1512418c0a701122d9a3f9c0a701121f9c3f287f316ce277a3f9c055014e192437087e70fca1fa460080ed0fb6063418485530ea6243c488880d0fe64d444e247f38fd2029c0ba80890fd61d2e019866a82a71fa40a9454b814e1924044806d0dc21f9c3f287e91802261c07687eb0fb60eec30d83af001e002495b816b14ba062c2a58bab0ce212b42a78029004a277c4e2830904be1d4c4878911101a030402b93631601152e3f387e5075e01b430d83bb001205ac52e818b001a029c32486e10fd2300407687db077200ac01389df138a0c242a9825f09621d4c4878911101a1516060805704562c020d8c7e50fce277c4c383bb0c42186c1d7930702ce29740698be10a1214cc0038ab1020905d63f480a70112054e3f58668814f0ebc036861b0776029c0b5816700861f9c3f2898712dd029e0a987e50fce29740c587e9180203b43128621014e0c242a981750c9619345d58aeb084200cc0d889c500aa097c2588b5082eb1f9c3f287e91802029c2a983090fe62972053c1530fce1f9452e818b00da1b843f48c0101da1f6c312862113be05d42108031006a06c44e28aeb00aa097c258864d060e030405388110a6623345f889150a8905d603687e50fce297437087e9180203b43ed8bab095a192c2a7817515d609741838753121e244447786be82eb1f943f389df130e00a4003804f008a3092053c7e70fca188430d8509014e2f820a9c7e50fce29740c5806d0dc21fa460080ed0fb60f1c501854b175612b4325854f18fe35640a98403072a0e6c17f83070612224444b889316d22bac4ef8931119a24440178835122a20344e280ff01f61d2c0608bf11556052c28d81748a971f943f38a5d0fce1f943f48c010a961d36183830915d600d44ef454b8816280c03686e10fce1f943f48c0101da1f6c3a689df0aa620c43268aeb0066271412f84b110661d3c4bb8bb907a62f840698c7b0a9631d24bbc18b00b22d42419c0ed0962097c3f387e50fd230042a9818b121e245448888cd101a208c060811300b2034c5dc83d317c120c63f387e50fd230043a689df0aa61fce0c586e10fb61d4c48a88cd104604423a6c40b1406062c04486e10fce1f943f48c0101da)))) (q (q (ReplayFast.packedGroup 6 0x1de40364825903e2f343b98bca904735e42328d2c903f1f9c3f28b7516f21dc45bb4813804233b2408c3ff07991ff6578877315f51fe665485811b151fd64d789bb0136268a3f9c7ef134a026c4d847ef8126025453647ed8b021dfe33d923c8227062c069830502251bce37987050c711d3607583690a891d2e13580cc8d3719e434d842d247e23aa3a4c5ed0fb11d1e08d80f68d7f0db43dc46bd89664c0234ac4bb0b8618a2302c7e30d79180e26180cc8a971f9c18b86fd0ecd15160c9816a894b0d643d6446d801e18f49a044458c1a184422e44398aae17c425a8628857b182c3fa817683b30a5414c8f5082a71b441e284fb09b501d6023843880db0ebc1da861b0c420eec3f287e7130e01b403a815300960764288844508da2f840b58a5d01ae2cf433982c883b31f943f382bd00ea012c3f387e5130e07645a0846d80ea012c0a9806d0fce1f944c38c89000e003423641d982a601b43f387e50776188430d83af019e1444222816b03b11116004807500821fe21eec6d50f2d054e1ee841b07ba18f40a943dd8fce1f943f48c01130e03b422283dd0c9619345d5933515d50f7622287e70fca261c25283dd0036001a252c4450fce1f944c3927c888b012c03a430788ba0f8212ec23f042507665f080d314b906969b683ce80eb0764183841300e905d6008936080eb0c1c0d281d900da1f9c3f287e9180203b4310861b07720ed41d7807505920f7459e864d15d607ec2058035088a14444ef80d517c101d618387e70fca1fa460080ed00ea193457581a507720ed401681d90fca1f9c01989c5006a07ec03689870776184c1d783a7000e097490782eb02ea0b041f9877f01e10976081804f030901d606783070fce1f9415e87e70fca1fa4600855303b2102c03a87e70fca1fa46008309181203b43ed811304ba208c46688f50d7d0c1e0d281d907d21f9c3f287e9180203b45d584ad0c96153c200889511e620841838c0907ba033c25289df0612044a252c7e50fce069407687e918022eac3258307022a0f760368d73196a1f9c3f283b5075e1fca183c0ed0fce1f945d584ad0fd230042a781d907d2192c2008897119a24540d2806d0fd61f6c1da83af0cd218f418382c908da1ff459e43078fd21fac0ec86690c7a1f9c3f2898707f201b4310861b0a66141c005811501e62ab400341b198ae313c3a28c58834b069406781990fce1f943f48c0101da06c412e83dd006600c457589df0c9a0c1c274818d0aa62e9c08943dd83620764205807504ba0694067806d0fce1f943f48c0101da1f6c1dc83a7138a063c1ee864d15d600d40f089df0a8a339418485530226315c41188cd11ea129435d45458fca1f9c0d887e9180203b41ee864d15d600d44ef81e1138a063c0ec840b00ea09740d280cf0fb60ee41d387490e8e044c411881f119a244447a880d017e1aec3448251163a08bc66e43dd8fca1f9c4e2818f03620764205807504ba069406781990fd2300407687db07ba1a2435e88f111ee23cc43e882110a213a4575803513be0c249c244e9860e076a1eec1d90362104c0d2801707ba0784235c115006d0f766b88c4f0fce1f941dc83a708d633620d8c1a5002e07641f487e70fca1fa460080ed0fb60ee41d38bab095a192c2a78401112e233447a81b1189e0f744e2803b04be078435e8cd9094b1a24235c22f0a890f760d887e70fca2eac0d28017130e0eec31283b9019a11ac1ee8645094911ae0ec87e70fca261c23583f8894b005c65d83e300ce01dc94881be87bb03b43f387e50fd23004325806d0c42186c684850707ba2f82235c53303b10f763f387e5130e0f242528bb883631fac3f48b54834b06640ec806d0fce1f943f48c01130e03b43f583bb0c4a0ee40d289c5019a00340d88bab0c962d8c1ee8b5508d50f7632284a507c506c603687e70fca1fa460080ed0816104c019846b15d619346b941a583b201b43f387e50fd2300407683bb0c42186c1d7800d036205ac52e83dd0816104c288846b17c235cc6448c2901ae193402b8b3d15d6069458043dd8fce1f9407684b103b20fa43f48c010fb62eac325854f0802225c46688f5269506c607684b104be063c0ec83e90fce1f943f48c0100aa0304409887d113206c45d5864b0a9e10020d8c1d900da1f9c3f287e9180203b4310861b0816104c2888be107ba11ac6b9864d15d600d40d8446b8fce1f943f48c0100da188430d851117c20f741da83af09ce152c3738d071a122cf43a282c31a2a1b7c91843dd991231c45eb84e318f60c0e36b923083b31f9c3f287e9180203b40ec864b0c9a2eac575825d006a00cc4ef89c5031a0c242a984b116a21f943f380ed0fd230040ec864b175619345758033138a00d44ef825d0776186c1d7805506060784274868907ba033c0b58a5d00ae034458081a516790f7607684b10fce1f943f48c0113be154c184818d0fb6044c41188cd11ea1aea181c05501da1f943f387e9180207643258bab0c9a2bac01989c5096200d44ef85530612063401686250c421924210825d130e0eec30d861307720ed41d781fb0606044c40f8911101a02fc222846b000e03cc3f68169092a04bc1ee8bd488d701543f387e5130e0eec30d83af07a62ee402c935914b9111603687e70fca1fa460083b5075e2f5c64482c918c62eb459e829518d5) (q (ReplayFast.packedGroup 6 0x72c5eec025000d2c561e283bb0c260e9c19d82eb17ae07340e78185153b08145ee810294731db498e89af0c4a188430d86130a7e28e45ea8a9d0d0e124c2d08be5176e2bea54ecbd5147226bc312861317de0f0c0298bf717f22da454e8213047e126c21d800707ae2fb43df851d0ff631340e3846f158d2a7651c8bd517ee2fe45b48bef00a60f0c31086130a7e1db44d78625075e0e9c1a18b390936001c21f843b15860f5c09e810b17da1f943df851d0ff631340e3846f153a2c525fcca3917aa2fdc5f780530c42184c29f89af0c4a2fe4109823f09362ffc5e2c7e5178a11bc6294bf980a60f0c31086130a7e1db44d78625075e0e9c19083431672126c21f856917f22ffe3df8bec97f319dc3f28bc508de29ec6264b39847e05e459c800697ef4c746748bf18f7e2bda5f7cbd514721884309853f0eda4c744d787e90fca189430d83af074e124c2d08be515f62da44128343009e2f9c5f687bf0a3a03b469f846512f62b665e9864d0c962b6499a8b9697db007c62c4afb8c4a26bc30984930eda0ebc1d38afb11322d14232834318922f9e027823f11b52f9630d86130eda1684310853f16c6334c2328afa97c3007c62a4a398c42184c29f8bd514722e041e1805305d62f825f1c2eb051d2f860838bdd03992f5e11f81ce97031884309853f0eda0eec30d85a105d6073c0858107047e4c3c027833b028a0a3c06f92f094731884309853f263a0ee41da8cd919d22d8c3df8b8114721d140fd924919c92f564d78d7897031db43f487e70fca186c3098bed17de1dcc3b88b8117c62f4619d85a4979708fc31c8285039d2f0e59b8844936318ac46c9251118220d44d84b138cee19ec6a74b0d935e266a39ac1030e6a04124bec84506820f763f387e507b9209630d86130eda168431289af0926207c5a2846519e23124025816b0c36184c3b685a10fca2c4c64e8b0d064e1a445c6481f903e20d4412497b8fce1f944bc897b0ee225f25c9c7e90fca2e4a412c7e70fca20925dec179027e041406f800697730f5c0034bab82f24c8a5d4c6771af12e9e0049306974b007c61b4b378fce1f941a08b2d0f351b9e37386e3166d2e862b4832124f52e769148cc119ae325466c83c30fd21f9c31286210c36184c1d783a7068633b42d283270afe10f45868b891716192c9458b6b19ca10845c283d30d9a1c320cec29503392e56312862107b210825c9c6d916b30bbc39d49afa4261f943f586810d62091c4d7801d16b12e16312862107aa108254eca9d012227025a7c02902052b1e3f487e5158e492c0774ac78e361c845a74ac3877618941dc8009019926e644887fb0fd21f9c4dc8ac30c9a1dcc5634a958e8a1c9a4dcca95012626e24c3c7eb130e2e14328864d17252e163f587e9179e193c5ca4b838b3610fa5bcc6250c36088c2304b778fce1f945b9c5990f29241e4748906923f23a448f40e5800e03940824b158fd21f9458b871b16292cb62cf884495cf0ed41d782bf0fd61fa43f38bcf17a22cb43728ae696df1fac3f487e70fca2dcc5df8bc517822f0c568864d0ee635da555caab17892d2e5a58d8887af189431083d708412d9e4758b671b15261e3f587e9130d2ad604583a70772094430986250936188429f8ab5156e11bc4754b6d8b3e1e52561c7e915862aea5a8cd3b16a2363a5b1cb6319d12da66948d750a3a35625aacac1000d2d165aa8b451a612d9e3f387e50c36184c5e28bc315f61dcc2d2833b16e52d8e667851d19ad2d6600f8cce96af19346b74b5588d211bc68f4b518a3a35b25a6c6130c4a022c24d8d8b1a62353c5a5846715f52d2e698851d1ac12d162338d4e968719e49224b3d9b1234c467d928d1ac12ce60828023015d01c6038822a906f18ac6558836963b002c2884b1396264d3c64f4b138afe15ec64e4ae18fd21f940768bf70c9a2b8252eca5d18b92c3e2bf8b8c961b1fac3f380ed17ea1dcc5c34b018ad2134257dc7e70fca2f0c5e28771177922663f387e5113220d45c2877117052be648288e495e315f45de4aef8cee1efc2bf87f095d719dc3df87f095cb1efc3c24adf8cf6160421848998fce1f9444c8b7e8fe31e143f8891c95af0c8492840df80120eec30d83af01bd2b5648d888d07e12b262bf89c4958719345b74ab7874e0ed417c87e71b1633846c48cfb1ac20b5428e80ef16b21dcc3b8927a956b0e9c1da82f91a6234ec69b8ccf14b233ba559c13d016d2ac63498bce91d71fac3f288eb161d2ab63f487e501da2fbc3258ba095572d3438e8bc095531fac3f48be90e3a2d5a548c2eb021525de38e927a91231fec3f587e911221dcc55d8b8f0ca22db2448c7eb0fd21f9c44847fb8fd21f9407687fb12ee193c5d44a7b8f0a4ad42684a5d874e0ed417c8c55186e316461c8a598f7e4de2520c179021528e63f487e501da2fbc3268ade82d705e40a340df81be05aa514d25119fd282638e925093bf14744e2d27509a1268e3f587e91346289c5a1864d168926ee46089b1916a13424d7cc41186d268e3f587e9156a2adc3258ab293370084670498795aa2b5c3258ac292ef1fa43f287fb15d1243e3df869c91df1fac3f48b151626192c58648eb978a1a4c5df48db82f202da466c91b11c522665f2877317cd225e46d862a912b1c843c2489197f62b943288ba490a329ec66e48358efa) (ReplayFast.packedGroup 6 0x4c744d78ce1173a33b46608cd70cee05e400386b90a261b9c39a80df0c56050446c856913751b9e3f487e50e760b2c4d846b980961fa43f2873f177a0f6e1658ad687af06c40da820385ee2f5a0dac61b0c26168431289af0926012c98e87eb0fd2338466c8ced19ae334c2bd846512f22f1c5e4864d0d722b4a0d8c7e70fca0f6c34381b1036a1b6c5b941b5836224841ed868700a606d498e83af074e33b45048343042608fc5c641b190ce2afc4d783db00a61a1c1e18203087610fc2b48867036a4c7c4778be10c42184c29f87eb0fd20f5c2378c4d18b214742688bc511661a444748be911ae06c4373930887af26bc1ed820310ce4c7c5f086130c4214fc5f680530d0e0f0c21d8bb907ad23be4778d8a90cf0f6c1e1820315b24c7a373cb850c561a5c55642038c42184c29f892107b61a1c02983c3135e1f9c31283b509364c7c11f8bd70396084c10782cb06422a7410186cf25aa219c67a8d7516d235646b9827f10ba218448d88c1120622d439386e70999219e1ed805307861a1c49086210c2614fc31289af09364c7c54e823f0426080c3c9843d0d9e2f5c165832106822ac41078d5d1b02147416587eb000e2ee403e8aad0016293c928868b0d322c62101c9af07b61a1c49086130c4a126c98f8bd70596014c11f821306420f0c310853f153a0d04558820f03961f9c3f287950ad236041018cf516d249ec6ac420386420b2c31086130a7e001c99a8009001e002c1018abb0a3a219c63d8d651a0e1d149524ac7818608aa55dc7eb155a293c93d92511a0e1a2c1ff8b9e949f0ebc1dd861b02ce1fa467e8c9718d630743a2814b149d2ac63f387e51ae2362467d8b4b167a15a413f879510ba1b3c48d8d8712062a5254ec23f04260ebc1d38b39068524861ed868700a60f0c0da931d135e0eec3128613074e2c546768921263a06d458a8ced135e362c312861317ee126c477cc5d08de2d3a1edc1b5263a26bc3f387e50776189430983a7092628e45ea8ac715a20f145b387f9171a1a1436d86390f2a1e5c2b4859d064206145bc8b550a262a7416580ff11de0f6c55848ef8ad223bc00f8c4891df19e455d43db8c721894310800711de071c4c383db084123be47781ca95770eec31283b90002011421880cd113a246c44683f107fa00e2477c639000e2aec10781af005a002400588ef04061a4c5734a9d839e2a740e64b55878a186c3098a0305964bf45ca83d7156333d45aa8d4687af280c3f587e9130e0f5c0e388eb11de1c6c5584b8d803e31725b3c3c515b12b465ea931d036a28e431289af0c26124c3f387e50c4214fc5a287f9169e1a14568804f06821e5c9b5879b042618dc2b48b6714062de66a98679248d2d9e31086130a7e18940e3800716ce2da44c38b6f801e10825b3c7e91782007c0d84ad1836a26bc98e8a3917aa2d143fc8ad11ad2354c6578b578cf215f49234ad1836a18944d7861309264c7451c8bd5158e2d143fc8b4f0fca1a143f3861b0b461e6c19086210a7e280c1658ad10a3a33cc69f8b558cf24942568c7eb0fd22f044758bbf038e2d5c5684b4f8c42184c29f87eb0fd2363c6bb8b5114062f044758bbf0c9a071c5684b458c4a26bc30984930fce1f9430d804b047e02cc5f381cb0b462bc434287950c6e2f72578c6250c26124c6ab932515e12b1e98e81b5147226e40da8b151b1e2f5498e8a390c4a26bc30984930c4214fc56387f916a22d9c5788a03038e0cec5b74b158d0a2d82578c6130c36168c310853f1aae35b45a88af119652b1e31086130a7e18944d78493009608fc9608d5716a24c945b34aab935e1a145b08be10c4a26bc3098493009608fc5eb8be704260b2c90d8321167928e631289af0c26124c3f387e50c420ed41d38ce119d2334c676867908ca1a145b082f9140614fc36d87950ad2491a501cac70fd21f9455541b5935e189430983b9075e0e9c3b68a39078a06d40298687263e280c50483430426084411f849b08762c545bc88919122001a58ac3c516a9280e0da931f0d0e014c51c83c5135e0eec3128613074e24865fb849b170606141758007169e07321ebc7e90fca03b45e9864b172d06d60da8a39078a1db498e89af0c4a186c309849307ae280c56c87f9103e169c027892095b3012c5f74a0394064c7451c81b50c4a26bc309849307ae0f143b683af074e0d0c0278be70ff224864908abf803e313a490cbff1575228e3c2892111452aee3f487e515b203b2501d31d147206d431289af0c26124c1eb89b98dbe2c523fccb4508ca31221ebc7e90fca18943108cd919d2334c3df846501da2f4c3a2864b19ca2e5c5018420836b28e41e2876d263a26bc312861307720ebc1d38ce117f21fe4029868714120d0c1098211047e126c21f843b07ae135431c8007036a224603e822a87af4c744d78ce1147235c45fc87f90d0e014c3b683af074e28241a18213047e08441e286130c4a126c21d8abf0776061462a8cfb19520c9c0858007038e0f5c55d8891130e193c4dc4a098d0e014c1e289af0c4a184c5c1849b047e2f5c59c81cb000e04045f147f9935e33ec6c4876d0fd21f9430d8613075e0e9c5898d4f1802169c1a18ca90ff20c9c5c68a09171130064d786250c26124c5f38be097f326bc98e8ce117c22fde1758bd697c700940574b15962a2f8a5f7c23f0166))) (q (ReplayFast.packedGroup 6 0x23ea415c8e91055205e474881691b3246c46f48cf923223e2464c91911b918ae46c862a8c17233c30548c79192182a462c8c70c15230e462860a90f3230c305439d90f20e7243bc877073902fe0c780be82ef06240bb48e38d0a25f23a6c0790e991af62f586bc8e931f943a446bf8fce1afa3a5c1970e95180e0cb860291b7006c65d4075878601d246bc017124502260c7808881cf0efc07348d5877e29f2469c3bf260504d60c981348273064409c48b5877e4b7a459c31325a9226600b92cc82cf064c0b343e3877e0f8a066c197019905960c9816482c7064c0b14169832605a221dc3c308751b263f586c88d8f1fac36346c58fd61b121f0c3bf07c10f9e1df83e689b30f1426c44d7878a135a1fcc3c107f10fde1e083f689b70f1426d44dd878a137221fc3c3087d10f61e1843c8f771f9c3dd476b8fd21daa3ecc7e50fb11da63f487688ecf1fa43b347658fd21d923b1c7e90ec506160c881848faf1f943eb47d58fca1f523e9c7e50fa51ee63f387b88f6f1f9c3db446d877e11b244ac0532589212e488884a90f70e7430592ef10f522462e8845690e321c41ce488d873a21f443d4867803a3a2a42cc179016120ce02080c3010920962b48baa87f70f0424783fa903f18ac92888d911aa230448288b5123a225426847f98092236a28bc51d093b15ec24bc43107774b24268429b8c56485447240ef893a184424b40df81de48a4696829b0d0a037c07783c50db618e431f87e50fce1e542cc8625135e184c249931b0eda1fac3f48a390a2e35e43fc868d2556246c44683bb0a260fc41fe81ed0ce10eee07787e50d0a1f9c36d87950b3a184c1d383bb030a037c1e286390c7618f4310861b09b2041408a85108d1b19e46a5451787720ebc025823f000e083c03880b2853734b498f80df053618b4522429b81be4c7c346805301de0f143098625135e0a6c24d843b07724df41d78517074e2e0c1a188908d1b037c98f89af05362f543fc8d850d1a204e11683dc8e6b19e4216468d8cee18ac469891b11c62fb428fc677121d145e98f89b901dd0a6e98f80ef078a037c02580070a2e2f5c11f804b1132040428f420992622162077c7e90fca082434280ef0daa25f439d82f719b903be69682090d0a26bc312861305360f0c029881f1026126c21f856901de11bc0d88c4d13be3162077c29b04121a141e180530c2618944d78813093610fc2b480df01de207c5b086210a7e1a3439a8d5d176e0b2c3f587e90fce1f9493d88eb0642071c3cb862f0cd51a3640986130c4a26bc24d86210a7e1a32409c0df102603ba40fc0df01de26bc5f08813847e0f760f681ca8537037c07786210c2614fc10486850eda26bc3f587e90fce1f94312861b09262d1414d87f907ba168c02783410f2e084c317866b038e1a365018bec87bb03bc104868501be1f9c3f287950c5e291214dc0ef15560822077c6210c2614fc104868516c226bc31283b5074e0be414d8d3119de34dc66782d5108a03bc59b8493140649c4348871b15510a6e104868516c20e9c1da82f90c42184c29f89af0c4a0a6c1e1805307ba126c21f8b2d19c233a461b846f14050f76104868516c20e9c1da82f90c42184c29f8a41108a337214dc2090eda008451c42099a5a1fa43f2829b0c661a1c1ee873b05ee08244098b93135e20944cd42098fd2037c3f5862d0cd619a431a820926690f7640f829b0d0e1a3445983dc8d1b26bc40f829b0d0e1a3240fc29b0a2f1fa406f87eb0c5a19ac334863500964cd214dc5170536037c39fc2f711dd147e3f587e913ba02ba28bc9af0c4a184c39f849b1066235c1ee83c300a64aa421d43dd971a26bc43387f90c36184c2d080df0c4a126c310853f0c920ebc1d38afb1626207c4bd83dd06420d0c0278007158623bc1658a290fca1f6c3df851d0a3e145c0768bcd1382301c2b684b10c16232447988f1269523be0f681cc91af037c419937d0c2618944d7873f0936186c1dc83af11660f0c029843b087e169419d889191220842459c6130c4a26bc24d86210a7e219c5c087f91b1e0bac50148678c36184c2d086210a7e36245a68c54906726bc39f883314ba219c55a48338e7e26bc1d383b904a2184c312849b0c3620cc1e18053087e2f4410948338e7e26bc346c3a70772094430986250936188429f868d1b162d443fc88ea8d1b1a34586473f8c42184c29f804b0e7e0f0c419889997ae0bac54e483390260e9c1da883305f21884309853f0c360ebc52085a506862264433c02116c520ce39f86210c2614fc41983c300960cec5de48338e7e0f0c025861b0c261694419473f935e189430983af074e124c39f8bd7036a0bac5f383428e7f186c30985a10c4a26bc24986210a7e1cfc55b8813074e0ed417c8be510ce11946a98a5919e1219e31086130a7e207c520932a8e7f186c30985a1135e2c343468af10d2f0cec5d5468d8c2618944d7849300422f921eecd530a3a34fa12ec837033d06c634b868d01d9037e69687e90fca06c406f86d7244d06d6025825c81bf06c498e87e90fce1f945c980df0d0a1b541ee87950e761ce419085690596144c17b8cc124f6335a06fc1b1263a1fa43f280df0c661a1c39d82f7036a2e9206fc0df0d711cd600f8c388d73007c62940df8362080c06f43d787862acc21f40df87ae0f0c02581b11726) (q (ReplayFast.packedGroup 6 0x33e436c928f0e712fce3b887730fd21f9c907827d1afa0a44366870e971f037c076876d0fd61fa430d8613076a0e9c5f98b8f0b42169c09e8303067636043df8d79242614cc17c810aa473352c1fe864b24714bbe23183f7104548e606f867b130635e41fc85132556499c3ba8d2724723604181924b1ab948e63df87229307260c6acd213048e48e466e4b9b919e4dc2183cd59060d2e6614c81a0958b1fac3f48b9b158a19345cc52e98c36184c26985a087974ca41e5433f8f2e1e5419f85a2a5bf118c14dc29b0a3d4b561658b78a5a31d143914b778db62dda966c53309b94b1633b862aa57b4cfc1e652b7a622135444a52b58fd61f9424086aea5630ff491852ad842a067a492c92524214aa62718b4ca54f111c52b52a5888e495a948c49926314a369a388c280df012409f806f015d49c626f925ba6520f3a92acc6b0cad492e2bd84d0938b15ec4e252498e8a1efc392890724cd491692d827a860f189430d800f060d49060278341042548d629e9310a46314f41fc522780660fda633ca5718cd486e19d8212a42b19e492b52118d1618aa907c7732515363e43f81109b174aac46c86569b13040405a4d8787fe4cba6bbc6ad0fb10e6e0c788c7118a1bdc57a80bf07364d326bac001019a09bc01e4d7382ca05a41b280f69ae317341af81689adb17042d34d6980360f8a6b2c2670d8d35861c781849ab3005497d4c3d987630f43144d578db6167426d46558e8a19526a9c00d037d353e232842c9a8f060405b4d3f8bee124a69dc3fd07f134de3d5934710e534c626f856909b534a616581cc9a3f12dc9824d158bf20612684c0212219341e0108eb699ff4c141d587ba99fb0f149834cfb878a4c5a67ac36304c20ef2679c79f0f2e17146244cf18e8a195a677c1f50c7e33b600681ba99d30b540e24ce589c61bba670c2d504f51bae3a286ea99b312f49824cd78a7e0412669c4e31e912ce636e82a51671333e010919e998309b43634cbb8206156c29f4cb5822a03da659c0211cdd32be25b83f69957078c0e54ca9a5d21f12650c2ad0515327e2be92190c56227c9438ab6993b261447c4c978a264c4264ac01b0c8a1b2c138826d03750ace1598ace991b137c2b484ce991312fc3a54c7f8026488263dc513099931d631f81f5082619b2638c4cd18d70ff428983f8977b106c5de4c6394ba10c22c8c53326320fe425a859098bb137c26d4c59803e3a0a62bc53309b116461fc8bef081e164262ac53317dd313e36d84db09b2148c2c84c4d88f210123a4c79d0f2e0e343a44c4986ce1eea620c3110ecd30e60109074986f007c73f4c318ca21c9a614c40b184b14cc1fc4c1d88c64c6260bc4f509b525ee1fe897a981300848a94c0781a24d32600c70b0c8d2ffe260855d08412ff600783e08b23161c2c8862897f313dc26c4bef8db613725f6c4cd116222b444f9233085a29f41e54be98cfa2f125f2c2df03992f8e25b86c697c30a443884bd588622f4696484ce979b19f44ee4b0196021e620f3c23b03ce072a5e4c1410326056c3144bc789ce13325e2c6cf0ffd2ace2be8ab29783106c45a4bbf9fd22de480643e5801e0f92202c40507ed1e6e20483f68f331e6c3198798977b003c45a4bb988ca0fc25d2c41307ed2e7e20983f8973b137c5a64b978882137c1f34b958cda19a418d8b8d8ab21d9a5c2c3bf0c7a18e25c1c1151703002c01e4b79852a09ea5b9c40b07f12da6010900696cf030c01d4b6389be132a5b0d00d003e39e25aac2cb03a207325a8c7450dd92d3e0ca819102092d36492862a969707840e64b4580922cf60bc80ae96730cb41464b3783c206ea58cc57d24792c4e367867d0f3e1e743e787b307792c3615981df159d2bee14b827a924719144914af18ace03da573c2b7037d1f363e686ae83bb07740e54ad9919e216a56bc1e1036d2b4e0f081ca95a312dc55f497b92f60fda55fc27126092aee0e8819e956f23e421889858a26261255ac57d07ee0fe42318513156710c496488f895634a1c41e4aad849a072a555c48f07ed2aa61b587ba948b0a4c5224a9d89ce0a5c5a34a7d87fa297623183f694b31b3c3d8879c94af13944904a4f852a2916931827a94730bac0e74a29a48210b2504c2eb264d280e0218015077e001a4eec3bf0d9e295a4e0c74525561dd439349bb8cfa0f0448e49b989c613324d8c11501e526be465893293370ff41fb498588c64c424bec3c1120925ee231842c92631b7419f828c924b4a1c2664923803606fa490d2970999247636792b09237010c0ab814492330f049834911885a48d41e5490f84fe218c452490580264c1a481c6dd051923ee2be843091f315f426848f38e5213443de85690f3d23c6282864101cd0f5e02883d6860f0efc18348eb83164af2474c0511705044e2a681128e8f002c3a348e5955203b2087c7e1021d237e00789849183003c5fe44a58fbe129243ec31325a121be3f48c168ea71f843a947518fc21d423e1c7dd0f851f163ee87c48177063c05d474f8fc21d3a3d4c7df0f5103060c780c0817b063c05e4111831a04423d5c7df0f551e9e3ef87a68f5b1f7c3d646bb8fc61aea436c87d10d9218e4378862905f21bc417481b90de206a403c86f100d20b6460882c9033230440c48a991e622a2449c911112522fe49288be914f249445348dd91d2) (ReplayFast.packedGroup 6 0x1fac3f483b5075e136426f871d051e0a34165870b1afa0b2492484f91ade343433883fd079d1c7657b93192452072a373c5690af613746ae46b99af203b46a586e70af61ae2373c0ed0d1a499c2898d2709a21ae62998d5c8a2b03b46a5868d0c5e1fa43f287390e760c0c28982cb1aba14544e28d848b6f138c1e745159aba03b4317862d0fce1f943ca8797067e15a419092fe879703b46a58d790d1a18bc31687e90fce1f941e5863d1ade499c90c8d270a2a16dc6c087390606144c6ae84d10ad215ec3ca8d848b6f1a642db451588161fea1e5c0ab196e03b46bc868d0fd21f941e5863b1ade14546c092672432241c34c8d850f7e1c9457482cb03ae073466e4699913e03b46a5868d0c5e18b43f387e50c36184c3ca87970ad20d042d1868f983a10c228ac63b01da1a3431787e90fca1ce439d83030a260b2c6ae8b9d1ade34343f487e70e220a4428a84e519060abc9228cf88c9f493c13d45158fd61fa43f28bdb17be2b6c348864f1776482c56243cb815634346bc87eb0fd2191c6be867107fa03b46a5868d0c624dc491983cf079a13ac2238c8302ea309a055c0ed0c5e1914321863f1a1a35f428a80ab09be138c62b8d5c815735e4076868d0d1e02ac1e593708b6f1efc6c243cb8c8a48ec68640ab8c8a190c9378d790c7e35bc0768515079616dc31886250c260ff432783f7155e126405580068d1f35e432286430c7e35bc0768515079616dc68687e90fca2f7c56d92110c9e289a2dbcd7d1a1a18bc3f487e50c42186c32687451b021ce418185130a0e3574271892515b90f2e3218d7d01da191431f85151af235bc686868d0c5e1fa43f283cb0e8a360439c83030a26146e9548d5c8797191468680ed1a9635e434686250c364b3c3218d7d0c7e35bc1e58447184e004c28a861326e2232432983fd07ee2d9c24c45159ade352c31286210c26124c2108823130d0f2e3f587e90a2a2ebc56586e30ca20f2a28ac7eb0fd21f9c5d88acd0c9a2ed2255c04302ae021a225c21504b90966318800681db03b43168259256a35e212ccd2d01da35e43f2862d0fd61abc24486b8836300440ab80f881db18bc31687e90fce1f943738d850f2a2cb466e880f16ca35743738d8516da32943f287e70c5e18b43ca8797064215a460584230fd21f6c310861b1b0216dc0d88b1519f21a64076806d0d1e0964219821b095616ec38e85150a36232c461892b114e1e9c22586e125164a1238ec06d1aba1fa43f386210c36134445788b70eea218c391827d25160a446be87110c82487a12cc06d00a6037c1908b651aba18b43f487e5262210ec1fb8b1717a6144c22083d503fa4a2c6868d7d14ae096464146999b0a2c5467c80df03620c842b487eb0fd21a2c34c871d26222f3c28989768e3b361458a8cf901be2cb466e83210ad2108c3f587e90fce10cc44384d124f622c4165871d105223940e78baf17f604ac1f981fd0b7612945d18afd125212a402e88a90899221e6c28b1519f20c843f587e90fce1c8438d827f16be2c6c5d78bfb10c2071c0fe85bb105a2b8c57e812b04aa0d5c02e84a510aa08622dbcd5d1b0236146528b2d19ba15a430983a724ce349c2688513176e4c442db84830e4206149288a9119f116de03680ed0ad2302c3ed921924ce20a469384d1099e144c28a851b0b6e4c44219821b0956230c0958835a68e1292373cb651aba1a24317862d0c36184c3b68ba90dce32942d2857f01be225444384631b021efc57592ab064223345f5822d0d391b9e3448ba916ca35743178051134633e45ac88350dce360241ac68917521fa43f387bf2556225c933806d0eea218c693872309a21334371883509be35f45f0827c96b31a245d486310c5e1fa43f285130e7236045db87bf25562bdc1fc9311119a118c34e822d266a072a4d1cb6516b2144c4d193110906314c98182eb25f94c0e317930096b318bc98187e90fca2d62981c689175236043df8d810c5e4aac3ba872905964c0619d828e96db18bc31687e70fca2db297fd27b19f14bf600e8cdc94f71efc53d52f180a2166c21e52e980a608425f5c05304252d965b2931901bd2e4e023845308752d965b2853301bd2d96318862f09ba10dc003859b0c260e9c06f848307f206140158104944f20fc1e749a397262eda459c51d1699219638d8864860f0c1c06f433f8dba1f9c3f2861b0c260cfa183c30711663612471c223002606ea459c3fd11660fdc1edc6250c26484c3428b15245235e424c81b519f2073c34683da91670f045f583fd0fd21f9c3f283b5074e337442292d70d0a2c544718341009e1b3c36d924119f2360442882f90f3208446be8d5d045a289c5b289a30ad233a44598847163e4a1c37484cea4730f045c852298c4a184c909823f0931483e0f080ff039933f600681e100792cde0068b3697eb03fc01c4beb860e36145f580df17e70f0496b4beb8d9e1b546be87451b012e3e0048cfc860f48e43f587e71a962e3c1838bf50af635745f592291b012fae07687bf1307260c6bc43078fce1fa43f59239171e2fec076876d0c36184c2d083071b021d1438d8d7d17d61b44974870c860f186c30985a107fa1fa43f283030dae34b439c83ff25d20c1c6864b8f9a9619ec91c80ed0fd21f943b9877101be2e3c4c18d790f7e36041818d5d112e499c4318d2717e6))))) (q (q (q (ReplayFast.packedGroup 6 0x9f21dcc0e30fce04dc3f28799086615a434192e900da086c94484df09c6343456083e68437038c02983c30436001a1d3c0e3026e1a0c1e1806d259504de513863301c60f0c30d861307720e9c06f805311ca04dc45486df14860944107921b0b4a26b421e4a43944e22a436f80e300a6037c31983c30c36184c241889508761694003833b14ba4ba2454c1371b0a037c4728ba9144e35e466e8a430dae35743159287003a22a46294a4397e23602454c0df01c6120c4548894935b2974003413781c6014c1e1800701c6014c5138633026e0ebc10781cb0772069c9b2499b89be4a02498c1a9154d20c60908a36826f038c02983c3000e037c4728d7901c6014c51386331b0a04dc3df8d81175a1b3436b8cf91afa357410d883125d22b0452e8d0d087a138c2b489310ee64a22418ccf91afa086c6ae8d850fce188430d83b5075e0c840058c830586142c27392890ee22cc210dc297052a320c00b8cb6826f08fc561822d106207f4004800f184e038c0298a270c661f94312861b0c26118421e821b1486169409b89ac9063038c0298a270c660f0c3f286210c36184c1da83af25d22b046868a431aba297421e8a650026266c2d2821719f2320c28486d309ca0b244188b32933732dc6ae8d0d01c60f0c3f286210c360ed41d782751336085c64182bf0a1213941498b3294cb0ee41d7888694bb2b04312861b00fa11824cdcd85194a0c9c4cd4a4381be23946bc8d851752289c07186d7256e4b7c6c04a2781c60f0c03689a38d0e18e24cdcca51b0a1f9430d86131aba1694587498796122c2c3b88b0692fb20fc47e49778786011c4ec49318dde133c94388fc925f2ac42674925a5ca0f3a472c0e30cfe4ad246ac483087d22a69888569251d221e006822a90b3030c040485189ce4a02422c5e706fe24ba41bc4e312411fa614b92448fb70b2c2898a9c8e171b5496b469994862a6408f8b708a2b278c533812314c9134e26985a2867f030c01c43038d0a0d0410840e380da037c1e083031b0a038c6ae83078db64b5a071c3031b0a352c3f387e501c60c1c34c862b250e23e43858ca4860f484c0718307098e14541818d8501be0f0403683b9075e337442287db0cfa2fcc19f86cf0682013c67c88511afa084454e822b042e320a3edc3031b0a337442280e30fce1f9434c862b250e1c2e1a08b0081c7037c1818d85078201b41ed8307196e131c28a83031b0a0ed41d78d7d01c619f419f8cf905820a549098d810fd20ed41d382f910a22bdc38d8b1e81c735f428a80df0a264c4418383031b0a0f043128613076a0ebc1d384990e1633744228049148205e417c81051262038c164470b860e32dc1818d850d32499c927862501be144c988861309322c545eb92d519f10c1e1818d85162a0c0c6c280df078201b41838d7d07b71b3c96b43078606361406f83070a264c441ed870a8e3b074432b470b81be14546c083031b0a352c3f486250c360ed41d38cdd05f2214457b88450e3625f422e8b49009e1c7400d92f4860f33e428a83031b0a037c1e0830719ba21444228a9d1906013c58143078a2a3604036937d1ade0c1c3a2870b2556484c34c470b91b21dd432b8b550e4d145606f83030a2a3612181c98301be1c2c1818d8100da352c312861b0f7e1f6c22e821b14961c72419c3c113791fee00d81ba8e171c2c3edc00901be0f049b0470b9a9619ec3858d5d1a96189430d845d00da48f4940871d09be23540738d7d09ce320a385cd4b0af63572347d219113e1a3a346c51324fe4c4228ac06d0daa2fca225c04910b10a763429240835f14f417c41ad80f215120d4cb8b023e2952076c04f028d01b631687eb0fca01b46ac86b080db1f6c076844b0a2a01b43fd81a9035e1914019829d1af21a340d686431afa1c2c38ecd0d088e309a385c21b0e161c72411c631262d1fee06f87fb0c4a03b4309844b00da00b412c804b25211fee22583b500da0ee432f8035005a07ec31887fb000e184c1d3804b009e0614407c2eb02051fee22583b500da0ee432f87fb006a07ec076862f0c5a1f9c3f2861b0c260ebc1d3880f0096013c2d181850f2a0d0c10681c70205203e225806d005a09623fdc06d089600b43189374889703b42258d4a8fb703b46a5451b801220ca225c51b0c7e03b434c806d03a232dc225851b25de18f4686862501da186c22b86990c5a184c06f83f70932012c10780a524ae111c613800901091e9e92f81a08e171a4492b451b80da0ee41da851b0c8607ec38583af077208ac9af87238c6225ba373c8370341146e6b78d791afa01b4373862501da186c96781af0352191434c81d11a1a146c1ff87231a5a309c52e92a48a3718bc3f487e51b161d146c087390a2618ac4478bb91a5a0c0c28d47238c4a184c1ff8d2d07ee20cc24c471d8fd61fa43f38bb1175e1b9459346e7996e01b437383b9076a07ec10a870b81da18b4312861301be0fdc24c92290096083a373c0ed0d324dc492f8abb00d91ae62be84ce8d331a346bc451581da189430d83d508ad0f2e97688c48157266c1e7406d81be35e40368d8501da1a3434c921880db35e405585151b020f2c0768d4b0c5e1f94310861b0c261db43df806d0d721b9c38585a115c235bc31e863b0a0e35f43718bd88e1714546c080ed1a9618bc3738aeb06421a349b892330f7e) (q (ReplayFast.packedGroup 6 0x272c0468c0f015e003401f800b182a071c60889d1183221040e248d7832a06440818105001e307c000819306422bfc09f8a0f1826272c09289ff001628fc0e38c1111ae306451e802109ca30842998c2293a348cc92f83cf01aa06824e5c197032a074401f4989832e06440c981951312272c4e881a70f1e211c4eb89d5038e00fa57fc0010322064c190811f027e304a3c7c191032a1e3a0d3c197032a069c01f48478002065c0c8884691af188c30e8afe834f30640c88195001630440d3878f8596040a0d5c78f0fad069e0e88001032e06440ca81a7131227440d58847845a02440578c0e8357003c60f83b3075a0edc1d2800d182a07144238841107e497c1e780d70341069e0e8800f183e188c1d98191075a18741db83a5032a034c0688925182a069c0d58b2511ae041429980211841283e0c9819113da065c4c98001015e283c0488c0ea5ef1b741968796814b12e405252ef86260c2c0e644d38b8217a426952e98afe1342972c04902f24b7e5d592d5827e171c2a252cf806e00f4261874aa56f00f401b85570986086a6a7c6791a9d4ad612f84b10c094a5631b86310e1a1c4c1b383130339234618485530222234405f5291877e0f0430b861908414a361e283c12517155c29f528581220dec0bb527f877e0f04308860f084149be184874ea4931b7c937828f070a06142979248a4df1b7c1c58101030a49262f784dca48315fc267523b8aba15541fc42298c1a186424c4227844e08a40ce5229899a4a541e7521f880e0fe26b4c83f11c132be026848308750ebe1e083f3075e35a42e488da8d971b2c6579304a42719fc244843aa42315643b1520b85e2073a757c81b111132ae0f0800d0c7e32ac0de8b37039a0e24185806c9b0b00346bc8cfd806e180c67e4d818f6e1eec30685c50fb21e7a6aecd5d1b0211a423791189b0344ac233911c9afb17143dc4d79861e07326bbc7b90e2935be10882130442087411e819c9abb3abc75384651d5135660f1863f000206ec0ff8caa9a9707f465548e38446238a561c4b71586083c10e93049a6f0c440ce4d2d8c86270a471c20f0422184c47140a584ca02940664d0d8d0e0e441c38bea99f31a1c1c4838117d533d61c88b9c99bb1e643cf86cf0f7532de2fb8ca5871a1f52641c6b718af099c98243af875e17c446d85550435314e343845f112a313e1fb9311166317a45984c27888e0f325edc5f51ac1238e009822311c62f3c5ed81be97ab15ec5ea4c1d809e0842605d28d0f552fee2bd84ce97e7043406c4bdb86b62f6a5f8c681041d2f861a0814497bf1a1c587820f07062f6e131819c97b317442a24bd3801a07cc0de4bcf8446004c4718313037d2f262fa8184978720bc4524bbb801a07845d74bb78ac61daa5dac24d039d2ec62e4821a975f06ec1b181bc975b14f4083445f80a610ea22dc45f0c32116a56bc00d15ad2ea639d87410ab21daa5d1c5f70fad2e762fb8d7696ef0c640814b7183d207225b6c04b047e1a0458fcb1f03692d9e28e8ab296cb084c1ae820e96bf13646b684dc96b308d413881ca969309cc1ee930496671a0435b4b318aae0ed2597c46908612cb619882109637072c58d8212964f014c3438beb163f072c58dc20f07022c5e1868b0a962b084c585820e962717e40778499096a04041fc41398d02090458a8b13070a04e410781cf03960b7c5854b138d02090458a8ac104260e2c5894b158bf217ec35b4b13809e0612587c68725d12c2e134835d03392c26186819c960313ac1e74afd87e61ce257bc4cf103622da574c3f309292b760cb819515b92b8e649814b18c92b760068adc901f06440ca880e95c306440c9833b027d2b760f0803695b7065c0c88ad1847e02ba46bc50711ae1422566d295099d2b2e00c80f2958b1b7c26c4ac3896e1a9c13386c8958309040e74abb8aaa2abe2f8821a95331f2439c4a678d621adc56881ca94cb166421e407184d601c252ec2ad0511290e3978c40944f15643b446098c02181c304877306ea34da502c5350dae1362437c31b10dd26b62f9838d0e6e1f524d4c6870426083c1ae826b0455260e4c1805900ba26a24c1ca0500b6264a472c5570aca041a454c6d305520a2232fc65f0c711a8635086c690fb4c1436387eb8f7219f43f3cbc50f7505760ae87e5802203c237ac2f704a11a562fa81388c53159c3b546258dea0d9c31c86218cfa1ee230dc6310cd5184e022820f070608422c8c5c30b92136a036c06d19e910e60368590886701b458943bd80da2f221dcc06d189d0ed60368694875f01b421c43a780da4bda163c06d10f90b16036930c843701b4314419d80da0ef209bc2c707520b12071c00902320cfa06fc51d07e101b607181370d062ddc6ae813700da038c1e192d70daa360409b806d01c60f0c96b86cf1afa037c1d38cf881bf037c26f84e309ce01b46868c830772039a06fc7e7026e1f9406f83210f3215a4071868325d208545e184cf115a22dc92f88cf10c6337410d827b16a20b2c6b781cd26fa07440ce8cb681bf04dc03680e307864b5c3678053074e1a0c5bb87eb0fca188430d83b5075e037c3c9843d13060ee428582c30436320c13e84e7249e2ccc597868b24cd0ee607180530786189430d80070022006423040df8fce04dc3f287990ad2037c1dc93110a26134445b88630436) (ReplayFast.packedGroup 6 0x1e7216bc191032a0c8a05dc61503220e940ca876d01761f5416b83238e5a1cac08442d7817618741d6876d0f7206440c982d706460494091877913f50c8e3b68615074a1f5438c87d7032e064c37b832307960e6409089910962129c51986a314550f2e1928553061218741d6876d0f7217843ef85790ade065c0c381930c4e0edc1e588cb0c922454982874f0f4a21ec1cd81211322097c519439b832e06444cf825f15150c8e3b683250c2a0e943eb86890faa1c641cd83228def06440c98a8d024228d22f0c191032620c21cdc19703260e64090837b1322283425886a514650e660cb8191133e12c42538a8b0d462a0a192c191032606544e48121139d0c8e1cb83990af215bc0c881870326189c1db85530796232c32488f5260a1aec545812114650b5e3b68615074a02ec3eb86890c3a0eb43dc81970322061c31383b7032a0b5c98286f706462a244da8b8b13b62e245c387df06b20c242a9825f09620e6c4009337111a05bc044c08902964d32191c1970322061c19183250cc6047c5528aa7134a178455146f7832e061c0c98195146229545298999139a294419183250bc31f7c184825f096222341cdc8f70d750b5e3b68615074a02ec3ea87190fae18741d687b90322064c324839b064e0c8c19286f705ae294c08f8aa485af198c38c8197030e064c3f083090aa61d444858913122e21a49b4888d0ede0f2c3b9811f0bca17844cc8a47149a0b5c12986ad0e6e282a3b9c689032e06444d292b504a62a8c3528a6c8edf1a240cb81910e36047c4d292b5094e2a8c3518a9a8e371a240cb819313324ad42538a510d46291a37bc61d075a1db43dc819103261a4c4a38a550f4635ec340880a8d27047c2df8aa68cc706440c9819513a6047c4e643cb8fc20c242a983cb0ea10e6e34481970322061c0c98195151226d45c58a3113b62e243ef85bf0612154c3a88913122a4da495a8b870d462dd42f284a7119502ee30e83ad0eda1ee40cb8191030e064c31383b7032a27f43ee877326ee2a244da8b8b1462276c2f385bf0d261c6c12b825f04b6094c3fe8b87157a261c66093050cc619943538b8916d62dd42a984af0126231c1cd86f7029602ea38dc193146218741d6876d0f722e2c2df835903222a242f3837f032a276c0cb89b50fba061c31383b726f20e7444689350f8e1c649bd8b87260a1c6c5c4866116d612bc2a8887a8e37064c518861d075a1db43dc8b8b0b7e1dbc0c88a890bce06544ed8197136a1f740c3871b0aa62dfc46584af094e2dac4328b7507e634aa9bdc187111a23dc0ca89db032e26d431183b309624ad443d86490aa61da45c4537983222a242f3837f032a276c0cb89b50fba188c1d98187060a0bf41848301157a2cfc5c48b2319b62e1c25893790ed2140438c872f16f61f1c5bf8541135d4de632486670c0a2dac47a85511195336e31383b70cc64c12349c61d075a1db43dc8191032627f43b9937714622e2c2df8a890bce0dfc0ca89db032e26d43ee8615030e189c1db86890d8e2e1c34984b10d22261c5ba8cdb0926126404582bd0a8e15445bf83f316d521de05f86f710ed336e30e83ad0eda1ee43b993770c4e0edc34486c7170e1a443df861d075a1db43dc877326ee2dd4313861526f2126c11f8d2b0042336a9bcc191076e0e940ca848304a235fc498c53d05ee04223b9c19103261df43b98930a6ef06440c98771106320c454753758c2a189c025805309314db60cb8193075a0edc1158045002a020a9b5c6850db6166444a8b9d0f3d4d8e28e8bc6914719e4193858115be1efc451535fa476086a9aec26104553cce9ae8f3309ca41b29aec4e309ce3c929acc32b05194d4e11f81caa6a31a04359534f8b8e05a29a5c7d517d21f6222fc68708bd140618b87030ed513f627e850104354d26340824704254d061fc84b526214b8e974857f25c54cfe21e84b3087d4cce46c8838a65f191427c80e6a6570374994c12304f92c2619d804f002e0aac143828d0c6618bc90d8211037a09841c4822116114c860009320a64b0cec587531f8bf61f5298ec4e316a14c6e15686d30e294c3e0068b90a61b0f0c474859b261318cc26e5307848608dc0ce53038e1a0c5c38a52ff851a0c2c14752fd85262c5e0d1827d042a2b3e190821095770e040df8b17159d164625986db0b221b6c5f78abb09b5498e27284ce987b13c429284d6983f19fc21f48db877e236a60dc81710753056343839f0672343466e4c138cce10820d7c3b303220e940ca8103035e04125b7c7c90d5d2c9601f8039001a07ea57fc32104f929ee12086b294ef065c0ca8009007129ae33b8a7a94c3139494c4a5b8322065417b8102947b07443374a0f8c4e18745c2846093ff065c0c880b093af188c0cb8627032a00dc5b7803e93ab065c0c8848301612746625859b185d272e931827c934306440ca8a5a93271d5438749898c461854313861d187a1394625408f8012023a46bd34d15ea21d2423c3590f55210631d87550cdd1e3e10a81a2834f1b4c145408f832e064442089a1032627b40d3878f14ee272c53081c714d60004057808f181d2106420800b182121064c48193032e21044c981a7101e306c0ca819102060b2c46b827f10c220fc0078c1f01a60f3a420c1950322262408182cb001e307c00083b3032e0eb41db83a5108e))) (q (ReplayFast.packedGroup 6 0x1bcc3dd414f832e064c4c884b104be1f8c0c3860b100202fa089c19703260224090899112860c940c8839706fe05bc1bd837713fa283451287090d4228cc37b84b111a102260c8819304662a240448b8702260dfc1bd89fd0e122c1a089c193046628c40c88a8912e2189c1db8089170e1b1c982814d03520d642df8689032a276c0898b890aa60c241a58197136a02ec0c3814f13fa179c3e28933126a232c44684a704a62dd43538b06829f189c1db86c7032e26d40c88a89030e1c243518b0716ea094c2f284a710f505361d6861d0fd502260ca823313b6044c5c4855306120d2c0c98a31032e26d40c88a89030e097c258814f011205340a8890c829f06544ed8197136a0644544816f11a1022604484b104be21ec1ce814f10fe4d32044c25f02e605c41ce80a710fe0222089c34b046625c40ca89db032628c40cb89b503222a2405d86230766061c1d6861d06a2044c18282fd06022af459f8b2319b61a845c389fd0962179c1b787bb0ece21bc0d4871916d616fc2a8884486df06544ed81931462064454481870dc21c0c37e8b7b035216e42a68c0a869708cc4b88191151202ec0c983ad0c4e18741db87e30fba1f7c6068b8713fa06a43c387e72609044e119851506a20d2c0ca89db032628c40c88a890176061c1d6861d073a21cc43f934707962af40898b7b06de1eec0d4854b8b7e12921e5c2330a2a0d441a580bb079514564b881911512064c1bf837713fa1a8459f4351832608cc518819115120eb430e835106b22c8c39681a8879706544ed81931462065c4da81911512188c0c3839d10e621fc9a3837316d621bc1b78b7b0a9a034a1b9c87f014e154435d436f8dc21bec0d485bf0f550d2e0cb89b504b6097c55e8cdb170d08ce05d81970322061c0c986630466047c1a5894b134a0dcc2fe86070c0215342a385510aa62a7c5508a93154a0dbc1ca89fd07961454446825b04be298c38d8aa28a2b188c0c883050602298c539870310dd0f2e31183b3032224d449687c30e321d9c37086fb0edd0e56311861507660e94395876926961d9a1b7c1911296064c1b7837514f21a844fe4373832208cc08f8197134a252c1a5866301760ecc0c38193075a0dcc531825b060a0e544fe854b15461f8c25883cb06de29e43508aa50c9a145448680c1019e03444068a7325da212c3a984e90dc206641644515860a096c0c88193075a0edc02a8057029614549a6822b1042066442684e887970c1412d839d0af2029c1e5454b832e06444d281870c4e0edc36386a30e122a6c05a8a6d094e1fbc1b88c0310ed0e563318305032e064408f89a504b60d2c0c38627076e1f741ba8579111a0e740a58935014e03042ff84b10f8a2a8c34486c686e70644119811f032e26944a586630176061c0c983ad0c3a0dcc2dd839505fa0c241808a79154a29cc66d8aa309621a844fe854b0e321cbc55085df0f8624cc46586930e5b1bf43dd454b8322064c08f894b0d4227f40cb89a509620d2c31183b3030e152c3b48c410d262a9c3cc86490dc236343d5892912564da446587c125691a86311861507660e943968769269631022ddc233023e06444a580bb03261a841b8836f06ea29b453c89fd038e16ec3d186ab0f4a18541d983a50faa0be436e879c8f4b1f246c147a38c2a0e943d145bb838e0ecc1d6861d076e1ee43dd878704ae16ea3d1c7d90fae1b543b9c6850f391c2631383b70d4a1b1a350c233023e0dcc0cb8191134a02ec0c38193075a189c30e83b70e12094c12f8a6d15461a84363871b0d121a9c3528a93153627f466e84af0bc61ee43e28693135d1dbe3d58aa68e1308cc08f81910ee629cc331818706e60d2c43a8af5111a24b41d6861d0ede1eec38480d3153d1dce0c38233023e0dcc1a5887515ea301c33140d381a64d323b7c233023e02ec0c88693094a2a9a38dc627076e199498246bb895e1a669a683cb829603021b9c1910fc61f845518cdb154908ce33181970322061c0c983ad0c3a06544fa899906e608cc52a87bb07961bf437d8a1f01ea29241a3830101aa153460285791402336c528825f11ad15e612d88d6879718741d68193046629543dc87bb0d9e06444fa8373128e198c31383b714a60f2c9828a510af21e1c34c8347143e1c1c31c46998326065c4cc84b104be154c18487e10dc218540c383a5111a245c47b926f0e321f6434486ba8b7724740fd4579832608cc52a861d075a11c63dc87bb05af1b3c16b43cb832618741d687b90f761b3c4a3825705af1a143cf42578c2a0e943c3880b269508ce0c8819313ea0dcc0cb89990cc6189c3d0834d05ae294c1e587990af21924119825704a6097c5038a1514a21a9466042338f421e642a983090fbe064c0cb8999032227d430a8187074a22344388917115623dc10487510e321f64344871b2576294435186a5148e28542f2809308e2008411945798f420c242a983cb0f321f7c0c98197133218540c38627076e0e949828a5104be12c444689170af21d4495d87190d121f622bcc92d03260edc313930514a21e8405d81910c3a192c51f87a90f5a1d1437185bb1afe292434c86d507a632fc3ce456f903649aa1e5c0bb1b050b5e3d080bb05ae0e663cc8d828647065c1d683b7032a00fc01c81f526c90b5e3d086230c2a0ecc1d282d70fb21f543b3867d0d9e) (q (ReplayFast.packedGroup 6 0x27dc25887e30176061c08988c3268e1eb2089c193032225040ca89c70a8e154c4f9839513f1034e05e8193011201f409281970322048c4c580a713ee12c412f87e3128206544e380bb030e1b8406989fb0b620d343d5892b119615342a3855313e227cc4fc8703072a279c4fe83010c11034e0c9808900fa04940c8812312820eb430e87b90d9e034c38392d681a718741d687b9011201f4092812302e2064c0c889e70c3a0eb43dc8941032a271c3c386f313e203d406a8c80817b022403e8125032606440918941032a271c30a83ad0c3a0e942ea85d90aee15d42eb89f313fa27bc05e87d90fae1cdc398817313d21a0c31c879d0f761c1438389f113ce03d414480d504ee31a205ec193011201f40918125032225041d6861d017a0d341a389fb13ce1eec060c7070c4902f603e8089024a048c0c881930bb227f42eb89ef0d5a27941b886a90d1206544e389410baa27cc1ca89f90612065c4c580a713ee12c412f80bb030e4aec32589ed07e605444d68d39039e008467540a7811201f409181250322064c31383b70d8e029c2ec85d713fa1a8c4f740a7811201f40928123017a029c0c881931282189c1db86c7260a05344fd834d0b621f7c3248197032a02ec0c388cb0c162314495884f266e224c3d580c113da100c1e380d313f2336c01f40d38dc206440ca8193138e188c30e83090dc64d349aa89f081831b8405e81910326250431383b70d8e4c140a689fb0c92065c4c58195138e0ecc1d6816f0e3627e44f083090dca096c27489e7269a066406782c8817b06440ca8193138e15442a989ed02de27e2053c07d0322022409281230326250431383b70d8e4c140a689fb069a1f7c3448197131606544e380bb030e17fc25384af13de27b406086a702de27f44f289f906ea094c1848ca880fb022405d81970322061c0c983ad0c4e18741db8325022625244f5899f014e01f437b8309017a17fc25884a715162a0c36380c10d4e21f434489fd14d217841be825306b232a205ec089064a01f437b85530612029c0c88193022627ac2d98197133e02ec0c38627076e02f44fe85d91196182c49980d30d8e1a243e2839703b5034e044832500fa1bdc2a981870322064c08989eb0b66029c05e89fd0bb20af205ec089064a01f437b85530612029c0c88193022627ac2d98197133e061c31383b701a6182c05e86c7046502f60538089064a01f437b85530322064c08989eb0b66061c069860b266e200446589150612065c4cf89490c4e0edc12b8a8305fa4c143848649029a29a43a985e104a6025437186bb017a2a140d48a7e85fb064408980a701120c9403e86f70aa6064c4f585b3030e034c15ec60b0612065c119899e84af029c044832500fa1bdc2a981910326044c4f585b3030e034c3058309032e267c06082338736076e99b88010d31034e044807d0dee06440c9811313d616cc4a48325017617542bb85750bae2a1c54180c11516034c0ed86a90466360c0a8c7c902a108ce0c883f3090229fc3258d4282a3188c30a83ad0c3a14fc36d879d02a2136a0edc5530322064c4f589490c2a0eb430e83a50fb21f5c38c873102e61a0c3ce86390f761c1c370870514de49bc54280d1268905ce30a8627092614c469e40d38226064404485d7150603041cd85d5150e0c9403e86f70aa60c240cb899f032627ac4a48615075a189c30e83a50c92034c3ec87d70e321cc43a8891506e629fc1f98d3f0d06202c3dd879c81a719240898191151602240c989eb0b66065c4cf894901761a240a692b50bc220d447640c18c4e0edc35186c680fb029c0c88113129202240c9817300fa034c2ea85d9150e0e544fe40a78322044c4a480bb03260eb4313861d076e1f8c3ee87df181a2a2c4fe8a8f260a095c3dd407d8322044c0c989eb129202241928623076615342a38551150a2a1c53f839513fa05bc1cd81a900fa1da43b585010e5e1bec5378a750bc20d4c068830106f223aa03ec16f073606445458173032e267c30a83ad0c4e0edc0ca86490cce297c18280c1101a029c42588f503b618140cc86890d222a0c1f9937509261a1c587843d045601f401b41a98322065c4cf819313d6189c30e805500b24be4540416f8c4e0edc0b741738322065c4cf8627076e12c42578a8b14fe05be330930481a702240c88193022627ac2d981871196182c4959337011206440c9811313d616cc19280bb075a187406986e10f7612942f040d38322064c4f583ad0c3a211c54787bb0df61bf45428a6f0602034a089c1130c3a0eb4238816e82e31a1466e416f822602ec1cc414f922a1d4a089c1970326022409089910322189c1db811314661b1c38486a3141a02d40488c508227064c0448121128606440ca8113029e05c437b414f832e064c0908991141a12c43f185db064a061c2a9814f10f21464942414f83260eb430e85b1146e05bc3dc411382260224090861503260e940a787d90fae1c6436a81730dee06a42d88a3702df1e1c0b741a981120c942a98309032e064c090899109621f8c2ed8187075a187446589150e9e1b843dd877282e7064c0908943032206540b8c6a1072a04220a7c197032604844c884b10fc6250c2ed8325030e1aac3568a2b012605bc0a786f7072a28bc2a382bc829f154c0a7416f8326250c1d6861d0b6216b451b8a2d02a3) (ReplayFast.packedGroup 6 0x40b2546c63b23d92a2e3e4879e951319147ff4a879e5e19147b54a8585324502541c81510b52a062728f2e94ff052c50e4a7b82c60d7c53cc369042129d6137839a94e700dc301803c87af1534123848907ad29be27284e31f5129b63218dde94d309b49824a6584822b4a531c9f30c8a45ca52fc2931b8129763e4824114cd2956320902c94a709041a94873848221cc10781cb04d208aa528c12d105a2182526d22d148529262cf843e948f00848244a438526068251fc01f00423a5a51ac81902460372406d22d101928ce05b85ef0b4928c631684890a9a091c21f87910d6d28be010903c945b137c4974a2ba2fa18ec8b94a25852620c250fc1cf061a072a50bc6430c7e47fa50ac2f71695283617081ce94170a440d04a078a5616aa500c10d01b527f631689fb847e2c7c5eb49f9862607ea4fbd09f0cee42924fac1d7173127ce834863d2135212e271884a93db0bdc0e649eb864e49724f0c4ff13c127a6149924493cf306c06d49e5852e036a4f0c41917f9276e5588b9893ab48b45cc49d389d647b24e7c33d0421272630686190925271e75783d0937f13ac9b949b58cee46b24d7c57f0cee4a024d4c2ed17ad269631687c91906176a4d1c4e309ca3dfa4cfc33d0a9926462aa8508930f18bc9ac497b810202142e8816692e317ac6b6494b907e48fc4bd83cc84cf2e940f681cb039a129c1334949907e4a1c4a1cc71079d25061ad8210926b055c07949338a662e7a496c62f0c5a0ccc1478389042524ae1958363042124a6160836501e5249e18b876a922f064c0cb8080922b4bbc0ce4913829204aa485c3211216068a486c43b0bd61692485c215161d23de1c4806c91eb0b2c92248ed87020672355c6a10d55235e1c088d684b718bc476412591ea04944f3812314e50496092825a91eb285c591812114dd104620883f891db148c91d84d891d710fc99f8aae91d30b7c5bb81cc91af0e0c0e748c5918a0672288c60d0c1e1442468c7c90f29231617088ab83d20732449c6771dfd21f626c887d09b9223623288a290ff06540c980f084cf0fcc133887e90cb219473082931d6121fe1f98671096e1a9c363487d8b82144237dc0450df521ee0d0864f8c9e20ea43bc3910fad099e133867090eb18bc316836d058a1e5a439c24116c921be24a85eb0be21782436c21506422c3a434d22d10c620820afc15f0a0d219614a82991ca1213e14a8820909b144c5cf484b959a0f3a423c1ed0225194692f9233119e06841e786510dd9211656c86ee906b1f2439d4831907a2184410c1a103a234a413d480d90c64bf2400c2ed05151ff618d876a8fdf196c39e47eb881a0fda207c40f0a520fe23f3c83d03411f8e13082508f8f141c2b080f08f8b17042e4843c8f87046c01e47c1852a3382265d29709951eae00880f68f53149426c476f867a100a3a7c62b107e1dbc3a747a588c62e923d1cc4f087d16fe2cc85bf0b2210fa3c3c5c104351dbe2898b4c8ea701142d986fb1a6e16aa3a8c46324691d3e69d83ce8e9b0cec146450f882648c2286c50f0c2e1432398cbd1085d1cbe0108ea28e5b0ffc92d472b9dfe19ec76e471b8af619ec9404709832a064c07a8c2c8e0b497c9278b168e07144c16587430e791bee112837a8def0c9c2bf927a8deb169403e46f3864e15fc94446bf89021aee1fb931108762cc421f46ab9cb213ac77646a3887610fc220856925311a8627184e51cc11a6694093730d2b15a4220843c8d27087c11c820e8cd7078467e437186e20832333c3890de903060608c48877b010c1de43978b920e5a331d36b094919860f08d848c9b190c55d43af8c8a0eba314c05317bd189602989a88c172c6c0e7443380fa10ca1bac4b306e918263688bf88c0f19f496c4605847a072a300cb27039d077611a81dc8bff13145a4433f80120cfa17ec55305f917f6321931a8bcb190400c850525f5178636f84dc8bbf1a0453d45db8cfa2dba255c011095517665b68bb48b7f1a0c53245bb80962b6a09cc191027116e60258ad08b671b5496145ab8daa2a622d4c6d314b915e61208b3281db0cec0764577809e486a2bac3c511d10e66343839886030e1c180454d80964d222a3c04d13a914561c9931e8a032b7465544e9809e2b82257c31d0c51129e2ac8a428607013c18144a58d0e2faa238c6df051d100e36f828c879717343a643bb8ba61afa1cec3c313450e6e25c80cc8733014c21e43978a12187c230439586d60df62e587b886f71a145964379a5de0a2a1bbc35b05910dd630c861f096a0f8c1f086410a150dce195930686e3083c025835886df16ac30685a886b30454429869502050d4e17b81ce86a31b64177828a86971b4c389434787520eac90643258a9e192c3a843059d9a3bd42328eda86031e442f687d685fb0c243a842bd924e2bd4088429b8d4e126212dc11f143d095e3ce87990daa2e72129c86d125908ce11681db8cee0a6a0d4c6d70a6a13720c3c19703222a6c4df8091162105ce36b853109b905c62448c1e82df1efc394407d8322064c0a1807d19450546313861d07860efc22b414d8c761d5433441138482072a069c63b0eaa19aa05ec3bb085d02ee16a9244814f15ec91e4089804230d203ec0bb075a187406987bb0732064c044807d024a0644091861d075a1eec4fd834d0b6202f40cb898b014e)))) (q (q (ReplayFast.packedGroup 6 0xf2633c84650c562d344478bb90792495aa02d27921c5245e3428916a8070a4c2be88319062498aa00c817103220ec9ffc86125f94ff633c93d88bb316ec2ec41eb8b7608fc0da9353041e0ce40f58b0aa7d30c8499b4b3797762b740f08b37043a4fa25c5c683171529263418a48a7f707e418f53f990d60ca29fbc7430cdd4fd627292dca7e7139438d4e69803e39a29f8c5550e790bce34090e484930bcc12481cea7df1a1c8c853ed897a1b1a9f5c1cf0e761cf42f98876a7d318140ce4c9d993a22da363c2710d8d4f9e0109104a7cb007476b53e39e0619e477253e18a3a29aa6a3c2470a9a12245b28d4706854f7e36692c6a3c7493c48f827d23c61e0a9eec44724794f6e1939292a5bb4dc45a6923325b94f6628e846515654f5e2bf9198a7ab00847c053d38a3a4ba29e8c01d1d014f3e67a879ea79b423433b9086a7971efc3c05017a02e19ec81953c9a4c610a41e853c78cf219ec8a445a985d216a255bc57d116e229455b53c58af6498a9e1d27524c54f062758a7ea77f19ec44b53bd89d62d429ddc01d1d214ee618682f8a76f0e4c3ec53b58cf61a329d9c67b193d4da633c928095cb19dc57244118a521042970c67726d14a5e2718c9d16d532be9709292887f13942418caf087e11042b49296a7632b9c44c819ca75f0c9c2bf8a6aa52f4a5c93153a390c64e8a93cc4471be949a6193924124f249a29d6c5a300f94eae882867721fd4ea6149827b10c6347a541ca8301b52e26311861d0a0e2e228e8d1d1274f19ec33c9204a3a3475433b91d0a74b218c5b550178cf219dc80b53a389c62daa9d0c4471221250e2718942917b0a549bd4521917a14829cfc2931a3e48b44318a43273b070c13d46f385261394379468d8af61a344e2539b803a3ba29ccc01d1cc94e5e00e8efea72b007473a539387fa2ad29c8c67b0af64a8a9c7c5cd0a11212e2bf884a8deb0e9430e83ad06861bd29c6c57d21d54e2e7a6867b1e7d4e2614b86f2a70f047469453858fb21e524f3c9e703414e0600e8ea8a6ff17cc3eb52ada55a082a6bdc4e5099e35ec1e8537589ca4dd468f486da45a218c0d1886d04f94df6149935317ae0744165864f8c9e290a9bdc869112d4dd6916886326ea4bf29bcc48326214dde00e8ef0a6eb19d43a74b3f967e1ce29b5c755029a19bc1388be2a39315fc8e44d7b8ad235ea9b4d267120e05ba573c22115cd245656e89148c170904340860aa6ab0c9c13f534d8d064b629a5c22d0642129257ed1d9091e3b8a34fc69f0d521b340a6875515f94d2611181bea68b1d5439c53378d0a084a98fc01d1d0d4c6e36e92bea5f3007476c43958e260e5438752ed8e261c3c3d88508a5931b7496b491597762b4c0f08b37039a06f4130838912294b0e2478ba4a577144c0b752b5a5de01b2942c685123949be1c387d8a44f173c230491791c6088c48b521ba16e0074755470d8e2a1c3418b8a269b0b410c00e8e889a5334a41a98d85246a17e46b046bf8cfe1afa906c68521d547fe1939272a3c71e841488714a3930c9c5755173842a082a312c489048e1894059513d803a39527cfc01d1cdd3ac614b907a9d5f216c4678b509b8300747644d8d842a0c0a6c4c4e51221361691a8d29015a0d4a28dc53d07f5069628d82150349360e9168d1e9aff27c404689969af711041cc4d438c5e14f439e4ba387221ab45d14d3f8a7a16ca69ec1d7148534ee16f88aa9a6f427c3219202857b0c242a982bc903f0c9c40f4d2985ee14f491881cd006a042268fc4e516d533f600e8e6699b7007473c4cbf84ce191a55ccab9080132ae2238e3099530a64651c4eb138f111c4e34c9da45a218c4274c8389d649aa638c679112d31a6779863b1df5313e97782be9883469431d91ae891b123423d821a983f252c3154c1b88d2467a557c293155d30361658a4497bf15f45ef4c07888e0f42602c5c50b452f7e33c8bde94a3294413f4c0396aa28925fcc44116212fb633c8469248d2fae1e68a7d24ad2f7e5ce9287193a491a5e8c57d08624b2493145378a6e2ed62459310973b19e43154b8b8b3e10f2462c23511892e260ca83ad03260ecc16080f48ca30a5432848c5847a23125c3c7070f2d2dfe1b5879696f7030c041426784ce2e7a556c3fb091e09345da8aad244e3622488cbed0a260fe498883fd08c624425bbc41315692dd694389088a4f149c2084b6f852249123d1c5470f452db6241854718a52dae45b888912852d5627289488d2b0f4434a84ce9693151c61a4b3f8e7a0e345d147a3995e120c3d14b338bd2168a52aca551ffd2cb627384ce964f0c443b54b2384da347a58fc33904252c6e8af86452109298e00f8e8a93e727cc31f8a62955f225c922922d155d2c5e5268896954b493c5524a2b9456190431e91fe9117421432191d285fb0bf444581109623373c28d8e74960f0fac1e64aff8afa2b863159247250e0fbc47c4a17942e2b8257ad0f90c764402418d28710612b86850863b2135094e1298328951b2a348f14adb9f5218ec7cf4ad9a39218ec8e94ad189c61ae24e3c9c724d52b360a58a18957b007c7434abb80424102557cb5514852a9e6ef86451c212a265448fc6954b2bfc2a64aa3a0d219048504aa1803e3a2254fc02120852a6e2758650857b0af42a54a99a27a18ec8a04a938c823842547d0230c76) (q (ReplayFast.packedGroup 6 0x356c13a86230c3a142c3ed8c7303c6317c4d38c8704ea0eb41d982c3032e06546308295023e138c45d8c6e83c7321c13a83ad07660b0c0c88195035e040c08289310596144c2538c8b03c6318414a929704f631bc42e8775152a31f443d8409135718f451e41e399160f040f184cd09a2138c2b48c6f00fa006c322926c83c706440c988af116e1dd44318a9504fe31f419081e30c7e04fc00081bc8fb709d43ed8293052e32e469989a795ba06ba3edcd5b032e06440ca81211a66040c08282cb0a2609ec4309287099a139445d8d12824306440ca81030fb6041208fc191032628745388121023e4a224cec04f0de92656311861d0a0e064c0ca80f3002e2e224c6c64107b51bd630a86f4931706440ca8103020a0bdc29e8cd50042348a04dc9a10a6a34d2049c0010c2a06440c9861d00fa04fc2d1405b832206545094059832e06444ca805900b601744ce809b134d016e0cb81910326263404d898a80b306440c9805b012601644f14995932a01644f74995832e064c4d5805d132924c60c88195126152160108cd494270bbc08149ef8322064c509809113dd324e1e0931a8fe7334466a857d1925061e0cb81910fe6061aa41c0030c714eb601b81ed0841201630a861d0402013c9d647f7a62a13ac3fb4061832e064c0a58061100a20ac094808d012e2652468c6d511a152060cb81950071093630a81970322189c05780b1049a124aa3fc5692479140e27f8503043551f64448885107e218c46e862b04fa1ddc377497d92fa2d42a3dc6d9051532863698ca0a8f31724285547783be0732a3ac63d0cdd2bc62af8af0a8e751040e7838f033951c615686430695519e322801b03de519c01f5237888e48daa37c2ed2881515e3db87bb0b0e172ca2d4a278ed2289c2af84d8a883073413181ce8ab7156c2b084d8a7af1b6439d94570ab2249a400c6d9100148262ab9208a5d715542e5821a97c719f45f147dd87120e0c1d0839f05920afc369828e8d230e2c08345e38bc61f7412f869125d50cb61968902a0074d6c80193d723194d6e9ad91a30b0240129adc57d0af6404245fc3c326b5160e46188bf0b05358e0c2860d02d104be09781849a23098c01b416382c6002ca30407386d201cc682861902d13416039874a990b15f40944c7984ca083a262c4c5288131b66368d0518f213ac6b14c6d990a31b42738d10990b138c2728c84a8db0114111820aa8d708740f781baa8d317340b2464d8da60ab432653b987164ee29c4c369033a09a49c4546784d606ea9c4c26b006d2bde1b2854489e713cca1e48ed861623b2541c4e7052e2a0c57d48f789ce2bdc93548558616273c47b92c08a97139c5cc931524d60374377825506ae086442a854a930f139c9c447858a3e1efc3c2492b8c5a0114495898685bb0b74150828aa8cb092c905546389be03da967c00b022a4b3aa30c0f101ee17340b4545f8da60a32a0fc5c10bda086a994d329099d40067388ed90b023bc2122c245283d3fee7fd8ffd9ffa15f42bf91669ffb45c42c0915a9ff740047fe857b1ff53f069738fcf1f8615ec7e052e7a5ce16042bf908096272c4c2fc8d61039d51768558fc90b02421a5e5c687078606d44fe8bcaa6bf4d7c24d538d8d0e014c199823d042535be02986871add3f5e7eb90f71fb216048704fd7a71a15fc2bd8fd6a71b4e347f2545b8dbe136aa1dc7c528751a9e25b86a71ac951660298687041d06e615686430371239e29a82ef02151e163c2891f11cd055606b8154a8a351441b754578db20bb43a05455913a233428f4a79809e29e409f545399a6432486884e71e75334ea298cd31e81514e27584e521e551462d285c308bd513e13580730455513611082a5042218cc146544b8dbe0a2aa24c6d9051d511e2e98168a88b17340b354438676013c105544184e60332a1fc333067a1f52326c64d051950f636884da8ec7158c3b147cd89161f32a1dc55511d5234633e88d096632cc497d54398622041aa1bc5590eae1d82a1ac447085d50ce08c81068ec31d842b38107020a0e2c17c47818af619ec3c0543186160c443874b3187ce2cc426d542f8bde0412a16c5eb043550ae0e8887a97634bec1f18555176150a609f85ef0289509e22983e28f5f18ec3d75425855e06c29b5c63b26d521d61d5887483d7012c0f54917808a245a80bc423202d4d361e1934c9463014c51843d78cfe0f5a2dfc6830b7d19861d8866082ab1f7c0aa4249809609224c9c63b13252b9e00b8ae6860f0f1418349cf8d0a273a349c0450d2522ee00788ba971701445c54a4980a22922a11c195032603cc632542182ae04fa5d9c3c3176548861e0922095872b0c358541f84720672602cc050f2d27ee13886ca8b7716ec02589faa83b08b499b4a5d8d0a2972a0dc0450e4550664d68a66a82f139472b5415888e3892506c00b1ef5092611f85bb141a092266cc0530c5a091c244820f26a2117c1368cd8a82713941499401a80249aa660c4c1198127f62dd89fc90db138c43641eb8d0a07aa471c04511c521b6343886ca8230f045a0540f80162e429b5cba508264daaa06c04b042127f602589fc8e07138c14a86ed099a1c0c13d4249a6a608fc1248b1490db014c14a886d0d2b22dc4448694a817007477254098786217aa03c01d1d251e8e02687a293271b344c94bb98a3a) (ReplayFast.packedGroup 6 0x40c1908d010c46185402d81050a7e1b7c69a8513059613a464d8c73011e136c26f83cf1102220c41f8775105218ac394877b2525023e69c80ab09d2326c4078ccb0c2a18742b485a72526014c00e8827187e1dd44ff848902de34ba030c0ab0c2a308427483ad0c3a0edc03e80610b4e2ecc4438b0e80c315a468080ab0c46185402d81950322041429f86df078a13a464d86270d0a1664126809510de346c000800b187e111c4e78c73042a018202bc19703220eb41db81951342041428980570002023c0489411117600340f1809304562c3a0f1c0ab101e13a430a861d06420cf42d281e3003a33520f1c0ab09d2078c62f81c71931078e05584e9101e065c0c981e30afe4b8c046801d13322b8c60c41e3991e345c0e3c4e52451023e0008191032a02ac081810513420f040cb86270c3a27fc05783f3011e151c049828503fa081c0e3863907be1162048c001032a064408285131342065c6259411117630b461d89892451015e0ca819101560414289810313420f042748615032e189c30e8bb3000e168c025880500fa0cf4140820510fe520445d83f308b2015c0488c0e82a3065c0c9804501060544003411f8d022e12044c01f07d2078c08f83c503c60fa4055880f032e06441d280890002008461a8ce713fe02bc04a848908c60ece1168cdf03b633ac19e8662811302ac4078b910111093631181970c4e0654a4080370cbe10820f1c05b0155061e23481218cf223ea04ac615032e0644313804b13fe02bc123849280af061c02b8d49185615ec6114091988a30b461d92a7189501661d983ad076e0e9466a8c671989015e0cb8191032601643fa809115da015c50840918122025454b40ab99ee048405589a11a5506be149926a824302ac09086270c460f544d081af08425202090c0ab134206bc0cb8191032a00043cd81030242078c0574121832206540558103059606bc4d089d7001a002c0e88120838f065c0c98983147626dc02b8af2835f071c05589a10322065437a8001169e1e6c0818513035e093400f8c50835f00242cc859b059600042638197032a003400581ed035e00fc42e886107fa4874416801f0fe627fc23183f08fe715a44e88c0f185a4f6c62d46f5815609d41d9819703220e940ca8103006e04140f686f4886f1a1410282410e91071e1ea80ab04ea0eb41d2807d086e0d0c36d8bef0d0a136c29a81c701560f1413a86230766065c0c8861d074a065408182f903da2f1458e8036838f02ac1d283ad04ea01f421b83430d0a0f544d08623032e064431383b7032a10840818789007e2b7453b8039038e0004115820e886f06540c880ab032605040828275074a00040cb89a107aa0ecc081853505f200e431181970c4e06549d643d581560f1413a83b3032e06441d28195086e1fcc081800f006e041416581d10a6a0be40038add07aa24c40248120926301f41e283ad074a0d0c36d92d707b2136a090c01f02410f5605583c5086e1fcc00781950322040c1658197006e0744082827507660e9429a82f9000e2b740e384d507a9193e149864e824330b461981210c9d0f5630a8197032218742dc8bb3009e169c96b868507aa4db4106832104fe216c92f801f185a290c61947f38326065427c8aca886f065c0ca84370fb7000401c479b815609d41d98191074a06545a781030deb14d417c443781560f145a941af84f609fc190807d0b3206bc1498c8f064e317a0d7c3b3075a0edc1d28cbd064e3242090cc2d052630ca055c0ab024210dc52d948482431bd421b81af015609d40c881950242040c17b879b0fb600644ca47db87660eb41db83a526791e6e05586f5024210dc0c8819502060bdc0109423134e31923c4c3b3032e0edc0ca8b248deb02ac0d7843714b60084671443781560fa408f41e3838e275a0d7c0ab07d2047c0d78a5b015652140c881950206041428982cb009e1e6a0d7c1af077e09d44c641af81560fa408f86270c4602ac1f481e308420ecc0cb8191076e065408182f7035e190c0fd803e835f09d437a934d0322065408182f7035d078e0c8819502060bdc13a86f50c761b3c1ce81af8c2a18742d1807d064206540c881050a26040c16580ab131600843f9927a823f188c30a8191032a335a055cd2b023e356c0c8819502060414165851303c61e24685811f04ea06bc6ad87db0322065408181050a260b2c0f187891262320427284cd115a22dc919886304fe0c8403e899d086e02aa4cec6150c3a013c2d1493185960f0413a83ad076e001c3cd86f51262024c341891d26ca0842498c2cb064209fc93d92850d0a218441f9287099a00242b48197075a189c30e83b7032a08ac230820f087a071c01f83fd126213941e68c11088e31da498cc990afa340a3cdc19103261e6a3c4c3c104ea06440c9898d14061e243cdc13f174205023c4c3c1131a1904313861d0002014422e83e683c706540c881050a26040c1658275035e24c41e087db023e356c31186150766064c1d686270c3a137c28481e3099a190414888b710c609fc190807d131a280c09f92e5133a014436789dd0f1219f438784990f361da24c6c98d0de91f6e0c981950fb627be00580f28fb7356c3ed89e3801621fa08fcd5b04ea064c0ca811f132a006407989a790fe1f6e26f829103c706440ca8103020a0b2c2898b46823f))) (q (ReplayFast.packedGroup 6 0x45442a80390306031c2814beba4160bc41c7810297c3002c08a8ba0969f045407b80f325de2d3a5d8c0530b7d2e8601e8037098610825c4c1150016136c26c80f701e614bc1b285c705820c4c24e4b87822a24a649480f6969f0d94160459d809e50421e5c04f1aae16741818341079605125a4c62f0c5a0a741a093ce9613013c108820f066e0cbc5844b3187560ec41604b2b86821532592c44717d52c7629e82f7020e12bc39e4b1985be067258ac0510b3e2f82585d075052a4682565c62f0b362b2c26e43238c5e14d41918a04961308d40ce4af397361bb2576c5350a66465a571cd7301e52b76120941915812b2e317862d0b36014435f84da84b718bc12d84dc875b4c449a083ac93e3045431789f1069d2ae6317862d05022e1a54bc5e10d7e516a545c8872492239a542c28f050e18cc163821094f30a3497f806c94ef1b7402793270cc61d32538c7c90cfa1ac24c4c683131129be13280cc94b717ac24c4a3d86860e0c1074a3b9fba287601090088dff14e437f47c7878a0efc00187c701f1284e1e283c30bda16824bfc5f90be2041202bc05719411ba61ae86e586720672371c6e312c21b944bf46e38dd21b8c4b3464b8da213ec26c43258c962ae41924a118cb24c12465d321262d12c62b3831d0ecd06360c68553119502fe25880be8a5b14b4a179216941f0d6c1c1819c94070e2438449ff809e182a4f8d2ef05d60a9c314c6290205278e148946293af1a1c524829d0b3e0d0412b49d18c5a2e524dbc3ab073e0844105868104a1194e025818102f202b41098b650685164699f85330b22120c23f84d70f8a194a4d3c559020d26862fa853e933b17d40814999803a3b524cbc50325f511e623c821a932b2cac0d146918d2206124c6cf3320ca42542758f2a93170a646d949898b1610f24c1cf1b05263fca4b8cf8d052644b2498cf6b14de3e52484c90905262a12484cf59052a3ea247dc11b033923b60bc813e84bf41a42239084817f097c05f48eb803213e438e41638bd64c42032c001022a4b3c032803680d3000408a80f100d20da40b148e3809a011c6d248c582f20412443c8e70a6a093409e85e0910717bc2fa85e090ff0bdc29e887e91030cbc53c487f87820fe499a81cc90df19dc23494550861215608a8104904f07940f4819c8ba7174c1b681668deb0f6437a83f8901f1b5433e8a8a882b12cc20a83e2900b17c41f184b30dfd1fee26c897109b91fd636884f70e391fce1e0800919de07d49b3879b882600ea3c4c3a9062651823c3c5550a7d1d4e2bd92468e971a0c3d1471d8e3a1362260c4b50982176a398c28f0516235c1ad819c8c9b18bc966853304b5015e02b864c8e3b015c598470980ae4ad2122c05704891bfe02b8bb08a07015c28146f580ae4baa35fc05728751aee02b88ea8d17015c6b7466380ae215232fc057283d195602b88ec8ca7015c9af462980ae51ca313c0572711188e02b93b08c17015c305461d80ae238a30ac0570d75180602b88c4891b015c24645bf80ae16fa2d2c0570ea5164602b86be89fb015c27e437380ae0dca2a3c0571611089e02b822689d3015c94a449d80ae4ada22cc057260d0ebe02b83ae8873015c2c8442f80ae2c521f9c0570c510f7e02b8b0a87ab015c62943b980ae1802036c05700d90ede02b8438876b015c1dc43b380ae0ed21d3c057074d0eb602b9312858f015c163421b80ae086a0cec05703390e96271873084b7015c98885eb2682136412d878686470bdc0e6873d0cba0c6c37f855f0ed50a1648488e10e8a0a1434586550ca607441fe81cd07f20b2c2898a94850b1d1448488e125a21c9428982cb07f207341fe871c817b19ec2bd80bc849b0bbca244171809a05c20f1c0570b8214242989341285a4c420cbc0cd0e9631e20cac679163102d61c480b4832719143fd4191801e50220a8c57b085d02ae2bd8a6081370c84a0e4095809a484a049c00b2811024633d849c811f20b4949408d84822fc2044c3c107b501f614a887a80b71b7419e828e80b30cf4238405780ae022402c405780ae0ff4000948080b302ac27486150c3a01642d2805b00f901660ca8191020a0164010801d032e268404d8d39187e27fc057824708c608b40ed8d2e80b706440ca80ab02060a1402b83fd29020024407878900b61a1c507843c80b702ac407805707fa1e24311805b0c2a06540c881050a7e2e94231861d2902003c005850902060a0402c801d09d202343848c4b1876316c6178c450cf62f42046c0ab101e015c1fe87890c46016c30a81950322041429f8ba508c6065c0578247045a0234048808f1aaa35340ed8d50811f474404740918156016c6b58d5f03b6359a047d39300ad0236055805b09d232b465881db194d0226055805707fa203ca40878900020c8c4e74061a4be2e6202cc0ab101e015c1fe948100b6339c0008195032204143118615032e0e9402c8ccb0a7e007c1f58c3513fe02bc04a848907650166055880f00ae0ff4a40800f198a13a4005800918322b8c6328195032204142898623032e064c30e89a119aa142402c84e5088e265c4f88cd1011a2d2202bc0570012054202bc0890156203c31186150322065402b8ccb00b6041429f83c500c2003c5c8801d187d018605581950322040c0448c2100c20a044f1808901560cf469c81950322) (q (ReplayFast.packedGroup 6 0x19bc9f686689d630ec41d4822b147a0842704c5850435378e4fe863100162d040f683dd008a08d408a8a729b171d1492a8a949ae714f491a8855022a17e43484d6f998a0a3a68ac0a91a292f0622d845d260a17245e04ae98be22ba2129c77904a61eb26b5c26104ca25ea45ac041266e1bec22c46ff851a3184a3d45e3803213e445a43d3801e2dcc2058c4b0dfd0eb61d68740856b0ad43a3418f831e178a023c04707a531961108c649917004c64544ad89ce30fa053c67b014d0c9625683249acf0bb49eb4bd58cf62f522d2c6930b4919ae006866a995f19dc9e54bef88162fba43ac00f195d089e2738226826714140994623802e188a28bc3a910e90dfe33d851682ef0dfc0bb4d5f8d9a4d1262fc00f18bd1f3633e87cc9ab712d49044d57801a51aa6aac32b2899245e0098916922b003448a4d538dae31ca6a8c5fb276d1a4e34086928273176409c4d4d8d9e4bb2311c1dd0c4517ce39e85f30e7532e61df927c8d8f00345d9414d87c632e40a687550c221b1ca3a4d4985263a3269cc38f0712040a69ac5f10be61ada52fc4b70d6d179e14b8a5e82ef179c0bb44cb89c6132a2a7c26f03390c962a783249a0702c42488d029a6713944594d2f818a067255fc0211ef90bf616a82fc83b321e488f81d920a5297e14990a693172afc52f898b1ba934ae00e90e49a4700746fa4d1b9dba3afc2238da49a2f00846fa4d13861a0c640834d0ba7f221c243cc87905260a547bf48799d623c9a290c52110f1165e2cb821a9a0711f410d413d8bde0e1409e81849a0317cc9374cff8f3a17b43cb4cf780424012677c5eb0b1611cc10d4845908a09f2675c01909f21b7c38e4caf8832236c2b0803886030bbc126853506021b7c3a04c5780b2198c3b74a79809e0cec2bb8a79042106ae1e082ef0db209340d5863889eb162427a84d685470a8c154819c960f002491047858cee1e1255fc27514be0a5c14a8dae955319dc7d64943907e4a1c4a14a118dae1372497c57f195e4902113c92f262907be0ce822703de06da46bc447160e495a3fac3a9044a2c223dbc26d01a51e4e36e8765867a0a323b0c2110f32173c554475782e21e4c2a64621822a1f6a2b3c001079719043fa4317878a013c1e5800684e71884318831714d2159c1b08273063609c436286f991ae0672139c62100061be413945ad8b6a16b44ba45678ace09ce55f862107820efc210800304e51bf600294288acf159c37e86210c6e0c5c1468abf0eae315c0e547578ab21d822b3c6fd0ace1564a1c87648dfb1d5c30b8cfe862f0c5c37e876b0c2e3122139d30504e600ea37cc5670ac600f2378c38b03391b262b3831d0ed11b1618d8d5303f5188636483ab076218843b586170f75188637886210df2181c36246c98de2188450886070d911bc631086f10d9a1eda673cf551eba138c7a74ce39e563e6414a8f5494bf378c52f8e088de31bc43dbd30507561eda378c6f9258e1b12310cce319ce1da43b286170de218e498286c507561882673c3b12609338e37c8a1107621d92238c6df05d611c266fc63f190d275614c8b5103ae275447f4b93903623fa351c44f0435071e1ff81c687a71a0c5c99427253e12d41e944838906013435140b7800217ac2f780b699af006445f4cd589ee50f2202c473080911c61458cc508e10e1e39e873b070e4dfa662c35b11ae51046624cd1854e0cb23f2c1570fc92e361d88b8d0c5a2744138866e999701342df4b9b97362d42662d2ef033932f6149932a99734bec0a684bd09f932c61e68a7d08551c06317873d0e020a2a656c3f9006a0732653c525286532160bc8b0493e34bec400c62f09b1062e4658bab06be15120c4c18b031232123a9c67b0ea5122e00c8853022a20044f8899d25164bea23cc48b08f12fbe5b98bef07ed18a6005811501ee0aec15a8628993717342834c99855e069a578c5b30b562bc45934a038c5e07340de81cb140606ea648c5e90b4d092e1258a67071a073a647c3c116050b860ef82e10391322e0228259122d321e36d83c5257d320616c947698fb0a7c0364c3b83da30ea597c679165d30ce36e8c3298f30b6c150828698ef05b4289810a91ab013446a48018db20b7440082ed28de0a3c50781ce98e714c4637c4dd18cf1364354d311268217ac2e0923b043506ae31993110e8217dc1c386a9035519561ad865498cb08740ce8391870e0e441094c6384c60ec41d18685085d105631e800f173e2ef45258ba50aaa17242f88415043531861c081bf037a0c341ef4c5f8c8a245262dc55f27e1314e149882098a31a0c4ee4c4b86ea1012622c53908fe0fd261fc2971d5e338246fc299099a22b440a925f01b62e6408681d111bd0f4e34184fd07a6165421e4c3b83960efc20d800f08da00ec25f8007013e019c5374c359162227c6314c33867a308e1468c23051d2fbe2f88bee89e313c43d44c2f8bea17e49864bd9828e05041af8bd882671b4c3208715077e0064a2f80f906c204cca234c2d8e8a362a240c48107a930ae2348679088e10b2611c30b094a2c3c67c806c85070c2c17c839f05810a0614082830e9130861738333050d306600b8ae7037a06fc134819c9823014421e4a29888e28a25f7c01907c64bec259850291770f4c08a88bb28ce12fc03380cd0a0614e45f74c0f81ee0c2c4944bef8032) (ReplayFast.packedGroup 6 0x36f45d98e2b0cf619e47228e3f15e2249c2d5482184b639045478e310c620f1c3248647001a001c2148bb31c5510a656888e2884f2eb42578d4287e30a2c702425b87e2387421486031c622524315825b1b7a002c56a8df5022a2fac69d83f11c3a109c7028a6d0852180c7188b6b245a218c410829101e2189c54994110c5a014c0278e2b1ae219e410682411c7d2b5612d8dbd001618c4567c01d1722369212dc429084e38141f88e1d0dc209dc536829304b62b3c6fa81d705aa24949588e42959f096c16584271c0a0fc470e8a6d039a180c0e88d831c61096e2138e0514da0a4c21483f11c3a1b8413b887b275209ec718885d10c2096c3ba883f0a2614c41e78c311c8510a61f884291b7a139442bc6031c6110a61f88e1d2822137c53686e104ee10a40e881d71bea072c08a835688530fc470e800b084e381453684291bea215c65a48e3809e373a42bca6d05220aec43d82cb039a073c11e88268853002c08a80f7052221ec16582d5175a390a213c3f1084e137c3018e3109ca215a213c4270852215e6de800b09070abc65a442987e238749b68df50c0638c431684291c56120c3b2c01d1b4910a653683f126da37d43018e310dc209dc0eb862f0e36391421482910ec910a60d09339107a497c94393710852498a213c3f10c0618bc31d83c70c86300414683f11c3a4db46fa862d1c6200746d287a31c561c6c19e8e4487e329b437082770c5e0ffc42b8e3107e2144c26c864b09be36f41e78889245a218c0108df518a611c470243f18dc2215c718827707fe29b41f8842709be13ec1e780211b7a22246fa886326da314c7024427804237d454980211bea0fc453681a103a2073437088571c6218bc26c83e904ee29b431d83c726da149407f8e0517c22e845678dbc87e31b8413b83ff107220f492f921d107e4dc41f88811003e109c65b88e31c552a4e1488a6d26da38141498dbd13cb002c65a48579a2e1b8413b8a6d07fe4db470288570a26147472189ed05ee07444298dbd09ca0a4c49248578dc209dc1ff8631038e48a46de84df1682002c08a80f717d60aec993882706ad21165498e408c07193470e4357800200f401b809f04ca180a10cc21904b2014c0258e2b1b4a348c52181d1052620840e5824110c631c471f42199c7209dc31e8e1109d60a4c0d1821514860954316800104220c8492c884510c2216c1ab8819107e233c10c89e5079e1bb442b83090aa2363a567c293034618bc00083ff19622b3c42e8861107e20441e784df09b2144c56a8cb7888218b42318427087638aa567c2150c5a0a4c0008acf04f932c652181d7112e218c6298df498d300740108d9c865b515c1b3832c82670abc0994c418a3a2b2256dc9ad15b52bd61768ac095b732dc9884ad988ce0dfa278c4f117c12a664a1862a951f14c412d4a2b9c72285e31f8dde91eb0a5447a88ee910b138c96e42d99bea27f46d2427784ee506c9bf4277a6ce31a413b801d15e909de13b9393188109de515938915b232c42238a17279620f40cf821510c218b413b81cf041a0b2c190827f276109de50b93cb107a068431882d906f22a64521928f15b609dc4428a8f2403013c5a04a8d8cf619e49004885a7122b64515864d151a15f444288a1105604b40b68b0485b308d411e8a17279620f40d082910c5e0b2c9478a9905b24d640ce528f942e4f2c41e81a10522067c10a8a4315b64edc9e5886127122b64515862d04fe0c841088001009e2a3c2be929909be32d2658d38915b228ac22393cb272620f462093b727122b64515844703a24f2c43093cf151e4d9456d8885113648cc1e683fd170522162be842b1962118c44293111a4e4a3a9e7ca170c6218b4496804f1532001c97e800b15b54f2e9c48ad9145618bc41f923f07a2137c9c98c41196215a426d8a8d09ca15f456d859d151d4d9e9b389fd15e94d9e9c48ad9145618c4911937f088e0084620864d151a285c316804b28222b6c272936507a22a3c444892d245a218c9b34d839b06290a9c4c05327263104a088adb271228ac3268d1f15194e4e010801f27262bd29dbc64d15194eb600489b2a71318b49c48c690f4631049d6802115e94ec69b68a98a75b4e249c9c9fd18d14e26431922d142e007457a936d153220841498adb2703002c5d9537f9c8218ec71c536d85d60de29b3d2fd15314d96272857d253124b6317862d009e24b453c535f82ca171c2794d6f9ade0a2a9a2c225008a26da644c07719114cf61b5935ca66b0c54036532b861a0c4ca25532989d63dda993c82703954c4e021942093670f0c4d9530d8c5e18b4176943f260b0834163828c96b32d649824bef89f213ec323473185da0de6a20862f06f21cc21e9cbef07a54c1e243821a91bf2dcc28988dea5db007473552eb803a430a971d3812169237e27388de95632e645588bc6a57f00747394d79863235e295bd2b72276160489252b78afa15fc89852b585aa193a953c2cb2855312e2f88c4b09314a7e29e8b72965b15fc596407d85aa01f294ac2cb0c9d49be00e90cca4db15f45f64f339e662a8a4edc9db165949562be8b2ca49318ec1334c058c5e18b460252138ea63dca904c2d503ae01f284ac83b249e20f440c84e71f534ca406e4385870a02ba7ccc01d1d79301629b87c9180a203a7aecd0d0fad3cce321917c9e57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ea469d4110016214c5828539025d16de2db8d6919e11e3600680568bdb1b5c1e28a0505ee0c8c50887410c7217b43c68d6c91070bac5a545e18bc22b1418082ef11ce16cc441409d801e2e245ba89f110aa18bc46985ef1529018e0058855022a2d04429838b006e0a0c17c809d01e20ec40318a72a60b17bc42a4cb5852232d2607c019181d2e2627c8b88a5a31b4432084f7001e1c72947ccf126660682633c6d118ce485a246c48d07ed48a636f92278a6631ba630d44b18c2100a90ec6430c39469e31d933aa2fb137c2b48d48a1ef14f491a8d730152215268ac85310aa0e2c68a9310a12b0ac45e949c18a3a270280ac01f0042399c2ec8fb89d5f074461647eb803e399a2c5c21b08f21faa21ac00f077e16542c58a95086a2ff254ac4191529384619e824c9c133f7453b910493cf10f499f922682d30a4c4f3406b8ba201ac0b44da58192079401b4d498a66135a182c3051a92472c23391a69a9311bc234918e9013352472f452388ca4a920bfc17f0161146601081d8891b148c2464177901214640bb4d979cf6119c80a4d8f8af616047f546918d220412399c021224517de2fb8732998b3fec1e99002869f0d3c66292da9107220c6b64b278e722c9c3a0436d86da511a691c53d0215345e1d5825095ab2b549784d01a6124bc21bec36106f93396193827c99af0d8c16483b1045511de23b9306900314cc00c84f910020f9a65bc6df18dd32c62ae85571589142e306860f0a1510ee33f843b087a11d44e94c538c661aca4f8c01909f227c2618cb7509f2170c2f5930a9803170c2e484d697931b7c6114bb79f063c441938f5096eb13e426b451189ba135c3688510963b12ec2104af188a6014466b8bd895ab18cc26d4acf885e083c5b283a3045526ce00a89b287e71b7c611932b06560ccc1ef83f28e1b1904368870d0b8a3352558c685154f1dcc68087949227244c07c4a95882e086a549d35d266d011e3208015008d1a8e22886a2951f075c95a4a6d88be33bc1cc4a338882029a515c04b142f007c6cb4a0f851618dc143800b022a2d045828359013a00e24fdc01d21a91cce3998ca493df3bc400e90f68ccb19944fd49d5803a410a4e9c58f1c1124c649889d322d6139c8be49d389ca274a088c1111ba526e600e8dd2934f007475f499fa192249e00e8eba91c70e241c083a3073e08ac10548e183a24d4a453c2af28bd215e3b384b1134d211636787b30e1d0f8e97d947907c505c6199819c812b013404a81710912170c3fc8a32904319342999319060e0e743fd481d8cb62eda3d8c3f1088e10aa3d6c7b10c8d1dde8a889a32652468211bc237048601b4507940c8c07180c08146578656195a375c62d0d624d442fb87d48caf0d8c10646039792041a2dec62f0c5a0cac9824429846a0cac0ce43f1813e02945158aa71c0a0fc4214455197060fdca088621014229d21f6c4eb13a90b6608a89ee82c714e40b140a5813e381405285511b49096e1778426814b027c70282d90c5a1e8c71580a50cf219ec71f899f1c89029616c862d0f4638ac0528dcf04b6327c718425b90ae0b62052c0a50c92066412d86e10c8e18c41f68da5001e4c5a2a8c01d08534db46fa43ed87da348a052c0a5013e38149b685bc85b30b641f6d36d013e38121ecc053152d0d5633b8e3e85b310a46fa421993722dd454a4111803a3652052ce390c7a384204fc6310222027c6de80a5078e18f40078aa7000e08640e8825b052e068441d88dd107a4a1c41c877511b2497c71c855105b2390c1918e31212a238a16cc32104b618bc316874516a21bac9b8865709ce1e843bb8e311c8a180c3cb83ed0f7a4b4210cc25b039a0b2c16c8afa814b027c6de811104b61b8431780a50c8e11340f08355039a043408c80ff05962a0c43e8e30814b096c04f8dbd0222192450b88ef05962bec42d925f0431027e088825b0dc218c45a08115013e0d5432383dd03da0d5a04fc1150016044469d825b0dc209d41e3863d0c8a2a9c71c8929052a137c1ec809f05960bdc13d8eaf1c85027e3188b410c42073c052809f07ee369400f8e1c8223096c3708df502222a9c70882950c7a38e40eb887b05960b547218427085104be08a8621007a09bc04e81fb07420c4c09780f08aa30b642a845bd822237d216cc5bd1b4a18c416c804b0222001c0078e108b7b216c467886104b61b8413a862f003a007c6fa8e1d0c06099c58e8e311c72390c4a18745154e38440cc829511be003c3768dbd09be2d3a2a8c25b24b209fc5158aa71bbe0b2c1f88b4b1be9096e422825b1c811136318867286ab2b4c0f08356822318c40888001159d04461f88e3902222e7c214411184b639044108e3107e228ac318851302222d046de411189c60a6452b8ab1245226e40ea84a9115a205492f88cf01ba036c98a8ce50b7a0d542a88111103a4d1c45387ad0e361132410c0210c050fc61f88429804238721f8c25b1c82208472187450c620f1c3248647001a001c1f883fd10ae38c449388e111fa2ecc32b931d1c5607441488429036e22b49879233259e2c046de492784b6250c720485787d2180a1f8c8211c860fa41fc851310ae096c72087450c5e138c4dc88af115a1dd4467872716a20b2c16a829107e12086958853d04b6390429383c70c92191c0068821115a349c91992671602) (q (ReplayFast.packedGroup 6 0x26c2392c3cd0c821c94010880520091c9603e83cd1f8e18242f2d0130e4a10542f289010177408480e8feb0cf602ea480d01308361f0433d926711ba4efc916863d0bc6003c5de84df12020b544f481d119234d9433749e98042193c78849019fe63c3c14c8b990dda07449fb45e5a0261f4c8108feb0cf60b5420d85e513d11c968098725082a240467b867b0c7a0efc36f8ceb2012003c20d8bbd08da007c26f811f17223cac7258e790e860a645794901882a1f4c67b4725882a1f02386c64110090dfe232837e8c1313dc3048cd50e1a324203ed02f1ba23f1c1e68fd10e4a408c0eb890100fa3fba480c3bf001e2e4466d47259fa21b74342805b067a0b2c331828d00960a4467987bd2046075c66d87450e4a1e9c4804fd18c822874402c00f16e6102c40283f69ba30f3420a8a1c8fa713dc5de43cd879a3ffa278c29113c90f3627890130fa60f347f19393207215ec33d8fe324ce18ac693923f24c650d478e8dd10022488499543cd89e21f4c80983cd1fca19ec4e2868d1fa9325e3a98463192e492a54dc17515362d021e6c4f10fa60f3480987c12012271633d89c496231474925482180423c421e6c82109e21f4c8098fd1206219ec2bd937124ce18ac92f92331a4e48fca1a902303ae067c10a8d7507fa0f34220801d162135d66ba83f89fb7111c4a54fd1a02640c4785c67b1b8f499c6938b209aeb144c9254b21909a492a54dc1151aea1882410c4f10fa6131c8098fb91f9e3f0433d88211f7e271628e89c490433f3c33d92670c56349c91f9263286a3c2c6e38011244233f23e9c4f10fa63f347f1901f2726404c81c867b1fc624cc813882103ae225c916927714860a5478e85330c9640d246cc569242d20869148ff48fa73f743e9901b09e2404c7e38a9b143a3c3416592292046208436888d8953724cc50e4a0f803e39d23e9c4f120262c843e98fc3203240840eb867b277e48b44249277033e08545078feb05aa33a4928801d045a0c84738804b0415283e14881a7203a0a646168f1307fa283a3e9d0131f8e2a6c78687d3112e48b4a25829126cd2a6e54d8f0d8cf640c254dc8970c5648b481181d7033e085400e894b088e2a6a6e6c6d127952c862788b21203527a64f48f129b97111c9b94cb388c64a92590d01312662c8433d87c096433f1c499901319661f4e00e83c5164218cc36887d29b173c5c0ba8dce9967362c8094c67803e4022590d3cb078a319a4dfc321042a08323e9c897137e32cc16a804b168204dc6e58243048e00843e9900b202207643df8b209b97218c916820f0426085419081a324b2260a4dfcff31cd6012c9118b411b963c3c22389be9023111c4084d8b8dbe0f1400e93cb18cf00846e64a3ba4b6137c6a447c1804240422dbc53318cd13c67ff902f09e228ec78690131fba3f1c7e887c10b6e482436e866300964f3a2dbc1d705960f047ed801d0b6e3fcc73c93a91722002c78d45b7859616dc635821891b30f040eb92ab112e23643ba922d003a362c93b8e79281e260a7edc6dd067a198c146804b052249dc41e801d128639e23e0cfdb0f822da27edc6dd0cc6012c95f4fd197f23f749858a1c97f34ec49bf4a9b97f2252a278d02f14763c341658fc727464ce47ec8fe11fb61b6c18393471fa2193414a8b7910f6216c0e88a9b09e14d1e18386db0cc64edc0258e699cd23f5299ccf0d14763f1c9d1934727ae4f6c99c901ca7b7193490453d79e1a28ec7e393a3268e18bc331804b27ae007473853d78c5e3c34331804b276e4f3e0108f9ea797111c91e8d3126e54ede3178820a68f0c1c80e937f26734ce49a34dcd9cde488c6e653b18d0a1b3c19e8663051a0114148830b0e0e0a0455c82a90ee60e34122819d0ad2083413682150d66068c231883d247e1ec29d1cfdd0d9e406c984d227143928ee786930914763ffa9cac01d1cd928ee51d902ea727008480753298042403251dd32914754dfe36e8663000a4b22994cfdd1f8e4dfc81684e326521b74331938980964e529bfc6cf1fba1a148d38a1ca6133f749658a1c8cc70cf4331828c891b12341fc4f0da61228ea278c4f11e194d9e93b9022a6cb12c401e5347a00a406480e8feb03ae0ffc14a928ea4130084803900d24123fa205dc29501754c26984902f1fba3f1c02d930ba0463fbc0eb92b51e2e00749858e748f8340949d18fed0f82409299cd33905aa0a5443d81d72666406299ccfeb266719341835309a61240ba995c01d1cf54c267ff930925963f1c7ee805b205a138c994cfef274a1f02985c04b28214c261e093078d0a2f12965c3b7203535c61bc92ca996b137c65a4d69852201a60008045022a01a407880f71ae208325edc10317b6041a68ac731255d31d60e889ec98331b641768d6e8fcf138c14a89490fcd26160e581cd045a0b2c0ed898525c12846148946080d7190400783bf022a2d0428283e7136203dc1b2806a9177003c5c1803d10eb04641f1425b8a7a096c0d545618c8a292c1f283bf11762d02054c61f08b9019e322800f08160f9452583e30a5221d42b083f500ce519c08280a90735234e20588d2855f0aac6108c1881f300641df8641055e229c28280f906be039c03580068fe7144c68a479b801a07d45d287f318ea1e6c05084c484df18841378b8291cf5044469c6211706234c137c26f061a) (ReplayFast.packedGroup 6 0x3f2c5078a330cf240547e44a3393820b2c00f8bd71ccd283e1e38fc315120c1a4fac3c7151220124c1c07d1876037a447c2eb1add1be69b688048bdb18ac3a99287178e3c7a29cc98326f510de20583f716e6006408a8039169e14e425c8502865b006427c8b4e83cf2e345f140df9ffe037c21b807d03ce294c101901307de0cb2212c4630af10fbe33c89e883cf037c03e8d292011037e21b85ed1f8e3ffc809807d01be079c81c9013079315ec33d862b248e4a1c1f7924a83cf14744e283c9003e40cc2ec8e7c81bf01f4809902f13ea0d3c28e862b111e4a1c5dc88b32552134426f856901be40ac7f7902d03ce408a06fc3ff1b0e109406f41e78d9e18ec0f3937b05221c4c38a875f0f661be421949f5813e176450749e988ca0f2496e84c9248d273619893268bdb3f1c8048fff086e404c2f68f0d0d1a40c24cdc24114711fae08a82eb17b628e2353c4690ea519b657593710642497c956426783da0f741338413174a18ec353866c8bdb0f0403e90130bda1fac342899a93570904034499b9336027c7f7860b04822b0408982cb03a2193c43d8d691e2d266e7f783c10c564dec4a58293088e362a3f5c05b25922fe432345ed8d0a0f045e28266886f406c21b85ed00f91c0e176805a8bdb14d42f64437886e406a1a7c6dd05d60d3a21bcfff20261fac786843700fa3f1c381847120460f1444b922d1fde40246c3801f088e39d46e7935302ea07445218f168e07404c3f58f0d00fa489c38186330b75199647a868102262b0412083f90cca2b6c35849018b72012c5ee935291eb1a0456e4847803e39f2409c8bd16c11c0e2998c250e0604e40898035020920064fe83068fdf161c60b47eb80fa0c1c4fe93330ea11f4e238807c8f97007c73547c1852a1d0e08992a715811cde3f58fbe8e030b1c10644378e6e10dc03e902f202640c48048701108e40aa39bc93320351c0e2999319184a4d0452d83fd147510de80d8fc70e6e4b2c03e874303d6211c805832d803e39da06dc3070d0a1b6c1968c57067a016419a828101b610dc67f87028ea3283c8044743a02619e403e902d08e223d47f74737a03618ec1834703a61a044a140c685065a1dbc14080588e03119440981da8cc7203444b45e38cc6016a03ecfdd00fa28722f0c4650ea5027e33c902a80fb027c94f807c84b7178412d451b883622ea04fc07d0a36027c80990310e0228722e9c7550d9a178c2e947018ea21d4a364c63b07824f7c9b5469f852a138c94445e38d9a469c34f92348ba748d429e8b3e85ff1b6417f451ba03601f436b9308870f1b64177853d24621fbc0d542ff849a0bbc1c3409f9ffe28742e982ff00fa131c80983c10e16191c2f183c10e163fbc28d84e51e2e027c33c86c92055027e1e0923508c605d4952809e8a3700744a48e75173a146c81546c98a3635ca2f1c3c10e161a1436a833d00b64bcc33187071572012c3ce8cff0e6e1f242d182292621178629e82ef0e0206aa213c53d2462109c2d582e31039174e17f8fc7143a0f0403e86d52026174c342870b178a178433c82fd20551786315889724ce4a1c43188dd205a1c0c7f745d3878201f436a8685067a016c5e292f319e6198c39b87cb0f92012c9a0938289ef07e401b42ff85fe406a1e6d22d24ed0bfe17f8a1c869714d42f042ff80fa1b5491342fd8a7a48c432d85aa81b70cb45ae40d5a6fe016a04ed24d07cd01f67ee83cd202601f404e90391f9a19ec06a8ff501b6409c0eb889724ce48b46938a431e3a0bf480f857b2502492c26f8513022a01ac607885285fb3f3481381d71fea40e4809867b112e48b45218f1d10024e4a06dd0391fea404c33d80db203e15ec4cd8bbc81b7192481c90130cf61f4c81a829508362ef42f184df1e3a2bcc44b87e905fe206c06d855305f90356809807d013a40e433d8fcd079a035481a834b204e075c44b9267245a349c5cc8f1d0b4e407c4fa93928697404c33d834b0bca407a1a5c63d19d63c7414c841b177a137c44b8af3245a1d0c4d581a081ab404c81c867b0c821b4c27b901f06de15ec2f280f9204e3c740eb871b112e137c91681a10522035c06a834b0e2a1b242e989cc89ef13dc5de86088e4b19042828a3301cd027603e809d1f8e0f348098725120227a43e0867b0af6499c693800f158a2bec0eb80a708824ca44288c2d1e220ff428e8b6307c12bee78a900726c64092562d3bf245a2b140d08cb50e3526c60038b0510a626c42ab89a0958b19ec9338d2703ae2c4480349b184de26c24f4cfc70e4a404c1e6807d013a24044f48ac5206e237c78f4ac58cf6499c69389f5881635d24f4c40b11cd2406320870d0f82003c0538b970e351c961e6809d00fa404c20a87c10bcb1c6c26f8bbc81770dfc78c409d9f8e01f41e690130bca1c9448080bb202630a404e89e90cf63fdc8148a8f1e3d27a644b922d10c627d416a89e903ae3c5457d902493eb3fb47f989f51e1d0276786889710c602740108bbe813b00641df82cb05aa3fb47f981d7185a02745a08b0507fa14bc097480190020efc2998c31263124067e383cd00fa179439290131202408480c901d0cf64efc0eb8c2d245a0ff45cc8f1311ce33da4d8cb0510a617d40974901a0263c3444b922d2452169c5b481d700423c445cc900c8b4f1b7c00c84f925722b1429785a70b8e))) (q (ReplayFast.packedGroup 6 0x50448cd406d801604549678d3903f2189c03680f0962b4b540a34b1189ca301a57dc463246a3572579c67d0daa1f245bf8a5495b32b6400e8eac95bb2b147674ad980fe029453b807c958b010c2f1412188ca048239ac4690e692ae67ba84151ec90296010801d014a4ccc7674a5f8cfa1f2452f8a7095273e840d78e3a82e730a40b94a8983f629ca0f1c3ab166251820b9c1730a62149c0f184d894c314cc42a47ef8db61fba52ecf77106636e21acc3bf049a0d645a94a59848a2c7c0ce4a558f921b5433e880f14a71e5c2e287ba9477384c41991529463452c4198e0e92df19e45bb40a58042029247bc2cb18ed0296052801d10663b3a2f1c3c112dd0cb636e85e2814b4e6c052801d1d9e105419681c11d5a3bcc0eb840b11ce48c472e92b51df90cb620a88f70afa0cb24edc1d111810cb60e08ef303ae102c4738e5d13b63bec19686410cf2324c77c49c199e60a324c1c40915691d969508c70814b02944d34737848a0832052c765014a17b44c1939b088e0f042be929b2532137c4e0801d0d0a1cdc5e28efa8e6f04747568ef303ae002c08a8d7301ee3bf414887369383007419e88a71df5260e03f8913803a3b72052c5ed003a3ba400e807f014a244c6cc8d9f1b220a4c2be9263115a22dc92f88631305244e00e8913003a3aa472b829309ca49ac40b8819107621844c1d39d0341029603f89831b3e36442be84e5014a324c9b48da6930723dc489c57d088e298472e48f780fe3b723a5c29911ed03063428a5901821dca2ccc4e509c63e3221cc2931f51101e7c6897124d50f36272919c82870f0471493071c5901fe0a18ccb004201fc0a185990db600749668e84828701fc2038683003a3a243d18c3880ff0f340a1859f1716292403f89d6879b050c66583cd080e050c34187a319ed050e0108407028629245c5859f08724e6a0a1c3cd080e00747388e6f0b32315203fc341053a0c0c056807f028501ee98b807b1195103e5c58b1500fe0c0a203d3ad0042101c489840f0e96275c7df440f93ae244c67e840793ae008448984070e964022203c021122627044c18a0b1f3e007402988a91972103c2038e4b1ce648c40eb92b51cf5260e4e08983141701441e18b529307244c4c149c1922627049ca89d780a2275a4e0c053138127d62728293268527064e089d712261a0c1e18b41003a1f2c72549d78b3e0d0414e8303028e4cf40bd89d69383244c4e08051130527061e18b411226260c5c5859f17b205ec14e8303267a275a4c1cc3325d9244e010891290f3277443c4625809a1892489c913130522a62ca88a893070f344334913879a1a0c3d1907691531a8c53644c989be132448947cb89ca203434a47038c422d021acc2ef06b10f3601093ad079914a6294921e879b0f3434187a3079a1654240870303821f2c4c188a914da1a8c4d348a9879a165445449838b2a014c3419411115229b4220801d1cba13941e88889245a218c97e8eac91530474437c52902321a421e6c5ed10de30cc38187d300a61a0c04983cc90eb003c5d946098d060f0c304486f8bda0f0c3418bc50e061f4c619911b10da46ba423c83d27fd1f4e0c89150879b446c7bd84e505261a541e691a48f97014c19e89cf25820984128839f1525165623f859511291d5e00e8eca8ea3007475b473785aa21ea381cbb1233a00743a58ee88c1328c43ab86388bdb007476745398096091c5f8409d89be02721bcc22f10dd0cb69b8925f067a282c48142898692342a103c10d02d1036e0368212817708bc28f407d80fa02ec10180db0ea1037e1df86d905da0de40e781cd255e4fac11e8601040e22a414487fd1ace183c3eb40db80fa34a405dc32d0fa6036c06f807d202602ec2f68539201e40e480f8d970ea514e629c80bb10ea0904340811315820744165864f1e1a003c1df8007248a0a4414a806916c2392c03589c08bdb0cb44c187d301b6037c03e90130cca405c13a83c7100a102c5b9864114aa0fdc289901b086e118c2f640bb8bb2012c3e58f0d0a722abc05d8cb91e3914e63818fcc865b01f406f901301b61f4c4c189f51466182439b832d0cf6211c808432d84ea4dc4933832d24be493c42785389467012c507c3bf16a527d661480de9383007c78840bb877e270493e8f1f01763c424e0ccb91e2521d6818902b20360dfc80448138202060c5af47d39fde037c03e87d317ee4db417581cf039a510411e8bdb1af210a40ce88a9001e045401a88748e073f3c7df8fc30e060dfc2ec8fc88f9727f440247039f9e3f347df8e6715b23f0a06dc0df00fa036c8098a0f13ea0efc385868504921b545c287030f960f1c52e809f117a29523e5c7cb1fd1036e50789f501be01f480980db0d0a16ec4ee8b61102619e434285bb052a319c3a18e769027404c06d868513ba16ec40940db8d0a277406d834f1fd23fd47f98feb14663fb44e086791fe217643e549c193820b2c00f8bd71cd528ce0f587ca81b71a144ee84c7060e27f406d8a33003e3fa2519ce7101b639aa507c9f501be01f48098a0f146628ec14a8743013d28ee1e38a55100928ce03e80df0d0a27744fa834f141e2abc21b8f16941f01f41a7933301be1a144ee89f51fd63fcc46f84371e1d27d6342807d13ea09247338d29003e3efa4fac0df00fa404c7e689831f8a27d47df868513ba) (q (ReplayFast.packedGroup 6 0x1b20cac679032a48f403e8ab18ad22a9e1a08baa948b4c5c01588c49463327c03e4845a1ee5042420d4111c2d1f1e33c86628f8700848a5424385322e645e340d380424642051c4e70871028603680a110820a741a0854d06061a140248b410146090c31b845901a622041b585979aa21e5a121c303053a0d043428049168218dc0518459046e0dac1b487730b1a1f1a051c00b009207e408d8243006e107c20e80a3027e4c8c0ac85968487002c0fc87c281a718ec121875501a607e4163884508b1210651880a100da01fc3428341053a27440248a0f0a9a0c5c42080210f2207547bd4841823a1db40108a4481a7210466080d2948b452c8c68f751a3a34640e94a31804228c251dcb8d226928c6050806d06820a7453b8685223627460248ba5160e02b444092de81d74c5c07588ca9317232c2e6818a92eb0124507496fa8224642298c6790a4512367bb8b071b7102860368a3301410ede26f89c68143008405041e78d8608aa050c0a100da0edc4b792c3174a104c5cf81e722d50ed614a828883cf11ec36d848d0a620ed42c384f30b962a9c0f389d092df0edc8a844f7842a49921dbc07f00fa0edc050806d0d0a012c527896f07824b0c5d28413173e2c1c5e2941108c611ec27b8975130619e4952898b0511260e71991f319523e5a4bad1371c0632a47aa496f80da012c34283b701421e3c8ce83c524462d044b782470a9a2fa41078321042a49948d7496f8f221b6c9e581d51b691e4633c91ac8f1f293c88d469f8cf24f2a1dbc0a100da01fc1db915b22964b0c5d28413173e11ec27b43b780da012c34283b704ea028403f807d23220f049618ba508262e7c5838bc5282211ec09b8a7b09ee389c8e1850d1f0a0a549e044f78db6123429883b50b0e172c55844078526291413d821510c2503440c882d064249ac6989292876f028403f806d149e44941db911881430284519806c81430084050898300fe01f4036878f0cfa012c123854d041e2d94190821509ee1a7c93291550782123c2038b908d3f19f434f92c3235d13de33e86cf0c762fa48d3948322a201b403f807d0afa19f4025824716ca083c2a684f71c3a116c115844712ea1b0c3c886b08f1f28c4025878f0afa25bc14a8a3b157319e41444a3ba2a628eca08874b1ed925be8aa896f23011e3e342869f009629fc33c819516ee111c5fc8e208d3f15f414a8ad10d3e22b4190925f0f1e503253fd1b52822178c7d78e47052613944e34a318d9e1a148d391510d9e1a148d3857d235a19e40ca928103aa111c26f8f7b15b23872050c02101411f9e08a8b6128c11886a078f8e880f01c405940a1930609d4263807f00fa01b4050914b14620f04583868500962f14a089163157204dc2868a7b052a050e2738a7e814301b44c1807f17f2028432481431c2e138c342804b282225244238db68143260c03f807d00da18848c88ba50826070c0509410838709d42cc894916d6218440d84070fce070c5bc4bf9801213de5b084f68287050c70b462197f218848c84bf98c7602247ba86850096504a310d411174a104c050c0a10c412f7636791a6971b13947ad4b7f80fe46423dbc1f70f6d053631d841b001e05324c1c07f00fa01b44c18b7f149e012c65c8b8d282234225c6c02100962e34a088bdc97c7111c94d4bdd8afa447c94d84471bfe2efe0088b60971b1a1436791a722352dfe527804b28222b725b0c04b022a030c01b8c6303f222d256cc0110096045406182b5006e318c45a498380da01fc03e8ad916c22d8c5bf86850096260c0108b8c93071db41e08bc51306495414c8b99915a205492f88cf0a95260e88a840913062aac33c9144971b283c8864b7f8afa0084272911b24c622b491983cf07fa2aac61a8b698cf244fa5b1ca4f00d92d8603f806d16bb293c89444f78df6012c061897b043e22d408b84f6916b1bec37288b495bb008488c4ad99eb2293e025832c932b15a45a1406d80da01fc052891b80fa196e0278a0e8bab105472a44a98bc63952144c897095249120eac293162e070c922406d803a2b6403f80a500fa075403682891d7a075c14e8303045a0854010819f1d6e20e4916884318e233a40e28ec11d8a0b2c69f4289804201fc052807d051201fc052807d15ba2b6403f80a500fa0704027829d060608b410a82610baa196c0eb819f107248b44218c7119d2071416594111daa3b4496786d50f9207ec18d873a8cb7504476645d58606085414e822d0baa0a4c2728a4513ea265416a844707fa36ac9188d9c8bab39546c88e5b088e075c0cf936f10720ff4421923119d2398a036c1d5003a2b6403f80a500fa01b43428303042a341c1e08bc51d86293c16582d51d8a48c496c865b1a8501b603f80a500fa01b4144c3171dd101b656c807f014a01f40108add098e09d4036939f167e0a22254d22d03860682144c3c11b221a141818447178a085443286ab268501b66ce8447053a0c0c10a89f500da39520eac01d15b201fc052807d0eda310c6238eb9009e0c5c76c81d31cae0084a088ec883a70a4c27284a9107a218452181a303aa074c14445838022246c98981b10ad20e3c267933509be24d2254c83f250e0f441e784cd0952133a144c27b04fa0b4414441b18362323448d44a98baa16bc2a184a90b052cfea088ba50826188453a8b82963f) (ReplayFast.packedGroup 6 0x2ba604b8ade8477067411d932695731a04279417da45205f2552cb130bf251940c24a938aca1a4253cc447183d291633c8ef8938319e445e417d82fa108c3c7d3190a664d04420849914b617e4614878e8c9b193448a49338cca48120becd53266605f449990f90b6e27048668a018c8a20124e0c3c12202440c882800d0cf61934612862b000e0ff441f8c2d160207447a2806519d91d8e1e089bd1bf105f6999817c874f19ec882417d9aa605f488583a71852434a1d3c67b131505f63b1817d0cf630a486a417d82fa225c4318763126616dc5008721074e270409b87450a292806614903c8e4330a485845158a660a545bc82cb16b6041c28a84af16761c8459a49c1985243421d3c64d0a66270400c89f116ea0e9c98849c1938243423b1c17d1266262c29983c10cf6176c82790c307f22ed42db83fd0ec6442414a8745251e07444de84110b16018c6fd8c01026e111c59449c18782239c03183fd1d5d262e315923f107e14cc1fc931907fa118c1e7917d08611e6e1e0800d0f36001a2d8c4bd1781094e2d8825290df183c437442785fa109a3c4c3ab1ad51bfe36c86fe86330c643c445918b224c622dec39f0b7910a611e84288fc3166c578429b896e0a6a0c6c7e10319221e2268b368697221c1a5490f8b363402419c0091b490f6634383d8896b12d457441ab8a7a06aa3b0c369289d0b7636c82dc80db066403644f78d0a1d82245c2eb09150ede19084f7041d05f66148833084614cc1db9311268205f452d849916261e3e42a8510876f20cc4998e9f21fa432c87d83b7088e1e3a419c9330a664c441fc846307fa20cc420cbb507f227fc08980350d2120ce87e90cb0cf628a43c7c8331be51cd65608adb0af11a7e193890f15bd176e33d8679220d13ce9808a79071215da1dbc735247e4b120bec5332682296c24c817d14c2144213cc58909e5074e6598ba482e701b483b40a180da424204dc6dd138101b64c585db014201b403f809b03a646f41e286db0d0a012c18b807d0042463c5a08f8702e61e3c34f91cc83a7026c2ed80a100da00840e983170092466c58f8b070d0a0d040bc888125c9074e04d898b0bb6028403681d3078a012c003800b00da02842ed898b0136008403f807d03a60f1434286db04f20a4c1db82d504f6218440c89bd108214cc01384d909be2ae45494841880e386a1dbc04b078a26f45078a01235221048bb8533076e1362500cc73140a386c1db914e8d3f0b5420342798db60f147bc8aa51852009c7b4869f1f41074e010919b0782012c0138b4123ca074c7c942078a6a281408384df140106960259336813700840d2933300da06941e2940f01363dea0d2c09b0bb6028403681c10042012c0d294111f2906960258f77197206948a64169878214f452292308137075c4c5806d00fe0a4c5218a8f107220ec421924f02d22d8c36d802115da081c1658279038a012c04d420789b2041c26f820696c705a44c581d7148620ec9278a8f0526176c036807f238a00845b1918c82d3262c54781d700fe2dfc0108169062e01f20b4c6db171a14cc26c84df02d2043494a8106971b0f144de91b1148620f440c8293140a137c5c1d26b1c392dfe4c585db00da075c521883b249e48b45478293004246740138b6318e247d25b1c04b0782001c91a92310a7a00ac0838105059602b49f48278954b488c6dd498b80422a92075c0eb1315009e1e0802717212a965528b632666446a552c5db16c644ca420d2231c791f1e33c809c8f5715f404ec09d2501176e0368a330329074e33c81d4832b00840ca81d300da012c24780a103821f1c420941100962d0400581150f560cfc061927f006e318c0fd830d06261d1c42984df17fe144c9468d5b169a176c3c8484183ae1a14552804b0782001c0138b7f03ae3db495a864f1082460a5bfc04b0d0a19e43318f6a954b012c7b18293101a290c638883b154a454a3e3c19500da012c050914f282201b40ca81d3091e02847b4804b0782001c34280270f8e45d20cac02100da012c0e080a1032a50440d2c1a50f55065624781d300da012c5bf86850f862c1c6de848f03a601b40258b7f0782001c34287c300fe111c01381951f4d2dfe24781d30d0a01b402587c31ef52b666c6807c8f8713940ea8847107e4a1c9e441d380fe074c3e180a100fe074c036804b091e0f040038ad928223d9256cd15d03ae4ad4327916510830b2c4b741d38042074a0d2c0110096030c08a8039006e318c45a830d062623940d247ab8016012c08a87ab18c62b623d5c11500162f845c186170aae15744628ae283a701b40e98b0716fd074e3d5806d0096123c03f81d31c2e24944208db683a701b40258685091e074c5b0941100fe3e225b0c4e51292211a5aec2cb05aa3e3c4b7d23100562eb20e9c48f00da012c342807f0eda347468c81d31eea01b4025807f12dd1eae050806d00fe463c1e0878f00fe01b40508d411a8a012c342848f0eda074ca088f8683a70a4c272940103a5069608a8be1067e1eac0e883fd163a137c0d2492583ae0a4c27292b5124a4ac47174ad983f61e241868c848f1f488c714448f804201b40258a0f0f1e123c03683c1149e26f4702448f80fe01b402583c1000e009c5ae806d149e444c0368a4f00fe111c0ca913e804f012c123848f1556009c059478f8f1e)))) (q (q (ReplayFast.packedGroup 6 0x3eba1b6c6790cea1b3c31c941b1c7e111c94c84df09ca3e9c08a800b05b22fac57185c706da18349c24565a226159483447fb8ff62a222b2c52d00da1594866483381ee24a459887fb863229ca3a2c4df0a65159669d9465047619f408e8ac10c160904089833105960744106864f06c601a47b54533822a002c494452d9602327a1fdc02b07f644ca28acbeb106606721fdc3fb005642421fdc3fb0a2a01b4296802b0a6647e43e090f48a6719f4036802b023a0f0429990ed21e60a544de8df119523d0408a8b4111ce002c1fe928f03a229cc1ab8b3100d114ce3e0802b23d914b601585330a5a47e44e091f48a6700ac1e090f11d3a19e423492a5137a37c2296c02b0a5a47944e091e68a5b14b469d802b07820a5445e8679137a38cc4c18447022a002c49484df12fa0f42296c02b078247cc33c89bd14f238d228ac02b212214541e0867d00da00ac8778d3b28ca08ec1d586cb137a177c560824102260cc4718846305960744219844711b215a491f842a8a2b00ac1e091eb0cf22e744de803087f700ac8b543eda0d2029486640e5805644ca031c1d111b100c6015916b1956252a015d229005603946a9853307822ed40118515202603941e0930f01ca354c9998031176a00ac29983fb173e1454614806307ea14b42b2912f20aa44b489383ed1ea515962b2908b23b247748f082950cee0a222b2c565137e1a3c33b91cb151e3e2a347cf91151e473a2b2c2d50aca49ca018c515078203942998d53176a008c018452da1d642d42ed8327147a494a28ac53326f203921fad165218e45748879063151e3d92015d22901ca4ccc29983fb07ea4f1c4c5802a87eb03941e0930f01ca354c999853307f614545cf802b0382108c031898b16fe19ec33c89bf151a2a3c7d940b58cf619e48c24031a6661b4490b84d90ff635b41fa81830a5a2d6c08b8031016a0be2015c0e518520f042998d530a2a070401183fb266600ac7f393c7222e1604347402b878203942998d530a2a0704011930f0055008e0bc8049262e2314520811700460be41c480ae805703942998d530a2a2e7c9998c290382018c390867b24ce493c21183c100fa2e44015832724e641bc92c91868e433dcc8c59179151e41c2015c53326661b4490b84d90ff635b41fa802b0a591456072853307f614545da84232666176c4c545b780962314520830f11c60be228ac533196e03941e0930f0a662e7c61480e51aa60fec1e0804b168216dc09b8bb5219e434c81e90d121961c849998d5318e21d144318514976b14cc07285bb0c6631ba580c67922f52bf60eb91788e0b4dc43829266954b004c9a44a93a1c6298633c90fe94b7212491681d719d2067c1169172937f2cec9e645db8bb626fa51ecbf9208126fe872867721d5159619385648f1f29841498bfe8c9b43943df90ea8b23111c3f64283801a2b4c0f08357000d039614180e482fb014c3439459161e0e0c68b8a3c81cb48a40be864d01ca354c77140e58c9a4ccc395817d0c9a3aa499985911d363b9407283c1001a001c02791ff2025193600e817d21c6164632680e48acb477c3f48f9081cb30a407244f580a6504223cc59b00a22a5a141c591176503d62b48aea81cb48a40be80e501ea120489440f581ca12040be82831d723a1c23c84f5180e3b9429983f90b6e03d41fe8ee11cae219461644f5983e11e60be80e509020a0c344807d0f1e301c74d8ee5064e4c646a98afd0e5649ca141c0e5090205f44df90630a660fe499985b707fa4234844828313fe03d461a8f28850705f42408c01090205f4999908d00fa0c9c2998bb50d2216dc84483f907fa4c648318aa516b60b2c13f8861107e2c0408a8f2881eb14cc6a985b707f24c6427a847911ca48ec2b28c3d10aa0a0c09880f4937f03944df817d1526013c29983f907fa16dc98c8481082211e42c48d490b9a05141908a5a983f27fc0724a9381ca27fc4dfc0e5090205f403e89bf064e1e3c29983f90b6e0ff452dcd5318620074873925910c220fc58080631e7d1e3e07284810f1d26fe072817d137e12049998c1e937f05f456081130596074443d8295266612042db91de91b320f4430819f137e09fa072c8d90b22000429983c101c913561dc84d507a916460008533244e4d0461293190c6611fc2c8859b1526274a26ac22d08c6076a072d22726824c6426a84991a9217e4072851089ab1354988934114b5319e00e903a98ab007481e4c47803a413a621c29319c930e6149832724a523665d988d8986b0a5c616cb0109d651f25fcc2931e7d23663c7817d185a1e3c0be92e30f1e4ccc0be83c111b23a6c7728edf0cee354c0038ee3009e2fe246cc17d0f1e4ccc60f8d2b1aa600740be8677078243a4003804f00fa0c9c92e8aeb11b2439a618c01d218d30b66008e86983f00748754c17803a3ae2607c677155d301e74d806d1d0d300600e904097ff0a5c8254a619e420a547a447238782011439192d680c714cc1e08a6110a6192c9dc806297f347fc03e4be997da42f25e0c3270b0229420bed333185205f4211872b02fa262c75f4b998cf645fa5c6c3c1258d2dfe33c867b240d2cde2118b3696c719d413b8638967719e433d90aa966f19ec9f1417d803a05f259ac67b22852ca60ee819d054a0cac2014b1f8676013c2a380ed1aaa4b52578c58117d9) (q (ReplayFast.packedGroup 6 0x8f49054243814a04ae01591be814b0294205812b04860dd462683f707f20ebc55a8b3520b210dc24790ba848704ac2be80a508160f1c08e83a7155631341fb843707f22ad440284630be2144c1d7867b0c821344458889f085611045fe84df09a61bd428182430a7a4294468852c8a7b01b40aa452d93e62a8c8518c3f150d090e880904704863d121d3c40b074e20143228ab50cf24744036909e874f0e9c2058a6115690e9e2be840b0056317c1e983f9156a1904289867909a2427c64e9202825700ac89980a506ea2014320840b07ee31341fc83af08c600ac21b90ef025614f405083a6825719ec09543a7a48e0e9c2c082d523f910de2058c4d07f22aac20a8b5906d9109e234921486eb02941ba800f24710dd6052800f081600ac1e083f907ee17c424c89bd0aa20dd21d3d267248e493c2c092e716f247ea072c3f907ee19042f88499086e0dd2052c0a5004e0e9c21380a50a5a039229bc679278e416c24790bc8a5b012ca088b070afa00ac5ef8e071476260a25ac0410b86171c5bd4427884e0294256c3c1261d123629e8740884f029401380e5014a0e9c213804b2822327c33a867b0cf2298484f8195832a1f0c7d94427878216ec9a98b910cea00b455a43a78a5a039210cc02b07d2376c6f881d509190396052802701c904ae87780a123e10396052802b22d62c1c114802b14f238c2052c0e50256029410c83c10afa327c33a8b35123a262a10cc12b22250396072812b874e029410c812b003a149c3cd9231193e103439584ad148904ae1d380a502560864213800d0ac9109e2968c9f078219d45cc8d2d084e181a256c3c10daa181c4dd87c9134a12d45934219874e15f409580a5023a0f0429b84ad1d42162c64f872b137608645f18efa8b17291491e89bd1a3512b6006801d0ac9086600683c1137608649b08e4284330f0400680070f360b549b08e391c8212b410c87f31b7915962be83c1193e19ec8829361250a25f229bd26f1d7d0fee33d867923ed0e9e095802b1dd2007417ec02b21dd08a633c91ea8257029411482fd15a6090456981e1039a0b2c48a844d03320e9c13d829102550e9e4308863250e2adc56886791a6d0bf611480a515a609042964229814a00ac56982290cf209048f5422983c207341658b6f122a1134569812b83fe2b5a052c0a5025608a417e93b325d63ad217ec02b243508a69c380a5025603949d9802b256e3ad45f683ad229104ae11480a505fa04ac64f83a702ab0074395412b8056361429b83fb0cf6160419392352462118c1fe84312486226c45092331056493c48f83cf0256339492c81550f0514de01583fb0cf60c9c29b8e9d24e63bba29bc3270b0219ec26543fb805627ba17ec0a504520bf408e8d292766099c64f867912650bf601582fd1de219ec01583c114f226f46d042fd823a0bf4694802b2132425c09e83ad21250bf61fd82fd0cf60c9c26543ad9a76519411d83ab078226f439a8ac10c160eb4420839b00022fd2265d267248e20ac04b812c87f7160417ec02b023a0bf433a867923ee182c120874305220a4c0348f9c85fb00ac1e08a79137a38da114c0a504520bf21f6cc551d050bf617e83ed27663b1a1f6cc9f0cf627ea17ec02b133d08a608e8d29014a00ac7fe822905fa327c33a8ac10c1609041d68adb00021ac42ff8bf510810eb639a84b510810bf605a8c9e845304740158ebb222234a401591710cf645bc09e916d248e118c39a413d88d2228a052c0a5023a00ac1e083ed045215941d683fb0c0e301417e83210782181c29385370b161eb4468813d0ec604744228d23059609fc4318d1f1e5d0fee11483ed0afa3a2c5f6909e875b08a4834437186720dc2114c3ed0afa029436a83c100da159432882290c922e7c5bb851316c60fec26542298aca01b485d865107da159403680a50a4e047401583c10452181c29b858b180a1eb4468813d108a1f34691422980da149c36a811d0a7a48d44228229075a1f3616593a91e8919462b2806d219915969c380a487db029408e802b07da0284694904287db0294015806d270e43ba1b8c24113990db61e08ac10c16044c4de85df01fe000453a84b5007102961e0836d173e2e94289846306e215f447c88b1113e10ac13383ed088e0fec05289bd1bbd0fee4de927886e300ac84880a506da00ac13390ee86db0fec1b683710aca19423b1cc671d01194643390468acb04742b2886f1a76519411d87690afa0f0432889bd21422f8c6ef465187561f321b8c36d07f6252c03685650afa04741e083710ca242fc4de8be31bd1194601583c1137a20cc2679299115a111c3b186511be520ce26f8cd3022a002c419497da2022f8c6fa437180da19f41e089bd24f24a6426f84e51e8a0454473800b056a03dc1fe8a8905224af41d18239042a0be41b8494b86da0fec2b2811d0afa0f044a5897d131726f48a08be31c0925f633e860b04821d0c6b48908929734eca32823b075621bc3b487cd8cfa1ecc36587cd0b160904198820d08660d8c2e0871086db0fec2b2836d17be427a1b6c57d00da252c1b68be91d290db62be811d0782327c33c836d137a45145f18e06929715f44a5806d14c225f24c1c447253125f692390ff08d23a824a5d2971a7615f408e83c107d2327c33c836d14fe00040228e47088e4a6426f84e5170e) (ReplayFast.packedGroup 6 0x9de33c89ff22f5027e03e8ad30482027a086c089021a3f741e08ba707e229e48664243a08e190c880410d80620f041218ba704ee066432181e1050607340868115059600ac1f8893127423ccc5418f6a84ef0f041218ba7009e504413b83f114f22abc7b5427787822e9c1f88a7920d1097e4c68f25052e2e6a121c08900fa113456981e1039a0b2c0ff842a811748c44f682f7006a2eb2018c08900560f0404580310cf2406c05281c3801a4cb2052c02b208627fc8494031878200c4044802b2035022e044819900fa022c4ff82fc811700ac11483c10112066403e8031974e00c43154089814a44a4044800f07822e44044929f0116022405281c3100a191429e931e8387029412180890116201420a81c1081619145b9862b0a264a1c97488e7263e01b434791e081cb070400e8c068117022400783c11722022405282430116039440240678ac2019a072c415001e0f043228641000e410487388df11a63cfa045c00f081600ac62f83d3086e0392044c0a522520294121811d04ee0224247808b03860f043859231108a0ff412f86750c721b341da84ad003a3b944258ee084bf097c92d801d261e13941ab425fa4b60074a0b41c38a1e0f044de811d04be19d431c86cd108a070c71489251b6d097e1e0870b04be2e4400592670c56493c4a484e51f222d749aa425f823a211400e81d51cad022e05282430112123c045825f07820db4987908486db0224052891284bf0f044de806d04be2e7c289836d075a0b548f08e2f091a3e3a1d6c6f727523e421b6c3c1137a002c5c88b3e84bf01b412f91e10cee4764013836c84bf01b41e0825f004e2e44005868f24d219dc2728f8a84bf0b5412f83270afe49a437b801d14a21394289816d10aa395a12fc06d2815022e0458089091e029412183ad0056097c256836d24e60c9ca05425f823a3f04846881f2115022e05282430112123c1d682770116422c256836c81171a141e089bd112e49cc40383210992022c987940d06ae376410a825f2449132631583c107b600744a18ee0876b140c84443ad878226f403683ad173e144c1da8ac923c10ed603683c105aa007437b93a91dca503c7c843ad80da499c44b801d10560eb48f08e2f1dc60c9c2bf92930c410eb6036927306420c9c77291cf0096296a044c0a521c6029413b83ad04860d1c0448675023a245469483b504ce422c2718943210623f41428b51210e0a4414b82410c1601a479443ad811213241d680a521c50eb608e8d29078219d42dd82770a2e0f6c1d691d08a2f090c94b802b0332029469d84110a2e21a468f8b6b0e8a3e3228bc29112e2002c08a84f1193603c2264c0a5023a431c69480a5218e09dc12183c122ca099c8ae84c907b6458c69d8295033221a447f852c8993047401583e9198a459c1938516811309dc12180a5023a0f0424789bd01122114694870b1e7e37bc875848d89ca0c9c497408984ee090c24780891532029487183b5805604741e08915211642241ed8fc1211a0c9c57583b5210e022c1d64089891e090c54c80a5023a022469490e28113022412180a50992009c24683ad21d11236015811d091a3f5c40f90ea899302240528243099214cc8ef91c923ad132687491e1064e15fc3158aaf26f64a0441692871f1e0a44268800b099114ce24780a5023a00ac299864d1fae43ac19387f08a67099c69d8411048602943b4862b24322abc9bd894925660a4426f871109e21e847c58f910afe32ba044c48f04ee090c052808921ce18ac557937b12920fe47c64517a2ce431c8b28aeb22c2123655683ac86db00747714347a18e245483142c782920b6213bc0a504860b1c13b834706da123428184ad1225140e27183c1137a37645b5881b003a0d5c14b8c82891b0294445436d814a0b1c13b834707820db4831434780da4744013815484ef0b1c12180a5068e2a6413b43b5a10e009c7434277878209dc0528243058e0d1c3158949003a13941ab8643095a3b821abcf29281e3a1a13bc2c7076a0b1c05283470486029413b81d70c562c5c4a4835705110d1e1a38b1a86db4c3c60b43478c5e00ac0368ffd22ce0c9c939916524a21fc416587bd09190b1e052834721c618b4052811d0486492428b8533155a2c6c6948d3b082251943b4823b0756140c0898241075a0dc41068cbf0d960dac163843306da1aa438845338a2e492412180a5023a2c6c2819083210e34a4445908b12860a1228bd2490c5a090c052811d0a2e2ab424792971582044c120860b0e860b2c0e881e9052223644a484df1a521044a3280690ed20eb411d89710f661c42296cb5109be139c2998f648a2f06649248243014a123c32383c1137a04748e885171c563e242728d1f052615ba28bc4111a7627f41e089bd282204542a88beb081a145c15d819d046a4c9a28bc115001618bc316806928c203c407b820517b61ecc28b865f0f39123e052915e868f0d1c247450393fa0f044de844d0c862b4c0f081dd0cc207fc11e81cd033a2b5c1658291056e09ec2cc93a4891f090c0528b1b0c56250c445442b96de2b5a1a3c0a5068e438a1fcc4df09e10d1e0528347048602949bd862b155e25241abc4df09e23e221a3c9fd249206641e089bd0c5a04749bd8aaf05223d940059411022a01a41ab8bdb068e51821d7d273064e471a1d3c19d06eb))) (q (ReplayFast.packedGroup 6 0x13ca08819513fe013ca0883c11eca4594149870b23a24dea0d2d013009e50440d290c720823cfc2728b611292483496282f2834b013ca0883c113fe099c0d283471e52420c84384e5129218ac14289bf07b642220d2c04f2822457c0cacc031f1106360a780890046404c0c6804f2822065412191652116300c7c7418d829e02240119013031a013ca08819513fe45848438c031f15063638c80890046404c0a78689009e50440c681958c5a431c8208b611e7d0636027941107822e9c3178cbf08564744315818d20c62d54794418d912e18b44068f88829f008c09540b5801e022405a807c812307ec4604023804628040484149801e102c088c02b014b2dcc62583f68143003c9964091811201f40118031801e02d2011c3c10142070c05280910142008c018804f2822044433a867b0cf2052433d8b3b004e501a0a4c7c3032a009c9cc4111809e50441e08ba70c5620fc94381110292111c05383ad07a105266d793c51bcd0446315801d250e07040ea8fdb1b22371492581690a2616da052c3c10142070c1e0802b012202845d38023006202940279411022219ec1fd91e925864dda088c01d0056044484781d31bb50446015862b022207047ed82188223075472c40a5878200ac04880a1174e008c018804f2822029433d83fb004e4dda052c02b0c56225c41f922d164a376c69e8db88143008c04880310112028403e83c1137a4c3c00e8e7d086e364a050c02b0112007473884ad00f9008e1e08023001a001c02783c100460034003803101124e22011c0310122022403e802b01420f045d3806d0382029433c859d150204340b480230a26248422380271bc1043600e806d1d15029601580a107822e9c03681c124ce18ac693883f0b3a007405281690046144c55884d0814b04445888e4c8123029404880d9801a02d61e0932c8123029401881a50122143c0b48f98812304340528031012219ec05a829b258608a2048c0a5034a1674086803104be09ec04890711b8e419a048c59d04f60f041418b9f174a144c2318091092e462c70a8f730ad215ac2b882d505262a7400e8ce1168e3b1c42e886109c2232c3ba8819247e0524393842d01b20c24221818d029d0a0e0e0917922ee3da416a8293003a338475e885d004e16dc3ba92bb22e909ee015906522d245c48b78f67173e0b54149851304f6007442e8ebb0eea009c0b7916c84bf2b1405241a5821a0294018828304be00740d2428380620294086864907820a6c5d38282853719ec2ce87208507499c693825f0c9207041e0804f28221c84925801d0a260a0c2db8e82850707040ea80231ca5097e015906522e2075c027867b2822225c5268f668453007476341a5a46a05a423187531d8d04361e080a50062043400680070092269a086c06d20d102960448ffe813f11640d24031814a027c01883c1021a08a45d382fd009e1c2ca088007001a097c22382831e9a123c27286751221097e6d88dfb09ca15ec93c9298845300ac04483c11fb21c2c4de8fe505063722086c0a5013e00c41e0825f174e043417e859d04520a6c5cf8ba50a26118c1da84470122295c7a643b59b6249e452b429b9e8643f46f984e50af6260a114c3c1009e001c0068ba70d0a0c0c14e8341042a08a45cf8413174a2f744e885f105362e52114cf431be6411422389f4821b0f045d382fd0b3a0ed40278007001a08a4340810d0506123e7a68b61209d04360868dd28453176c315894909ca36c41148f4c886f111c05343b585fa0f040278303000e085400683b488570d0414e83030d0a4d7444087b30b2d0ed601583c107b6334c3c78b6b129248b447e81a3209a4c74825425f813e02247ee40a5a19a027e018809f014a022c12f43ad89ca3cda13bc4e51e69097e13383c10112245403e8ba704ee097c6ee804f13fe111ca08909d1e5a19e46c4436d88d22f5212fc2770782022448a807d174e097c02789ff28222cec1abca791b5e4fcc6f3425f84ee022448a807d0056097c1ab86750cf24cec367898d129223f44ff90a91e62429c2f393bc86af00ac1e083db131a1d3a12fc08904bd0a0e33d822884ef300c044891500fa09dc14186750cf619e499d83570d9e27fc7d94357a52e013c4ff8b611f5d0a0e13b83c10112245403e8ba714f22abc6de42778112245412fc59d00f908a62bd8447248631ac05e40a58116027c01882670112245403e802b078202948379067009e27fca08906b0cf2097c1ed90710d4e08a4741425f84be41b2052c27707820294114c179120102961e0804f13fe504455788bd1ca63db47b7846907b6484a04fc02b0062027c48a83c1011201f45d382291bb629e433c80a48453027c48a808900fa0a0c044807d13fe00ac114428385060f040158ba7009250445578a791b710a0e01583e9009e27fca089219155e227c72c8f971856297204fc089122a01f40159065013e00ac33c89ff22d9027e0158aaf0b3a3d9a018c0890062027c04583c11fba4334141804f000e003482342838c5a0a0a121c04f10fd04365b08db0813f00c404483c1021a19ec04f90cd06ae090c7ee8ba707e2111c5f188370ad2144c988804f1692001c006904e86af18b40cc807d0507013ca088b611e89027e33c8089013e0a0c02789ff089a427a141c089013e09dc33c862d009e27fca088b611f4d) (q (ReplayFast.packedGroup 6 0x83ca06822d06421a6c34e812702ee02fa1bbc01f1d161b6c1bb83ff0cf2140a1bbc1eb21350d1e05b807b17624212178c1db20b902de05b8a628507147c82e418b8b022d0a05bc283009601ec1e28b41009601ec1e28007047e0bc433c846508460fa491190a50c5648fc56f807d17ce05e44e485b90316031c05b849285e30a0c17f908485df0f1442f42dfa0d20a8e5198a628537014c65c4285802a4d820a0c59b0aea4bc499f849b0c1a30bc2f887e1028211840ab851080f701ec84f42658042412417f82f280f701ec848424987620b6c245407b85be092414d83e905de26fc14282ef00f60a8c132807d17ee00848208b672099099602582ef067605e45d5813f0ad2171c95185a10bd6099484490ad06fe42ba151c2ef08c61194846908b0a3a4aa484486d304ca01f47e092e914d622bc190877507ea0a3a132c6d326021d3422587f905ce099415142df803e0b7a143c6870aee4c9419d938d05d61c2414342df84920a6c1a383e905be0a1474842df98663a4c33b86870a3a4aa474786d3184613cc1908e670afe4f82124c24914c501ee00f807a8493092416f816b153d0b7e12482df04062a7a16fc24906ee415c287807d153e05e41f48be70b7212e424985f10bd629045d582f105be0cbc697437785fe2a7a124c34706ee0f6c14d83ef0d0a0922207c21f041d0f6e1bb8347053626fc101802113d241021bbc34705360ddc0b5802107de41021bbc347053626fc1bb8021208241341bf904e86ef16ec0258635168227a4221434785360bfc24783c3009600848278b410cee10b217fc6870b750a6e84f83770536419482882ff18b2418c527907106fe41bc4d48a2e85ff0a6c62c829b06ee41445e58a2e80f30f0c02980070d0e0cec99281790aee04fc440807925ca31e422c429b86ee0a6a177cc3314ee01f402d8a4f069e0bbc1ed8abb0cf22d9c264429b881e0a6c507804b068d0a6e43a829b1832080c17f44f78aee4d7499242d785ae13da296d35d045612941d183428493092455d437786ee14b462c8203145d14b62968a3321220f6c1df8b53009e01f45ab8abc8a6f15ec3bf8b97250114b643a852d18b114ce3708f33138514b63438377049228ba28bc1190a56231227fc68700a60e7c1d5825116c911be0298b5287b711942378e8686ef0ddc34283db20ca41bc27f906308ca19e45b38fbd0682008481e81b518b113fe62c868500fe16ec81e43db87b6103e507804b15410f6e43a829b8cb6283c025807d0536007c9fe8e86876b103c4eb437786ee41941da906f20e2008481e83db275e3ef21edd06f20ca0dfc831868700a60fa400f8e83047e05e40da85b907b62d9419b80c516310f6e5f3848707b50dde1bb887509fe143e84c9097111a420227fc3bf003e003c5c8807b80f63a421bbc875123501ee1bb8e8680eb0f1442f807500f613fa277c4ef0f51140e5a1856924e2136a075c3c501d6136a26ec6bf09b913fe02683c50b3605e45ec80eb15a9100e20180e9027d135e26f8569287901d61e2859b00ea4c8203dc04d078a166c0759321187a135c26d81590c661aea03ac07b02b6243c03a852508ed138673f92231ba513269dd904c892f23dc096428598320a12247c07f208d122e15181a688874fd4794442da7ea3c821fac2cb02dd0f6e0bc8cbb14810ed6832851d20dd0eb61758c1909162c1442984ff13410dde1bf8e9281cf283c2b3800f09f204545c482d915c618bc2e880e6868f008461b4309a62e01aa180c6410da223aa0b7c51d02dd0bfe00f8e80829b18f4007841b08da0534795875907c50bf617f8351049a1d6c3aa8376817711bc05d42f3803e3a3214dc01f1d210a1683b82838042411a13dc3c31681097e9338d2709ca498c9b992410ad211046088fbe8453002c4d84219804241ca0e9c6df0a6a0c0426e4163975601240b141a59756058e0bc81630349070e1978545028106962d085c7027d05ae34285ba81b32abc7ca4023884609d401140b5865e082a044c0d92252022450080b5011305ac1e0800d000e013c0d280d9011212b4976416b81b20694044807d03a6070c8898447014e111c0279411043201b41a08f2309ca4a6400e856902d63a0210cc1c11ec2139400e8eb5004e14dc6e541d383860f045d38dfd1baa01b40278e0b282219ec2bd93c31b65070e015911107822e9c015905700da44ec33d8a791c0506960d28a01011201f401881a5834a036404483c1001a001c0278fee834b0364044807d034a27fc85d41a5811201f41e08ba701b2444c5b48a791c09065692289e324b50366095808900460364809418d88161542095c12b0112008c0189012829f013c65c412b8046421401180892026053c095818d0b3a06540d281c3009e4dd42878f8683873e3c0279374834b075c6c18f88832b167403682d5032a06945cf93a90a263e449708f8b2586007472b41a585aa4ea47c3419580da1924547868f009e007472b80271f1619dc93988970642296a0c6c0230112404c0a7812b009e50440c69165032a143c8ae4195a8223d941e081d70c9e0b2c918922b175906360118f650526053c036916703821c6416a8ce107ea21744308b9f0eea4a1c289872909a21df43bd9272829f053c0448023202606340d290e3009e50441e089ff032a0d1c8458f290e1613944df874e832b) (ReplayFast.packedGroup 6 0x24042dd8bd7030604043198b5e876f0f1436887fe870f0f145a0437988ca147a03dc07b20f10bfe014907882d7176406b816b05fe00ac1bb912906f2225c33a81b5047e012c1db4379a45a0a5447081a082d705ac17f91d286ef02dc839416b82d6035c36882ff01ae0f145eb8901004a204a1abc029210d035e0b580d6868f1e448c842f38a3a23ca151c1d9134621a434a426798ea067a132c0292125097e014906a838f00a485540d781ae012c0e3424387f6471c33b91c0817b111c05e41c7968218d42dd41c3801635e497781e917021d1c2ae8ba08293170c04140d797ee035c11f83b90111035e0e182ff0bb2090c101807d01ae05247cb937d226905269a981d10bb24744025823f02924df47bb8f9d1f0a22347cd4149a27644e495b866c81af070c5eb82cb0bb20bfc8e8807d0406090c0a480d726fa3df47d981c71f61035e06b911c8293070c5eb82cb0bb20bfc8e8807d0406097c151826504ce05247af42a38406400c7c08f83176e2baa133c71f04cb3e449ec8fb684bf097c33a85ba84bf00a40e1826505fe01f412f857d009608fc101935303a22d0c9be866d2241099601482ff00fa097c2be8b4326fa448a12fc2ff00fa097c2bf8203009608fc9a9937d03a219b489741c385fe012c11f85d917ce05e44e480af0972124c2f580c30385097e9be913084930a4c41841c78a3a1bda0bbc51d038d05261bf8f5281cb030c004803681af45248a38c411fe102965578ce326f500a6014802b0d12090a014d09104921a2406b8243005229dc0bb807d0292293c05283c101ca15f400e8e4d1d0613944de92371b29092633c80e58d12035c01481770292293c07241498d12035c0148177048602940d281490cf241020a4c689048600a406b817714ee01f40528a4f034a40f473f8f21029211a45e841a58d0a1b7419e83c1267635c413282670e921eb41468707189105260bb8149005102960d28689048605dc05241a58d12035c527802882ef1a2406b8c3300531a24151802902ee09240bb868904bd05de344817700520a8c98f417780521a2415182f300521a2415181a519fa1a2443a80290546501c2bf81c1003a4a040bb83ec85e719dca0340298d120a8c0d282430782035c0148679068e0bcc1bb89bd06ad0dde211807d0cf21a2474184691566144c9888b1315210d1e344802904bf108c15180a50485052634480d7069e4102052c40b001e0292014c2a3034a035c0a48029137e3f0412f426587823452014c029209e3ee413289ae80532ecc1dc82eb17b600a40e641498546090c43a814885e3014c17842a3834a090c5b689bf00fa3f045198c9f04bd069612180d706ee07041c381a505464c7c12d94070af60d1c1bc439783b629f492d42a386764c9415184a4834b035c027833b04862db40d243799c9a0de479a43878486035c496880486ef411c06b836d809e0cec1758a39039a08f4542424984920d1ea03801d27e63a0a179d04f04ca0db473f4129829604a212dc38704b50b7e369888e854709841288cf90fba4cc206bc0d70486022403f90470507022402986830c2a0ee411a823d076a34a42088d3b19ea29b4677819d06620b5a06bc0b701ae09de01590768283013c0158687028105f6a1a8bc32525035e06b8243011209dc82b8f23050640ec029868702fa414421f93d082fb0224029819109fe0bcc0be428384ee417c06b8fbb20ae15fc79182430112014c1dc83d5045a118c178905124c622bc4668d29050509de121808901ae0d1c13b837705be014c27f817d05e6361415183c1072e315424689bd13710e5e1e08e83091a26f46ca42df868e0ddc121808901ae014c1dc83d5045a118c17882df1a52135484b42df864e0f042bf8785072e26f41ed848d05bd0f6e6948de4872f34a4837437784ee3a4c623834704ee3a4c79b90990486022406b80530d0e0f541dc847f08e63584178907109ca178c53d81971bce21bc0a5821b0f8a35fa13bc27704850d1e06b8fc685e70224343840513663ac49ae8197159e2302178c3c116a50b7e6948f3484bf3ca49e19062848702dc83b40d784be429413b80d71d02319c02780890d0e0ee430a8243045a118c17840d784be429413b808901ae3a244ea804f0d0e0ee430a8243045a118c0ed909681af097c8528277011219dc06b8a0b24ce18ac693883f054635ec1f642a39e42092600e8e4c81af135412493ad01ad09261218f3481af19dc02786870c2a118c1dc822d24322be434e92671a4e135450583c101ae4a04931898d0a66092206bd267249e013c343861508e60ee411e8a0b0ad21df43b8839913ce494413e8461072e0b2c2e881cd11562c241ef8b7d01ae28da13bcb6d0111097e05b907f016e41d4793825f20e6196c9f9906084bf02dc83a8f270cb64184343867704bd070e02781c3028d099679084e52079092613b906e82ef13947264127878a05d2037c04b078a001c36f833b0e9a05e497f8bab027e100c2c48af706ca116403740bf8742092205bc0b7213d01ee05b80bf137e421c03d83c5054641ac093945d137a4f746f04127816e291c05b82f300f6009667d81790b7200949a940bf84ca02de03d82df016e0d1c18b842300fa19e42328685078a007c01083771cfe13840258b41088e3c846a7814b113a226c45088cd100620ac912805f042a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0412087430c160a4402780688887468c33c846924da4a9403e814f22b110460a7806a87db1a7c04b8bc0830f05ac05283ed008a10440c343f585261d0c6079192830f0fb4052809923460264052816b23320a4c0678743144a03bc8db923f08d2061c03e8ba70c6a257c3fa8c4e87db05ac052809907da0fd40278411a322467414987430af6289491f9287165e498c507915287eb01f4801832718862184416923f252604b45748e16862f1b4426e943c82d74eb41f68317079a02941fa816a87f72d047bb43f5936a46740a08c3920110fb6052809923650f469de8b9319050c5e0528099236621d418b83cd8cfe014c4394317862e19dc02986870786198c5a08f7a876b34ec1d3431780a61a1c1e1915305462d047be40a5814a0c5c044802b09020ed489a84d52272014c43f43b5876a120489f8677085e18ac41f92871af63d621dac87522250c5e04c80a522850bc614a8ee0850705d46d4412b9a4e0366193857f25d2125c13f40638d02090456081130596018a052c12b090202940158099050647ac21782f10cee00ac06c42f1805647c2141c09909020a0c1788c03085e3e9a178c48122f50a0e0298283085e0bc426a842f180621fc7d542f198063eb2141c05307820a0c17884d507822d0443f8f7085e32d047b9428380a61a1c33182498cee45fa11ac677117905962118088828712040444123802a0f2a05cc44722a1026604c82832235026604c9077014a02e4095411d80523cc2052c2f10255026604c80a5023a14a4454411d8132029405cc3d507724eb405c86d50a4e4d343008cef197e0cc43d9877281730ee411e84810b2a1f641dc8235047a014c1ea8685082234ec677819d13ce0cc43cc40a58256026604c83bf08de026405c83bf16a6003c4de804f00fa04740918293014a3b2c7648d9d0afa050c3a18ed31da219043e340a580fa048c14980a51c2e386493687431c3d02968c8807d02460a4c34280a513ba468493687432369029603e82930dc21d0c05281438afa1d2a052d19f0cf20292091c6851eea39547bb857d17da3df443c8742823b0efc5a9804f00fa4b440ec8137023a3b4c2468ec8823b0efc4de8f7b0db6047470b87431c3e31c45f6881b10c615a462e8cbc823b46441df89bd16a63dec0a586db009e1d0c07791ad07ea11a42b48a1b28d2136a04cc0b90d0a050c04c8bb1275a38646da82a31c1902660a180991ec63adc8a58e0d0526011437d89bd189e0ed4077915308d2257a04cc14302ca3dec04c807d053a0c0c11e82151c3a1bec4138c0d039902661498685023a387400480450df626f462783b501de257c18b918d1d9213944068847049225844448819288a0f4406e80990882048c4ac808703fa256a18bc29328060c5a1dac24106e24cda18bc0ef12be0b1e60d8eca82cb0f144de8e1c828705940a191510d0a05ac8ce82a380a61f2a0b5ca0d1765050e0b2814302d6454436780550d0a0a8c03e829d06060d041208235042a10ac30087b3068e1e742b48667039a07440cf883d247e50d48c682491ee90a8e8c88f7b05260f344e3416b83b23dfc8aa91952342139422389c715b227d20b2c16522a22ec4151829123222ec436d80550e860d1c0b542a39762100c8c882a305263dea151c447062e01549af8bb100aa3dec22d8acc82cb100c5d883170db601540a181d9026e3dfc8aa91951da6271c0a5844709be136c2c3816514321af450d874308d246d20a1c68507da0b1c02983b5275a29ec0a18e1910da38320a1c053052a21a445b888902863c447fc8d7b2009050e370850d026e0a541518f6302864532151c6e1026e0a5415193c11eed0fb61e28bb1080626f41fd83ed1caa3adc6548ec887f70fc418343ed9762100c8c882950e861b8443488a507f632a46158f7c817310bc22180b907da00641df89bd029e2ecc70c8d9d00fa385c93682bb1c3d110e21780b907da110c00c814f1766122c247806b2329123e14a86e100aa04540f18a7303a207a40d0887b125220f416584df250e31ec429448b89163b3a246c74313823b42245c0191766053c03e8685091a15f40a783bf16a6006408a806b091649b414889ab236912365d9807d0afa1b8414a8115091701540f18a7303a207a40d08a2d1251110e00c8bb3231a053c02a811500d6078c5858a730e8607443b2919e817302e4217844282af1bec008829d0606055c11e82350e1223ec07844439c3a1bec1f7c1151a76145205cc0b907de10be27a808887df002c5d99190858f0a543a1834726f502e6211812b07da108c05c8eb7229a0b1c08e926d0576454a05cc42301720b1e03e829d060608f4384800b022a34ec31380f081733b3c08e80b9057709040e5813911d21a14a32842f06e24c9c034820d05764b4a05cd1ad00bf045400584470cf211a46158a2911360ff4401923300720f4405c84df058e017a1f6c3ed07de00ac1e28bb102ea385a201c317176201f21f7c31700aa1fbc183800b022a378c5f78ae287db0fbc1f6840304821a1418b80550226287c567842d9ad21d0a201c02b22a200ac3c88307088e100ca3f81528807378c32343fba2a627048aa43f59d9e2fb48d643ef803213e41808b4e87db0f14183817507e1009601283df9002035a1edc02b223505ae015915127963872012c0d7004a035c1e2816b0846) (q (ReplayFast.packedGroup 6 0x358417588e9039a10a45424141866a19f4120833d02261c043c940e78dba0cf4342805b0e920b946c08367120501ee1a7806380f60144745405f86aa3912028c07b1d5a017c03d80e700a2018c0a0872b1d7e2abc0ab807d171e27fc02783871cae36442918e5e82af1cac933924f1dfe0c9c13f82cb11de2b040ab414180a2050436b8323073905060c3807b00c6014402983870282014c3438235112e2abc4318e4b1cca398c72f8ce5064e2bac4328569062d018e0b0805100c605ac1918c8682d70bc40288063190e19f436d83c500f6039c02f818713fe044c1208371080626f40e881e903da0794106824b0c8e08ec5138433057608541b1836b0ad2067c388883d09be206441f923f079e05ac1f587b082af0f144de81ae80c7055c03180e700f6014475f830700be01ec02883c5137a039c0be863b035f06bc77a8edb0a46368a0d7cd1b1b0d05f603d80e70c8e4dec6f1886482d7367c0d78e5682af01ec1a980639762014603d8ead00c627fc03182f100f6039c02f805102ae3ba41e5816b155e1cfc02783e9112e48b472e8b41038618d4584821504cd05ae1e5817d03da23bc557816b009e2d0431a82cb24ce4dec9288d2705220c8410881b1259d05f602783cb07d2225c933922d1a4e2abc0b58b410c6a070c5848215033e07440e581fd0b064b3a0b5ce651cae397c1bf8e6282af09cc0ab817d1dd5055e139868705463972028c05f00f6018c0288303042a0d4c44b8157245a1b3c0cf81d102d627b4215416b853a0c0c13086fb0769055e1818215112e48b40d1819f10ca07440ab92ce80a30fa4028868314922e2c2cf933f093617e41398051275a2f62031c07b00c63ab2034c67b15fd018e03d805f02d6018c12b868100d1095e0c3807d030e1cac1e6406382d601ec33e806905e205ac0c38062826b2f84284406380be19f403d83e90226090456083710e86018c0e881ed041a0b2c149883f250e08540cf88390eea095c367813505e60aec73142578e860a5430580450002095c6d488111ded05ae178807b00be05ac17b807d07960f347758ed920022d0a1e6d2671a4e493c57f8ee51886339492083f91cad0f2e59b93e30cee3b7a17bc2f71dd639c477883270cee499c928925d249e0b2c7768c4311de3964773872d09be18a217bc3c300a61a1c5a082a31cbe39947258677012e499a0b5c07b00be0bdc03e816b1dd10d4e5228edc82d705ac76e42f780f60bc477480530d060f0c1518b411cb90bc6073807b1d7d0a167a9867b1ec109ce1e180511681061e029860a81cf039c0b0c07b1d5904f69e3813c81cf039c4ff818681cf058400783cb00f605840c383bf0e860a14073886484af2ecc1788742830f095c03d8161001e0f2c0c3425782c2003c1e5807b02c2003c12b937124ce497c9278bb3109e3b8212bcedd176208d64498ef8825b1b44096416180f6058477440698c1627fc560811304820b2c0e887430c9e0a440348e5882fb39646078ef082c3017c0b0807b02fa27fc211807d15fe108c3958bcd0e860a5477d417d80be058403d865b02f9061e52288bd1df505f6211807d02d715f45228ae082c301ec43a8edc827b44ac33b91308273275c5c584551492167c34186fb053a0d0460a87bb04ad04d612086850d9e1f245388579096e12542f58d3511a2357c1398738825b0f0c095c67f0c71029614a8ce48143085419089ca81331604949407b803e017e050805f014a3a1404c907f009e182c03d82ff00160e1c5d990750d4e41ca050c05f014a3efc742809920fe414c05082ff0256011430540a180be0294829809920fe3efc742938120e60454050907d027a01ec56081390596215434f89ad084904ae17f8ac1079a0b2c1f69072814b10bc02f80890052120484f405f814a446c052805f1d9d02861a982f717b5025e415924f025501ae1df828480bf02940b5809900d60f140508b41009e01f4096805f15e20c9c33d925d078a2d0402781750016025c8da84fb02a6045416c8ae302c204d204bc3c51682013c0be405f878a05d4712805f236e09041ee80970f8246e204bc8f50c95017e33c88bd00be025a096c3c51682013c8cc812d232605f63408241085904b61938677025a49748ca412d82a6192c2b48aeb15d902861e2812d236619ec0c3829501421d0c11a8f7d09d605f403e8b8f1b96387a0bec67b064e16040be40a1830e0a541e28743046a454c050867b13d601f211ac235030f19ec1e28187171e013c5a9860b07de0fd48da8dcd1c3d0fd633d83c516a60fbc2348c0f254a36d21f7c60b1ec6303c8a941878cf601f41938581099505f6149817d0e8626f470f412da3320fd47ba4097a3720c048ac406b884e0264052816b030e46440358097008a182c8cf8f7717da0fec80186350fea0fba04bd191008a182c2218045137a18d408a83ef044a25040ae406b813202940b581872322109c33d806b1eee11bc70c82c7233e2fb49529003029e4532035c0a502d64644213857b00d61a0412081131582182c0e882cb009e236403e882d064e04b404b869e80d702940b58187232201ac21344438d4e3df2035c0a50d4e387c7be806b086e454a035c00b014a053c035848f2369109e04c80a502d6061c8c88f83088638948d180450c1646dc213926d088201f4255822507dd110e22191b708df) (ReplayFast.packedGroup 6 0x46ca00cc0f9028213e446d932f0976006427c8228803303e40a08645265e08ec297801884df03e4129c02b04e508a622e85d105b1006600c84f9045227c45ba841913a508a620b844f07c1050607c814119d624b414d85a6828303e41148301028108a607c84f9177903e61df8019172203e41148ee9003e28048ce4229853603e43228019003a3b7439582ba831b00843ab4189a27e19dc8a140f9877e03e40298b40829f1a1c27b41338cde12c401f412f846e083a07cc41101f104a601091b681f300641df8b9102524be40e0814f02520efc00c8b9101f2070409989bd000e04541ac818d009e08a480982db05ce2a241d591d124ce349c8ea924125d2137c28982d91ac62152094c0f90252090c1df8019172226f4003818d009e18ac03e923f23e22b7c01082c6825307040948649025e04a413381d70c920efc00c8b9101f207044de8007022a0d640c6804f04520b6c54483ab28c20a449d386e6829f04cc0974129804204cc1df8019172203e44de818d060a1d4c8d540f9804203e41df8019172226f40c68dc081f3008409488f1088203e40c491a30fda053c80241898e4a00741298ed681f304a407c8088825304a400c83bf17220b7c3ab4129826604a40a0c1c1025f01ac00c83bf172205045a08611082e04bc1378b0482530efc00c8b910266099c172812905be46bc33d9371119246940eb8019077e0704114800704de0ff400e8cf11df904a634086d905ba04a403e87190af619ec3f6871b0c56499c92384410b6a12844169287123e27840c492e90ed6144c2a085dd0e721ef43c087df0a410b961df801917224f9416fd411008a0632099c3bf00322e4420d846d02662a6a15dc5371dfd04ce25f870281f31414099942501f10a1e0ce8181160909ce01085ec84cf00641df8b9102f907d632281f50a35099600c8257877e2e42129c019077e0c22125c2450d6908ee00c8451089e2a544cb4233843a0cdc0ce409b8d0a026a10bc34d04a507b66408b2883d319ac03141e5816e0bfa0f1c0090969073e00889348397198403141c3816e41e2028c19900a10096012806281af035c03141b18532152a097c001025d06be3ef8c0a834b17a442a417d82fa3a2a0c3c6d30c822e320bec01d00c6411a0b6c33d114d05ae171873a82af0cbc9a2409b867a026a0a0c3bf00c62d0408a8a9b009e078c20d87fa82531b6427940df890a225204ec29719c901ee3428a5880c704a4031809d133601ec05b80df1d0a3a2474683c10052055c741816b1d0e19e40a0821714f236520a0c67900f605020b5c07b1d1a02dc742807b1d2201ec031834f09aa3a4a0a0cc9f1ccd037e03d80b700c6037c83a907905fe05041b68fbe828301ec9c0814081bf037c1b6806281bf01ec03180df0fd6099206fc07b00c605ac7e480df210e327c1a789be82d701ec03187eb00510586453907a82af01ec05b806302d60eb417f4141a4da41ca073c61108c101ee03d809d88e2018a03dc09d1dd2027403d8063183247ba03dc15700c6037c04e807b237e47ac8f88a3908d208ca04ec0e700c601ec0b0809d02da05f40a08c190af619ec17593f32546398c64c8f0482fb266c4e28bb91e0505b6073816101be018c03d8ee518323b8c031899b06da0f2c0d740e782c2039c0318c191daa027406f807b02da3b5c2bd867b13363b4457593f325460c8472a88a71da5039e031899b01be058403d83cb013a018c0b6868d1532039a0b6cec904b60bac51c8ee31ade08b43698ee109c6090477283cb072e3b7a0b0c01f00c6266c04e80df00c605841a7818702da0bac1b692671ade073c5ed807d1a4e1b4c08a89a3248105860be809d078e018c06f81a523a20bac1b68161147105f604e83c700c6037c0d291d105d60db451c8d6f17b61b4c65681150a2616645a6416d8356061a0a0cc191e11039e16f8f0681bf018c17581cd1472014c9c6836d150a2f6c6bc8428813b027406f817d01ce037c04e806302da050475c81b102ae3b020d8c0630cf211941bf8b671d8e282473641af988201f2073c0df013a039c0bec01f1d75039e06f809d00c605b4073814198323b12073c0631336018c1a78ec71d8219dc62082871cd9037e04e80df003e3ba206fc0e700c630ec560811301be0904340814105ca209c1958657051a299c65285f70c222d642ef40e7801e30ec1df809d00c64cb406f887500fa007c07383cb15fe3b8c6208ee482db007c04e40df85da2bd402d80de82c32f6c0e6807d006a2ad204ec09d02c23b3a073c68501cd058604e816d02c23aec031834f1d8e12049da8eb882db0274031817d1832018c03d8ec11d8e3b1475d867709aa3ae464f836d1cd9039e4ee80e682c31be4031409d813a055e4cd806282533064031409d82ae01ec0b0809d22b2454c8a586a7229902760ab919d02c2055c03d8063030e06ac3159287112e20bc1df800f265a400c03e92e90a264db44de83ad1522027470b8f7502da04a20d5c6770cf6464a0c3d1b723322fb42b4900301da0cec02782eb02f62a140e6416182ae21d48a8415780c605840ab807b00c605f40c3917122da456c8b7898518e211a45f681d1245a076c7fd819f045a0854a214187a3a2061c8b0836d1461061e8bf86a722bd05f6031816ba6da0f4a0b0c7310355055e031938d00a60db41dc83d508fe))) (q (ReplayFast.packedGroup 6 0x4a0a0c1410325004e010801302823dea009c6c7002506e60298b8b1492167c1a0829d0d5a0b5a06fc00d05dd03762c780de80270374009804503ea06e401092f5232906e601a81b903ea03740098021237e0a6c6458201130e464448c90128403011400992f5233107d601a81f50042099a0fac0dd008a004c0dc80210402081c0fa8675000e18c430e4207808a004c97a919c81bb09340a080dd042e06e4286803500420074103826504de1394223845b12e64c3c77d426f82ca4552132c1651c41085e10b8141006a037401081b90a1a116c13284e702ca09cc05c804b001a25cc00341f589ce0a5c93388510fd2493c46e857d03e9085e0108035042d0376010803501ba02248c840dd81ba008401a826782ca46ba103c165234103761038297006a06e432280210036099c273871b003a0a7c13782d519c22a0c430885b1032233c06e86ed057a1bba137c1651d9e46c48d98791009609ba14fc4e7052e225c933924510a21eac43188dd03eb0b440fa827c84cf00d4132c1652339085e0b28e1c840f0084100c03502ca446a0fac2170ddd06e60dc802b01a506e60dc804500260f1400341b9837200ac1e28021003a4c3c76941b983ea0a5c0dc802b0282099414f82070cf20084100915119464022100c02b078a38341008e1f07e213ac3038c3f1c45081e14b802b248a499c16582d5102e008413382ab1906081c8ab429f852e00ac14f867b004245647128ca320210a7e14b8141248a499c16582d5102e493c01082970056099c1558c8319ca4562133c02b040e388a132c01b00560f1412bc021172217b20fac02b03e9094e0448264849b00d404480d28417010442c42018056386c66f8e1e83eb0b7401ac035067a07d4156945e83eb00d436e868503e20cf413381f5036608043ec8d8119fd0806708803483671b7434281f1067a0354146829f03661cda0fac38d00b507c6152935883df067433e82de832700847bd409b80423dd201ac0350326026c15686430da63284a2f833306560674a18875f06fa51c20c9c035055a1b4c321800d1aae0ba40df8221072a067417b83330b521da2054c92d0151019e30685ef0a8a0c1202cc33b183900d6363814100ce24b401a805903e24e6c0c9815503dd07c60338631261d019e36380a9006a0164033815502824e6c0c981ef8c564a1c00e86ab0d7249047724193a0263c34315928703263c7c9c88f1a832713945fd903080cf0ba46ab800d00cd02a618c861d0c6607ba01ac0590282003401a86310c8a24b45c886c71ff6082c8b5801d015100d60068bb3006a187431a89bc806b016418c803504163fec0a0805922d60ba46ab800d003a02a4033c04b00ce355422c40a99d862144729406780962e446aa8635033a0ccc109403580b207d40a08059001a019c12b81f1077e0c641748d57006a358400381ff040a248c12682a5061206741c4810a80cf102c52583e507c61724054403580b2050400681f104a6095c18c82e91aae0c8c03383090d2204641f18417192a00d424a8193175e08040ce82e7051e314c0c6802123a240243d58dc084a70ba46ab800d0db21bfc152819d0666094a191c3bf0ce5095e00682568633355c19d804f163e355418c86330aee08441c78c7d17a6067218cc33b26024bfc3784309a5161e1c97d43058676013c0a240578036015a180c02122790bfe01093e485ef185c2af87b90bf90bc60108f8285db139438d941526e50ba614f8bd2850300847bb425385d20a3a0f8c50b088a0f9a02cc0590373003467d825280b3016432282f70042016400d864518c20a4417681410056402401581b90dbe1c7426f80f91ef64dc440a8b8283731b7c1ce40598056016450e409b843a07c40dc405985fe2ce43428c57067a01643b78001055a0a7c04d838d033a0874106824505e20a0217fc02b00420f140068b910ea200ac1e2800d17220bb4634802b05fe2ecc0158dc085ff111c00e87ed1dad0bde9bf805885e700ac70e42f186960bbc54541ef8086004c496833b1aaa2f3c980946d03de0e240ce42ed878a488c129407780ee04ca15dcc4509f90abe1f392fb08321a8a155cf11040e403a143c01d1cc50966026843e82770f145a081a90a6a096409d885484b306a45028535260a35b2124c467248d08d600b825884172e648af41b7849245ea0a0c141002e0aac0db8547041618bc146828b0656518407f80fb10a9082e00b82ab036e08d20a0c42f028107be10e81bb04c6082a0dbcaa5044624ac316862f036e184c145830d03dd08d62a382e5055d050600b82730282012c12c4141802e09cc11a81410c3908d65738287002e09cc02582e508b20aec5c8863504690b9600b82b1063206f2143c01704e6208c139801715ce42545c88635034908d61098381050d08ce00e8234834b012c22c8147842608cc10741418c6a2e42084c681048a1f440a08b230d610386027817b066e051c09f85c701c216842f4810882b32eac024817911da05640d285a085bf1f3c13342dd8042446a163c01d1a0d027e374809e85772b9c6ab909503390a1e5738d57212a0a1a133ca530f3d09960108dc080330064036826504cd0a6e044911884cb2804132827284df19f4123820f0cfa1b545c2823b94e2297c5344141848a1ada00cc141077e006463f826e8453008407cd1910cf6) (q (ReplayFast.packedGroup 6 0x1d6c24a8d350b55016e3e486d50096091c5b28a710d8601ec3ad816a800703cc33a805b17ba18ec06a800300da099c10c400383d6091c33a80f300b62f140028b650c7603540019047048e0a7485d80a105220a4c3f38f4483d703cc02d867517ba05f4036812281e707ac031405b84fa438c13e904701e61db433a90cd220237d412a833d0dba38242a68ca9065a016c4818f4506160a9c0f7824503ee01941064255a202411c04490bb04aa436a14bc0a1027109f6036817d0096091c960908504cf080482c40f381e618dc4de4255803e0a540508ea081e7011433a80f30a720c0c107941b008a1bec349807b00124b1c08b81f9007a2f6c188861b0d4a099c94685e90c1a0952133c691020a18342f782558f761e52079c0450df61a4c03d81f9001203cca0d8c9081e7506c20e8723008a1bec349807b03f2002418380d5258e09540798117023704dc06b800901ca00dc0be8d0500da514c4b0893d128a1e3c0688f3881e7046c0798761006d095620f850d0a0e2efc08d860d0b96170429f877306821a42021c0c3008205e422580431a0611f40f183bc846300945fb806284530084101420982365182101c02302e508061008021002601b433c817d20ee009c84f42018846008c11441c7804e4e5a0d8c6870f464e5a0d4c019036206a47c8848115523eca0d4c1b1078e102c0d4800f00560f043868007038e12048e388df23bd071e02991d08363102c9d38aab272d06a600981c7155605f2050c54d014214e20bbce9d003e43620bac01320c201b48ac4139803e3a8204ac2470c120252093d0b1216e3ce486081772171048e7508121803e436a070c90d08790146070805d0406014202ed0bb008e099c044404780ba438c09190db00a61a143b68199024243345d890ef024e3d14149880d108e22dc47f8819008e04e48808fdd09ce06c49308438808f2064320804713ae37d47ee926b003e137c75084350545049e067829e8243014c1e18bb121de095c0904123a756017414b90e282432d047a2405da1fe038409390db024601740cc8679084618ac91f812121dd017633c8685098e281427c805c8247048c33c90cd13d243ba093d0ff01c2049c86d85e122090486090891a824f436c8778123932a06a2070c199004a42ec14d8199004a438c0cc802514c20a6c0448199004a440c0cc802501c2436c00f8a331d41017602e8f4105261c14025826e80bb066402e8175008a048c3c7870480bb1194315923f112e218c916881b0332007c6a784310ad233543c7924504fa068c38282cb0642085402e804f009608345ed8bf31c9d03860cc80250536038409390dd21ca433c7a382af1a6637dc15290f0824f18ac943889710c648b409390d7199a33248628f3d0526290c922827d0346095416782d3069221c4435820121b2498c9f9857d0651080686283c5040218cc9e589bd1bd908061008705008a37b2093d2ab119a18ac91f889710c648b409390e30556331c6618f3b0526290c922827d0346095416782d3069221c410482ad0d0a007c86a823106f10ab644b922d03460854431827d0642503451f42ab8c5648fc29882ab0c6a26f493c8d4e855705d4022870505263d04152c3c5137905d66d8829314561c12093c199003e277c2b4812717720dfc0908e9721aa2a9c03e41279e7e34cc86340e18332009414d80e121fe1a1431a8199004a049c86d863503320094155863502ea0a92093c199004a436c26389df24023f5a070c199004a0a6c07082ad21ba439487890cf055e049c6fb42af8c5620fc46b42ad8332009415690d7218a436410081271bd90806315923f1856111c74c82010096437c14a8704855b066401282ad03320094152812721dd0ab686483c50557503c51f42a58332009415285311be20f140058b91142d0a9601290e1078a002c5c8801f1d3503860cc80250536436c263889710c622cc4ef84df0ad2002c08a82d901ee0a441b2924504fa0b2c1908b0510a635444d085f50c2e155c66e849d00723f5c07083130a9d0a8e00782af090e225214dc29b0332009485d41418c82050214fd3811e890a6e0cc802504cf099c14bc68700a64e0438282931e8909e614a890b24b9099e0cc80252176099c0cc802527562ec4877426f803e3a72133c053033200949c08f4504ae283c8664265a18a007c74b42578d0e0a8a126cf470cee3d320b8c6930a7215341128170842f00745198ece83cf079c35941a7834e51ec42b41c7802641c400c81c6840f02e405341f586be082a075c24f0709012613c80490da203ac0bc859309de06ee10d80c71a0505ce0098172825718ec095418d8042387a0bfceab1d4e34cc75240138d8e004a0a8c0211ef1050620283e508160aea097c64303e900d622f83990b0a11da009c0350112004c0a0401b8cf60542009c0350112006c009921d0c6a034e02289d88087010c061849102fd006e069801b0026190c00681f3025e09ca00dc01b004245441038447004203e40099257247a4dcc17684630ad2137c00681f3287a4d6c0c687f9262e05e40dd42079c4a19ec1768e19003a36741e2930e84034dcc26b923c83eb00340fa41bb8c6a220422c401b80360efc12b412f809604bc10e8c63037507d66ab81f3025f012c342812f013f088404f412f825e06fa0f9c1f30565004e36380350112) (ReplayFast.packedGroup 6 0xccc02a805f03da4eaa02ac675007e037c02a403f80a62a5c2c78bc907e601d430f847508760ecc25f84bd007e0cac5458117287e092a03ac053152e065c03a89d28147004c01a805f090209ca04dcb411ca9024e010899880ef2d0418040758dbe0fcc658855b007d017e1188001275600d40008232806b08c401a800100be176c02a8089027a080401081ab2331017e29c804b0cea091c5b2805f167a09ac563405f8a9a0154000804b0cea091c5b2834303020e040138035160a017c03a8093040201dc10c4093804e01d402f80350462024c33d80772081024e013800100ea017c1188077209d01d601a80550462000403a90c30cf642d203ac03500aa0004399867b15b9017e01a8055046200049c582850402026a01ac0550096000433a803507ae351a01ac231000203140498113005604bc06281130056070c04980d500aa012c33a8001052601449d6807505de017c53d8eb1001e06dc81580a302961b4418b84070b1e161416582d505a20b347ae8ca713a600d423b80c7097a02cc22c8237068a288c50d898f031e2882051c00102520a4c6218861031a206464180a2822700044fb80c501263e9c11880c501aa0154089812704ae00040c881b68227014482440d580aa00040c440c58cee01541188001018a014482740c58002012c0108677078619d48d9802b03522d048f881b704b22aa202ac0550786035411880012446189408f802b018a0004089411f80aa0f0c911862500962d0406a823100022db408f812f957e093208fc00100aa0f0c911862504624eac02a83c324462db4312819101aa049c08f8c08824f2db4667411f80aa0f0c911862501aa19d412c8001004203164da91b6814700848da4055814601540978e2b000219ec722405580aa047c051854d065614e4000822b018a09a4093800b08d5049e7c4867b1f5900561d48014823f00048e8811f0cf608c48718027024d047e1188001023e009c88281278042049a097c171001226f406182db022e18dc01b83130515049e00080f8823f012c50780d5046200042ed91db230a047c12184e5004246dc5838e49088e4a642b4857d0d2e405a08fc001005604a206ac0d50cea1e8c33b8689046200048d9811380424eaa06ac689014700048e8401585420822000c01500020f7c03140018002005405181df17c9028e0ee80f30d15005600086c7002901fe0298ac30d6d0056000805b00a601fc4e780a3002a0144014401580fe028c0008053139e016c240853902fa00545d890bb21b63d1451f825704dd0056051800100a60dec18180d5002a114c043898902cd03560008c5100a6273c02d853902fa0deca2c824504722c3c19090bb2202003c14a925910b6497c0d081d1022e29ca051d381000101fe000805307862d040008bb1042a0004619800100b6035403f8481012a31440bb800100b606e424080531cd205f433a80a31c9e3a544328ea3108e49942738a35044d028e089809f0cea1e3c4068847034622dc40c801f1076437c92780a281ab016c619807f090202540be817704ca016c06a8e4f04ae3a5206ac48100b60354089c01f1e79035612b809f803e42ca03fc0d50051016e009807e805300a482440018226027c000805b0366004c0f58ea080b7000402d81138cea000404f80c081e70cc437240c183ba00340f08a030226030402281cb15a6073411e81ff040a067456b836713da1d22060c44d110e245c0e5409f800219d402580c103ba27f411f81b5041e027c5b8865517a50306000805b0a72091c111821d013e0a74097804b0026283c987845b219a18c41e282e50a1a514ca02897280b7004c54940018002016c0608063152503061ef8a9280b7016c000c27d000101961718bda800707643c781268003000c03280010112028485d90e321b60304750804b0a72091c2a68387053a08ec19090ef00fa440c2be851d11f249ec45882cb022a040c4148d0e81830284001800103d5019605090470002022485d8f4521b60a4c14b4001867a1534050832d008a19d475092db0dba0a34185800100ca08e41228a8906ce4bdc07f86ad26220482032c33d0a9a05f4050832d008a19d40328ea10dba0a341488005041a195c10a8cd70456068c136883d247e048464980f30ad20302079c64126a2433423187b121c5019619e832d25b61b74146830b0a9a05b4668824503de0834134806481431764031407785260282001c0f3000601da06ac06d00a101de549805b80da05f405b804b068e0cb404440038cea000c08f800f0c7a2ef4236841b179a1b542e4805b0a9a01dc11c80d50422011422e85b1097e19a425887da81ab08e40ff8c89026607e403d86fb08ba16c430f87670cd101de2a68213041a0114644845d0fb61b04258866880b7000c08f86d5179a106c236863d001e19d419883390f16016c35886c30b62067402281f900ee2fc202dc003023e0cc436d8bcd083618f412281f91175000e33a800300b605f4079806d01aa3a8412a816b14ee07aa12ac0f3067a07ae044812082d708e43e486d5101e1e5c2e2816b15e6295410883a90df6000400292d903d616ac40e86590cba00ec1cd86ae83d7203c2f484d3140a168a0b5c3b71666357a06ac05b0f921b5453886c301aa1e5c109820d06d64d5a06aca710d861f2435b8a5f06620ce419e819d0112)))) (q (q (ReplayFast.packedGroup 6 0x3dc06489f88077214c9dc8854806704541df83c117c22e0430785570aba073c348402f80be0f1409783bf0c6e0f04017839f07420e8c17a803305820afc4298b050a560e4c39d875503f62f82019c02f05ea0e8431b80050c6a00cc01d8391175100ee1df8033078a04bc01783a1074607ec1cf80b302fa017c31b83c10c6218d41e1861302120e54a1b8be101061c549c78509007617040324083873e02cc0be83c31afa0eec01d806580fa02041e083c301de0f1457d92b712f100ce31a802f0066184a01dc00502f60cdc09f4033816600bc17a803b00be00cc1e283bf0c6e002408a80f701e2316c0af403b8c6e18c43aa8394805f001431a8009005e00ec032808501062d940ce4085805e001431a820f042a0a44063408385c6045c0c493fa80cb00bc002863500ca083a040c0010782075418040658076017c00480650102020c29d852b030a021408b8225033902161e2812f077e0f045d0810305c607ea041c63701061a44082860f0bf62c9a041c3c301660f141b7807d02fa18dc08b8115095e0674969873d06d20d7407d8125003a2192040c065042a00ec05983c5025e0efc31b83c1000a0f0c0048081033a07ec1b4835d027e1bf40a285a10c2e1dac5d080fb01fa1cf2040c3bf0c6e0f0400482e3022e062439e852b17420744000825d02f9019601d83bf0c6e0f040048225033a0b8c08b81890e7a17cc081852b030a01945d0403b8166017c1e283bf0c6e18c400483ab0762032404080830f6e09a401b803b022a4a4415f80551aed020e01780050c6a083a040c0c9005e02cc1df8637000a18d41e18009010609a40fb8271010a02042e884570c22187c25984bb0ffa1acc01c87d70e7603fc39c40838756017c00480c9006e0ec408a82c100be00ce1df83c50a1a05f40b883bf078a0f040108776805f0efc00283c3001200bc064826104c600ec0428133010100be01980b302fa017c1e2812f078200141e18009033a055c112934500fa0dbc190835f06b60204041808712c6036c4a3802f127e057401080d11ef5021e00080b3078a0efc1e192b724ba007406a4083878a04bc0ce8225001200149a2835f010e0d6c1b083bf0c6e0f0431880830e2a264ca1b86c50b9204d2041c19d268a0d841ad870e80cb0ec41e283bf0c6e18c418984e90fca1c3c2e58990806718dc004818905c61cf429580b30e762e8c1e2812f076209443528117020601942f982fb0e32017c1e08631010605dc0a481310b8a17040194083878a0ec408b80b302fa017c1df83c1000a002409b8039006e07e4189929108422c743f2849f010a020c4c881fd09d20eec0b8802118da16b40ec896712be24ec4b1895b12d2154c2eb8779069a1b8c0d74137822e0bec02f8637078218c400280090196086c0ad814503fa021c2e485cf00670b649818137063e00cc01081d912ba259c192896483130efc1e0831b063a1d743ad8ba083030c6c18e80e4829300140bb815b029105de1e286370786168450985e90e8105c6484896082d7001431a800908b208940fa821081b7258c4a7819b12a9017e09e863701b6017c16d816b0515036e31b80050c6a05c4147828d05ce036c1084171827a001431a800906660cac0ce80c9043e25ec10781151a21048675083c5025e0f04090416d82da0c3c18680e482db0e0400482c5033a0d74105416b862a0c4c0724155800a05520b3c00115fd05561c4838b015d031e063817c82970854063413d8c6e18d4279413389762242097c631122a035a094c0012555049e92f812380024dc208fc4e512920432089c943021b000431540f9800249d2075c0010d31018e339806281bf00040ea40c5818a3a840318b4b018a0bac75040c58042031206ec1cb058503560008ec301aa3b4c0158eed0c5620fc94380dd1dc235ec02994111cc1037600080d51da600ac06e8ea3016618ac91f8f071d863bb41e0857b27e650d41418e6081bb037c06e8da881bf000406a8ed300563bb403183c112ee24147708c9f1cf103760008ec301aa3b4c0158eed01ba000406a8ed300c63b0c6478a7900a63b8206ec6a10e9d035606a80211d46285403140d581aa02cc3428ea30183030403140d580023c1406a8eed1d863c1c0108ea300c60374780837f1dc20f0c02988b316061aaa06eca6500c5035600083e91d8603540098ea303c214040068ef714060ffc92d84df09b214949078ba081ab018c39740c780024a72062c02b1d9d02ce009810c8147078494140a18706098c128408da1c2004c03690808117484418f407581d60d0a02ac55d0a1100d6009806d149e05f2000c03500020154871802100e901fe07b8365269d000603a8055000219ec9f34075800200d407c8075000200d48e880270cf601540aa90e280eb000401a91d101f201540e3910480bf0e8416d81170c0501561188035000247442ec872b00aa356400f80f90116199202ac001006a182c8e84035a75a015401a80a300024eac24080950245015601a805301ae07842268887001a06f40e5830b047e072201ac075006a028c33a800100aa037402f802b024501d605186750002015406e805f0056037c091405f80a602840468241094a352c03f8d0d18ca0b843ea405580aa028c02980010cea017c9d581e1089a2eec0068887117e072c0da86050685015605180011792) (q (ReplayFast.packedGroup 6 0x10e01790e31be63d0c822844700721fdc4039101244a012403e4009811e438c04f80090086014403e818b220a293c09c4051803e01bc75040438056027c02140098056027c01d80510272012c04790e30dbe00246fb80c7141e433a04fc3c5013b007c9878ea0811f4e04097805301ae1a1c04e809f08f20f645e48569064216fc88293ad03a604fc068910315d604340478df681a33f7c5758fe2813f04bc06b802b0d8e010c04ed381025e014c06b85bf220a04b45658155013a055406b812d0c5e1b1c9c0812f00a600ac34380d1028a3364750809f0002007c079409f8056027a0aac0d70d8e00fa096c6c701ae04b401fd3ad0d0e189401f412d82aa035c9c0812f00a616fc882812d013b4404039924f1e8a3f7404e90ba82ab04bc1eb8ea1003e04bc06b81498056436a0a3c053070d04ae149812a81af035c09790ee828b04bc0be8cd9007504fe7a58aeb1e8d04be363823081af04bc26386c701ad04be0919233025e04349438d7b053d04be43a90cc821315fc0844047808e00ea069c4c70332034a095c68700a60002069c0d70085011e13a8046816b051c02780b481a30f0c09540b381660bfa054c00d03e501061e2812e805307a45444025804a16da004c01f001201047504011a19a02a425690cd015203448719239004e00a400880cf1ba503465b680a982fa034c05486c721c502a6750816501521e3488083c101a24e446fd8dc907e24c6c9368df681a705f41e080d2826f076c9a58aea826b41d400990d880c3018409141338f4e048a098c17d004e0d5a092c17d004e097a090c17d012a0792084c109252502d611080b482370a5406541198526020a087c09300f9042e009807c821320a4032410588c20382073c45f28a2170c07340fda0aa059482940fb87824aba07cc01300320b2207bc36306b626da079cf3d052642ca068c4e301a103c6271808481df0a74123805081cb059c871400180021c12071c00104f1036e000824881ab00047ed40d18002372a067c00114f1032e00082888193000492d40c780024f2a061c001286902de00092a4816300041d240af8002478a049c001193d023600092a2810f0004428408580024dca041c00124890206000924680f7000491e407580022ad2039c00124cd0196000921880bf000434e405d800249ca001c003137901560008662807b000c5d340398002225a01bc001110900ce07c8bc6805f000c91140098012001600380038c6a18c430e802f078a04bc090800300be00e2001c02f00be0f14097800500ca05f4001805d0df61a4c03d400380ca05f4017805f0012000c03a80508007045c032817d078a0efc0048003061a0c44185803d006e015404080cf00661d1c0788649083e173403985070dc2020c042819b12ce043c49d4085926e043c4a840839272043c4ab4081801200f41e283bf0c620204286855d1a9902060048037019600bc02f83c5025e0efc31b86310e26514c08d8961129a066c4a94055801200dc065803d00be0f141df86370c62001418183410fca1d840a2858d00aa1c4c08d4003822e0ec41d0802f00be0f1409783bf0782002408381031342267430b85590aaa061424e81cf09d207e418994530006258203ac63705c6062441a406580ea045c0324075800a18d40b5840f11690196017805f078a04bc1e0800501ca0cfc0408c63116a0b8c47280830087017401dc0b7207d00be02f83c1005e00ec01c806d20a602dc2a6869301e605b408b81810102281c041403980ea091c0b58039022e020201dc02f00be00ec03280430073030c31b800900ea05ac1718117031200e443b873a80eb030c0028635245e194c057404380ca00ec01780c300be001402185390a9a089403a40438a2e010a032c06500da00ec01783c10786145c021808480cb01b41e083c300ca021605b820306ed019601d802f00ca038c2b18a0680cb00ec03282f5005e00142d280c30a7603fc08080e5015e06ec13181e302da203a032c06d007600bc06183c1000a002403280850a56020c29d8117022a03f405781bb049e1e240f1819d0f6a2342041c0e501060cfa042c06d016e05ca041c3bf0c6e0f043e484c118261cea032c8530b66079201dc02f0186017c1e2812f07820f0c01d8081022e0464032808302f22684042808700da0234839908b0a3a0b544b5408780020f141e1807d010e0ebc8e24087810e0f0c03e80931f1e4784379908a81270f0c1e2836f07820b544b5896d0a3a400a043c3c5077e0f041e190632296456c8b2806d0a3a0dbc7fd8980810b05e41148001078601f41e283c106de02147e0896d05aa41f457f9096810b00041e183c506de0f04010900312da0b540ea8f8081070f141e080050162042c2f8853e8103030c1e2812f01ca0cfc01c928d020e344c032c15505f100e60028183007100ee06183c5025e0f04002811501ca0cfc01d8557134214fc01cc97f016100be02f802f016600e400e83c507820f0c7548ea71d563ad44e28eb2807300bc1e080930002020402f802f00ca0454002863500120b549399245032a0c8414883fd0fca03c401c8073042102061df83c1058d0196032801d1d6600041e283bf078205fc7284065810205f2019c05f078a04bc0048115006600ec032899d24fe0c3401c80c903f501961e2812f0782002494687870072) (ReplayFast.packedGroup 6 0xb40188fa11f4a3e8c0398d27006e3c5419d8079008900de2bf93d3026e3de423183d480630014009811d004600b4018806515f24acc01b803d0086011419080471e3a392c3df8041174a08bc231805e808f15fc5728286808b001400981c1161e129413082510fba3082021c0050d0e00f40398d270f465024007804127aa49042bf93d315d63d8c4d183210da6308a020c821000900f6002806d0d0e00ee00e80211cca1e8c7c14037a64a1a1c2bb8261000a004c0e0803680630014009811d00da008c016868703823ecc7d880731a4e00c478c93250aee098401bc079000613fc1154031a7a64ba44268f7c805b0034016800504b60542016c0050026047403682fc8047007c0048f85000a1a1c00e8e590f460a0200fc009001a001400f8f93006e0a0200fc01f001a0014009811d005a00ec01e80731a4e010c01180411e9e00c47ab4043800a003400f802d0026047401d803d00423d8c2f28f78808300b40028013023a003400f800907d200f42bd8065113e2cbc01d80411ca6175472d4041800a01b421180130126014403e403d807600140368fa51ee61054178403b800a01b401d8fb717723e0c00180cf1b8900ee032889f0af62cbc061803b1cc600bc6e1403b80ca227c2bd80c3165e01cc693837f007636d45908dba8077011401784a8805b0014009811d00da00347d08fb3005a3c2c7be402d803e3ec40028013023a01b44e28fb2803f00140168abf005a00ec7b6801f00123e5c2bd800d1f421b240018faf17c636fa01dc00d005a3e8400b84151ef900b60028021001200340168f931eee00de20a80031ece033c6dc402d800a007c211800d002615ec032889f165e00b47bc8e5b012605a403e402d803e17940164031881235d2016c01f00e6349c0168b211ec500b600f857b00ca227c59780c3005a39540178db4805b3c2c00fc009001a0014009811d00da3e947ce80171f0610547b981130ba63ed200bc0210009004600e80c4801b00140108f7b000a004c08e81d700da048c92f81a10522003400e819f042a00241a88011264a2c3c5b683211cbe39947318e4b15de3962008c005002604740eb812324be0684148800d003a067c10a80090c920044319874d1f1201f40498f94802301640088e4b1cb2024c72b401186a2012c91c940d041e0dcc05f82db022e007c081802d015a0fda006c0050026047403681d70246497c0cf82150252210c00e800d01121a1ca2c8b0f176608b419081c5059625bc0088f611ca23d6c7af80f511a900460948843003a075c67487a31cc500360c9800480130014010802b1ef50016008800d0012001458681dd002e08841d34017801200440ee800d000a2c3400b81bf05720e9a006c00d0021007e0458106800b005c00280110012220c02089bd261e028c5dd80dc802f002400b863113fa018a00bc0110c7e190c00489fd0c8a18bc316800503ba023c022804f002e090411e81ff003e00dc0f481e115ae03045a58291059603fc01d89ed0062020c8098e011ea6449c896910f07a244ba01dc55b10f900c60418030806f002400b823d003e023c044401f8c5e002400881dd190207c40ce401780222b4c00440058022005c00f80450009007e0048011003e013c01b8623113208f405a8635160500de00f8011009e08d200fc0090022007c01b822115ad00de0088017003e00dc00481dd074d00de1d48208803f002400881dd05620adc00f819c806335740408d8f256e3fda00fc3750011004611880098022007c7508009006e00c4024808f21c6010c81d803d0075010e04790e30022007c7508009006e01241f48047165600ee1e4910480130024054800d006e013c008801f000e3a8431a81a502f2220201bcfdd0092023c01b403180121e3401880090092023c871803b14ee0cec88288a7013e433201dc0490022023c871807d003e3a845278069220900c6024808f0012015c018807d006f03940084031806e002402b86d300220fa419d874d15724bfc154803b08b2010ca214009801200c4877403781323a82018c09d006200dc008808f21c6059c7dc4037a20202ac01b409d81a20efc0088031013a02c2068d101006f004401b90cc816325d40be40ab877e027400840318332004404790e30062059c03e4031806229dc04c80ef1d41026600f8010807b29dc00883e91656034a018c08f21c644142bd910100622f8c0018df48063023c871857b0332004406d81671d4201f44ba90cc8023004404790e3009200c403e809321b500c604790db0112023c8718031219a0cec53b9105013200f493c409fa7e63d1204cc08f21c601242bd80ab016244044538f44806300c486d40518676058a008d0db0022012600490ee80230664500801080870a440a54009829204e41e2809d001214e410a804b00860f145a08a0f1e7640f402880492201014609393148093010c0258a0f207a0f145a08f3b001215341908681011e438c0249105149e01548584049805e37ac086882d013201247e94043803e3a8402583870012007c750854d0a720d741238681078a023c8718043076e4404028930f005e079c6d88463016d014601c922d042a13ac98a80510109010e00f8ea1005e043441f808f21c6010c1ff8c271be9010e004801f1d4214e410a83c5011e4c3c0214051811e438c93c8223208d))) (q (ReplayFast.packedGroup 6 0x20fc916801b231a111c61380b70186037c04285490bae128c2b688c3118e22e438b84ed052a49dc200401b802200140e081350786014c09583fa800300140128031000237041e18053025601da000c031004a012c000801f00450006025803100560094086928700361c640058b41281218d470b8d1d1a32000414889e509be13342678085019216bc2b984490a861482018c02b000a0094032889f003615ec00e93f30e36030c04684df1b3a36d471086cd009601cc5a082b50c6a18c400080af05220c8438a821304220dac22c402b800a00940368e25003a3b5c0159199088e021406f80cb09be13c47c14025800a004c012907f0452016c8394025802200140098dd702fa012c21b9073078600fa00dc275000a004c0228229006205f46eb907f088e02f4289801b004a228404b8fbe80630014022822900ca227c00e804700623b5c01d8d9c808f46ec711803b8af6030a018c011000a019444f8045045200c402e803b0642153400480471c4a030c0ac935a808f00140869287008a00c413a801324960c9c2898025021501160088031000a004c8cb907305aa01b48cc811900ba3dd400e8321064e3b240ac90128063004400280130786014c018803f96820482018c3c300a604ac018802d013500be008914d007e00140ba802f1c1a007475b801f040e452a017c02f0ea2001201fc03f2702452a01fc011229a00140ba857b007e02e403d4041805e00ac020802100960114021c0110086400c032889f01863872022c013065a01b407e40438086448c21b8dfe808700f427293f3282a0212020c021223200d40869287008200f419d882524c50106008810d250e4664801901324c649047ba808d09be002c2419194807b012c19d854d001204f45a0402d9682007e008801e8057004402683c31682007e04a800c802300140108005007a01b400f8423002600ac008802d008600640208f8300e6493c052891a808700b400f802b00863d8c0228f7f0da2031c0018db4808b0044002811b0079010e01e80110086046c00240438056001401e806d0086007c2118013078a45548dc800316823884027859100f9010e0a984fb070e000c08a800b05b2013c03f4041805600649688f7e805b00f4008829301960012008c3db002200b40024011800a004c00f8423002201f436f803d00da00ac02081750006031c7124041803e00ac3f68041017200fa020c01f0dbe031c00182f2802300140378010807f000c706403d800a0084002801304ed00ee16a8118805b0f14007802c803f0014010802b003e4642016cb910021007e002801f0026051c01f800c803f00ac00f9119000a004c83983c5005a465c16a81191eea002c5c88252805b007c0159119000a004c839806d233200e4431813b005a3dd40278c4300f900b600f802b223200140099073078a2d04011cf7527de015200fc01f028e003200fc005004600b400e801e805b0014009802302fa014c343802b078a2d0402a83008047001402d80130a72153412383d709120d74917852c803f00ac0628ea6801b0014009802d16da05f4006802d16da001400e8ef8801b008c01693ad000a004c0e0868716da13fc0a7800900760f0c01c803d28b22c3c116801f0666003200fc039109248b436991a7003e0b2c14582910342075c95f401f803a07140eb8e72801b00140e0802d275a1a1c011802b00b62db400483c3007613fc009814f007200f4a2c8251076221d400f86191aca2c3c050822d008a118c00680410c8e03ec0214045800a016c0738894808740c40ed902e80832e7c2098671094e069a01ed22d042a4c540cf81d7003a39cc3d78efa807700b45b6802d007601ac20280530d0e00c40cb8141005a002477d89db00c100ee9d68023005a2db401d802b001200c401e86d3021a3bec9438b2d1dd100f65b6802b18460c84086883f250e3ba40848d7b1b3500ee002802d00b606c2016c009002e008c016800500b646b48d9803b07b22f242b4832115d6074c8d8403ba33a043441f92871af61f4a016c0050012008c00b801d005900de3ee8250805b014c09180731a4e48cc0628ecb1af6283c75b4023804600b47568031803a0012016c02300120014009812b02f9008e00b80050012004c0118b6d03c9008e34387a30256446a00fc0530d0e001402d80e1020a12cc073933e801b001400981c10592335c1d8825128b1002600f8f8900460024006802d006200dc7ab814d0d0e0f0c40580531e9e339c0754037800a00c40168687001a004c08e8037003a396c3d18150806f1a1c1e1880b0246497c002868700a6004c0718001003a3bec3d18518806300b43438023000a004c08e8031006e3ec47ad802105aa3df4041801d0f46202201bc00500da01940398829249e349c01b803d00763c7406c8f5e807700dc00280731a4e0194959868700761e8c1ea8463026e076c2bf822f1c9500ee020857f27a62edc5724037800a01cc483806515f21a1c02180370075010e3438005003a398c3d193d4806f014c1e18005006e010c16a8e51045e02ec0ed87a51ea1010e0b7801d25c2213404d4037805e05e4029868711022c541908aeb0ad22f6421e4031800a004c08e806d005a00347d08fa51f463d5c03982d5249e09fc00e92e1064e396c2898003004a3c52016c023001a0014009811d00da) (q (ReplayFast.packedGroup 5 0xd400c833b02b1000e0118007000a00d40058013024a002400a80030532021c099857b15f9000e0058007000a008c01a8003276a4622001c0150012002c00380050026008c09286d3276a000a00cc023000a004c08740038022001c00280350016004c8c2917903ae31c4099882f0522000c146874d1c2a0c8403e8ffb25250056004800b000e00140118035002a2e7c28980331e16462200ac023000a004c007810f0da648e4002801306761d3497f82a908b2510c0388b44801f0014003800b182e0014009800f0046006c00c80032822005200dc0050026013c00cc07d0126008a007c011000e008c002803500164d04289800f003211ec1fb84c3021a4a1c268844b1ff500660088023000e0014009800b001e0f0430c9341006a18442d0801900fa007475c840d00e9006600281c1009e4cb4076830502024c04998863301ee03a40d68058801f11cc1ea40078046001c0074015801a001400981c1067600ac00a80f709322c549888101260218cc02c857704c200da00ac0050382013c19d802b01ee019c58a400f800a006400683c1001e102c5c88110800f001401183c1006a009c0c3880516e6003c205806b189a001c1fb80150036230406684c50746096c375401b80d618bc00285bd14ea1f6c08b80ff01f20a2a00ac00f0782001c626806b100a18bc20a8027000a004c0e08239040a29bc97f80908017009400280210002002c00a802700960f045a08009023e001401080010016033c00880031c610056008800500420004001801d021a005406a8da0802b4a1c00280210002000c00e8035192e03546d6400b8022001401080010006007400f8013005e00e476c80310246395c92f941100162cfc08a804f002a3b6c014801b24ed00e600280210002009c02583c11682002400f8031002246fa018c0050042047c000402f87820014009817d281e04c200fc005003e00b60299411001b1204006402b809e001400981c126621d34471863300b21f8c2bb4025804a005c0008089085e0032012c1430047005c000401f8042000200dc3ab142100060028217000600bc00d8e1d0002007c0118005009e0434020883f250e35ec13d83008047007c00080050026008c0be905320e60cec223854d01e205840f24023800200140368065113e008c88c803b2245008e00f8005000200940028447014e021405984e50079007e0088001000a007c011806d2006019444f80c3004b01046e04023803e0004002801302fa414c83980350085007e02983c3000a043441f92871af600b403b401b80224672000c011000a070400081351a4a348470c806d234601940868039113e) (ReplayFast.packedGroup 2 0x28003002e10bc0004005800600140108001001a0222001c10d250e002401180030902009c0038005006a002c00e81c7192e3ae2004c011000a008c0018027000e0022001c011000e000c005916a8013002c4934003804600b4003800b22be003c0018011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41641 : (runProg 6 (evenMask 217) (s41641,get4 s41641 0) p41641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h73 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41641 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7452,(R u65 Z20 65)⟩,⟨(R u85 Z1076 85),Z5083,Z7839,(R u85 Z1076 85)⟩,⟨(R Z1843 u4 4),Z5872,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2461 48),Z6984,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z294,Z3633,Z7539,Z294⟩,⟨Z1281,Z5259,Z1281,Z1281⟩,⟨Z2015,(R (R Z6214 u54 54) u118 118),Z2015,Z2015⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7084,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3850,(R (R Z7624 u54 54) u118 118),(R u75 Z557 75)⟩,⟨(R u32 Z1425 32),Z5508,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2179,Z6534,Z2179,Z2179⟩,⟨Z2987,Z7167,Z2987,Z2987⟩⟩,⟨⟨(R u75 Z767 75),Z4676,Z7763,(R u75 Z767 75)⟩,⟨(R u96 Z1599 96),Z5740,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2315,(R (R Z6684 u54 54) u118 118),Z2315,Z2315⟩,⟨(R Z3126 u57 57),Z7263,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3436,Z7473,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u85 Z1126 85),Z5123,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1865,Z6066,Z1865,Z1865⟩,⟨(R u112 Z2482 112),Z7006,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z330,Z3666,(R (R Z7558 u54 54) u118 118),Z330⟩,⟨Z1336,Z5298,Z1336,Z1336⟩,⟨(R u48 Z2032 48),Z6328,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2817,(R (R Z7102 u54 54) u118 118),Z2817,Z2817⟩⟩,⟨⟨Z622,Z3871,Z7703,Z622⟩,⟨Z1466,Z5597,Z1466,Z1466⟩,⟨(R Z2214 u11 11),Z6573,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3018,Z7202,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4774,Z7779,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5778,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,Z6894,Z2342,Z2342⟩,⟨Z3158,Z7279,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3498,Z7493,(R u65 Z221 65)⟩,⟨(R u85 Z1187 85),Z5156,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u113 Z2556 113),(R (R Z7028 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3756,Z7586,(R Z379 u4 4)⟩,⟨Z1355,Z5370,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6408,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,Z7133,Z2872,Z2872⟩⟩,⟨⟨(R Z666 u73 73),Z4124,(R (R Z7724 u54 54) u118 118),(R Z666 u73 73)⟩,⟨(R u85 Z1512 85),Z5662,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2243 48),Z6605,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3051 u115 115),Z7220,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z936,Z4882,Z7799,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5825,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z6914,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3228,Z7403,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3560,Z7522,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1229 96),Z5198,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1976 u118 118),Z6178,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2671,Z7050,Z2671,Z2671⟩⟩,⟨⟨Z497,Z3799,Z7605,Z497⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨Z2140,Z6436,Z2140,Z2140⟩,⟨Z2946,Z7149,Z2946,Z2946⟩⟩,⟨⟨Z716,Z4444,Z7744,Z716⟩,⟨(R u96 Z1549 96),Z5703,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),Z6640,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3094,Z7247,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z1018 68),Z5057,Z7817,(R u68 Z1018 68)⟩,⟨Z1760,Z5852,Z1760,Z1760⟩,⟨(R u48 Z2408 48),Z6955,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7420,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3392,(R (R Z7456 u54 54) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u85 Z1088 85),Z5101,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z1847,Z5930,Z1847,Z1847⟩,⟨(R u48 Z2467 48),Z6989,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z299,Z3641,Z7543,Z299⟩,⟨(R Z1302 u81 81),Z5263,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2019,Z6224,Z2019,Z2019⟩,⟨Z2787,Z7088,Z2787,Z2787⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3856,Z7631,(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1432 32),Z5540,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2184,Z6548,Z2184,Z2184⟩,⟨Z2991,Z7172,Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4741,Z7767,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5744,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2328,Z6696,Z2328,Z2328⟩,⟨Z3139,(R (R Z7267 u54 54) u118 118),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3445,Z7478,(R u68 Z181 68)⟩,⟨Z1138,Z5137,Z1138,Z1138⟩,⟨Z1879,Z6092,Z1879,Z1879⟩,⟨(R u112 Z2487 112),Z7010,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z3675,Z7562,Z341⟩,⟨Z1340,Z5306,Z1340,Z1340⟩,⟨(R u48 Z2041 48),Z6336,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2827,Z7120,Z2827,Z2827⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3877,(R (R Z7707 u54 54) u118 118),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1490 u21 21),Z5622,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u75 Z2224 75),Z6580,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7207,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z922,Z4803,Z7785,Z922⟩,⟨(R u96 Z1648 96),Z5787,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2346,Z6898,Z2346,Z2346⟩,⟨(R Z3180 u54 54),(R (R Z7284 u54 54) u118 118),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3506,Z7497,(R u65 Z231 65)⟩,⟨Z1191,Z5173,Z1191,Z1191⟩,⟨Z1937,Z6140,Z1937,Z1937⟩,⟨Z2628,Z7033,Z2628,Z2628⟩⟩,⟨⟨(R u68 Z391 68),Z3761,Z7590,(R u68 Z391 68)⟩,⟨Z1359,Z5381,Z1359,Z1359⟩,⟨Z2084,Z6413,Z2084,Z2084⟩,⟨Z2891,Z7137,Z2891,Z2891⟩⟩,⟨⟨Z671,Z4212,Z7729,Z671⟩,⟨(R u32 Z1521 32),Z5677,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),(R (R Z6610 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3067,Z7224,Z3067,Z3067⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4910,(R (R Z7803 u54 54) u118 118),(R (R Z984 u81 81) u115 115)⟩,⟨Z1723,Z5829,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z6933,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3248,Z7407,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z281,Z3572,(R (R Z7526 u54 54) u118 118),Z281⟩,⟨(R u96 Z1238 96),Z5224,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z6190,Z1993,Z1993⟩,⟨(R Z2675 u115 115),Z7069,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z502,Z3823,Z7610,Z502⟩,⟨Z1399,Z5416,Z1399,Z1399⟩,⟨Z2153,Z6444,Z2153,Z2153⟩,⟨Z2965,(R (R Z7153 u54 54) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z721,Z4464,Z7748,Z721⟩,⟨(R u96 Z1559 96),Z5707,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z6648,Z2295,Z2295⟩,⟨Z3103,Z7251,Z3103,Z3103⟩⟩,⟨⟨(R u68 Z1023 68),Z5061,Z7822,(R u68 Z1023 68)⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R u112 Z2428 112),Z6960,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7435,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3397,Z7460,(R u65 Z66 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5106,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u68 Z1853 68),Z6034,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2474 112),(R (R Z6996 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3652,(R (R Z7547 u54 54) u118 118),Z308⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨Z2023,Z6294,Z2023,Z2023⟩,⟨Z2795,Z7093,Z2795,Z2795⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3861,Z7690,(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1446 96),Z5561,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2188,Z6557,Z2188,Z2188⟩,⟨Z2995,Z7193,Z2995,Z2995⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4757,(R (R Z7771 u54 54) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5760,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,Z6884,Z2333,Z2333⟩,⟨Z3147,Z7271,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3452,(R (R Z7482 u54 54) u118 118),(R u68 Z185 68)⟩,⟨(R Z1169 u21 21),Z5143,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6112,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2509 113),(R (R Z7017 u54 54) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3701,Z7578,(R Z348 u67 67)⟩,⟨Z1347,Z5351,Z1347,Z1347⟩,⟨(R u48 Z2050 48),Z6346,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2835 u115 115),Z7125,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z648,Z3881,Z7711,Z648⟩,⟨(R u85 Z1501 85),Z5636,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2229,Z6588,Z2229,Z2229⟩,⟨Z3037,Z7211,Z3037,Z3037⟩⟩,⟨⟨Z926,Z4821,(R (R Z7789 u54 54) u118 118),Z926⟩,⟨(R u96 Z1652 96),Z5812,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6904,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3190,Z7288,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3515,Z7512,(R u65 Z238 65)⟩,⟨Z1199,Z5183,Z1199,Z1199⟩,⟨Z1955,(R (R Z6150 u54 54) u118 118),Z1955,Z1955⟩,⟨Z2648,Z7042,Z2648,Z2648⟩⟩,⟨⟨Z471,Z3765,Z7594,Z471⟩,⟨Z1371,Z5391,Z1371,Z1371⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6418,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z7141,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z679,Z4304,(R (R Z7736 u54 54) u118 118),Z679⟩,⟨(R u32 Z1531 32),Z5686,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2260 48),Z6622,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3077,Z7239,Z3077,Z3077⟩⟩,⟨⟨Z989,Z4927,(R (R Z7808 u54 54) u118 118),Z989⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5833,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z6944,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3255,Z7412,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z285,Z3614,Z7530,Z285⟩,⟨(R u96 Z1245 96),Z5240,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2002,Z6196,Z2002,Z2002⟩,⟨(R Z2679 u115 115),Z7075,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z506 u73 73),Z3829,Z7614,(R Z506 u73 73)⟩,⟨(R u75 Z1403 75),Z5459,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2166,Z6504,Z2166,Z2166⟩,⟨Z2973,Z7157,Z2973,Z2973⟩⟩,⟨⟨Z739,Z4536,Z7753,Z739⟩,⟨(R u32 Z1574 32),Z5720,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,Z6660,Z2306,Z2306⟩,⟨Z3108,Z7255,Z3108,Z3108⟩⟩,⟨⟨Z1028,Z5066,(R (R Z7826 u54 54) u118 118),Z1028⟩,⟨(R (R Z1786 u33 33) u51 51),Z5862,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z6964,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3322,Z7440,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3418,Z7468,(R u65 Z70 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5118,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u68 Z1859 68),Z6050,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2478 112),Z7002,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u3 Z319 3),Z3660,Z7551,(R u3 Z319 3)⟩,⟨Z1327,Z5280,Z1327,Z1327⟩,⟨Z2027,Z6310,Z2027,Z2027⟩,⟨Z2802,Z7098,Z2802,Z2802⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z3866,Z7697,(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1456 96),Z5573,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2200,Z6569,Z2200,Z2200⟩,⟨Z2999,Z7198,Z2999,Z2999⟩⟩,⟨⟨Z883,Z4763,Z7775,Z883⟩,⟨(R u32 Z1631 32),Z5770,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2338,Z6890,Z2338,Z2338⟩,⟨Z3154,Z7275,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3489,Z7488,(R u68 (R Z189 u67 67) 68)⟩,⟨(R u85 Z1178 85),Z5147,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1919,Z6128,Z1919,Z1919⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z7022 u54 54) u118 118),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z353,Z3708,Z7582,Z353⟩,⟨Z1351,Z5362,Z1351,Z1351⟩,⟨(R u112 Z2065 112),Z6390,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2862 u54 54),Z7129,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z658,Z4064,Z7716,Z658⟩,⟨(R u85 Z1507 85),Z5649,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u75 Z2233 75),Z6598,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3046 u115 115),Z7216,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z931 u81 81),Z4865,Z7795,(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z5816,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6910,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3208 u118 118),Z7398,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z262,Z3536,(R (R Z7517 u54 54) u118 118),Z262⟩,⟨(R u32 Z1216 32),Z5189,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1972,Z6164,Z1972,Z1972⟩,⟨Z2665,Z7046,Z2665,Z2665⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3773,Z7598,(R (R Z480 u2 2) u9 9)⟩,⟨Z1388,Z5396,Z1388,Z1388⟩,⟨(R Z2133 u73 73),Z6428,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2934 113),Z7145,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z704,Z4372,Z7740,Z704⟩,⟨(R u32 Z1535 32),Z5696,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2274 112),Z6632,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3086,(R (R Z7243 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z1014 u4 4),Z5001,Z7813,(R Z1014 u4 4)⟩,⟨Z1752,Z5846,Z1752,Z1752⟩,⟨(R u48 Z2404 48),Z6951,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3262,Z7416,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z290,Z3618,Z7535,Z290⟩,⟨(R (R Z1275 u9 9) u17 17),Z5253,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2009,Z6205,Z2009,Z2009⟩,⟨(R u49 Z2693 49),Z7079,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z510 u73 73),Z3842,(R (R Z7618 u54 54) u118 118),(R Z510 u73 73)⟩,⟨Z1408,Z5493,Z1408,Z1408⟩,⟨Z2171,(R (R Z6516 u54 54) u118 118),Z2171,Z2171⟩,⟨Z2983,(R (R Z7163 u54 54) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u75 Z761 75),Z4632,Z7758,(R u75 Z761 75)⟩,⟨(R u32 Z1579 32),Z5731,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2311,(R (R Z6676 u54 54) u118 118),Z2311,Z2311⟩,⟨Z3115,Z7259,Z3115,Z3115⟩⟩,⟨⟨(R u68 Z1035 68),Z5070,Z7830,(R u68 Z1035 68)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5868,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z6968,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7453,(R u65 Z23 65)⟩,⟨(R u85 Z1077 85),Z5087,(R (R Z7843 u54 54) u118 118),(R u85 Z1077 85)⟩,⟨(R Z1844 u4 4),Z5883,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2462 48),Z6985,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z295,Z3635,Z7540,Z295⟩,⟨Z1284,Z5260,Z1284,Z1284⟩,⟨Z2016,(R (R Z6216 u54 54) u118 118),Z2016,Z2016⟩,⟨(R u113 Z2724 113),Z7085,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3852,(R (R Z7625 u54 54) u118 118),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5529,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2180,Z6538,Z2180,Z2180⟩,⟨Z2988,Z7169,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z768 75),Z4692,Z7764,(R u75 Z768 75)⟩,⟨(R u96 Z1600 96),Z5741,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2319,(R (R Z6686 u54 54) u118 118),Z2319,Z2319⟩,⟨(R Z3130 u57 57),Z7264,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3437,(R (R Z7474 u54 54) u118 118),(R u68 Z178 68)⟩,⟨(R u85 Z1127 85),Z5126,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z7007,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z3668,(R (R Z7559 u54 54) u118 118),Z334⟩,⟨Z1337,Z5303,Z1337,Z1337⟩,⟨(R u48 Z2035 48),(R (R Z6330 u54 54) u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2821,Z7104,Z2821,Z2821⟩⟩,⟨⟨Z628,Z3874,Z7704,Z628⟩,⟨Z1476,Z5603,Z1476,Z1476⟩,⟨Z2217,Z6574,Z2217,Z2217⟩,⟨(R (R Z3020 u51 51) u57 57),Z7204,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4775,Z7781,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5783,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,Z6895,Z2343,Z2343⟩,⟨Z3164,Z7281,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3500,Z7494,(R u65 Z225 65)⟩,⟨(R u85 Z1188 85),Z5160,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1928,Z6137,Z1928,Z1928⟩,⟨(R u113 Z2557 113),(R (R Z7029 u54 54) u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3758,Z7587,(R u68 Z380 68)⟩,⟨Z1356,Z5374,Z1356,Z1356⟩,⟨(R u112 Z2074 112),Z6409,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,Z7134,Z2873,Z2873⟩⟩,⟨⟨(R Z667 u73 73),Z4148,(R (R Z7726 u54 54) u118 118),(R Z667 u73 73)⟩,⟨Z1515,Z5668,Z1515,Z1515⟩,⟨(R u48 Z2247 48),Z6606,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,Z7221,Z3052,Z3052⟩⟩,⟨⟨(R u3 Z944 3),Z4900,Z7800,(R u3 Z944 3)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5826,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),Z6915,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,Z7404,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z275,Z3561,Z7523,Z275⟩,⟨(R u96 Z1232 96),Z5203,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨Z2672,Z7051,Z2672,Z2672⟩⟩,⟨⟨Z499,Z3820,(R (R Z7607 u54 54) u118 118),Z499⟩,⟨(R u75 Z1396 75),Z5412,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2144,Z6438,Z2144,Z2144⟩,⟨Z2958,Z7150,Z2958,Z2958⟩⟩,⟨⟨Z718,Z4452,Z7745,Z718⟩,⟨(R u96 Z1556 96),Z5704,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),Z6641,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3099,Z7248,Z3099,Z3099⟩⟩,⟨⟨Z1019,Z5058,(R (R Z7818 u54 54) u118 118),Z1019⟩,⟨Z1761,Z5854,Z1761,Z1761⟩,⟨(R u48 Z2409 48),Z6956,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7421,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3393,Z7457,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5103,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u68 Z1848 68),(R (R Z5934 u54 54) u118 118),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2471 48),Z6991,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z300,Z3642,Z7544,Z300⟩,⟨(R (R Z1304 u73 73) u81 81),Z5264,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2020,Z6226,Z2020,Z2020⟩,⟨Z2789,(R (R Z7090 u54 54) u118 118),Z2789,Z2789⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3858,Z7632,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5541,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2185,(R (R Z6550 u54 54) u118 118),Z2185,Z2185⟩,⟨Z2992,Z7188,Z2992,Z2992⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4751,Z7768,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5745,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,Z6700,Z2329,Z2329⟩,⟨Z3144,Z7268,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3446,(R (R Z7479 u54 54) u118 118),(R u68 Z182 68)⟩,⟨(R Z1147 u118 118),Z5140,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6098,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7011 u54 54) u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z342,Z3688,Z7563,Z342⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨(R u48 Z2044 48),Z6340,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2828,Z7121,Z2828,Z2828⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3878,Z7708,(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1497 85),Z5624,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u75 Z2225 75),(R (R Z6582 u54 54) u118 118),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3031,Z7208,Z3031,Z3031⟩⟩,⟨⟨Z923,Z4805,Z7786,Z923⟩,⟨(R u96 Z1649 96),Z5788,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2347,Z6899,Z2347,Z2347⟩,⟨Z3181,(R (R Z7285 u54 54) u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3510,Z7498,(R u85 (R u65 Z232 65) 85)⟩,⟨Z1192,Z5177,Z1192,Z1192⟩,⟨(R Z1945 u54 54),Z6142,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2645,Z7038,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z392 68),Z3762,Z7591,(R u68 Z392 68)⟩,⟨Z1360,Z5386,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z6414,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2892 u118 118),Z7138,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z676,Z4236,Z7733,Z676⟩,⟨(R u32 Z1522 32),Z5679,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),(R (R Z6612 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3073,Z7225,Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4911,Z7804,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5830,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6935,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3249,Z7408,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z282,Z3589,Z7527,Z282⟩,⟨(R u96 Z1241 96),Z5225,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1994,Z6192,Z1994,Z1994⟩,⟨(R Z2676 u115 115),Z7071,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z503,Z3824,Z7611,Z503⟩,⟨(R u75 Z1400 75),Z5417,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2156,Z6446,Z2156,Z2156⟩,⟨(R (R Z2968 u50 50) u57 57),Z7154,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z723,Z4492,(R (R Z7749 u54 54) u118 118),Z723⟩,⟨(R u96 Z1560 96),Z5712,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z6650,Z2300,Z2300⟩,⟨Z3104,(R (R Z7252 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z1024,Z5062,(R (R Z7823 u54 54) u118 118),Z1024⟩,⟨(R u3 Z1772 3),Z5858,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2429 112),Z6961,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7437,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3399,(R (R Z7463 u54 54) u118 118),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5107,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R u68 Z1854 68),Z6042,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2475 112),Z6997,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3654,Z7548,Z309⟩,⟨Z1315,Z5272,Z1315,Z1315⟩,⟨Z2024,Z6298,Z2024,Z2024⟩,⟨Z2796,Z7094,Z2796,Z2796⟩⟩,⟨⟨(R Z591 u4 4),Z3862,(R (R Z7692 u54 54) u118 118),(R Z591 u4 4)⟩,⟨(R u96 Z1450 96),Z5562,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,⟨Z2996,Z7195,Z2996,Z2996⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4758,Z7772,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5764,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2334,Z6886,Z2334,Z2334⟩,⟨Z3150,Z7272,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3456,Z7485,(R u68 Z186 68)⟩,⟨Z1173,Z5144,Z1173,Z1173⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨(R u113 Z2515 113),Z7018,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3703,Z7579,(R Z349 u67 67)⟩,⟨Z1348,Z5353,Z1348,Z1348⟩,⟨(R u112 Z2058 112),Z6348,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2836 u115 115),Z7126,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z652,Z3885,(R (R Z7713 u54 54) u118 118),Z652⟩,⟨(R u85 Z1503 85),Z5637,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u75 Z2230 75),Z6590,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3038,Z7212,Z3038,Z3038⟩⟩,⟨⟨Z927,Z4848,(R (R Z7790 u54 54) u118 118),Z927⟩,⟨(R u96 Z1653 96),Z5813,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6906,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3191,Z7289,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3528,Z7513,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1209 32),Z5184,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1957,(R (R Z6152 u54 54) u118 118),Z1957,Z1957⟩,⟨(R (R Z2649 u50 50) u51 51),Z7043,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z472,Z3767,Z7595,Z472⟩,⟨Z1373,Z5392,Z1373,Z1373⟩,⟨Z2110,Z6420,Z2110,Z2110⟩,⟨(R u113 Z2928 113),Z7142,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z693,Z4344,Z7737,Z693⟩,⟨(R u32 Z1532 32),Z5690,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2261 48),Z6624,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3078,Z7240,Z3078,Z3078⟩⟩,⟨⟨Z990,Z4932,(R (R Z7809 u54 54) u118 118),Z990⟩,⟨Z1749,Z5836,Z1749,Z1749⟩,⟨(R u112 Z2390 112),Z6946,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3259,Z7413,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z287,Z3615,Z7531,Z287⟩,⟨(R u96 Z1247 96),Z5242,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2004,Z6198,Z2004,Z2004⟩,⟨Z2680,Z7076,Z2680,Z2680⟩⟩,⟨⟨(R Z507 u73 73),Z3830,Z7615,(R Z507 u73 73)⟩,⟨Z1404,Z5464,Z1404,Z1404⟩,⟨Z2168,Z6508,Z2168,Z2168⟩,⟨Z2978,(R (R Z7158 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z740,Z4596,(R (R Z7754 u54 54) u118 118),Z740⟩,⟨(R u32 Z1575 32),Z5726,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2307,Z6664,Z2307,Z2307⟩,⟨Z3109,Z7256,Z3109,Z3109⟩⟩,⟨⟨(R u68 Z1029 68),Z5067,Z7827,(R u68 Z1029 68)⟩,⟨Z1796,Z5863,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6965,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3324,Z7441,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3420,(R (R Z7469 u54 54) u118 118),(R u65 Z71 65)⟩,⟨(R Z1121 u54 54),Z5119,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u68 Z1860 68),Z6058,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2479 112),Z7003,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3661,(R (R Z7552 u54 54) u118 118),Z320⟩,⟨Z1330,Z5287,Z1330,Z1330⟩,⟨Z2028,Z6314,Z2028,Z2028⟩,⟨(R Z2810 u51 51),Z7099,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u68 Z605 68),Z3868,(R (R Z7700 u54 54) u118 118),(R u68 Z605 68)⟩,⟨(R u96 Z1457 96),Z5581,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2201,Z6570,Z2201,Z2201⟩,⟨Z3005,Z7199,Z3005,Z3005⟩⟩,⟨⟨Z894,Z4767,Z7776,Z894⟩,⟨(R u32 Z1636 32),Z5771,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,Z6891,Z2339,Z2339⟩,⟨Z3155,Z7276,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3493,Z7490,(R u68 (R Z190 u67 67) 68)⟩,⟨Z1181,Z5148,Z1181,Z1181⟩,⟨Z1920,Z6130,Z1920,Z1920⟩,⟨(R u113 Z2550 113),Z7023,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3710,(R (R Z7583 u54 54) u118 118),(R Z375 u4 4)⟩,⟨Z1352,Z5363,Z1352,Z1352⟩,⟨(R u112 Z2067 112),Z6392,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2864 u54 54),Z7130,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z659,Z4072,Z7717,Z659⟩,⟨(R u85 Z1509 85),Z5651,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u75 Z2234 75),Z6600,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3047 u115 115),Z7217,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z932 u81 81),Z4868,Z7796,(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z5820,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6911,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3210 u118 118),Z7400,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z263,Z3553,Z7518,Z263⟩,⟨(R u32 Z1218 32),Z5191,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1973 u118 118),Z6166,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2668,Z7047,Z2668,Z2668⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3774,(R (R Z7600 u54 54) u118 118),(R (R Z483 u2 2) u9 9)⟩,⟨(R u75 Z1389 75),Z5400,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2134 u73 73),(R (R Z6430 u54 54) u118 118),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2936 113),Z7146,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z706,Z4428,Z7741,Z706⟩,⟨(R u96 Z1546 96),Z5699,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),(R (R Z6634 u54 54) u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3087,Z7244,Z3087,Z3087⟩⟩,⟨⟨(R Z1015 u4 4),Z5007,Z7814,(R Z1015 u4 4)⟩,⟨Z1754,Z5847,Z1754,Z1754⟩,⟨(R u48 Z2405 48),Z6952,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3264,Z7417,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z291,Z3619,Z7536,Z291⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5255,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2010,Z6208,Z2010,Z2010⟩,⟨(R u49 Z2698 49),Z7080,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R u75 Z544 75),Z3847,Z7619,(R u75 Z544 75)⟩,⟨Z1413,Z5501,Z1413,Z1413⟩,⟨Z2172,Z6520,Z2172,Z2172⟩,⟨Z2984,(R (R Z7164 u54 54) u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u75 Z762 75),Z4644,(R (R Z7759 u54 54) u118 118),(R u75 Z762 75)⟩,⟨(R u32 Z1580 32),Z5733,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2312,(R (R Z6678 u54 54) u118 118),Z2312,Z2312⟩,⟨Z3119,(R (R Z7260 u54 54) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z1037,Z5071,Z7831,Z1037⟩,⟨(R (R Z1817 u67 67) u115 115),Z5869,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),Z6970,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3333,Z7445,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3376,Z7454,(R u65 Z30 65)⟩,⟨(R u85 Z1082 85),Z5092,(R (R Z7845 u54 54) u118 118),(R u85 Z1082 85)⟩,⟨Z1845,Z5887,Z1845,Z1845⟩,⟨(R u48 Z2465 48),(R (R Z6987 u54 54) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z296,Z3637,(R (R Z7541 u54 54) u118 118),Z296⟩,⟨Z1293,Z5261,Z1293,Z1293⟩,⟨Z2017,Z6221,Z2017,Z2017⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7086,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3854,(R (R Z7626 u54 54) u118 118),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5531,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2182,Z6541,Z2182,Z2182⟩,⟨Z2989,Z7170,Z2989,Z2989⟩⟩,⟨⟨Z774,Z4720,Z7765,Z774⟩,⟨(R u96 Z1601 96),Z5742,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,(R (R Z6688 u54 54) u118 118),Z2326,Z2326⟩,⟨(R Z3131 u57 57),Z7265,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3439,Z7476,(R u68 Z179 68)⟩,⟨(R u85 Z1129 85),Z5127,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1873,Z6080,Z1873,Z1873⟩,⟨(R u112 Z2484 112),Z7008,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z336,Z3670,(R (R Z7560 u54 54) u118 118),Z336⟩,⟨Z1338,Z5304,Z1338,Z1338⟩,⟨(R u48 Z2038 48),(R (R Z6332 u54 54) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2822,Z7118,Z2822,Z2822⟩⟩,⟨⟨Z634,Z3875,Z7705,Z634⟩,⟨Z1482,Z5610,Z1482,Z1482⟩,⟨(R u75 Z2219 75),Z6575,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7205,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z920,Z4779,(R (R Z7782 u54 54) u118 118),Z920⟩,⟨(R u96 Z1646 96),Z5784,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,(R (R Z6896 u54 54) u118 118),Z2344,Z2344⟩,⟨Z3165,Z7282,Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3503,Z7495,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1189 85),Z5164,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1929,Z6138,Z1929,Z1929⟩,⟨(R u113 Z2558 113),(R (R Z7030 u54 54) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u68 Z385 68),Z3759,Z7588,(R u68 Z385 68)⟩,⟨Z1357,Z5375,Z1357,Z1357⟩,⟨(R u112 Z2076 112),Z6410,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2887 u118 118),Z7135,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z669 u73 73),Z4164,Z7727,(R Z669 u73 73)⟩,⟨Z1519,Z5669,Z1519,Z1519⟩,⟨(R u48 Z2248 48),Z6607,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,(R (R Z7222 u54 54) u118 118),Z3054,Z3054⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4903,Z7801,(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5827,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z6916,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3235,Z7405,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z276,Z3564,Z7524,Z276⟩,⟨(R u96 Z1235 96),Z5211,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1989,Z6182,Z1989,Z1989⟩,⟨Z2673,Z7052,Z2673,Z2673⟩⟩,⟨⟨Z500,Z3821,Z7608,Z500⟩,⟨Z1397,Z5413,Z1397,Z1397⟩,⟨Z2145,Z6440,Z2145,Z2145⟩,⟨Z2959,Z7151,Z2959,Z2959⟩⟩,⟨⟨Z719,Z4456,Z7746,Z719⟩,⟨(R u96 Z1557 96),Z5705,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),Z6644,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3100,Z7249,Z3100,Z3100⟩⟩,⟨⟨(R u68 Z1021 68),Z5059,Z7819,(R u68 Z1021 68)⟩,⟨Z1762,Z5855,Z1762,Z1762⟩,⟨(R u48 Z2410 48),Z6957,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7422,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3394,Z7458,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5104,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u68 Z1851 68),Z5951,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2472 112),Z6992,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u3 Z305 3),Z3644,Z7545,(R u3 Z305 3)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5265,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2021,Z6228,Z2021,Z2021⟩,⟨Z2790,Z7091,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3859,Z7688,Z565⟩,⟨(R u96 Z1444 96),Z5543,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2186,(R (R Z6552 u54 54) u118 118),Z2186,Z2186⟩,⟨Z2993,Z7189,Z2993,Z2993⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4754,Z7769,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5746,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2331,Z6710,Z2331,Z2331⟩,⟨Z3145,Z7269,Z3145,Z3145⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3447,(R (R Z7480 u54 54) u118 118),(R u68 Z183 68)⟩,⟨Z1148,Z5141,Z1148,Z1148⟩,⟨(R (R Z1894 u5 5) u33 33),Z6102,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2507 113),Z7013,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z346,Z3697,Z7564,Z346⟩,⟨Z1342,Z5326,Z1342,Z1342⟩,⟨(R u48 Z2047 48),Z6342,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2833,(R (R Z7123 u54 54) u118 118),Z2833,Z2833⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3879,Z7709,(R (R Z644 u5 5) u9 9)⟩,⟨Z1499,Z5628,Z1499,Z1499⟩,⟨Z2226,(R (R Z6584 u54 54) u118 118),Z2226,Z2226⟩,⟨Z3032,Z7209,Z3032,Z3032⟩⟩,⟨⟨Z924,Z4812,(R (R Z7787 u54 54) u118 118),Z924⟩,⟨(R u96 Z1650 96),Z5801,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z6900,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3182 u54 54),(R (R Z7286 u54 54) u118 118),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3512,Z7499,(R u65 Z233 65)⟩,⟨Z1193,Z5178,Z1193,Z1193⟩,⟨(R Z1948 u54 54),Z6144,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2646,Z7039,Z2646,Z2646⟩⟩,⟨⟨Z403,Z3763,(R (R Z7592 u54 54) u118 118),Z403⟩,⟨Z1362,Z5388,Z1362,Z1362⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6415,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),Z7139,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z677,Z4288,Z7734,Z677⟩,⟨(R u32 Z1523 32),Z5681,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6614,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3074,Z7226,Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4916,Z7806,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5831,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6937,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3251,Z7409,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z283,Z3596,Z7528,Z283⟩,⟨(R u96 Z1242 96),Z5230,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1995,Z6193,Z1995,Z1995⟩,⟨(R Z2677 u115 115),Z7072,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z504,Z3827,Z7612,Z504⟩,⟨Z1401,Z5422,Z1401,Z1401⟩,⟨Z2159,Z6448,Z2159,Z2159⟩,⟨(R (R Z2970 u50 50) u57 57),Z7155,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z724,Z4496,Z7750,Z724⟩,⟨(R u96 Z1561 96),Z5713,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2303,Z6652,Z2303,Z2303⟩,⟨Z3105,Z7253,Z3105,Z3105⟩⟩,⟨⟨(R u68 Z1025 68),Z5063,(R (R Z7824 u54 54) u118 118),(R u68 Z1025 68)⟩,⟨(R u3 Z1774 3),Z5860,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2430 112),Z6962,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3412,Z7466,(R u65 Z68 65)⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨Z1856,Z6046,Z1856,Z1856⟩,⟨(R u112 Z2476 112),Z7000,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3656,Z7549,Z310⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨Z2025,Z6300,Z2025,Z2025⟩,⟨Z2797,Z7096,Z2797,Z2797⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z3863,Z7694,(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1451 96),Z5563,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,Z6564,Z2192,Z2192⟩,⟨Z2997,Z7196,Z2997,Z2997⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4760,Z7773,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1628 32),Z5765,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z6887,Z2335,Z2335⟩,⟨Z3152,(R (R Z7273 u54 54) u118 118),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3460,Z7486,(R u68 Z187 68)⟩,⟨(R u85 Z1175 85),Z5145,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1906,Z6118,Z1906,Z1906⟩,⟨(R u113 Z2516 113),Z7019,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3704,Z7580,(R Z351 u67 67)⟩,⟨Z1349,Z5359,Z1349,Z1349⟩,⟨(R u112 Z2061 112),Z6380,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2838 u115 115),Z7127,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z653,Z3886,Z7714,Z653⟩,⟨Z1505,Z5640,Z1505,Z1505⟩,⟨(R u75 Z2231 75),Z6594,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3041,Z7213,Z3041,Z3041⟩⟩,⟨⟨Z928,Z4854,Z7791,Z928⟩,⟨(R u96 Z1654 96),Z5814,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z6908,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3194,Z7291,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z247,Z3531,Z7514,Z247⟩,⟨(R u32 Z1212 32),Z5185,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1959,Z6156,Z1959,Z1959⟩,⟨(R (R Z2650 u50 50) u51 51),Z7044,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z475,Z3769,Z7596,Z475⟩,⟨Z1375,Z5393,Z1375,Z1375⟩,⟨Z2121,Z6422,Z2121,Z2121⟩,⟨(R u113 Z2930 113),Z7143,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z697,Z4352,Z7738,Z697⟩,⟨(R u32 Z1533 32),Z5692,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2269 112),Z6626,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3080,Z7241,Z3080,Z3080⟩⟩,⟨⟨Z991,Z4969,(R (R Z7811 u54 54) u118 118),Z991⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨(R u48 Z2402 48),Z6948,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3260,Z7414,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z288,Z3616,Z7532,Z288⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨Z2006,Z6200,Z2006,Z2006⟩,⟨Z2681,(R (R Z7077 u54 54) u118 118),Z2681,Z2681⟩⟩,⟨⟨(R Z508 u73 73),Z3831,Z7616,(R Z508 u73 73)⟩,⟨(R u75 Z1405 75),Z5472,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2169,Z6512,Z2169,Z2169⟩,⟨Z2979,Z7159,Z2979,Z2979⟩⟩,⟨⟨(R Z747 u11 11),Z4604,Z7755,(R Z747 u11 11)⟩,⟨(R u32 Z1576 32),Z5727,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,Z6668,Z2308,Z2308⟩,⟨Z3113,Z7257,Z3113,Z3113⟩⟩,⟨⟨(R u68 Z1031 68),Z5068,Z7828,(R u68 Z1031 68)⟩,⟨(R Z1812 u115 115),Z5864,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2434 112),(R (R Z6966 u54 54) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,Z7442,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3433,Z7471,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u85 Z1122 85),Z5120,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u68 Z1863 68),Z6060,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2480 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z328,Z3663,Z7553,Z328⟩,⟨Z1333,Z5291,Z1333,Z1333⟩,⟨Z2029,Z6320,Z2029,Z2029⟩,⟨(R Z2813 u51 51),Z7100,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z618,Z3869,Z7701,Z618⟩,⟨(R u96 Z1458 96),Z5586,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z6571,Z2203,Z2203⟩,⟨Z3006,Z7200,Z3006,Z3006⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4769,(R (R Z7777 u54 54) u118 118),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5773,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z6892,Z2340,Z2340⟩,⟨Z3156,Z7277,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3495,Z7491,(R u68 (R Z191 u67 67) 68)⟩,⟨(R u85 Z1185 85),Z5150,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1922,Z6132,Z1922,Z1922⟩,⟨(R u113 Z2551 113),Z7025,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z377,Z3716,Z7584,Z377⟩,⟨Z1353,Z5368,Z1353,Z1353⟩,⟨(R u112 Z2070 112),Z6398,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,Z7131,Z2865,Z2865⟩⟩,⟨⟨Z660,Z4096,(R (R Z7718 u54 54) u118 118),Z660⟩,⟨(R u85 Z1510 85),Z5652,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u75 Z2235 75),Z6602,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3049 u115 115),Z7218,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z933 u81 81),Z4875,Z7797,(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),Z5823,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),(R (R Z6912 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,Z7401,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z267,Z3555,Z7520,Z267⟩,⟨(R u32 Z1219 32),Z5192,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1974 u118 118),Z6168,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2669,(R (R Z7048 u54 54) u118 118),Z2669,Z2669⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3793,Z7601,(R (R Z484 u2 2) u9 9)⟩,⟨Z1390,Z5402,Z1390,Z1390⟩,⟨(R Z2135 u73 73),(R (R Z6432 u54 54) u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2937 113),(R (R Z7147 u54 54) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z714,Z4432,Z7742,Z714⟩,⟨(R u96 Z1547 96),Z5701,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),(R (R Z6636 u54 54) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3088,Z7245,Z3088,Z3088⟩⟩,⟨⟨Z1016,Z5028,Z7815,Z1016⟩,⟨Z1756,Z5849,Z1756,Z1756⟩,⟨(R u48 Z2406 48),Z6953,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7418 u54 54) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z292,Z3620,Z7537,Z292⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5257,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2013,Z6210,Z2013,Z2013⟩,⟨(R u113 Z2718 113),Z7081,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3848,Z7622,(R u75 Z545 75)⟩,⟨(R u32 Z1419 32),Z5503,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,Z6524,Z2176,Z2176⟩,⟨Z2985,(R (R Z7165 u54 54) u118 118),Z2985,Z2985⟩⟩,⟨⟨(R u75 Z763 75),Z4648,(R (R Z7760 u54 54) u118 118),(R u75 Z763 75)⟩,⟨(R u32 Z1581 32),Z5736,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,(R (R Z6680 u54 54) u118 118),Z2313,Z2313⟩,⟨Z3121,Z7261,Z3121,Z3121⟩⟩,⟨⟨(R u85 Z1070 85),Z5072,Z7832,(R u85 Z1070 85)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u48 Z2457 48),Z6982,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,Z7446,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3380,Z7455,(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R u85 Z1083 85),Z5097,Z7851,(R u85 Z1083 85)⟩,⟨Z1846,Z5926,Z1846,Z1846⟩,⟨(R u48 Z2466 48),Z6988,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z298,Z3639,Z7542,Z298⟩,⟨(R (R Z1301 u73 73) u81 81),Z5262,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2018,Z6222,Z2018,Z2018⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7087,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3855,Z7629,(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5537,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z6544,Z2183,Z2183⟩,⟨Z2990,Z7171,Z2990,Z2990⟩⟩,⟨⟨Z777,Z4732,Z7766,Z777⟩,⟨(R u96 Z1602 96),Z5743,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,Z6692,Z2327,Z2327⟩,⟨Z3133,Z7266,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3443,Z7477,(R u68 Z180 68)⟩,⟨Z1133,Z5135,Z1133,Z1133⟩,⟨Z1874,(R (R Z6084 u54 54) u118 118),Z1874,Z1874⟩,⟨(R u112 Z2485 112),Z7009,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z340,Z3672,Z7561,Z340⟩,⟨Z1339,Z5305,Z1339,Z1339⟩,⟨(R u48 Z2039 48),Z6334,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2823,Z7119,Z2823,Z2823⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3876,Z7706,(R (R Z639 u5 5) u9 9)⟩,⟨Z1485,Z5621,Z1485,Z1485⟩,⟨Z2223,Z6576,Z2223,Z2223⟩,⟨(R (R Z3023 u51 51) u57 57),Z7206,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z921,Z4799,Z7783,Z921⟩,⟨(R u96 Z1647 96),Z5785,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,Z6897,Z2345,Z2345⟩,⟨(R Z3179 u54 54),(R (R Z7283 u54 54) u118 118),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3505,(R (R Z7496 u54 54) u118 118),(R u65 Z227 65)⟩,⟨(R u85 Z1190 85),Z5167,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1931,Z6139,Z1931,Z1931⟩,⟨(R Z2574 u118 118),Z7031,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R u68 Z386 68),Z3760,Z7589,(R u68 Z386 68)⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨Z2083,Z6411,Z2083,Z2083⟩,⟨(R Z2890 u118 118),Z7136,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z670 u73 73),Z4172,Z7728,(R Z670 u73 73)⟩,⟨(R u32 Z1520 32),Z5671,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z6608,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3066,Z7223,Z3066,Z3066⟩⟩,⟨⟨Z967,Z4904,Z7802,Z967⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,⟨(R u112 Z2378 112),Z6932,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3236,(R (R Z7406 u54 54) u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z277,Z3566,Z7525,Z277⟩,⟨(R u96 Z1236 96),Z5217,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,Z6184,Z1990,Z1990⟩,⟨Z2674,Z7068,Z2674,Z2674⟩⟩,⟨⟨Z501,Z3822,Z7609,Z501⟩,⟨(R u75 Z1398 75),Z5414,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2146,Z6442,Z2146,Z2146⟩,⟨Z2962,Z7152,Z2962,Z2962⟩⟩,⟨⟨Z720,Z4460,Z7747,Z720⟩,⟨(R u96 Z1558 96),Z5706,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),Z6646,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3101,Z7250,Z3101,Z3101⟩⟩,⟨⟨Z1022,Z5060,Z7820,Z1022⟩,⟨Z1763,Z5856,Z1763,Z1763⟩,⟨(R u48 Z2411 48),Z6958,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7434,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3395,Z7459,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5105,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨(R u112 Z2473 112),Z6993,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3649,Z7546,(R u3 Z306 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5266,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2022,Z6230,Z2022,Z2022⟩,⟨Z2791,Z7092,Z2791,Z2791⟩⟩,⟨⟨(R Z588 u11 11),Z3860,Z7689,(R Z588 u11 11)⟩,⟨(R u96 Z1445 96),Z5560,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2187,Z6556,Z2187,Z2187⟩,⟨Z2994,Z7191,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4755,Z7770,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5747,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,Z6712,Z2332,Z2332⟩,⟨Z3146,Z7270,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3449,(R (R Z7481 u54 54) u118 118),(R u68 Z184 68)⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨(R (R Z1896 u5 5) u33 33),Z6110,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2508 113),Z7014,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3699,Z7565,(R Z347 u67 67)⟩,⟨Z1343,Z5337,Z1343,Z1343⟩,⟨(R u48 Z2048 48),Z6344,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2834 u115 115),Z7124,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z646,Z3880,Z7710,Z646⟩,⟨(R u85 Z1500 85),Z5634,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u75 Z2228 75),Z6586,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3035,(R (R Z7210 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z925,Z4817,(R (R Z7788 u54 54) u118 118),Z925⟩,⟨(R u96 Z1651 96),Z5811,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),Z6903,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3184 u54 54),Z7287,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3514,Z7500,(R u85 (R u65 Z237 65) 85)⟩,⟨Z1194,Z5180,Z1194,Z1194⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨Z2647,Z7040,Z2647,Z2647⟩⟩,⟨⟨Z459,Z3764,Z7593,Z459⟩,⟨Z1364,Z5389,Z1364,Z1364⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6416,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R (R Z7140 u54 54) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z678,Z4296,Z7735,Z678⟩,⟨(R u32 Z1530 32),Z5684,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2259 48),Z6616,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,Z7238,Z3075,Z3075⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4926,Z7807,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5832,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),(R (R Z6941 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3252,Z7410,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z284,Z3613,Z7529,Z284⟩,⟨(R u96 Z1244 96),Z5236,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1996,Z6194,Z1996,Z1996⟩,⟨(R Z2678 u115 115),Z7073,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z505,Z3828,(R (R Z7613 u54 54) u118 118),Z505⟩,⟨(R u75 Z1402 75),Z5453,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2165,Z6500,Z2165,Z2165⟩,⟨(R (R Z2971 u50 50) u57 57),Z7156,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4512,Z7752,Z738⟩,⟨(R u32 Z1573 32),Z5714,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R (R Z6656 u54 54) u118 118),Z2305,Z2305⟩,⟨Z3107,Z7254,Z3107,Z3107⟩⟩,⟨⟨(R u68 Z1027 68),Z5065,(R (R Z7825 u54 54) u118 118),(R u68 Z1027 68)⟩,⟨(R u3 Z1783 3),Z5861,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2431 112),Z6963,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3320,(R (R Z7439 u54 54) u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3417,Z7467,(R u65 Z69 65)⟩,⟨Z1112,Z5116,Z1112,Z1112⟩,⟨(R u68 Z1857 68),Z6048,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2477 112),Z7001,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u3 Z318 3),Z3658,Z7550,(R u3 Z318 3)⟩,⟨Z1317,Z5277,Z1317,Z1317⟩,⟨Z2026,Z6308,Z2026,Z2026⟩,⟨Z2801,Z7097,Z2801,Z2801⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z3864,Z7696,(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1452 96),Z5565,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2197,Z6566,Z2197,Z2197⟩,⟨Z2998,(R (R Z7197 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4761,Z7774,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1629 32),Z5767,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,Z6888,Z2337,Z2337⟩,⟨Z3153,Z7274,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3488,Z7487,(R u68 (R Z188 u67 67) 68)⟩,⟨(R u85 Z1177 85),Z5146,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1912,Z6120,Z1912,Z1912⟩,⟨(R u113 Z2518 113),Z7021,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3706,Z7581,(R Z352 u67 67)⟩,⟨Z1350,Z5360,Z1350,Z1350⟩,⟨(R u112 Z2064 112),(R (R Z6384 u54 54) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2839 u115 115),Z7128,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z654,Z4060,Z7715,Z654⟩,⟨(R u85 Z1506 85),Z5641,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2232,Z6596,Z2232,Z2232⟩,⟨Z3044,Z7214,Z3044,Z3044⟩⟩,⟨⟨(R Z930 u81 81),Z4859,Z7793,(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),Z5815,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6909,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3206 u118 118),Z7292,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z261,Z3533,Z7515,Z261⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1971 u118 118),Z6160,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7045,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z478,Z3771,Z7597,Z478⟩,⟨(R Z1383 u11 11),Z5394,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2131 u73 73),Z6424,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2933 113),Z7144,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z702,Z4360,Z7739,Z702⟩,⟨(R u32 Z1534 32),Z5694,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2273 112),Z6628,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3081,Z7242,Z3081,Z3081⟩⟩,⟨⟨Z993,Z4992,Z7812,Z993⟩,⟨Z1751,Z5842,Z1751,Z1751⟩,⟨(R u48 Z2403 48),Z6950,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3261,Z7415,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z289,Z3617,(R (R Z7534 u54 54) u118 118),Z289⟩,⟨Z1255,Z5248,Z1255,Z1255⟩,⟨Z2007,Z6202,Z2007,Z2007⟩,⟨(R u49 Z2692 49),Z7078,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z509 u73 73),Z3832,Z7617,(R Z509 u73 73)⟩,⟨(R u75 Z1406 75),Z5480,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2170,(R (R Z6514 u54 54) u118 118),Z2170,Z2170⟩,⟨Z2982,Z7160,Z2982,Z2982⟩⟩,⟨⟨(R Z749 u11 11),Z4620,Z7757,(R Z749 u11 11)⟩,⟨(R u32 Z1578 32),Z5730,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2310,Z6672,Z2310,Z2310⟩,⟨Z3114,Z7258,Z3114,Z3114⟩⟩,⟨⟨(R u68 Z1034 68),Z5069,Z7829,(R u68 Z1034 68)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5867,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),Z6967,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3328,Z7443,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3434,Z7472,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u85 Z1124 85),Z5122,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u68 Z1864 68),Z6062,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2481 112),Z7005,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z329,Z3665,(R (R Z7557 u54 54) u118 118),Z329⟩,⟨Z1335,Z5293,Z1335,Z1335⟩,⟨Z2030,Z6324,Z2030,Z2030⟩,⟨Z2816,Z7101,Z2816,Z2816⟩⟩,⟨⟨Z621,Z3870,Z7702,Z621⟩,⟨Z1463,Z5595,Z1463,Z1463⟩,⟨Z2206,Z6572,Z2206,Z2206⟩,⟨Z3009,Z7201,Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4773,Z7778,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5775,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,Z6893,Z2341,Z2341⟩,⟨Z3157,(R (R Z7278 u54 54) u118 118),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3496,Z7492,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u85 Z1186 85),Z5152,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1923,Z6134,Z1923,Z1923⟩,⟨(R u113 Z2552 113),(R (R Z7027 u54 54) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3735,Z7585,(R Z378 u4 4)⟩,⟨Z1354,Z5369,Z1354,Z1354⟩,⟨(R u112 Z2071 112),Z6400,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2866 u54 54),(R (R Z7132 u54 54) u118 118),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z665 u73 73),Z4104,(R (R Z7723 u54 54) u118 118),(R Z665 u73 73)⟩,⟨Z1511,Z5658,Z1511,Z1511⟩,⟨Z2236,Z6604,Z2236,Z2236⟩,⟨(R Z3050 u115 115),Z7219,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z934 u81 81),Z4878,(R (R Z7798 u54 54) u118 118),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5824,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z6913,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3222,Z7402,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3559,Z7521,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5197,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1975 u118 118),Z6174,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2670,Z7049,Z2670,Z2670⟩⟩,⟨⟨Z496,Z3794,Z7602,Z496⟩,⟨(R u75 Z1394 75),Z5407,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨(R u113 Z2939 113),Z7148,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4440,(R (R Z7743 u54 54) u118 118),Z715⟩,⟨(R u96 Z1548 96),Z5702,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),Z6638,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3093,Z7246,Z3093,Z3093⟩⟩,⟨⟨Z1017,Z5056,Z7816,Z1017⟩,⟨Z1757,Z5851,Z1757,Z1757⟩,⟨(R u48 Z2407 48),(R (R Z6954 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7419,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z293,Z3632,Z7538,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5258,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2014,Z6212,Z2014,Z2014⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3849,(R (R Z7623 u54 54) u118 118),(R u75 Z548 75)⟩,⟨(R u32 Z1420 32),Z5505,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2177,Z6528,Z2177,Z2177⟩,⟨Z2986,(R (R Z7166 u54 54) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z765,Z4664,(R (R Z7762 u54 54) u118 118),Z765⟩,⟨(R u32 Z1582 32),Z5738,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2314,(R (R Z6682 u54 54) u118 118),Z2314,Z2314⟩,⟨Z3125,Z7262,Z3125,Z3125⟩⟩,⟨⟨(R u85 Z1071 85),Z5078,(R (R Z7834 u54 54) u118 118),(R u85 Z1071 85)⟩,⟨Z1821,Z5871,Z1821,Z1821⟩,⟨(R u48 Z2458 48),Z6983,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3337,(R (R Z7448 u54 54) u118 118),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41641 ok41641)
