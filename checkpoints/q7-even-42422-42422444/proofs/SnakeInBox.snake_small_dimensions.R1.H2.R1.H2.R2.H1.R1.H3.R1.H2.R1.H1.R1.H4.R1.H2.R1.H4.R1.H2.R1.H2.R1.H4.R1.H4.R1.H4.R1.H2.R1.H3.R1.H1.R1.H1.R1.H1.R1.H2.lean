import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 14093533234) (lf 57349)) (node (lf 1318945) (lf 8043618169236979400728) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 8043708259921224646714) (lf 57729259987013) (lf 57729259987013)) (node (lf 778321) (lf 7305586271203111387150) (lf 778321) (lf 778321))) (node (node (lf 900812294652559497) (lf 3162439) (lf 1108016358136594482) (lf 900812294652559497)) (node (lf 1071961176731410574) (lf 7896044218846057807900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 909815645347594260) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080994218401956012) (lf 91269397528596) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 7600878300367170224158) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573217428) (lf 666607516205088776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 10066886678) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 6198817656675055681552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341855) (lf 7822347323339725979692) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 9076437672385918910476) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067245757) (lf 130849266090010) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 115462009143366) (lf 4630585349)) (node (lf 10846928735012546469894) (lf 9298122867041077215256) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486230763086635018) (lf 7896161336625625464904) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9445732885817342951584) (lf 8707610878401625505806) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81000833945388945089052676) (lf 3440975) (lf 1099008059235991620) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 8043708243428550230044) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 2105394) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485263) (lf 891794094777843732) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 115458788458643) (lf 3473791) (lf 115458788458643) (lf 115458788458643)) (node (lf 12416622745) (lf 7600959365160463040542) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 74770146344968) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 1107967979624480790) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822190145161560200) (lf 8043618164838932889616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 466993) (lf 7822239241346715402292) (lf 466993) (lf 466993)) (node (lf 999920078253867210) (lf 76970377560076) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204578889951) (lf 111057654333466) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 130857722298476) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 9297870667660967264284) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59928551710733) (lf 9298140911126400680014) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 891790798524825614) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794827) (lf 3490139) (lf 1071972167417921618) (lf 43432789794827)) (node (lf 11363464596172608782356) (lf 9371927859933582409756) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 50033618231379) (lf 137449758998596) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 7748524305053594992660) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136283283) (lf 963877533244899358) (lf 117110136283283) (lf 117110136283283)) (node (lf 16778756283) (lf 8855419026968287068190) (lf 16778756283) (lf 16778756283)) (node (lf 8191327264458147414166) (lf 129751499767816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 9076743922658138800150) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 85232590957989897410068490) (lf 8043483061248158040088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1450145) (lf 9298086853637220974644) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 137448349712396) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 11140923430) (lf 2105585) (lf 2105585)))) (node (node (node (lf 22541666230281) (lf 3473717) (lf 135247849619506) (lf 22541666230281)) (node (lf 12684992653) (lf 7600842270470639566876) (lf 12684992653) (lf 12684992653)) (node (lf 44535523139599) (lf 725160913262510092) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 7305586274501646270484) (lf 16040943819) (lf 16040943819))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 9224480053213180903534) (lf 7600842271574514024582)) (node (lf 65424633258007) (lf 8043555122140730982430) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995624981) (lf 7748263089678137262088) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 82466727739414) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 5756068777307456864272) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091067) (lf 9298059825442386935848) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 909801898499457032) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501002938) (lf 1062940778772611098) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1302559) (lf 9371657641756916432920) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 9371783759039157452854) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604055) (lf 1062926485121990668) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 1125991174495567910) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 3293463) (lf 16375513138) (lf 155655)) (node (lf 270353) (lf 8855337958876459368472) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 8043735281518988918842) (lf 57729259970569) (lf 57729259970569)) (node (lf 106390194915959185433296928) (lf 9529671694) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 5033271307) (lf 3342663) (lf 111057654333508) (lf 5033271307)) (node (lf 3288719405) (lf 9297996768450533867548) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 1125988427461771284) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574799) (lf 9224119715764967358484) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812111379) (lf 3342715) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 9297978755151535980574) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 6124994647185017716744) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 129752439291926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84628054252200188107210772) (lf 7822131135164449013776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325179) (lf 9371765740242601426990) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 81373255860236) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 108856349327386) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1105927) (lf 3359007) (lf 129755928952906) (lf 1105927)) (node (lf 100617059377319) (lf 6346391615862070296604) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410282221707) (lf 8855401035659521736776) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990891) (lf 9530310670) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3277139) (lf 1108016358136594500) (lf 112710479093899)) (node (lf 11879653521) (lf 7896161312436369653788) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 2105412) (lf 14027448525) (lf 14027448525)) (node (lf 140203773452463) (lf 1098959680723894292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 963877532842246168) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 8855337962174994251806) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415303) (lf 74773770223624) (lf 135804250415303) (lf 135804250415303)) (node (lf 2039929) (lf 82470351962134) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 8855337954478412857360) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564861) (lf 7822257255745224917044) (lf 1564861) (lf 1564861)) (node (lf 1126021967331868874) (lf 7748380185467472363532) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106334) (lf 1108000964973576218) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 134156391448686) (lf 11208351879)) (node (lf 11342766217) (lf 7379454319987958022172) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114897932) (lf 9298122900026426048596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584161865) (lf 9076743918260092289038) (lf 7584161865) (lf 7584161865))) (node (node (lf 81605370723237347941498886) (lf 3408225) (lf 1071986461069115496) (lf 81605370723237347941498886)) (node (lf 16443187381) (lf 6641584558137745408030) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846519826) (lf 1098993765584617505) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 132507191877809) (lf 8707809040083765051412) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136348821) (lf 954870335063883822) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124077) (lf 9298275992726942973982) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 137448081276936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702428837122097210) (lf 1107967979624923158) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 51129237069845) (lf 6641539518842936737816) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 9298113875234985246772) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1107962482066341900) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 137450094542886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 1098989367538040882) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 17248124940) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 9224047658170929299476) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 7822203200455068467230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 78074452492296) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 1062931982679490582) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84023517438318590189256710) (lf 7600743184681767469072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992669) (lf 9298086847040151207976) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 1071931485487693832) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 14093533210) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 7895963151853741735960) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 8043708257722201391158) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523603999) (lf 5534689832924518449166) (lf 8523603999) (lf 8523603999)) (node (lf 3293449) (lf 9076707902657212792870) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3473689) (lf 13556596804) (lf 1204359)) (node (lf 1319057) (lf 8043708241229526974488) (lf 1319057) (lf 1319057)) (node (lf 118761216090310) (lf 8855419042361449857082) (lf 118761216090310) (lf 118761216090310)) (node (lf 1826977) (lf 78072305106958) (lf 1826977) (lf 1826977))) (node (node (lf 9597722763) (lf 3260747) (lf 1062964968028782660) (lf 9597722763)) (node (lf 7583703085) (lf 7896107269240841109532) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1062938032812687382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648379043718479918) (lf 115458653700116) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (node (lf 3825541145) (lf 7822257243650597011486) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 7305586267904576503816) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672231) (lf 137449020801046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 101715094462613) (lf 7379454313390888255504) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 9371783754641110941742) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 9002677717688710758412) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 129749620391962) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 14093713490) (lf 4764803079)) (node (lf 100617059360903) (lf 6862900449926877265948) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 9298113888429124780108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 860229) (lf 137448483930126) (lf 860229) (lf 860229))) (node (node (lf 918820095555379338) (lf 3391829) (lf 1098987168515031110) (lf 918820095555379338)) (node (lf 11289668611578937106450) (lf 9371900838335818137628) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14027432137) (lf 15839010924) (lf 14027432137) (lf 14027432137)) (node (lf 8855513644349823500462) (lf 909808493555908628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83417800140907063963435012) (lf 918841536836894748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67624059232283) (lf 8043699237328807100446) (lf 67624059232283) (lf 67624059232283)) (node (lf 122609976631447) (lf 747672308289945608) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955257345633878072) (lf 1107967979624628246) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859659787) (lf 9298122862643030704144) (lf 50029859659787) (lf 50029859659787)) (node (lf 2105535) (lf 7822320306140008218676) (lf 2105535) (lf 2105535)) (node (lf 8389369947) (lf 9395798028) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 135247849914394) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 137455329034356) (lf 13356032135)) (node (lf 828759099802173576) (lf 8043537106642709839900) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 121509793849485) (lf 9298239993616737894484) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 1125977980356329486) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113810124955787) (lf 3514795) (lf 1108016358136594536) (lf 113810124955787)) (node (lf 1098981675520925844) (lf 7527028273677414498334) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 120410953375891) (lf 1126030759531855982) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011597390000) (lf 1125981278891212820) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 954862087519248530) (lf 1144024269602144328) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 9297942731852075089960) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 909801896486141960) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229371) (lf 9076861016248450646038) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736230924) (lf 7526983234382605828120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734143692805) (lf 9150666023434607001652) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832738461) (lf 76972793823244) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 1071947978161668134) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 3375425) (lf 130849266532402) (lf 92919001391241)) (node (lf 97318524477583) (lf 7822239228152575868956) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 747686058359308302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792233005) (lf 81368424071188) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 7600869293167915466782) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 7748272096877392019464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028021) (lf 747680004871340054) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985504407) (lf 5829873768000938803216) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 9371900844932887904296) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 9003074032256896827400) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366109) (lf 16375513114) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550765582) (lf 7379481339386699038744) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023109831) (lf 9150539923744552026166) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 666610817155891214) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 9002956955159259398182) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 15972810820) (lf 1597587)) (node (lf 1474728) (lf 7896161310237346398232) (lf 1474728) (lf 1474728)) (node (lf 972891882211819656) (lf 9298239979323086733370) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 747675606824828942) (lf 1777873) (lf 1777873))) (node (node (lf 1155085) (lf 3457357) (lf 130849266532420) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 7822338307344378200092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5436465225) (lf 10805379098) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058031) (lf 134150351650836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5570453523) (lf 3359103) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 9150422816960100646942) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907479) (lf 9002686722688942260232) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775308983) (lf 82470351814678) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6789122479188201341064) (lf 7379481334988652527632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516153) (lf 7822347324439237607470) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 675616914483101708) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634616894) (lf 137447141310490) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 15972810856) (lf 2617434119)) (node (lf 1035927981128999046) (lf 7895918118056491204636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8634058124478159274122) (lf 9150539936938691559502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577847527) (lf 78072305451022) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3359063) (lf 1098989367538286666) (lf 1171471)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 115454224400417) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 1071938082557165588) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 878304192522305566) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751533025091610) (lf 8043735266125826129950) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068487) (lf 9127362568) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812229816) (lf 9076689879462610255894) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85231410240267290920763402) (lf 6862891440528599253016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2105533) (lf 7822347327737772490804) (lf 2105533) (lf 2105533)) (node (lf 6241820701) (lf 129751768203276) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 1108016358136594458) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13745036271621) (lf 3326259) (lf 6979878962) (lf 13745036271621)) (node (lf 1351139265865949196) (lf 7895981168451274506268) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1062970472298815690) (lf 9298276037806919712880) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960235) (lf 6124994653782087483412) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 1126035154961088616) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 9150341752166807830558) (lf 34638307680295) (lf 34638307680295)) (node (lf 8929206032956583854226) (lf 630578716367486984) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846348531) (lf 9224443974938138624020) (lf 16846348531) (lf 16846348531))) (node (node (lf 30238650343447) (lf 1144030866671910996) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107741) (lf 7600959370658021179432) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1071931485487398920) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791643) (lf 91264028819482) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 990879889489035404) (lf 8043492068447412797464) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5704818693) (lf 7896044233139708969014) (lf 5704818693) (lf 5704818693)) (node (lf 6376087631) (lf 1107962482066489356) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 91266444984358) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753158) (lf 3506497) (lf 1071986461069115442) (lf 756688309946753158)) (node (lf 131403384938639) (lf 7379535384781250838556) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 10805739540) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 1071938082556821524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697043081) (lf 3473785) (lf 114908697043081) (lf 114908697043081)) (node (lf 855785096552431766) (lf 9297969747952281223198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510330785941) (lf 9076437670186895654920) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863540) (lf 747680008495218710) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 6715326495144419672198) (lf 7379400270195359711248) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309023) (lf 9298239969427482083368) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 78074720927756) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 108856349179930) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999887088878010510) (lf 7600878297068635340824) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8486466154191170060422) (lf 9298276005921082507318) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587343) (lf 6124994650483552600078) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 1125991174495862822) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 852018) (lf 90117)) (node (lf 270367) (lf 7600959361861928157208) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 8855364999165921312826) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 675618016410648590) (lf 761945) (lf 761945))) (node (node (lf 1138699) (lf 3211591) (lf 1108019656671526962) (lf 1138699)) (node (lf 8781505959783715618958) (lf 8043618171436002656284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 945837291111456788) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135037413930401964) (lf 747678906567671828) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7674638256168252833928) (lf 3244411) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 7822239229252087496734) (lf 1515577) (lf 1515577)) (node (lf 1098997070630109332) (lf 7748299118475156291592) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69827109511255) (lf 111060741341206) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7896026205551422750854) (lf 6715326490739862650896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819325111) (lf 7896161321232462676012) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 5534689831825006821388) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 134148203626522) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 13288407110) (lf 1409392645)) (node (lf 1324083581899038726) (lf 9371909843336049639448) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1486237360156401674) (lf 8855392028460266979400) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925351) (lf 9530015758) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 1108015258624950340) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 8855364982673246896156) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 557089) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485231) (lf 945837291111596052) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 7822320294045380313118) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 74771354304520) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363734) (lf 1125982378402398230) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 17044376608779) (lf 7600959357463881646096) (lf 17044376608779) (lf 17044376608779)) (node (lf 1056825) (lf 9150404814656219037748) (lf 1056825) (lf 1056825)) (node (lf 1126021967399051474) (lf 91268860657676) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889919) (lf 1062960569982205978) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208302727) (lf 3506473) (lf 134156257230956) (lf 11208302727)) (node (lf 10920940896786848227336) (lf 9371657643955939688476) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 100344827939109294114947140) (lf 9298239990318203011150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 945833994053369870) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 3539291) (lf 1108000964973756498) (lf 43433863667727)) (node (lf 93091568025198314593337364) (lf 9298239962830412316700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12470404365078758055954) (lf 1126008769299300422) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111225898279994892218925104) (lf 909808495569223700) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 99516339658901) (lf 981891931754414110) (lf 99516339658901) (lf 99516339658901)) (node (lf 16778772667) (lf 9150566932148176764958) (lf 16778772667) (lf 16778772667)) (node (lf 9076798002144061571222) (lf 130851011411976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 1062931982680129558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 6198817661073102192664) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 8043735278220454035508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 76970377756684) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 129753513033766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3506485) (lf 137447141310514) (lf 40133852274697)) (node (lf 15906349229) (lf 7895990175650529263644) (lf 15906349229) (lf 15906349229)) (node (lf 61028331806791) (lf 666609719321985036) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250187) (lf 7748308132271480815636) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 6715398556030482104350) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327135158341) (lf 630578721601978376) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 82467935698966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650327047) (lf 5829855753602429288464) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 7822347321140702724136) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 945830695518486536) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034554964132026) (lf 409626) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 17044242358287) (lf 6420223625954293252120) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468216364308684806) (lf 7896107283534492270646) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 6376054815) (lf 1098955282677825548) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 909818391173873702) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 16509747250) (lf 155659)) (node (lf 1319071) (lf 9298059816646293913624) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877768) (lf 9150539925943575281722) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827037) (lf 78069889187854) (lf 1827037) (lf 1827037))) (node (node (lf 1812062219) (lf 3490121) (lf 1098989367538040900) (lf 1812062219)) (node (lf 3288719401) (lf 9371783744745506291740) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491847) (lf 10805755926) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574767) (lf 9932521492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (node (lf 3825639465) (lf 7379535385880762466334) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 82472499068936) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537923153974) (lf 130851950936086) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054252200188107210760) (lf 8043492064049366286352) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 7896044228741662457902) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961290) (lf 666609715228344332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345000124) (lf 111055641018394) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 134153975529546) (lf 1006706695)) (node (lf 96218610196615) (lf 6420178592157042720796) (lf 96218610196615) (lf 96218610196615)) (node (lf 129206375243915) (lf 9298122893429356281928) (lf 129206375243915) (lf 129206375243915)) (node (lf 133056612319426) (lf 129751902421006) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 112711552868493) (lf 3293523) (lf 1108019656671526980) (lf 112711552868493)) (node (lf 16174686377) (lf 8043735265026314502172) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 852001) (lf 14027448521) (lf 14027448521)) (node (lf 140203773255855) (lf 1107966880112853012) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 9150485867354883948574) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1062924286098096136) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393833) (lf 1062931982679834646) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738724379) (lf 7822347307946563190800) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 8043618184630142189620) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 9002758782482003574796) (lf 1810525) (lf 1810525)) (node (lf 9445881521099733975230) (lf 129749620686874) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 135255903092846) (lf 13355835527)) (node (lf 97318121824393) (lf 7600815248872875294748) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323595) (lf 9371909876321398472788) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161833) (lf 1062927584633618446) (lf 7584161833) (lf 7584161833))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 1099008059235991656) (lf 81605370723245044522893318)) (node (lf 12685058197) (lf 6715371534432717832222) (lf 12685058197) (lf 12685058197)) (node (lf 120410953392339) (lf 134151224066152) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837136) (lf 9076743921558627172372) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 810733705035423890) (lf 954870335600754742) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094124061) (lf 7379481348182792060968) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 74771354501128) (lf 1777753) (lf 1777753)) (node (lf 1702429936633724986) (lf 1125982378402840598) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 33537051025421) (lf 6715326495137909162008) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 9150548929844295155764) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 891789696731480076) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 91264028917798) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869319544422404) (lf 3522871) (lf 115455700910130) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 8043591149838238384156) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 88520081833996) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930637) (lf 747678904554307604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361882121) (lf 3277175) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 8043564129339985739806) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 639585917232857096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 1098960780235325462) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84023517546404981246148614) (lf 7822104113566684741648) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091053) (lf 9371873823335123632168) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1098953083654569992) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084845) (lf 851994) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882915343) (lf 9297915701458217795608) (lf 52228882915343) (lf 52228882915343)) (node (lf 113812943986823) (lf 9298086854736732602422) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070935) (lf 81373390077966) (lf 14967070935) (lf 14967070935)) (node (lf 3326217) (lf 9224281855247157641254) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 14093533252) (lf 1597575)) (node (lf 12148121769) (lf 8855364980474223640600) (lf 12148121769) (lf 12148121769)) (node (lf 972891882211819656) (lf 9150566947541339553850) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1810649) (lf 1062927584632979470) (lf 1810649) (lf 1810649))) (node (node (lf 13624254603) (lf 3293515) (lf 1098993765584617540) (lf 13624254603)) (node (lf 3288670225) (lf 8043681221830785957916) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 1071945232067444758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740299874350) (lf 9932963860) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5570224147) (lf 3473789) (lf 5570224147) (lf 5570224147)) (node (lf 8120639529) (lf 7896044219945569435678) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 7453160220494521352200) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 82467935895574) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119307280507029) (lf 7600815242275805528080) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325167) (lf 7600959373956556062766) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 9224038646573628030988) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 130849266237466) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 129756465823826) (lf 1543626759)) (node (lf 127005875364007) (lf 7379409283991684235292) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 7896161339924160348238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958573) (lf 78069889384462) (lf 958573) (lf 958573))) (node (node (lf 918828891648401546) (lf 3424597) (lf 1107994367903989830) (lf 918828891648401546)) (node (lf 1378131176279400466) (lf 8043744272225569259548) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16174948557) (lf 15973228654) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762365821102) (lf 945837291111743508) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980732527781374738436) (lf 963877533110681628) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 7822347315643144585246) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116164807) (lf 747672309497905160) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1125982378402545686) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738740763) (lf 9298239956233342550032) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 8855337974269622157364) (lf 1548473) (lf 1548473)) (node (lf 6241869853) (lf 111060070252556) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 1099008059235991578) (lf 1056895) (lf 1056895)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 137455463252086) (lf 7305658333200028598407)) (node (lf 1417261) (lf 9297915703657241051164) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 9298276022413756923988) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642281) (lf 9003074035555431710734) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113811198697611) (lf 3539297) (lf 1126030756914511976) (lf 113811198697611)) (node (lf 1499191) (lf 7822176178857304195102) (lf 1499191) (lf 1499191)) (node (lf 8929206034056162730178) (lf 5239505895649074839560) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 9003074038853966594068) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087519273109) (lf 963882483530252364) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 945830694041976840) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 9076897045045469675542) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121506572181645) (lf 7600770210677578252312) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899512325) (lf 9298239976024551850036) (lf 4899512325) (lf 4899512325)) (node (lf 16980353181) (lf 1062926485121695756) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1098969576328544294) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110511187435657) (lf 3408193) (lf 134148204068914) (lf 110511187435657)) (node (lf 131403519221927) (lf 7896026204447548293148) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 891801246435426318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 891794094777647124) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322663) (lf 7822230222052832739358) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 639585920856735752) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641074869) (lf 747680006079299606) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782161559) (lf 6198808649475800924176) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341807) (lf 8855401018067335692328) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 5460875833932270125068) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 16509747226) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 105014031999119) (lf 7600842268271616311320) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466157489772093634) (lf 9298113876334496874550) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 14967038159) (lf 8707529813608332689422) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 1062940778773151782) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 106662426919046) (lf 3277083) (lf 16375513156) (lf 106662426919046)) (node (lf 1474732) (lf 8855392002071987912728) (lf 1474732) (lf 1474732)) (node (lf 118761216090248) (lf 9298276008120105762874) (lf 118761216090248) (lf 118761216090248)) (node (lf 2105561) (lf 747675608032788494) (lf 2105561) (lf 2105561))) (node (node (lf 24740957921293) (lf 3490125) (lf 134148204068932) (lf 24740957921293)) (node (lf 11879702701) (lf 8043699236229295472668) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 129753177489434) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 135249863294996) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 9297996769550045495326) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 9076473698983914684424) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421719) (lf 1062931982679687190) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7969714099905612644488) (lf 7822203192758487072784) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516145) (lf 7896161322331974303790) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 7748308127873434304524) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186097745982) (lf 108858631045146) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 16375513192) (lf 4764917767)) (node (lf 1035927981531652230) (lf 8043492070646436053020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 9298113889528636407886) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 1062927584633323534) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 3424599) (lf 1107996566927245386) (lf 25840603766799)) (node (lf 31339638579221) (lf 8855419025868775440412) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948497) (lf 10805379140) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946281) (lf 1098959680724041748) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235091) (lf 900827138461597726) (lf 117108257235091) (lf 117108257235091)) (node (lf 12752224443) (lf 9298113863140357341214) (lf 12752224443) (lf 12752224443)) (node (lf 122609976533143) (lf 111059801817096) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315055288) (lf 9076707893861119770646) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590831888008332066826) (lf 7600761203478323494936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515697) (lf 8043708256622689763380) (lf 1515697) (lf 1515697)) (node (lf 8389369933) (lf 130851279847436) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 11140481062) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541129293829) (lf 3375413) (lf 129749620391986) (lf 22541129293829)) (node (lf 11068532865974057410572) (lf 8043555121041219354652) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 990906280989769868) (lf 88520216551438) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846266603) (lf 82473304375316) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842263877932630150) (lf 3309935) (lf 9003083094431732973676) (lf 7600842263877932630150)) (node (lf 34638307680279) (lf 9297915704756752678942) (lf 34638307680279) (lf 34638307680279)) (node (lf 8929206034056095482002) (lf 76974940848136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 9224470996535902896148) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 1135024766928781398) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107381) (lf 7822320299542938452008) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1098953083654275080) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 909818389160312858) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 990895282853224596) (lf 8855148807692109463576) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11953868503918762827780) (lf 8043618185729653817398) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604059) (lf 1125976880844406796) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 1071947978161815590) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609030) (lf 3522881) (lf 1099008059235991602) (lf 900803498022609030)) (node (lf 855780697969049742) (lf 7527109337371195686940) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912858300559) (lf 17248190484) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127393965) (lf 1098959680723697684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6493974569610265067656) (lf 3506553) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974287311014) (lf 6863008537417445982238) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704470319253) (lf 5534689829625983565832) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004367540) (lf 9076545764274534137878) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7895918115861830975622) (lf 7600761199080276983824) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 9372080988917983051816) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 639588116256112652) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 115454224252954) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581619609750) (lf 9297978751853001097240) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8486466157489704943750) (lf 8043681238323460374586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14966972575) (lf 82472901722126) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 9003074048749571244070) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 15838576690) (lf 155653)) (node (lf 270365) (lf 7822320290746845429784) (lf 270365) (lf 270365)) (node (lf 57729796874311) (lf 9150512904345811009594) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056861) (lf 9076473702282449567758) (lf 1056861) (lf 1056861))) (node (node (lf 1006739467) (lf 3260743) (lf 1098987168514752580) (lf 1006739467)) (node (lf 1071961176664227982) (lf 8855274910680699322396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 1062938032678469652) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399170220) (lf 747678908983590932) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1204243) (lf 3277179) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 8043600158137004769310) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653364884) (lf 666607518621007880) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511223) (lf 115458787917846) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1253401) (lf 6862900443329807499280) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9298122878036193493036) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 666609712409772044) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527069) (lf 135247849472026) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 129755660517446) (lf 4630618117)) (node (lf 1324087979945549830) (lf 9298239960631389061144) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1486237360290619402) (lf 9150539933640156676168) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990887) (lf 111060204470286) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3195219) (lf 1126029657402867780) (lf 95117487743115)) (node (lf 11879686289) (lf 9298086840443081441308) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 1318980) (lf 5436416017) (lf 5436416017)) (node (lf 131407411798191) (lf 81370840186900) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416524441) (lf 7896107270340352737310) (lf 12416524441) (lf 12416524441)) (node (lf 135804250415315) (lf 891787497707880456) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 891795194289618966) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 32437673631771) (lf 7822320286348798918672) (lf 32437673631771) (lf 32437673631771)) (node (lf 1056817) (lf 9297978767246163886132) (lf 1056817) (lf 1056817)) (node (lf 1126021967399051466) (lf 747674507313201164) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578824415) (lf 1062964968028782618) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355786375) (lf 3375405) (lf 135255768875116) (lf 13355786375)) (node (lf 11879653543) (lf 6420223628153316507676) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 9298276019115222040654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1108016365720617126) (lf 8707809036785230168078) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 1126015363751673938) (lf 81604190059559036492267526)) (node (lf 11363716799950966136852) (lf 9372080982320913285148) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1522263958689046546) (lf 945866983227408458) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 132507192107217) (lf 8707773011286746021908) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525703317) (lf 1135014319085289502) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 9298140884738121613342) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 134149546344456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727731871803) (lf 1071939182069088278) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 6346391613663047041048) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 8855392017465150701620) (lf 1630403) (lf 1630403)) (node (lf 16980353243) (lf 945832893065084940) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 134151559610406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 108858631045170) (lf 40134926016521)) (node (lf 15906218125) (lf 8043564128240474112028) (lf 15906218125) (lf 15906218125)) (node (lf 61028331806735) (lf 1157506477490077708) (lf 61028331806735) (lf 61028331806735)) (node (lf 1126030764565946570) (lf 675621314945531924) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 9346855575561) (lf 3539313) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 6862972508620426952734) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 5534662808028219293704) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 945838390623027222) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447049751) (lf 6420151563962208682000) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 7896134297435675148328) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 8707809033486695284744) (lf 14564384921) (lf 14564384921)) (node (lf 9298289549712696230074) (lf 557082) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 34636696870935) (lf 6715371531134182948888) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762355195910) (lf 9371846809433940754486) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8523604047) (lf 1125976880844701708) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 8707773021182350671910) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1161938600137375748) (lf 3408153) (lf 16778215474) (lf 1161938600137375748)) (node (lf 1319069) (lf 7822347312344609701912) (lf 1319069) (lf 1319069)) (node (lf 114912455614601) (lf 9298113878533520130106) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827033) (lf 891790796242763790) (lf 1827033) (lf 1827033))) (node (node (lf 5033287691) (lf 3195211) (lf 1126010965704917060) (lf 5033287691)) (node (lf 3288719377) (lf 7600959364060951412764) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 88520753217558) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826438094895) (lf 9932668948) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 3825639449) (lf 7527109338470707314718) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 675614714251886600) (lf 48934106587159) (lf 48934106587159)) (node (lf 1684412239320891446) (lf 134150485868566) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 84628054252200188107194376) (lf 8855148803294062952464) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 8043618181331607306286) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 7453151215494289850380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513899808129212) (lf 115454224400410) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 135253487173706) (lf 1543577607)) (node (lf 127005338443943) (lf 6641539521041959993372) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 9298239987019668127816) (lf 129207314800843) (lf 129207314800843)) (node (lf 893033) (lf 134149948997646) (lf 893033) (lf 893033))) (node (node (lf 112711552966797) (lf 3342675) (lf 1126034055449444420) (lf 112711552966797)) (node (lf 16174686353) (lf 8855392004271011168284) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 1319016) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017742) (lf 1125981278890770452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190509573) (lf 878304192388087836) (lf 46731190509573) (lf 46731190509573)) (node (lf 33539064487963) (lf 9298059819944828796958) (lf 33539064487963) (lf 33539064487963)) (node (lf 122609976631495) (lf 1098953083653931016) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 1071939182068793366) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859659795) (lf 8855391997673941401616) (lf 50029859659795) (lf 50029859659795)) (node (lf 1564849) (lf 9150422829054728552500) (lf 1564849) (lf 1564849)) (node (lf 6241869909) (lf 9076545758776975998988) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099197104318) (lf 130849266532378) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 137454926381166) (lf 11208417415)) (node (lf 11879653513) (lf 7822176177757792567324) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 9150566961834990714964) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032777) (lf 1098956382189453326) (lf 8121032777) (lf 8121032777))) (node (node (lf 113809185431687) (lf 3473761) (lf 1108015258624950376) (lf 113809185431687)) (node (lf 16443220149) (lf 6862945487022662680606) (lf 16443220149) (lf 16443220149)) (node (lf 133605092925651) (lf 137449758998632) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464107209818288) (lf 1071938082557460500) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 954848893111279762) (lf 981891933633462330) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8389107771) (lf 7527055300772736909352) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 74773770420232) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 8781713111068560949270) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 51129237069837) (lf 6862900447727854010392) (lf 51129237069837) (lf 51129237069837)) (node (lf 42336097181701) (lf 9150566944242804670516) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832803997) (lf 909804095509397516) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 891803990382493734) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 3506491) (lf 1098993765584617522) (lf 92918464454791)) (node (lf 61026049777679) (lf 6863008536317934354460) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104501263) (lf 141296639967244) (lf 52232104501263) (lf 52232104501263)) (node (lf 68727060930605) (lf 9932324884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398537) (lf 3309943) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 6862999530218191224862) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 639585918440816648) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 1107967979624284182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84023517546408279781031942) (lf 7895891089861657165840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091037) (lf 7896161319033439420456) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1107960283043528712) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 15838576666) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52231030431771) (lf 7895981166252251250712) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023060679) (lf 7896161326730020814902) (lf 127008023060679) (lf 127008023060679)) (node (lf 14967070927) (lf 666610813532012558) (lf 14967070927) (lf 14967070927)) (node (lf 3244301) (lf 945847188192903206) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 852036) (lf 1204363)) (node (lf 12081004712) (lf 9298086838244058185752) (lf 12081004712) (lf 12081004712)) (node (lf 114362699792520) (lf 9298140900131284402234) (lf 114362699792520) (lf 114362699792520)) (node (lf 1810641) (lf 1071934784021938190) (lf 1810641) (lf 1810641))) (node (node (lf 13624270987) (lf 3342667) (lf 1108000964973576260) (lf 13624270987)) (node (lf 7583703081) (lf 8855337961075482624028) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1125988427595989014) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735783) (lf 129752305074196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3422773267) (lf 3506557) (lf 3422773267) (lf 3422773267)) (node (lf 8120639513) (lf 8043618172535514284062) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 7748308125674411048968) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672183) (lf 891795194289471510) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 101715094462601) (lf 7895963147455695224848) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325151) (lf 7822320302841473335342) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 82472767504396) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243728991) (lf 134148203773978) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 134154512400466) (lf 2617368583)) (node (lf 819750800968704134) (lf 7600770212876601507868) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8634004080183119200394) (lf 8043735292514105196622) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 892997) (lf 78072305303566) (lf 892997) (lf 892997))) (node (node (lf 918828892453707914) (lf 3490133) (lf 9002956974950468698186) (lf 918828892453707914)) (node (lf 1378133375302656018) (lf 8855401011470265925660) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14027432081) (lf 16778535034) (lf 14027432081) (lf 14027432081)) (node (lf 9372026984762097385646) (lf 81370840334356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840614172431630340) (lf 981891931620196380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 67624193450011) (lf 8043708244528061857822) (lf 67624193450011) (lf 67624193450011)) (node (lf 118211661586583) (lf 9076545756577952743432) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284696) (lf 7748524306153106620438) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 50031738707987) (lf 5829873772398985314328) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548465) (lf 9150485879449511854132) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 115458116829196) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 1108015258624950298) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1122313) (lf 3277107) (lf 111055641018418) (lf 1122313)) (node (lf 1351112876781576204) (lf 6862963500321660567580) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 130306155323533) (lf 9298239994716249522262) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 9076861011850404134926) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3211631) (lf 1108019656671527016) (lf 113811198828687)) (node (lf 31339772796967) (lf 7895963155152276619294) (lf 31339772796967) (lf 31339772796967)) (node (lf 8043744303020015894674) (lf 5460866824533992112136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 9076861015148939018260) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237015) (lf 1144026468625399884) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9297978760649094119464) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 74773770567688) (lf 5973385289) (lf 5973385289)) (node (lf 140204578857179) (lf 11140382746) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 121508719730837) (lf 7822131139562495524888) (lf 121508719730837) (lf 121508719730837)) (node (lf 5704884293) (lf 9298276004821570879540) (lf 5704884293) (lf 5704884293)) (node (lf 1826911) (lf 1071933684510654476) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 909818389160558630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3440961) (lf 135247849914418) (lf 110512261177481)) (node (lf 105015105872015) (lf 8043600157037493141532) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 88520216346638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091597) (lf 81370839990292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322647) (lf 8043591150937750011934) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307530389) (lf 8707502788712033533960) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 7305658333195195957270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 6420169578360718196752) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341791) (lf 9298122875837170237480) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278171) (lf 5534662810227242549260) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 16778215450) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218043535) (lf 8043564126041450856472) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 9371909859828724056118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114587351) (lf 9224038647673139658766) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 1071947978162110502) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 872488965) (lf 3293467) (lf 16509747268) (lf 872488965)) (node (lf 1368103) (lf 9298113859841822457880) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7822347338732888768584) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 7748380186566983991310) (lf 1777825) (lf 1777825))) (node (node (lf 42333143965709) (lf 3359055) (lf 135247849914436) (lf 42333143965709)) (node (lf 11879702697) (lf 9298077833243826683932) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1125991177113255974) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735727) (lf 137448886583316) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 9371783745845017919518) (lf 16711622839) (lf 16711622839)) (node (lf 103367511432038939215151174) (lf 747672307484540936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323415) (lf 1071939182068645910) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7969822190145161576596) (lf 8855247882485865283600) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1056831) (lf 9298239972726016966702) (lf 1056831) (lf 1056831)) (node (lf 138003407855819) (lf 675616916899020812) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 1071965570347876378) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4765048839) (lf 3408169) (lf 16509747304) (lf 4765048839)) (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 9371900865823608832078) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1098956382189158414) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 3473751) (lf 9003074068540780544074) (lf 43432789811215)) (node (lf 33538661834773) (lf 9150566931048665137180) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855378520966094717072) (lf 134148203773985) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129454063665) (lf 1107966880113000468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 918841536971112478) (lf 99516339626131) (lf 99516339626131)) (node (lf 137451705696443) (lf 8043744273325080887326) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116066455) (lf 115457848393736) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180837560) (lf 8707809041183276679190) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 85232590957989897477251090) (lf 7822122132363240767512) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1515681) (lf 8855364995867386429492) (lf 1515681) (lf 1515681)) (node (lf 6241755165) (lf 134149814779916) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 11140628518) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133315338245) (lf 3391797) (lf 130849266237490) (lf 40133315338245)) (node (lf 11879686285) (lf 9297933718055750565916) (lf 11879686285) (lf 11879686285)) (node (lf 1062970472298815628) (lf 88520619204628) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726091) (lf 675621311321653268) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600842271574581174410) (lf 3342703) (lf 9076870070726705397868) (lf 7600842271574581174410)) (node (lf 30239992635415) (lf 6862963501421172195358) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 630578717978099720) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 747680004065935382) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447000599) (lf 1144031966183538774) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107373) (lf 7896107275837910876200) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1107960283043233800) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501134042) (lf 945847186716147738) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 990895282853224588) (lf 9150296712871999160344) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1630279) (lf 9150422830154240180278) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 9002920912068589207564) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1098969576328691750) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631238) (lf 3547567) (lf 1108015258624950322) (lf 900812294115631238)) (node (lf 1071961176731410598) (lf 7600896313666168111132) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405666967751) (lf 88520618557460) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063399416012) (lf 1107966880112656404) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7674566190327676371080) (lf 3539321) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974287310998) (lf 7379517371482252951582) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134704738771093) (lf 81372987424776) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 9224119716864478986262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551489900690) (lf 7822122127965194256400) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228243487) (lf 8043618180232095678508) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 639588117464072204) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245805) (lf 6979731482) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 999903581619609742) (lf 9371765728147973521432) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 8043699252721969889338) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 675618012786769934) (lf 17114587295) (lf 17114587295)) (node (lf 3178773) (lf 557106) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 15972810802) (lf 90119)) (node (lf 270361) (lf 7896107267041817853976) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 9298086856935755857978) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056857) (lf 747675606019424270) (lf 1056857) (lf 1056857))) (node (node (lf 1812045835) (lf 3293511) (lf 945866977925742660) (lf 1812045835)) (node (lf 1450033) (lf 9150422815860589019164) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 1098959680723755028) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 9002758786880050085908) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 3309947) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 9150404802561591132190) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716052) (lf 675614712641273864) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 66528440148023) (lf 10067181590) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13745439023113) (lf 7379409277394614468624) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 6863008546213539004462) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 6124985642184786214924) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345131228) (lf 137447141163034) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 13556842570) (lf 4630683653)) (node (lf 1324087980348203014) (lf 6198817663272125448220) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 120410416455883) (lf 9298113886230101524552) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892547) (lf 115458251046926) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3227987) (lf 1099009158747635780) (lf 95118293049483)) (node (lf 16174686381) (lf 9371873816738053865500) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 1056836) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452495) (lf 1071938082557018132) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004497941) (lf 878288798956634136) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 8043681222930297585694) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 945830694041632776) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372058511608756486326) (lf 945838390623371286) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 50029859676187) (lf 7896107262643771342864) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 7600896326860307644468) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1126020867820241098) (lf 747674508521160716) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140204578824383) (lf 1098993765584617498) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 137454792163436) (lf 10134610055)) (node (lf 12416524455) (lf 6862945485923151052828) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114947084) (lf 8855401042256591503444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121098345) (lf 9002956941965119864846) (lf 8121098345) (lf 8121098345))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 9076861049233799479378) (lf 81605370651179753903570950)) (node (lf 12416622741) (lf 6346436652957855711262) (lf 12416622741) (lf 12416622741)) (node (lf 1522266157712302098) (lf 111061479784522) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 132507192107185) (lf 945837292588253204) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 954870334661230632) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124085) (lf 9371927861033094037534) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061472918) (lf 135249057988616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 1098960780235964438) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 6420178589958019465240) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663171) (lf 9150539922645040398388) (lf 1663171) (lf 1663171)) (node (lf 14832853149) (lf 76972793675788) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 135251071254566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 111057654333490) (lf 40134926082057)) (node (lf 1062952877965025420) (lf 9297942725255005323292) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 10805673996) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 9076473705580984451092) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 3211639) (lf 26939175854089) (lf 26939175854089)) (node (lf 93694038668630720082395158) (lf 7379481342685233922078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158293) (lf 6124958618387998687240) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 82470351618070) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84022336846697872777953286) (lf 7379382255796850196496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16980091061) (lf 8855364989270316662824) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 1062924286098735112) (lf 14564368585) (lf 14564368585)) (node (lf 9372076526007534436538) (lf 13288128538) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 52228882915351) (lf 7600815246673852039192) (lf 52228882915351) (lf 52228882915351)) (node (lf 1468220762757849094) (lf 7822347328837284118582) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 6375989279) (lf 9003074034455920082956) (lf 6375989279) (lf 6375989279)) (node (lf 3260681) (lf 9002920926362240368678) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 13288128580) (lf 1138823)) (node (lf 1319065) (lf 7896134288639582126104) (lf 1319065) (lf 1319065)) (node (lf 119310502125705) (lf 8043744288718243676218) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827025) (lf 909805195020681230) (lf 1827025) (lf 1827025))) (node (node (lf 5033385995) (lf 3244363) (lf 115455700910148) (lf 5033385995)) (node (lf 3288702993) (lf 7822320292945868685340) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 141297311350806) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740367253550) (lf 111060607123476) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 7600896314765679738910) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 675614715459846152) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537855774774) (lf 135249997512726) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84122774184073) (lf 6420223621556246741008) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 9297996778346138517550) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357895706) (lf 8707529812508821061644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872510601273245884) (lf 6979878938) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 137452510462026) (lf 2617319431)) (node (lf 100616656707719) (lf 6715326497336932417564) (lf 100616656707719) (lf 100616656707719)) (node (lf 129206509461643) (lf 9298276015816687157320) (lf 129206509461643) (lf 129206509461643)) (node (lf 958569) (lf 135249460641806) (lf 958569) (lf 958569))) (node (node (lf 774704907479523466) (lf 3375445) (lf 9002956972751445442630) (lf 774704907479523466)) (node (lf 32439284441139) (lf 9298113862040845713436) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 2105448) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762366017710) (lf 891794094777991188) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 900827138327379996) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232307) (lf 9371846796239801221150) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804653068499) (lf 91268592222216) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 1098960780235669526) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 32437673615371) (lf 9371900831738748370960) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564833) (lf 9297996781644673400884) (lf 1564833) (lf 1564833)) (node (lf 6241869901) (lf 9395650572) (lf 6241869901) (lf 6241869901)) (node (lf 9445881518900173848766) (lf 134148204068890) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 135256305746036) (lf 13355901063)) (node (lf 12416524425) (lf 7895963154052764991516) (lf 12416524425) (lf 12416524425)) (node (lf 130306960629963) (lf 9298140914424935563348) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121032745) (lf 1107963581578412046) (lf 8121032745) (lf 8121032745))) (node (node (lf 96217938911371) (lf 3490145) (lf 1126029657402867816) (lf 96217938911371)) (node (lf 16443154581) (lf 7379454321087469649950) (lf 16443154581) (lf 16443154581)) (node (lf 133605361377491) (lf 1126029660020228204) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731607728) (lf 1107966880113295380) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 954862087250813074) (lf 963880284506996808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4094074925) (lf 7822203205952626606120) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 1071931485487251464) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140459) (lf 9003074039953478221846) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 51131384569883) (lf 7379409281792660979736) (lf 51131384569883) (lf 51131384569883)) (node (lf 5704851525) (lf 9298140896832749518900) (lf 5704851525) (lf 5704851525)) (node (lf 16980353229) (lf 945832893065232396) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 91266444836902) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261111943) (lf 3350935) (lf 129749620686898) (lf 110512261111943)) (node (lf 91277957943850287122137102) (lf 7600878299267658596380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 1125988426924900364) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722466349) (lf 81367216111636) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907356971112272592904) (lf 3342711) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669463) (lf 7379508364282998194206) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726246480931749908) (lf 7453124191697502322696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028053) (lf 91269531746326) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118207768879251) (lf 9297843639466133225488) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 8781713103371979554824) (lf 14564270233) (lf 14564270233)) (node (lf 68727732019261) (lf 15972810778) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550798358) (lf 6862972505321892069400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 118210990497927) (lf 8043735279319965663286) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587355) (lf 666610814739972110) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 8707809049979369701414) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597579) (lf 3195163) (lf 15838576708) (lf 1597579)) (node (lf 1409192) (lf 9371873814539030609944) (lf 1409192) (lf 1409192)) (node (lf 118760746303624) (lf 9371927876426256826426) (lf 118760746303624) (lf 118760746303624)) (node (lf 1810593) (lf 1107963581577773070) (lf 1810593) (lf 1810593))) (node (node (lf 111060205011083) (lf 3391821) (lf 1126015363751493700) (lf 111060205011083)) (node (lf 7583703057) (lf 9298059818845317169180) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 10805084186) (lf 1712209) (lf 1712209)) (node (lf 132507192058063) (lf 130851816718356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (node (lf 12416639157) (lf 8855274911780210950174) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 675614717875765256) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775440087) (lf 909809593067388950) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 119307280507017) (lf 9297915697060171284496) (lf 119307280507017) (lf 119307280507017)) (node (lf 9371806279240076607646) (lf 8855337970971087274030) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066955) (lf 675616913275142156) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634747966) (lf 135247849619482) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 15838576744) (lf 4764852231)) (node (lf 1035923583082487942) (lf 7822131141761518780444) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8634058123378647646346) (lf 8855392031758801862734) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958533) (lf 945833992576860174) (lf 958533) (lf 958533))) (node (node (lf 918828892453732493) (lf 3539285) (lf 1062960569982451786) (lf 918828892453732493)) (node (lf 1378133375436873746) (lf 9298122869240100470812) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16174948553) (lf 10805379122) (lf 16174948553) (lf 16174948553)) (node (lf 9372022478413690945710) (lf 1062930883168206868) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840616371454885892) (lf 1144021518205829148) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924949019) (lf 7896161313535881281566) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164759) (lf 9127215112) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284664) (lf 891795196571336726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50031738707979) (lf 6715317487938654404632) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548449) (lf 9150503893848021368884) (lf 1548449) (lf 1548449)) (node (lf 8389369941) (lf 9396092940) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 1099009158747635738) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13745036271623) (lf 3309875) (lf 115454224400434) (lf 13745036271623)) (node (lf 11068532865974057410572) (lf 7600833263271384809500) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629901) (lf 9372081014206750490710) (lf 130306960629901) (lf 130306960629901)) (node (lf 66527500509225) (lf 675621309711040532) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6420178585566483398790) (lf 3244399) (lf 1126034055449444456) (lf 6420178585566483398790)) (node (lf 31339772796951) (lf 8043537107742221467678) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 5534653800828964536328) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 9224434967738883866644) (lf 16443662547) (lf 16443662547))) (node (node (lf 17044108140551) (lf 963886881576763476) (lf 17044108140551) (lf 17044108140551)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1062924286098440200) (lf 8120901717) (lf 8120901717)) (node (lf 140204578857147) (lf 91262820859930) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 846764701413179532) (lf 7895918115857467949080) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5167947781) (lf 7600896327959819272246) (lf 5167947781) (lf 5167947781)) (node (lf 6376087639) (lf 1098955282677530636) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 945847186716393510) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 137447141605426) (lf 110512261243017)) (node (lf 131404458746023) (lf 9297978754052024352796) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300615) (lf 1107974028549603342) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091565) (lf 1062930883167862804) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 9150395795362336374814) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206611) (lf 9002650693891923230728) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 7748380190965030502422) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118209782210711) (lf 6862891436130552741904) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 9371909852132142661672) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 639588114645499916) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 4563812378) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771900802154638) (lf 7379517368183718068248) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486430125394151096454) (lf 9298140897932261146678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038111) (lf 675618011176157198) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 1107976775717945382) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1409359877) (lf 3326235) (lf 16778215492) (lf 1409359877)) (node (lf 30239724216359) (lf 8855401009271242670104) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 8855365006862502707272) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 747675610448707598) (lf 1712289) (lf 1712289))) (node (node (lf 42334217707533) (lf 3408207) (lf 137447141605444) (lf 42334217707533)) (node (lf 11879702673) (lf 7896134290838605381660) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1318962) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 81368424267796) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 7527172388865490616350) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 9127018504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 1098960780235522070) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7969822190145161576584) (lf 7822239221555506102288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056829) (lf 7600878312461798129716) (lf 1056829) (lf 1056829)) (node (lf 9224371956933029675210) (lf 9395453964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889967) (lf 1107994367903711258) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 16778215528) (lf 9597689991)) (node (lf 57727112241161) (lf 9150296715071022415900) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 9150566958536455831630) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 1125977980356034574) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863553039) (lf 3539287) (lf 9224471026222716846154) (lf 43433863553039)) (node (lf 64324987412501) (lf 9298140883638609985564) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 134151224066116) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 1125981278890917908) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670547) (lf 954870333990141982) (lf 117108525670547) (lf 117108525670547)) (node (lf 137451705696443) (lf 9298122870339612098590) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571270) (lf 9127657480) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 9002956946363166375958) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 7895909108658213191704) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2105529) (lf 9150512901047276126260) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 135249326424076) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 115459861659686) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40133852209157) (lf 3424565) (lf 134148203774002) (lf 40133852209157)) (node (lf 15906250925) (lf 6862972507520915324956) (lf 15906250925) (lf 15906250925)) (node (lf 1695823) (lf 137449759055994) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 675621312529612820) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574581174406) (lf 3457393) (lf 9224471044914414518380) (lf 7600842271574581174406)) (node (lf 65424633258023) (lf 7379472335485979164702) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 630578719186059272) (lf 51132995625029) (lf 51132995625029)) (node (lf 1126035163149394130) (lf 10066542614) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 30238650327059) (lf 1144052856904466556) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685107357) (lf 8855337967672552390696) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 1125974681821151240) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134010) (lf 91266444738586) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8117414157133615890572) (lf 9297870665461944008728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834058006599) (lf 9297996782744185028662) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 9002956940865608237068) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1107976775717650470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502150) (lf 3342661) (lf 1099009158747635762) (lf 900812294652502150)) (node (lf 1071953480082833550) (lf 7822257242551085383708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858267791) (lf 81368424128532) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399415980) (lf 1125981278890573844) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986675685179542) (lf 7527091324072197799966) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098999269854716114) (lf 666607514997129224) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982617780) (lf 10066739222) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7896026202252887867526) (lf 8043483056850111528976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341871) (lf 9297996777246626889772) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 9002650696090946486284) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245789) (lf 129749620244506) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8191210140627843072142) (lf 7600896311467144855576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933166964805) (lf 7822347331036307374138) (lf 48933166964805) (lf 48933166964805)) (node (lf 778329) (lf 675618013994729486) (lf 778329) (lf 778329)) (node (lf 3277077) (lf 13556596786) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p29908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27642e2878e98d3199c2588ca10da2276c33689de9423084c0f1815518f6273c6c48019038604740a985671bb6369c50884170836190c30a8c638c561b5427f4a11875a0ea432d826693eb12dc368450d80aa0074010801f041203a4073805b00b20174403813b02aa27bc63283b1075a0ea40f1850d1386273c4fa89c504360d546348d9318c60b443708c6d13aa16e45084c6d938a461c37a89d113be19c46c78c6b8cb61a0a634c1c3043605342b38927059e094439e89dd1bae105c20d8dd100a2190c30a84ab0e5613fc1fd85331bb127d602c805502aa27bc0f1805b003a008400f820901d2017409d80e7100e319428689c30426015402c815513de078c00e8021003e0824074805b00ba04ec073880718ca14340e189f48a1b0ebc0e181550332459c2a5856b0ade15c42b28151159e2c945918b2b0b721edc1098adf06aa1432632c1e302aa31a463d89c318ca31ec4e7821313920d446368c6b06d6277c3da85bf03a2209c3ee89150eee1b8437486e513aa27742b3873c98d731b41518c6b0785361e4ef86e513b931ee107813898d3070c41189c318f631964e283550436319c6328c611b0e09141e1836713be16fc12a81d1229a2122633c2cb18d2368c6339168a30b196c3404c7b842627d60a58d889047070c0aa91672316152c2b5856f0ae2159456f8b2516462cac1aa85b90f6e14360e8882110461f5c3ec88c911661434275413b83c6055402e805900b6039c10480b9003e008400e805513ea461409d460586a2181209dc0e30386005405880af041202e44f78c7b075e04e44e189cf07620ea409d8121097e084c4e4835104ca461c4ea85b903a2208c3ec88b309de1b843748ca113bd04ee0e19196827306648b3813b027215bc1a88aee98f7070c8c1834b0276270c4e78c7b232f084c25881530ace106a09dc20f0332459c09c813b0ade15c45778b2316560c3c2dc86e703a20b14411919591ee217a8c9c6d90c5546461f58412a317083c8c5819893df02e410589ef03ed27d60f1815500b2016c07382090172007c00e89f5230b0c0c1d583b323120cec8c0834b231e270c18f8319139218144e549f5900e070c0f1815500ba016402d80e70412038c05c801f0042007402a9193075e46444f789c3139e461474649ef93de06ac4fa5191838606648b3860d0c2618642b5856f03f205445678b230b72084c05b80af15be024c1aa9190a327070c0aa91892326270c4e7918518f60ee405b4c7b8546098463d5185829a052c2b38213230a02da8c9c1c3041e06648b3918b0c2618642b5856f016e02bc56f8b2301260d542dc919188b20744333882704b61f74425518f86960c0c190832506362b245658605855e0dc430282c0a31b190c315518b841e459c30d856b0ade0544567836305460f0a8c1d18922f60d748c14a1183a2208c41387d90fba22cc48a84f10eee155c4ef86f113b90ee68be918914220d2c74089c51386273c12284b118f60ee410d836713be16fc0e888250fb6212412d86670cda1b444ed517d841e0662508d18922fa0edc0cc89cd06b6086a4fac3af017207e41c8860d0be217ec8b389f5017e28428c4c20b03ed461e2b391858962106a4ffc65b0c5527be1d780b903f20e1c1c8860d0bf6459c4ff80bf13dd45ee19d917b03ee460e4e6819f161546065668325139945fe3118766a2fb0cec8bd81f7033227328bdc20b041e27328bcc5f10b4145de19282189943173c3c74c9f9942327c1e151758f4e1aba8b9c383067545c6163916f848e08628b6cae7033e271a8b5c6430475449e893880498f731e463d83c2a2d309141e1419f841e15bc0cf5167841e067a8b2c20b070e07da3f7c7ef120222328b1c88f114d458640e915f918a241a8aec01d1b61456e874888ca2b344a426451578c7618aa8aac3c71b99454e0659151906a1e7647487f08a231ecc2f0879c8a1b14442868608a29f18e431543f3878a0fca8a6c8e11049452e3d9879ca2931ed42df83a703a221cc4878820a28f1ee43609145874e237c4708876900f078c02c805b000a00048a282dd100d45160108ffc8f9b001400181c110361f344488424a287229c481c8e91205201e0b388070f9a20dc11248b9923622e244ec91b11394506167821a8c0b217442f87d70fb221cc41183a70c0a074289fc8d9100d221e4628886a27b0424011913ba24600348818818a247042489147d1801a1f3e3e887cea1eb43d41f147d58faa20ea89cc83b07ce44de3ea8888a26b24043f748339066089a899c535009e060a898c8830f8e2234212512f899244b689483e6a257144c1f390e52253220c893c9011149223e474888ea24b0b7c15b47fd91fe1ff2891c1c5037d448616f8513222d447e020801aa23b0ad488a84c691572314455511b91b222a288cc03d0449445e26482b7222b22ac4628856a22700d41368226a2232404429510f821207140118136906720cc3e38853056d44364298901007220cc112510ba1d2214a884c6f905720ad242ac8d910a9441e2119105801a223c881c8e90f91440607b803f0122036a87fc09121f143f64628892a1f7023c21250f98096006a87bc467084a0f9c87ad0ed111943ce023801aa1e3024401f801aa1df024400d50ed9202220a875c53509b543a64808832a1cf119c1f350e5822e1322871c03d044d) (ReplayFast.packedGroup 6 0x772117c2550752078c02c8055003a008400f820901d2039c02d805d027204ec0fb89b5041a272411781db0b56171c2e685d10ba6276422289d4845f015400e8021003e082407480e700b6016402e81e3027204ec0fb89c9043609541d481e300b2015400e8021003e082407480e700b6017409c813b03ee26d4106822f13aa17540ee85ab0b8e17442e989d9088b27444ef85190f6a1ba433887450eee244448987d90fb622cc44c84ef0b0a11122eac1e300b207dc02a801d0042007c10480e901ce016c02e8139027608bc4ea89cf02aa09542ea916d017e274c25583b1136a083400280030002074c05689d10b6a1464338832b0fc227841cb87b305a6059c40287c7102e06ec2ed84eb13ae15842f9862089d71534260860909d6211e4648845921e22c23f0c4ab07620dbc1c785f9139618840cc856d0f6e2772338c36f000a000c00089cd03720e0c1c48817139627843e383050f6620141d3816910f215342f0861b8fba233c30445d5870a17544e645198b6a09541b781f700aa0074010801f041203a4073805b00b201740f1813902760554002800300020e7c1a389cd03720e0c1c48385102e272c4f0916d0f8e02fc40281690a9a17843848609118e23243f087d71232225c3cc84450b121f32117c25507620ea40f1805900aa0074010801f041203a4073805b00ba04e409d81f7136a08344e789c3124e055405c85cd0ace04fc0ee80a70036146419585d522da02fc4e984ab0c36188411785f9072d17561b7838b0726272c4f087b30331146602a801d0042007c10480e901ce016c02c805d03c604e409d81f7139e159c12a8155139a0e148b6825b817e274c255919084ab078c02c8055003a008400f820901d2039c02d805d027204ec0fb89b5041a270c12a836504b6076c2e885d3042627444ef89c506ae175212dc1e300b2015400e8021003e082407480e700b6017409c813b03ee26d412a8365041a273c4e1892702aa02e409e814913aa084c4e2825b07860aac14e89db22da02fc4e985190cde27442e8867103b919be2da866f089119c625580a900360fac20a461b87d6014a28cc05500b201740aa805b138626d41b28213138a0d248bd425b8f7a1efc3e089df13ba276c2db83570dc6155c33684f104b622cc47b884684ab015400e8021003e082407480e700b6016402e81e3027204ec0fb89c3136a272428c82550c3608340ed83c30ba2174c15189d113be27141a985d484ab078c02c8055003a008400f820901d2039c02d805d027204ec0fb89b504aa186e1b4821a8bab16ec338844984b6112442588d11135095610480e700b2078c09c8055003a008400f80e900b6017409d81f7139214644da820d139e270c0aa80e307860a8c155829d138a276c8b6834f0f7202fc4e982550baa07742d585cd0ba2174c4ea89d113be1ba4338825b0ef6212447089128bab08340e9861a84ab1ee41a7801d000a000c00085d50bda17e42f989d913c2275c1bf868b10be059c40287c7102e06e43a382550f361ec4422485f860a1c241d3914b100f21c43d8c91b1231186e25589c90c42152c2b0856d0ace275c4ee814f13aa0c3c00a811d0dce050405985ad13b2181621385a08a33007c002800300021ec43dd87bd0f7e27844ef89dd06a61b9418782c510ba1f5c43983a706ee0dec0dc8167067b205c160c901100907de02a801d0042007c10480e901ce016c02c805d03c604e409d81550172082c0fb81f90722183430785fb058227c405f8a028583015420d4199868e0c1415783a7067a0b020a1c90f10b904ee0aa80b9041e06648b3854b0c1a184c30d856b0ade15c42b281f9159e2c945918b2b14661edc0a18aef0dce0c3c09d81410b6a16dc58f8b2d06da0f0c0ee836f015a2b7c1a7833f858a0e9c19ec85d121e21ca0a0c7b709e222c43eb88c911e6182428c872c82770a8c56f834f058a217c3ec884704a904e60f1815500b2016c07382090172007c00e813b0e7e04e418183ab076646240a089c3063e0c644e489cb0c0a0cf48c0414187660eac192918f067a2b3209cc13b100e078c0aa805d00b2016c07380e9041202e400f8021003a01544f7813913860cfc0a08d8a877315b439d4141939e007c010801d00aa0ee463383b1075a0ea40e18213138a05040a685671b86369c19b89cd082e0e0c1c28c6980a245aa633c73f0386052c0a9811d0ace373c2c3841b13b2183c30a85a287730074633801d00aa0ee2632c1c11423229c40cc8e910310ee610d9183066e36ba19fc05500b205544f781e300ba0074010801f041203a402d813b0272201c19f802100b20ea439f83411046273219fc05500b227bc02e805b01ce082407180b9003e008400e833f1386070c10980b707720b2c8bd8823866e3ff219fc05900b6270c39f821b0546098419f89cd066e327a286c613083504e60e18155041e06648b381390c26186c2b5856f0ae2208c0a88b2b07522c8c39f82cf0f162cb4371901a8277201c0f1815500b2016c05c8021003a04ec28683ab231220944e182471b4d209619091768a1b04ec40381e302aa017402c805b01ce03a4104801f0042007402a89ef18ca0ea41d683b10a1a31ec4e189cf1422271410d8d8b02830d5408e814113aa16e40e888250fb6212444c825b0cce0b3c63489d1088a19c46e7858513be)) (q (ReplayFast.packedGroup 6 0x46061d3887d10f545ee31d848f22ef012c1fd516d812203dc059516b884a44868b184c8850b0464890427f84fe0eb414247f181161fc28b4c6d70c551f1e01e87c6a2bf04642625153857e139c5dc514d8dba18aa449c74b22be224a3e5c7cb001945160268182a26f03940645123a1da214a88bc587098d44462c384c8a207454c11347f3918a1fca875c51b07cd363e2c390e4995f011400d47c98f920032654c04300351cae395870c993f08fc1124c7b87ce1c3444288eb91b223aa482c8d9120931b601b912a8b17162c3cc88c111a2248a46bc8e911ad319e8828424982f1e4c3a54b93810e448a596c08f165716242124b21844e1f3e00687cf10712c7e3c988e911ae1a4a573cae7195d2bbe3a5914309912b9e3188ca895bf0f9c441c00d110624043e242e392020b8a56cc2df10652b463c98692959f223434988d592022352566c45f08492b261698226958f107404b4ac1817a02fc5754a8b822e131a3f8c10f03c600cc065800d22061fc252ec20502520c440c64a558dd618aa4fac7b9052a195436149f3854a03fa4f8c5ef0f5d27be2fa853e882f12ec1568100882b105430c841693bb12c42e186208d831ee436049db897203fa0efc20d03bd275e152826691870d643bc482f8cb21ada3fbc6090fee07c22c6c1ef0b1a230c41749d18dae0f2408e84fb09b1272e04984328f8f1f1c11243138626090a3fcc8d10ff103c614b84a701e1271e2df81d10ef62454413c8d1104d2716369862a923324645608a8b0366290a48cc919163a069c60b4927878a047c36b90ea8fbf1f7c417491ba28a1b0a48cc1ab034a2d1a486c63b0d59210647088409043081c41048ff8dae1bda407c8f7101d21d643a83a691eb081c0c680f5116b203c47b87f48fbb1f7445a486b8fbe21aa432c90b12362192409c8d11025217e04a885e82e705cc8b341d186b20742473c11d09ad1fde41488c68fb71f6c3fb48c38fbe230a414c91b1051205640a88b29043063441081d091bf214c467c90111cd22c61248218915320dc42a82b29137063c08d817e8ff71f7c3fd48219042243c40648998fb6237a439c03f00fd01b6036801a90bf012400d485d852e129c361484b86b216fc398877b11e6211e487890c902b23dc48846b58fbe2052359c6b50c461aca41dc08d084120c608c9116902f1324403c00d115223643e548058c721ab23f1c63b07f51f86006806b0fae1f0a3ecc8310faf23fc3f147c7907644dc1f247538a6a0fea3a8c04f07f51b462c184c68ce31eec2fc86208cdf171c0ee45d5870e07f22a8c551069a0d2452e455194aa0d5c54443fb878a0fea28cc4b1082513be304884709e1076e30487990f62231a09ec365041a04f40ed44eb853a08a412844499232246c485444586be0fae10681da877f05042d043b1817e02f44e3439f8daa18aa1a7c29b04cd0c0e1ad833a85c7220c1f2425b8f8227d212ac2e105ca3692117c5c908b507e63e086d083ef274c05d89f2833721cc1d341998d761a420a4c16513f1016e02d814580423d920a0c4d509ae1b742d2413f9f2e0b845f1413b827602fc05e8ae682772c8405d8b928273201c1d340e9841607e2073c7df11a502a6888880480bb1f6447a405b82aa017402c805b01ce03a410480b9003e008400280030002078c09c80a907560ecc1de9189028a26d44e1831f06320c9c4e489cb13ba1edc0a481b9102e1f1c40281690276076c2d585c70b9a27644ea85d709d504ee10480e901ce016c02c805d03c604e405480b902aa0eac8c4814513860c9c4ee8001000a000c00f831f13920c644e587b7029206e440b87c7100a05a42a885092302273c49389b5077e0ecc181814102761b8437386e513aa277c2e68567027e1e2c3a8875309b613fa0a4c3710331050610480e901ce016c02c805d03c604e405480b902aa0eac8c4814513860c9c4ee831f1392273c4da83bd07660c0c00f802100aa00140018001069e0d4c1a389c513be06e405685d3102e27440ee87c7014e20140b485510292275437385b50281052649383bb075602e42b3813f0036052412d89c6829308ac13d4145877a0ecc1818155003e008402a800500060004190832506360ca45138acf15962b2456c856f0336051456986e70aae04ec1a78347158e06e4056881715a21f1c2da8805028205a209dc7b7058a21743eb887311e60e9c171872c815304e40f1805d00b2016c07380e90412007c010801d00aa04ec0fb89b51386273c106825507520eb41d8822f0152076c2e685d10ba627544e889df042627141ab83ea815308bc12a83b1075a0ea40f1805900aa0074010801f041203a4073805b00ba04e409d81f7136a08344e789c30292275410989c5015227441f58357073e277c2e981dc87d716d433789db096e1b443338448873f038c0548055003a008402c805d003e082407480e700b6078c09c813b03ee26d44e18255045e084c059809303a605244ea89d10b6a27140aa8005000600041cf834906ae27340dc89df07120e1440b89e122da1f1c05f880513a605a42f084eb13b217b43a985a48153078c02c8055003a008400f820901d2039c02d805d027204ec0fb89b5138609541d4822f027a08344e7892702aa17440ee80a9003611144e983eb00aa12c420a4445875a02fc8b6822b04a102b610685d1015a) (ReplayFast.packedGroup 6 0xdc1f1525b8ae6117c21c5259a4922d1292bc1a715112e3e5c78b910e822e3292ac4850871076e2f4838103b5494e1c0879aa4a346f4927d13f02cd2b862f4838101cd28be51c8159137d26de517815b136d2b765148ae103562b72566cacd07f544c62c491308f8f146c17287c6a49b2b545b280bd1329492e16e82b2a49330540d28abea48f14d426d524580ba21da921c051047149060f0826901c10cf619e816ca47f1e4c577523d8fe6032a91dcb1315f605744e652398e822c7287ac469006e43d441d523780a20fe24fac08f13e948d636c8542a467010c124807e83df07bc3ef8608a463092410b511d823244728f5c23d23d548be32c862aa45b078c065522b806e2b7a914c26d006a088a913c49b244b211c42840a38232021405147eb8fd62222490c899124105d60ba81faa43f092490f52238cb60e7a910c65d0126114c21a521f808608da90ec0312411486e35587ae90f30c7439d43a1841221e443b87db101e03cc1d0818ca43307640ee8365029d485e2e085a4a42b03549075213812a006a908c36904cd483e1c881fca41b01dc19281a0a417159c2af83f2a413220c1f1429f853e040a903c02f00723442875c26921d5481620d860f0a8510862338420a247448c15951e9859e0482647c03923d132366478c8d078547c608c91f0a4070d343bb888b908e066a436c88b10d9480636e83c90c5547fe1708111056d47f62fd81fca3f71f2c40d81baa3f307ec07051f786c60a6c1e151f58c760fda8bac65f04ee45d28f9c6350c6618b484d51f185be0aca8f7c4b303f147b6319862d1bc547ae15c8218a3d3086437d823d0e52089438691e791d620da8f2c5650a7d478e02e8730a3c3063c0a7508f8c6a18b484751df807208928eec4031a5146be089851705ca46ba8edc51323514766086919ca3af12b41fb519d805e46728eac1390f35474e18f8250a3a318b471c51cf8a2e0b848d243b188ce0ec28e6c021005a1f228e5c8550f95472608787c4a34b041c8d243618eca1d7c1c787ba86031d9c3ae83610f1d0bfe18083ab05fd16362ee858ca38f047427c84d8a38b15cc28491bea387164c2cc8620a3831d943c783a90f5d46fe36e84daa37b00b400f87caa37710948dcd163098d46de01883e4a36b00ac6ff51b39f2a139c73849f38b0a27ca8d8c807098946be01c816c8ec70b9401c82268ec31d8c3148760a35b012c0278dfea3570b040b6482d905a0e9a8d4c03d07c9195e38686570449469e20383e49a4b102469251a5830e007c01691a382d644fc3e551a18fa2215c159519f912a10828cec01f0f89466e31a9058a3330c6417e516f859245ba839c63320e5465e25a8100a3230b2c10d518f8f4a1ab28c5c8f3108e1dda139c63d04e6461e1228236a30700ec1f25149895a0aac0fc50eb85a608ea650c42514bb142422f83fa93eb16141fb83f908be14244f9c42522c623424f8c02d0fa1271e13c8236921f1b543bf8764814700ac072801d0f921fb405149018cbe0f1431d839e91ef063c0a648e98c36248a470c2b90435236689183e485c70b8c3df48cd806e2332054c2b3015205aa469c2b710b22252468c58521c9233623483e691971afc464c89910f1231e2e185a28b1b080c2c648c5840a271a425c7b5109505061e48140918708148a443b1807643aa0fbc3b103ed23062ac8a5c90fb1ed446141d1840a0742398c7b70e611cbe3db872e8f331ecc3cc479b8f661e6a3cbc7b30f2d03be10480ee8e5b1edc39647758f6a1dd207ac20901e91b0e3dc86c2831b081c0c64189840e06220c5c20703151dde3da87768ef71ed43bd47738f6a1dca3bcc7b50ef11afe3dc86be909f21f4427488b91a22302437c8d1111520b6468882c8f8b21bc3e2485990de216240fc86f103d202e437880a900721bc40147eb90de1faa40ec8c51039202646288089003231440047e9918a1fa2424c8e1109122ee47b88ba916723dc459486991ee21a244bc90f112d206e46c881a8fff23643ff47ed91d21fb214cc90105311f9648087e48c13234c3044879919a182243bc8cb0c11214646486088fa7231c30443a790f20e9a3e1c877074d0a664288298801b1f0c00647c58fa600323dfc7c50019162e3da85db0e8216c42c541ef840607ba079c20901e507c610181f08947128c4fa47bb8f7627c21dcc7bf0771276e10889f2939708444ed48e7878e272a078c20901e121763dc885c8ea7013c3a947c18792239a28cc5670a3119be106866e8bab082c2ea422f896208ba3dec7bd1941040e108810281fb084407e40fb842203ea080c211020103fe10880fe83b308340ec41d7841a075a0eec20d03b910d61e3843483ff082c0ff41fb841607ea367c7c10d9d1b363e086cc8d971f0436544d78792135a26ac3c909a9134e1e484d287f30f141fc43f5878a0fd21fbc3c507ed13661e484d889b70f2426d4431878e10c221cc3c70871068610781a0833b083c0ce4433878e10ca21bc3c7086d1e3e3de878e8e7b1efc39e47af8f761eba39dc7bf0e751ce63df87388e6f1efc39b47358f7e1cd20fec20b03f91eb63dd87ac8f571eec3d547a98f761ea23c6c7bd0f191e2e3de878a8f131ef43c447878f7a1e1a20bc211082d226e2e3813c815b0da4056487b8082226a41fc8f7107d039e1d3860901ce21ea438c871074d))) (q (q (ReplayFast.packedGroup 6 0x69c5434b2b8416083459549b98422083447281a706fa25dc52f84a70d3a2a12472c21104162614253849d162e1a6c587476b8416083410789b9034e27321cec39b07320e742c0857b04160804106861f0782157430d88fb11c607e4396876b0d7e2c5c0d38a84866b1cfc30883af105a1eb434387ab0e02185c1db878d0422082c100861f0782083c0fc9349066a2c544d08c151402304c60887b506b20c542ae8297094e23943fd86b5230207a40f2934781e207140c443358422082c1008331066a27640d28b43168a262c9a38b40a6930844100820d041e2a0c55f8abd12fe270455d8331066a4d1e3da83150aba0a5c253918111cb23f4472872d0ed61afa9a2cabd034a2d0a9a0c1a50b7e2d124ecc20b041a083c4ec81a5138123a63db83150aba4914397482d8c2e0edc39f878d0422082c106861f0782246492b8741134220b44748297268523a61068a830c2e0edc39f878d182a16fc1ac820b162a17a41c087b30402187c1e088e9230224948a5870126824d0e0fc8c10a68308041078a010422268430e83bd094e039c2ae873b182523a61058b150bd20e041078a01042226843d9861d077a08041838315061a2f6c6098bab171e3044253873b26621c0438c8c092296303c2a688e8971f187c1e081f8905b185c1db873f0f1a082c106891924ae1d045418c1506b22c542f48381042226843d9861f07821a1c3668c110d160a5c2538b8f041e280410889a104162c5410083c1075e09f414080b9105a2f6c1148b5700c20c4499fc0f3267b1f6c3e1482d82b20c1c41681f0a4af082c10687470e8649623a0c20b041a1d04595d2571635224e04783370b122cac3c98892a6774c9c01e888907c50a0e1c986a9050619043d7490f8b86243a964d11125914ce62f5854082d3081c101851502d14cde1908147266b15ac0d05333821e05a2998c3230de61cf2997c2a502054cb604581150f894cae08c8816a6531f8c94d91f4a64f00f43e249f3811e27ca990c08d08d61094990888d00b644d4064529588d609b494a511187f212ac1fd4167800a00040f1816698cb44442c38c64a64b10dc2548438a647196c36a877d0ec912b634b84ad0d9d04de3e587ff10aa04dc0d582b4a64300ac2358c66a63f2254212531d8bfa1eaa98dc62909b54a46306860f08360fd293fc663060144c61c1821b25220862873c08f08ce44c487351f789521b748fb86dd237e49fc26c531989ca131a98bc6610871450e26391430e914c56195911ca627002c00383e72252130a988c4e522394c3e29e817c900b1e7c402530d8a2e20c2985c51505ba20c2984c21104164c1e025848501b1326e64b863519354c164078874a6070d643bb5301a3960ada97fc31b04710c7e18f83170471037e132821a81bb037400780dea5fb01e403f84b913b54bee01b846915bd4be618b8218a5ef0a5c25386c0a5eb0f141e3869b095a124245ac3150aba062c2a4c8b501e515162a4860d0a894bce05d837d03e14bc625085b510ed13ae18c84eaa5df0c5439641ff8bfa07fa976c0410305445e08b9116a5d7159c2af83f8a5d3190c02885a70b4a17b429683faa5cf182c30a8492a38710dc23b84812386171c2d152e584c6097c1a1425d84ba09841a152e3812a121421a46b387f61ac4359865f0e41475e95891d70d9d4b8612d91d703f14b7e3218051250e0fec2b0841aa5bb0a8494492b1250d271e024863d138d4b6e95886cf097601f296cc66325af19048c947358ac61cd296ac04d05e208ea969c51509894b4631e8043049248c490f8273043209dc9658ae6a59f12bc2f684948d9712b436552cd88a60994059523da47a236a965c04325960c8410c52cb80f2272c91952c988360fe2963c3950bfa07f2962c5c50f191436258850d08b9452631e9148a58717bc3ad87aaa4370e4c90d52c18ec21d9c36a878ea57f1ab435b82a103f14af61fb83fb253717ac94d51bb8b0646ea95dd2250eed077e2e881dea573086c18f8216a56f093c10b52b5849e0862943c051250d4ace0728068a56312dc36752af84924aaa956c0490c7a09e411d52ab842e0d8c10c52a98a7a05fa953c05107f54a962c184c880e301c40d052a38bf21eb290dc5f924354a860c3806aa2d7160c8b5529f8a2627ca94ec59d237d4a6e2b08620a53311ac21252978b86116a948c31925214a5621287ef01954a4e2fd85fd0d6d4a46151835d06854a3e2c4874a9007200c456528d8422083c021824900f1498631f9260a51713fc8a08500a51312b434f82a10d9d4a1e32183f6a50b188c341867f09661b3a941c4b70d9517de2fb80e8a503202c444527f8abe49f62f983c2a2931abc35b9149046d49ee2ce8436a3530e1c2f881fa8e0f43a4876803d23521c1c112527985ba044493bc7cf044949d62b1873aa4e7157c2658542a4e3047c29b86db09ad49be193873ca4db0c3c372872c8e4317d4390417781be17dc0bb838d03f51c861c787210f5549ae1b5867b0f1949a62b883290341499e2b0856f02fd49962b8819ca4c70e7c3c75261809e14f41fd41818dda0d9c315865f0f1905f60be80110301497e36c914ea3ef170c2e484d8a38702d405882a50201074e30981d309f205440a6832122cd2b9e57391f693bb2b9c8e1462195ce27721e1cae70c410d0e57383c286830d041d48342a4bb) (ReplayFast.packedGroup 6 0x204c07881e3031107b614b81ed03d6079c1d387f910264d1a19ac6010626083c500820d042226841058b1501da1874303833506220c1c1868b5717b62eac5c786691822246425385e924de083c500820d1506082c58a82010dc21bcc3788c09249216e42ac92ba8c030c4c4a6820b162a03b410683b70c3e185c1e087b90f661ed462f8c11123249243a786cd0d2a498a19ac3130d3e181c19a820f1402083454182111342082c58a80ed0c3a0ef410083a70336204c423860316ae01844608c090c021cf2301c3130d3e181c19a8211134203b45c78603094e304234fc20b162a08341c08379123219a45ed4607841a0c4c541820b162a0edc30b835106b22eac47e92488c07083c500820d1506082c58a861d04020e9c0cd8813108e49bc3008c090b72156409480e703ce0622300c6e10dde49242df8776866b08444d08297171e3042189c0ed0422082c100820d13b20cd40d2834b13160c4c2ff86070c0615642a9855d16722cf45a1833f07322464300876f0d3e46023b7c61d04160c441868ad715ea1bcc93746018c3a0ef41058925122e1e6438087390dc21bbc45d43998c3a0ef4389873a867f082c106837106ee2c1433489188627082c19a81a50422262c1a589d901da0804106833f15ae01841498311073224643008b410f72129c3b78371160a19a45a186530ee203d43fa883f06251dc6188829300c207140c6881110820c4a3b7c311052601841d3876f0ff220b2300c2110416262c100861f07821b3434d872f166a0374575849d15820dcc62d933e873327641888211041606944c5829300c20d2c100861f07821ecc1bb876f23020e9c0e289250ff203d430084a70f362d0434386cc867f082c19a81a50422262c4ec80ed040208341db86170ee20cfc1cc8307062a0c345828b4315ea2e3c5a084a70cd224643b687010e322cf42f087991246186c9a088fd8de21e3a3b6c61d077a1cea334c61d077a1c5439d433f866a0694105894301da083419f837306e20ddc5758b05123208a43978b410eda2d1445f866911cb0ef41d782fa8cd31e7c3348cce917f0f041d7827c8edb18441db8617075e1e343c7874f0eda1ebc38f839e8e5f187c1e0869d0d990cfe19a81a50422082c4c5833f0d3f0a5c397433f866a06943b8820b069603b430e82012302245c19f8af50d3e2d0c93786e10de24d0445dc77716891a7e19a81a5041608043b8834b171e2d048c0891711fa0edc30b88bb0f1e1b8434f433f84020cd40d28771069621d440789d9024e0cfc0c648bb866a0d2c0d280ed041608349a08b4510fa1ddc372866d15ea084c56e482d838a03d23b8c20b0f721cbe5c78b40867f0cd410581a513b208444c58063164e015430e861f08350cd64ec82110416080410683b70c2e083c51d897f06ea0cd455f878f0dc21cbc37886ef14d6054c5558347061a04ac62e8b8f15760a5c19f476f80c20a4c982818c8e5f185c1db820d066a2afc3c7820b14760dd44ec861f07822af40fc8abb0e5e0d241a3832d14b629ac1098a510ca632da397c20d042225fc14b855d062a1edc37082010e5d1db6354839e8e5f460447e869f8c8e1cc21ceccb3195a1aec65843358416083451d837513b20d3419a8abd0ed20c542ae839d0ec21ed4106821112fe1844100861f07820ebc0fc8abb052e129c8c088fd0d3e1cbc8a387010d0e1eba34fc20d0782187c0fc864715750e763da820d042225fc1058a3b01da1844100861f07820ebc667839d0f5624642f4869f03f22aec14b86bb23a91a7e105820d147617a43da821112fe080434f8abb052e129c8c080e711fa1dc4398469f8416083451d85e90f6a08444bf82010c3e0f0436686870f36247c491892500ba4604398828d0ee2299430d869f093a2a821cec70101da333c3da820d042225fc100861f078207e46668abb052e194c336918114a2296c47e926d042629aa19ac34d0f6a1da4105820d14760dd4108897f13b203b430e83bd0402187c1e083350ec2246466781f90e761cf46668abb0e021b8435d82970f2e2474492884723021ddc18685b714d61bcc55543358ed2187430883bd075e0cd43d787ab0e72197c36a8764866b082c1068a3b13b2083c38a871314ea05f40ac8c8a81db1844105820d075e083c39f882d0f560cd438a871302fa03b41ce89d90eda06945598a7502ca322a3b6c20b041e05f45828b3d02ba322a1cec20b041e185c1db873f0f1a0844100820d0c3e0f0458a89a1182a2a0c5008c0f17b61ed42df83590aa6178c183837903f2304414b84a701cd03b639f8611075e1eac38087ad0c2e0edc3c6820b0402083c2bd85870b020e743b58b2b0f6a03b40d388e524762c4c2a9851f90ee22ec28f40ed8f6a082c107817d042208041068a3112ee29b45408159060e0de42a9851f192222fc45c876f0d6a21c43e980ed03150e76105820d0ed90cd64168617076e1cfc3c6820b041a0cd41ce876d836606ac3a28a40873b1cfc30883af0f561c043d68211041a2a1c1ce876d11ca069c4bb84a7093a2a1434d8a7c8edb1dac2ae83150c2e0edc39f878d16561ed42c0857b04220804106861f0782186c47d81f90e5a1db407389b9034e25dc14b8a84937308441058985052e2c5a1cec617076e1cfc3c68b2b0ed618441d787ad0d0e1eac38089b907392a1e105820d1632)) (q (ReplayFast.packedGroup 6 0x6b497b88e30c3616c42d68a41146e1e343c7874f14a906b60e58057036606ac0c0815700de0834108820b12e22e3c51e84a70f7203b430e83bd04020edc30b81ad0e021e7c3c68ccf148216c41a6866d10a221dc56e884700ba1ddc370873d147e194c9368a27042628b20d6c20d041618741de873b0c8e28fa02cc20d0422082c4b884a7052e083c4da861d077a18ec31e86390d521a9c39d8a2b01ba28d451f80bf18ee31cc63a8c710ca2194c01e87070f8e1efc02c88b483030834105820f136a154c2ae8a39073228fa0abc20d0396015c0d9820b03562e3c1ce8a3c80df072c02b81b3041a082c0d5892b0c220ebc2eb85db0afe15f42ec8a39123228d4189820d0396015c0d581b30416176451a85db123224ac1db86170d4e01bc1a68347148228b40c0878e80df015c0e581b30356082c10685db1232176451a86ab14560dcc35386a10d0e083c4da892b0bae28e41cc8a3f062a17fc1088971171e28f425382970f7206d40db80ed0c3a080430f9147074e194432987f9102628cc51383e9083207a402a806f0e42330c07a818d04760f840118c9d264e222202bc2110416187c1e08057130a08845c781cb0ed6055c543855d0402082c1068057146216cc0d682831232176c30d88e311f60c541088985162e0cd4398863310b90cd610580570396055c5438647162d0a0e0e5876b02ae2a1c105820d00ae28c42d986110402187c1e083af05060cd436687af162e1c0432388e8866b187c1e081f90416015c34381ad03961dac0ab8a870aba083451885b304020a0c30d88e3162e26e432386c08507072c0ab8a870416015c49c8611075e175c2bf857d0bb22c4c5878283162e0cd435086a7073607a43d5871b0c5507a63cf81e88737082c1f484831616194466341e98c3a18441db86170a7e151c36e811f0eca07a426c4335841624e430883af06271ebc3d6871d0e360c4c331862a8627184430f84910a663312141c61f07821a6c3664157835a082c02b81cb041a0a0c18981570bae176c5898399123106b610580570c3e0f043dc81ac8627082c02b820d1462072c3b5861d077a15642a98b1116260e6448c8b8f13720c4c39d873d26621c643778aed15f62cac1a98127061a0dec4614313841608444c2820d1462187c30b8099013a11745864283841608444c2861f0782088625381ac82af072c105820d00ae28c42d982010c36214448a884502ad06b60fc8b1682af072c105820d00ae28c42d9876b01da18741de81570dc21cf20abc20b041a28c41db8617041e4c0c58d878f0dde1bc45888153025213c431a8c8480af072c3b582110416080410683b70c2e083c0d385dd12ee055c48c87b3171e2a1425380570f1a1e3c96086e10cc606b454386ef0de229fc53481530b5a15640958851190221142c284ec835b08340e581a7171e2a142ee820b02ae24643d9821112ee129c30b83b700ae1e3c370878d2582198c3b583150aba191c1008cc70e6215e4922405780ae08340e581a7171e2a140ab80ed0ec2333c66886bb1999015e108820d0396069c4bb8b8f150a129c105815712321ecc02b85dd0ed603b430e83bd04020edc30b86870f36248c0f2878d165616c430d855d150e06b439e41e5876e185c32f92c0835b1b8448e88471246080410685b10eee186c1a9855914d21bcc53f4157841a072c0d3861f0782055c0fc8a8482af015c10681cb034e1dac076861d077a082c10781e50506055c5438669073229b40be8159192a1e7c39d41578d0e084410681a712ee297c05d84a7052e1ee40d681b10bba1dac100855d0442186c3e98609109a238c41487fb04de1b0497980f30ca605640ab91df00b21f3a110c20d0c3a084410583b70c3e185c2d88a890f1a1d3c110863b0d4e037463a8651082229e2141c1cb034e08340f28a5f042225dc2ee876b0c220edc30b83af0f5e1eb41898701150e157419a85b115121e3c3a786e104424bbc38e871f11e22a04536882902ca4bca0f2c057039617740d3876b0c2208341db861707820ebc0f287af0f5a1c041898a870aba0cd42d88a890f1e1d3c370822125de1c74141871f11e22a0405c8a6d105205940f8433583961dac2ae8315042208340d38977094e0a5c3dc80570bba08041db861711d2039c30d865311f6291c39686e10f1e2cac2a88353042629a2189c3af041a069c3b583bd04160edc1e0820f0cd20e64536817d02b2324464986bb19190796108820d034e25dc25387b90bba1dac10086870d461aa43558a7d017a08840f28a870cd20e645368a8102b2154c3fb41e58aba0792110c20d125a0edc30b85b10b5a2a2453f81e994aa1e3a0f2c211041a25dc25382970f721874100861f0c361f4c30488e3113a1fec360847501e619441ee8055083229e202bc211041a072c0d38977035a06c43b580ed04160e6c1c081e903ca0df41bc891914be29b43978669150a2a1c25388b500ae018402c87d1148e20e41148221117e32743cf88e483970c4c30f83c103964d0a0f6c5e924a507368c587308397083c1898a01066a304c2ae83150c02083454182111342082c58a8201052e129c0e680f106a20d540e381cb17562df447a806104262d5a0e6c20f140208444d0820b162a07a40f2837d06f222d45c68bdb00aa01842758b5681e307b4253829701ce0e9c0e481cd0ff2) (ReplayFast.packedGroup 6 0x4c8c4a180b712320ddc09584190f6e19d433b8b3115ba027414781578f86212412b412b8f6e191c14b84a712350176075805907361edc02b839926461b840da821104160804106820f126a2a0c4bf89c11476157418a80b7123217a402e8349069a0d1c52d8abf14d619ec33b86f51536106455592f10c8e478a02ec12b0416083402c8a3b036a015c1cc9323126a02dc48c85e915060dd4075839b041e270418a855d042225fc3db86e10cce080402e828f052e09f452d8419074e19e43ba8a9b108e12842dd885080bb1edc100861f078221d4438805d0f621cc43cd86470d0e0b0a095c20b041a06d402b83992646016449a80b712322a0c51d837501d60e6c10789c1062a15743db86e10402187c1e08331066e495c095815704fa21d402e87310c8e0b0e367841884fb0834108897f150606d402b828f052e296c33b84188257083c10689c10dd61bb45558a6b02a604ac63e415780ae196402c820d126a03ac1cd861d0c3e18ac31d81570c9a10445494157836a01641068a83066e32da05bc611075e055a02cc05707324c8c0da8611041608341d78059035606cc49580b70e8e24640abc7ad0f56049e3698220816f015c1cc9323024e333202cc0eb00ae0e6499186e1036a199c108820d0ed62a1c2ae831500b225dc05b815714f6049c39888f311f2211c44c885d150a19d459585b10ee5055e105820d1462177410889770ed60c542ae87b7040212842d7861b11f6049c39840b78416083402c8a310bba08444bb81b50ed603ac54383150aba1edc1cc86e100ae199c10085890af602dc53d84a10c36214447d88970e6218c422140b7836a15ec105820d00b228c42ee821112ee1dac0758a870aba1edc1cc86e100ae199c10080b711e623ec423861b094e2a1433a8679165615443bd40b780b206d43b580eb150e0c542ae805707324c8c3708611041608341d7872d0e621c0432387ab150a246433a874080b306d43b580eb150e0c542ae87b700ae199c108820b0402069c2d9898500b22cac05b85890b02055c5868675162e191c25388c910b9055e250809d10a2225c22340b7841608444c2805707324c8c37081b50cce0834093873111f2226442e8b170cea19dc05b8b0d15ba027c63741278c62330202cc20b042206d40d389850b661dac0758a87062a15743db805707324c8c37086670c220804106861f07820ebc1ac877b1096242c48889150c8e1ec402e8b170e5a1b3c38086870f56246402c85db0f36186c1bf849d15ca4a2458740eb80ae0e6499186e1036a199c105820d041e09f4161876b02ae069c2d98939076e24640758b2b0e820d643b98911232a049c588812919120b3c0a941278dc2082c3798aed024e0c3416240eb841608340da805726460b0c0ab81a712720edc48c85db0f6608444c285b30ed61b84100820f0dde1bc40a98b1115da1564094830d01d5055e0da82c30ed6015c99186e10cce08441058201041a083c496897714620edc2ee89190f660cfc37786f102a629fc53485ad0ab20c3409580eb991216242c38c8109da19740ab88b7108a318435a885101d6063219fc20b041a28c41c085dd0c3a0ef459587410b620cfc3b942c380ae4c8c37081b50cce18741de820b041a06ac0d9892b076e24643a385db06ee0b0c520834d0eea0cfe48587b10f321c0439d42c38416083c10689b50dde1bc40a98a37145a04ac644427d8c3a0ef439d81b504fa0f8420c87b913b2015c1cc93230dc208441058201041a11d40d2834b1316250c19f8297076e24642489257066e1bbc3788b3915ea04a418682c28923082c10681b500ae4c8c0d28943076e246419f834b0e0227643708667040212441d393410ef6242c48b87b123021e6418385e1160a1c6459e44918416083410786ef0de2054c59c8129191111d61cc81b504fa0f8420c87b900ae4c8c108820d12fe0a5c65a820b041a06d402b9323126a0edc48c8a3b06ea276437082010662495c19b86ef0de22aac535830d02560b0e0cd814305850f8613e8057073206d4106876d08ea069449a83e088eb082c4a183e08833082c1068abb034a2d0213ec0570732253413e8c1107c21db213ec61d077a1cec10889a1094e082c58a820d036a015c1cc9323129a0edc48c85e90d3e199c38086d3044232b4325864916ae2fec20c86230cba09f48a5892103c909f6105820d036a2464308861f07820ebc3458689171a300413e849104520fa4393441997f625341cc86d30c3a187c315863f08210f8630f83c10da6088436743b78c220ebc3d687ab0e2219644e2439b836a0e6c60943a7836a082c1069258873b023c2c2932a8737082c106934487330e6465f863119950e66317863719750dce0498436866b190431543138066319a141c6391389088631c922e83d31b6c29984da83cb0a5c35f41cb852e129c46541b5993218c464b41ad8f261c3a0c0c65d02af024c229843681db04443e8406fa242108a02cc0590e8a1d0c5a34059a4722c5202bcc9b0c3a0ef4108820b040208341db8617041e03b40e58057036606ac4da8971171e28f43dc84a700de055c3438059123207941bb878d0f36290448e87b10b620d3442387d30eee1574370873d147d01660ab868700de08340e580570366084410581ab12e22e3c51e84a70f7224ac0da81b704020edc30b818100b2)))) (q (q (q (ReplayFast.packedGroup 6 0x3540d24b139d2e046c7854b0ba062047c7834aed9f7e047c777461f85ee14f430f823915d708340be4ae1806a4cb256bc2dd2341032e13680ca8333023c01c81e308d60662560c2e51d552afe1fc827d0e492af62c48b1488af115422b4abb950e3e8a559c4e91d212aae20492a09543023c8144a9b8786277427b84d2952714cc1fd4a8b8f9e48a223fc48d08fe0f0a29cc539091a0fea40ec81d056d2a1e0478f6c95071614456889511a214241fd845f21f529ae2c290fb22c60ef23c7c011002a29aa0ccc26d033102c607b80b08eeb1dd42cd85950f1d066691e8198917700cc45d4177a2f6123c13c92ad138e05dc03a83f69503206c0e04a7f8a2e0b84395915f115623b23bac4390eea10da294c529081e0fe2535d2e3090a0c545354a69862a29a253ec2dd222529ee21c8a6d086929e63928a75871e4a8a536c427250e4a6c18641ad85c206b2535d2bd087129a69718485250e18041864a658076101c0c3823f00d5297e11f82228d3f023c34f4a5b89ce131a52acf1f023e41b2528c08f08d2232498f431d863a1cf24d0ca51023e2682528cf05023a396a523ce8d02363c0251ecf01023e404a51dcf8d023e3b8a518ce9902363c324ecc9d9202528b647282b6944f145446849d9823a3a320ffd16503fe1d9a44bc8971dcd27067d2811d1ced26e601d88831021268608d8e9093172254210497f830a0ff403f48e991d21c9a4bbc4e30d35253604387c49287138c49cc81122521a6a49ac02500463a3203dc07b00fe0aa4100492d925a00940118e5e925b36640138d829247248c01280231d7d248e6ed80271b2523f627288fc924313942718ed292370a9c0fc46b58d6a245a484c0870fa123f62718e9891f702143e848a99152089247cd135018d20760e0881d10ad21d6018887491eb13cc26948f184760c6411b48e98f221a4a472d1ab10a5232e19b8474919300dc45d48c58492271a127c24f058e0852461ce9302363c1a45fd12d098922ee04587c4916f046c73d48b58a2a45644084897823639d243ec51307c921d601d8d0c87c700c420183e290bb229441882c1035e05b2426c859121104de3e28137109722b426348458b0a023c2d3483f900604d2406c80d00f11ef63de8764905b004400a80f722020364414c39103f5204628a9182901b45f40ce856f00f920162af8500816702bc05985d107d5115e22b83c28ff717b490b47f58a120c323e3c3fd08be4a1a3e1c53507f11e3e049844d078611dc21a478b887210d42f588c68eeb12042264771815e465c05a476f86461cf23b6c3210aca459a3b5c1c3037d1d3e2af85068e8f145401d912e81db00ec07645818406160222cc4b508b11d1688a84c48e87226c05a445187060d0a226c44d08a11d06240852d25211cbe20191b68e5b08ec8cc82368e43103403d471f8c2a4b9c96f4707822a0ad2378c439264a49f2375c38504751b16305860d0a0d1b063cf875c8d7f17c407446bb9c1e38542338e0c8d57135c35584da8d6711f436284a08d57170428346a98b0a2a2a34fc58508451a6e08992d28d17120c21c9329086919ee2e085c9086d19b604791c888f3024c23c844d086919a60c2806a8ca7149c26b464b87ce496c264434b8b3a0d2c8fb84388c930b040b546478b0a023c883461f8a7a141602783f88a07141430985028c2f0adc3a582d30f221c9a303c3370b0e20c2228c4510785180e19b85872239180694d84388bff024c2ce834b0302114493f45b3a2ce067c2d4c56507e5169e40384c68b031ecc570455980564c8205bc559016d072e10481ca8aff023497d457b807249e20edc20303b5154612492ca89d7023c94f44a18c761aca248d28d25a111d608b8c64888f041c8de444386b223120b4c03b02d1106618c92f887c3046c88f43bd821a4c621dbc65f24bd079625381e4874f197c402439b812a4c1a1ccc11f248d0d4604992cc869b17ac939434b8cc649ea1a4c03d04450cfe31e9174866316fc43e41d18b7e07420d2c04d03490c5604a9308861b190c95342c38bf24bd214bc395263907fe1ca81fe851f190c91b427d8ada49ba12bc32924c908461c492c2841f173c935420d8ade4832105c5730a12136a100c4af01fd073e1e2918c838f16a430585a6836b146c1f241a58c820bdc11d41578b8a1e2a095c29b04f503c615584ac81d7099410b40b78252063427888451019017636c89fe80b316fc3bd4057836a015c108820b0402083410783990dc24c8c075805907361edc02e812b129a2c5450089a1016e157448c85e901e20d541a881cf038e0d645be8bab182a1bd433d8c0917fa0f5497888b309e103c602c820b02562c5410681b500ae0e64991894d016e24641c080eb0736083c50083150422268402e87b70cce08040788b7d051e026c0ab40f180b204ac10081b504162c5410889a100ba083c50080eb07361edc18a820d00ae0e64991894d016e24641c0855d01e230442f486e10cce19dc33c83a717fa16fc3bd84a1244904ae02e80eb00b20e6c3db805707324c8c37081b50cce08441058201041a187c1e089d9034a0d2c18a898b128602dc48c83770256106412b83a724ae4d04981890b122e1b3c3d891810d0e0a343cd8aeb0bca4a2459a4257836a016410080570cce03ac1cd805d0696276418a8211041606944c5820d0732) (ReplayFast.packedGroup 6 0x29fc7f14f05805a061c0b5469f99622b3402b8635020a3b6c7e18fc705c2145c46888ab114e215c44782b30d3e0ae421f80df1b45383e3188e0e9dd718c47e04edb8c623d7a658c6311962409a707c635216d32c631888c309ca009c5668635020a3f047b58ccf108a10ec21f8035005e40dc6db8e29196234fa64fc02f193d2b3631890270c62190c70780110fbe32ec69f802115993b4e2b993228ddb1bb433f4e0f918618c431b84e50246004432187df0c6a041400a90371ed6409c81d8a6b13ea333c22f843f25be383c6db84b91d8b0b3413280b2918718c44614e998cba2712743c631116f18dc81d4057916e055464b80569cf718dc6b54e538c6218dc85c4e1585720afc06f8dbc907f20fc1de4e0f81be36da706c6370c6235aa6eec6350c623fca6d5c631206d364e31a86312191359e31a86311acd27c601089f09b23099422b916c9b07078c0e0405780ae231a6a2c6372069231e31890308b1f18d48194057916e163c01280211a8a231c32e8056918f006431f86310c6a231c31586d318f135fe31a8d669a8b041465d858f07b20f5c6678cd18c62409a667c58523721a7a665c631182531e631886370c6a432a609c635206d163e3188637116e32ec31f80190b1e18ac36c86d318261e3c63c4c13916e163c6098cd1204d304e31f858f003218ac3698cce8b1f18d42c788c78cba40da2c7c63f0022163c813808f198a00e43ef8fc08b1f18fc8138acd1a7d015e31f80190c561b642c7848108ee0054008815518261e3c1a08ccb0a52015c46385a30b8a1a0c33e82a723ad332e6658cda98f304148288e2d066e161c0458ccd18f1334631f808f198a00e431f80190c561b4c00887df1f89333e6a28acd2055015e21b8057089e0f0a666c03905ba4c02566c585011e2b320b1c2b702c60702662c5851989332e00a84532385331600881050f8a4cac44a8ca0959b00b4008810526564734284888f1599330e11e80ea94eb18fc53a4cbf8c623e82490c635191d22de49080271342248401380250c7e18d400c8cbf0c561b4c45b8cc3023633141ec86370c0636447698cc78572037a662c63f003218ac36c886c998722dc490863f003232fc31586d9198922de49080270c7e006465f862b0da622da65fc921004e00940018635020a225c65f8cc502360f6431b863119863b42662c027004a000c31a810507b218dc3188f4b19870cdc2c391172286229c3da8443103206fa65fc921004e18d432d8cb59966046c74a4cb38c6a18c47a148978c62225a658c26522d924864908aed8c622c2a490c63f1926498422f811b15da18d400c8cb10c561b643698cb30f1e32dc4908cb5066e161c31b8e9909ca0ef430188a7115a0ae440c8ae11726037c6bf4cb58c6e4142490c921197e445c4568ae10c6e394a659c11b0c6a32cc65b8cb5066e161c66084e5077a180c45382b9057e20644478b93165a037c6ee4cc18c6e3a6265accb514d618dc85f4cb58c6e3b6a659c921196632fc88b8603114e223c65a8b2d057e42f265fc63721bd32c6649926102362bb431a8cb1197e197424286311eda3a542729047222e22b45708e4a997f324c930845f023618c465d8e9314d6409a65dc6311ed532de31b8f70996b3b5c5968ec49963498422f811b0c7e006462d865b0c6232c46464cb38c6e3eca658c635205229ac74a4c9b8c6e3cfa64cc01900b9325e0918120916f18dc45b4c958c6e3c32647c6311f552bb66478631192a325c64c8c9b15d9327631b8ff0993718fc930811b0c6a006464d8c9d0c561b4c65884e51ff20cdc2c391170c06229c15c82bf10323fec5c980df1b5532c631b8e86993b19747e14c9b88be326c5358fe29937046c7424c99992a3d5264bcc950c623be264acc9301ab18fc00880d4992718c47834c91857e2f0a647c63f0c6a006436c862b0cb618c431f80111e8603547f94c8d8c6a3eaa645c5690a01035608d80d4991320e41124c85806a1f12640c65f2299304e31d8c1298fb3da408e8e6c98bf022c01981e318be1f2a5edd02f0daa40aa436cf1102363a722c7c011002a2f6a19cc58f10da0ce245bc8b71dd531e6082801514623f145348a811c5918061fb860107f531de2c383371503022c01981e315021f2a53cca790e4531d6777811b1d0131ce45288ad21d221648ef8c71a3d647c2484c025121131be31282cf191d31960ee815298c33d2408d8ece98bf44fc0b64a7f89c629fa62ec66308712c4e30a860f0962168c21947dfa51a0c7a38dc65f073d187600c8011002a2c4c3458c13023631e2308d14b078307c43ef8924875f37ac08d8dfa862b120c330868b07f618ac1d783c10c22187418a827b0a861c6c35b4c5b8cc6464a300c315090a18049714c138906198434583fb0c561e2c308861d2469303e172911297fb18dc6bf4bfb830e03944b54bdb8f160fea1cdc0e303c20e6a3bfc6fb0df21dfc280431fa55e487c12492310472086414d838b063e0d0a5d5c4b125bd2e3e172822496fb0c7c5734a758e4a1c8c53a83fa96af1d745a3c3890f5d2d0601692a08943123c13c84a125592cf6166821a955700b45554b358dfa1bdc598c32324e91dd633187748c3f00ac99640d58c3e069406a92610bf6483a345c6610d152c9e3b48b269657198c8a64b2785721bf2590c03905ba2c8206ad2610c3e)) (q (ReplayFast.packedGroup 6 0x18d455081d08e93001c3a2865b1fd61d1e31a90248e8b42ec31881f10e8a1d1c80141d183e200ec28a81d123611d1e08285ab20791d1685d828310ae20e4318800700324b5c7e09003020a0d4a301d13f036605b20b4c03b02d116ae01d851505c21c6c23981b7036223948ff44738076145442e90e488c71bf437b82b90e520acc46f870c87a34884229877d0cfa1a0c15384ac85b7144c16d84c5114a22b4874885905d247c21a9c2dd05660adc174c2b9055e086411e911885b7144c3a2912485af086410d824704b90af6179827504750aee13292308533330c6e442858b06119c3a34007800e32ea141c887115620441e7869a84b33fac120c6311f3507c61ec83d3127107461e789b8800f001c0e4c631207d066e44388ab10220f4434d4169811e201c51341338cc20a0a003c0070d6503be32e8334800f03bc0cd83372176161c08284bf02d21b840e88123004e13941de86032286229445388a3115a0ae415d82bd21da206448187fd10b223245c9874b056e1e441bd863503e2144c3c9872f0f2a0724003808f26260f9424c83ff08e6227c4508847101e1dec0c585bf026507c616987690dc2087417481e710ce190436988470e4e1bf43bd85ab1009074607788c2837b144c91f41699c2a03be0cd821d2176041425f81550242048c19b85870a2a43944568859056a229416081690076253445389031032181c16d82d7217e2bbc31887490f660d4c31b80ee833706f485d90c903360cdc2c38c7509ca0ef430188a7057220645c986351b46037c7e141c9866e161c46581bf03e2072441588470ef506f685d8587066e0a1401e90c9020a005425f81bd0246009c27283bd0c06450c42288ad05721da431a8631129a079c0e890370cba409a0f3d04501be36fa0e8c6d314fe409a0ded0bb2192230c0cdc3370b0e041425f8155217e145401d930b024243943038123114a229c45682d705b620644818859129a0ad408282c102d21454370858715de18c43a487b306a603be162885b10c2218c0a187b10fb621044248827033607440df81bd0116079c8a586350e8e22d412c84630d1a1a2420180ef04820a624a6c0251299432685d83370b0e3f149858e158c6e0cdc2c38a3109ca0ef430188a70c6a20648218b931c293f1631b8fc4a16318dc31890b0964f215448282b5164e1d2219ac6d3066942fe170930ca17718c485d50bd866e2e4a85dcfeb204542e63189022a16f119c5354feb897e3faa815c77d0cf92fd601c8bf50fa13fee31a8ffa9f0718dc7c14ffb8c6e41ea7f9c26522813fc62c290fa8347068c0994feb80ae1aca3a1c18108a609943a180de9fd30aa40804fe78bea1ea27f2d12709891ace3189002891f123c8bd92ad04f205dc1fb85610d66106a7a2c6311e893f8e312877d26461d7c94283ad0f753e8e3188f7c9eb718d4761c63120dd32d6426874a99631df453f4acd8df24ad4566405780ae231a646d1cb22492aae0138aaa991718c47f64c6f81be03ac15c823d221a0aca5fac51717e931861ca87ae97eb202445591af0362132253fc6fd0df219ec645471b8a2e0b843e5932b227e21540b681b323fd1a7e00c871a862b006491140a18c62434202bc0a102aa0c5432180571dd60b740908631207a145c53f84dd09c631bc81d40a1862a18ec311869f00ae230c5fa886d197618c40138105207a0b7c0508e290fdb00d4045839b8f9e444a050c635206e009c0828015090a4b8c21c9221087615cc6db83bd038a021c45387ed103202841cd81ba97eb190c7754a1194222e4a5abc77d16ae4c8a5f2d0e92225225e3be86fc90db18c481c478f83c609b4571461d85be444a1d7c0851b290c5634f80570032004400a83af02aa21b410e831505ba18d400c8105002a331428b8c7314fe18dc26483d9079e15cc30e865d0f1e10e424088970c0e317c71892231c59225e28b8155043a0bfc16e80191ee232c47b792230f261ea45f283e917e9187600c90431eda181c30e904690db0ebc34f86351eb60b8428b8cbb0c6240dc32e878f1f82004408287df1a7e38a40108c5e875f1a7c00c81051fc631841d780270c6e21b4665865d0f1e3e8c42c8ae1224a38b419b92231c6121b631882df191a19743c78fa30faa21648f882b9043208f411280351c511876331839e875f3f8c63082df0d3e00640828897196a19743c786370c3a0ebc518826d006a488c419833710d931867f1869f00ae3b0c32e878f18c2009c3188fa31f622b847174fe38c623f0434f88c30c62009c00887df199619743c78cbb1f4634fc30f8e289f4713940138011002a22b443f83bd22be15cc284843707f210ec1fe83da996b18d465a4f5b80ae33127a4d0d524464362761c6350c624332630c0570c623182658c0191ee63dd453f922309c63dc2566c5690e751a7e02b8acd19621a7c77586311d86139453f903c9d870b7481e851718e629fc26e8f491d8631bc7294f4991a23daa79fc6311fc53c363188ff694ff145c639915e8d3f32c434f863100ae29fc70790bb0a2e18dc16e8019197e181c8179223205529fe34f8cb100ae29fc00c8105198a145c31b8c7311a213242c18f7124463dd2639c2dd18e53316318903c94ff00e40828921011e33141ec83d7199d1a7e6588acd00ae1a7c7f48f5b0c6a3f9428b82e10032181c7f592231fce) (ReplayFast.packedGroup 6 0xbdc02682388fb3327c11f87d9155522a610d8217057208f44544a658296053c2e681dc82e715940b94a2d828e06724e3c08b021e360a4dcc9b9138e16142c3908c938f425c2c4908693733e647c685831f1525de026817892870aac10b46f18cf61bc246ac88d11aa2b42492c32102f1240e25d86ce8ba7174c0ee484f909e2492479c2ad01fd23ae36b84d891cb0acc42990ed0369237e1c582a10685232e36a86fd0dee15b4191873a919318ec245918e826b061c00f81349187013c29581a102f11bc62af86f08d83197c36048a1880e487244fc5c10abe17ac1e14423811210fc2114897896e19f2443c38d05f5219e99286710871218e7758fbc90c315c4194873a90bf0b4c43d4809a03209b47de464b89c62aca1a3c08507350ce6136900683e31e7489b41ad8c6e34b20a1c113000e06b4012802102860ce41a3819b03e21d1a1a3c1ad004a050c6cf4339878e367c049819b003601146b342c5859e08620d6c631035a0744162833883a3044c0e843398a2a044c01c80830c961f5442c811306a506b60d682c58cba304a0d6c1ad204618dc0a1811306720d1c04182c4868f145c2418113087215cc63984c886730f1c31d862b1ee61b4c7b841ada046001c18582dd0286044c01c841d078e18dc31a90391c52444c1368839106e20cc590880911562154475808505660ae41a3885f10c2145c0d6833890c321744e281e690bf410c0cd8dbc8673044c19c84df09890ce6089816d09920dd42ee833890bb18fc81e464b911222b4325485b8dba2a6a424c117199d1f7e2558b128ef7007c53240b78b7202da0e5c7b903951c86046929483b71ecc0ed45ff878e2caa2d5c0430fbd16a600f8b4082ef18ec0bb4557808a1c821a5c6630695154636e85fe8a730eec2a841d3823a074a221c7b508850af632082bc8a53012c29c44798c7e14a2121c66108f105ae2b785a882d314241fe83f282cf05ac3bd82b281df18c407781190aae050c077811902d2409a0a1c63101de04642ab814301de04642d581670092090a18fc08b1c51059e08c80ef063e059a121c3c7207a4b641214167878e059a18fc08303a1050e31880ef02863f020b3c007003503be85c80ef02ce008431880510c8632b418f8d3e82cf18c40b34843878a43fa0b3cfc1108642e41e280ef0042001c424801b0126024416e90b901de009c00180010232001c8138e291d2616140f1929502ce207481c84e3066e40ec480903e9093011469f484381de2106012883d8c6236da415c0930d15059e0f180030232131c45288a7115a0b0440c885902ce06ec159818503860ae40a546078c62338a0b1c3c718b503be07781632171128631b8e4c82c718c4303864300a233440b181c90c6e40ec4138c12891f014432184a1138e123c15592e0904f1b5432d81ce8e370a8c1b582668c0f3bac66880390361180e30685a088e70d7419d41af8efa1d72077c119078e06bc07784730c86180c04580330ed21c6c31a86370c623d248664603897e001c0aa86030c860f1c31a86370c62392c7278e4d0cba145c1708607073e3942301c643078e0f4404a84850e86198c32e92870ac22c4c2a1841b0c1617ac878845d086511ce07781190c6242cc28b82e118be06bc00387451c8103be0d783c70c8211cc3b486350c6e18c462d90d701de433a239c0070e8a19041e386350c6e18c47258e991c9906be08c8473035e42e43018f0d0a2e0b8462f8794835f11cc0d78cc488e711cc85c863f078e316c30187950ed2200e3188ff88f2b18c470f4603800e0c2e04a830a88e742e408c82c50106022c003830b07ff18c4714430b878e43e2162c74b050747ac2bd42439c521da481f41b789061f8a0d8c119108a0f54323419b85ba31ba0a1c1b10042009c01d851502320b740cd883910ae438c88c82b705660a2c196830b0486210c41e881302860b144bb8943114a0ffc14141b18076145408c82dd0c0611cc0db81b11459180e16e803b0a2a04643e5932b0c0633323bdc2b9030a053a3b4c11918ed06be28b811900722fd438d885723fe06bc0db82c1114a43920d7c119007246bc0d7871a8cdb0f1465741638b0a023c08c83371506207c42c81630cd91d2e01c8ad68e93021c0b1894c8c030254242804b0c011d161e3885e8e8712148bb43d1812a29a212cc77d18d5001e0038cba824700543a140078d6618d40918259000e3fac1e8865f0cb640a482090b720490f4600c800704b20f4409190bb19a218dc3188a6b2076119c1cf863d20710f4685d812304b2139401381050c623f0401e8845204d04de33e86950eb9048e31a800704b204dc85d84e50c6e18c481b8019024612fc33192d7002a40ec81e839f07a21cc42898db70572457c401910e8e63198c3984137a176001c331825909ca009c0918019020a005425f86370c6240ec81b8fc10daa0e7c1e8877d007a36dc53f8087057204da398c6d51961192616492b484b30964461455b8daa225a2abc00303a10a0e0c6864884b309643a28fa284b3055425f8c97020a096428a86370e9218c43a282831f62215c47682e123fe1c34159830f068e0b140a188f30e62156c2ab89388e93041412c86310e8a001c3a4863503a21d2c331865b15751d2e00c92d71ebd1d2612c8105050620e442b835284b309643a2c0070e8a196c33181050e92))) (q (q (ReplayFast.packedGroup 6 0x436a8e8d1d11c75490680a923f8c5a405a91ecf6b0c5a3db288fc085223d48e6084810f1cc52b3e5679237811a4a6291ac5f1241d23e6042802b01ca23e43df4e41810e00f4720521f812a495290ec63f0a66136c90cc4d724270fec88885ed0b824bac1e152118c32184c22d4189860e05740c44553840e154a3bac0930ee911461ad8450a41b17b425483c2a407044c3df4167822244fc42a8166a3f70b5c6dc51f7880e16a28f1c271046947761d483b504f5213e31c884ea3b711a492e51d58db6136426b85910a4a0f0a8cec4f50ca50e2e235843f107508ce8ce8222846308c4119838aa39b190c92151cb85da0bcc12e51c985be327a364c79f0cbe0e9c95f86c923dd16361c0858ca38717440a651bd8b2a1d541e184b71219141633186d5039d064e0278505223205ec0c9841a8d0b12ec25a86849a4b349420091dc9a4b34947cd407f8082063c03f8079097210428dcc6b1230624328dbc04f07ed46ae90c814ca33b02fc034519987f6444433851978b3a13628cac117010e00743e549e5a49e1f2a438c5e113c90c66155831906851b361ac87b3040a0eb41b7887123021ec448b879b06621a1c33386cca3270aac0fc926ea29727fc133484f8f3e197c35743758f6a0dd490146118bd2030c346861084df452c427826ea31f046c879518d812207f224ac6190ac60a3c24a518b87520ed4140429b869e0a6c1d48280a30f17b4249431388d60234189518387261eaa2a4c3ad0f550e9616f91a0874718ec1e2862a87430e841d183a5031b15240c645a7804a02242d3517d864e0d0a8bbc6d709f61f0202cc35900b117962f284990c3545d610285bf244a0cc28b6c2ab256113be2aa83cb09dd104e209848d252145ae2f881fca2c7080c24e80bd22bf179c3fb4b538a764a4256ac5c9159712c41e143298ae20ca439c49e58e121e624e1c9c3159627a40b289e4959705640ad8b5293872b544e1815d159545663899274a2af109c22d436586d20d9410d4f378a5a047c49385f102f53c9639e82510546450277dc35b070a0d0a77bc0510c8608dc9218219042e0e2e1c58b7c9d8315b425583c29d5f0cdc6a44ea185ba0b7c73344099e4a3cdc2048d109ce73abc7608e611d4203bc7394ef59dea3bec2898ef6a29b043c7c24c7f98fe07f28a3cffd203e0cdc7b2464b8c96404c2738e8c91fb23f480d5143a11616147ca513b82320ad289cd005208e0cdc7b64dc19b8236bc19b8d9ea26f019407a5135a05210fc80b45538aa62142898c3b507760b4245dc10f117544b62f69290a24f190c18691110bda0f0a53fc00f031e29fc052807898df00540c7814b014e0da46375121802a003c1fd862509ad447e0848023038a3d2218dc17b030615ac18d47c3809e1f0a46ac46b11aa109288cc11b031e05ea3fdc4d70ff6136a7d9c6351f65445633186009273100c49c510d82320234234916aa20f005400880daa20344e41a44ca5895612dc1d34b7d994a2df2641cca51905237e65288de8de332943784867994a219a44fcca5113d11466528450872332941c842d7994a0b5a6c8cca51b21115e652845694db32945364a7b994a29ea42dcca510b511fe652847e8eeb32943ba434b994a0d2a226cca5089920ae652882a8d17329434550ff994a4ca212ecca504b943ee65292e4a1c7329494d50df994a44c2573cca515cd277665289dc8c4332943104671994a19c21e1cca507850d0e6528342a1af3294025809507ea227c21c50d5a35e49043b140ab81564cba441c08d08d200dc441925ca19705ec18dc31b034143261c580dca04b40941fb50bb8cb64b5a85bc63f0e4542ce3e8885723fd425e5178a72a11b198c94e859d002a10e2843c4691075410e36e84d2a08314cc18650258c7e150a7f5d28102d932b622387ff026132966568ca49f870ae45f14fb18a2e205a7ccc65922ad3d2601981e323f507c60f887c89ca300dc3e84dbd9b7a01a2727c08b1c9b04248ce4b51807a1f3c1a44b4b88d63fc24f1cb4b131e018c4f14adb96a22da40618ada9c83042489d4e1f8212009c3e24be3a3960ad2592cb2517c6056c57e4b2582ba05645924e158c7a48ba6e4c01f1b7b1f943df4a81821e2a02360c6d90d81361e033896a995b18c46564ce3878e338a3a5c1110e95328645590fd0022041465084c89b07013c9544d67864e34b6151825099c700fc9094ccf8be6150a1c8ccaf04760e441a14cc9994606721f2d28107c932f62b5817c997302540704cb18e7649d42b484d6995f08e414e823a9957196c1b047898f124b1455d878c994715942b584d6945b15ac5164c978552040a644c2130df9321e1d683ab096e1cec39e81f98d9e049c0fc4c838abe172c1e14c7f871a05fc07441fb83f607f463bc04702fd23fe47f82d098eb01040bc4c738126006a637ca6503ad31ae36b86fc98b70be417e8641046d23ce25d88f29827304c65c8c8309d23322609cc1318fe139c65e4c1389c613946434bf5849a085a5a0c035191223ee01a88fa96570a8c9084b138a2e1312577cca30c6232aa56bc6430b551d9e2ce87669393081c1018d8713912aee27b88ea82e70c6c0b94451862e1142559c1170fa12aae138918695431df432d93230ebe17bc2e085a08caf233c87490ed007a144c16f865723b52a6e13b92d494ff01040c792fc94d3) (ReplayFast.packedGroup 6 0x3a7a183c5710c1a170c2d08453235504e612c8211035e156c3be865b0daa1d7c1ad809b097e04e433f421184b2196c3be867f09661b5437b855b060e170c2f783c30e660844911430784b2196c3be867f09660c8c36a932306b60e241a186c70562315c5ab409b8cb61b5404d862a85631834936413989660cec09c8ea9070a20ba04dc65b0efa1b5437b809b0eca1d7c388821081372cfc04d428982522aba143c54b0ada147209cc5c30bda181204dc2590ab61b543be86f70cb619fc7f185c3088a1d6c1ad832b0136142425983230572199c370873f050e18342a585710ada1ccc1aa86870d8e1a5c31e863b0d320d0c228838702fa085c11e825106b2167426b845b105a026428e89fd02720a244fc8a6f17d62f9c0948442851304146fd8035044a20dc42a82b11e2e11a478a413986de361c23882030bc604e414482df1e2e3c542348dfc85133ce479d84691c0904e61b78449154a2a9c4dd8a5714c21ed4288830706ae0a2409c44498b02285450b8331089214422c0c129060e30ec61e8b9917020a24366447188e2274c51a8129166511c62c08a371482290c51489b5146616dc384835708e116062c08b3b0252277a2c0c5df0f6a0cc48ba890b09321ec44388b2e8a3b14740b2815d13a6273c4da837f13bd14764db85810bc6056c28e89f713f227ec3d9849922e916065808afd16120dfe2ef84990f6a45d21acc5c30ae61684090845319c60dfc2c090951d96009c1ac45818a3640821bfcef51e6a398c6cd8ee5125a39021acce491e822a047d443558966250c367428784b2156c36a877d0dee196c33f84b306460a1a04dc2590cb61df433f84b30daa1bdc2ad832301360a1e39d9193042d026e12c865b0efa19fc25986d50ab6026c1da835b0d9e1d7c34a862a8137156c36a877d0dee196c33f8b3f1fc6488c36a877d0dee1ccc2b1856d0ae2152c12c85c30cb619fc259855b0646199c370873f04221d7c222809b068612b42288efb0d9e0e1c34383551892312c5c18b9b184228645548c3317da2cdc1ac82890b7e0a1a1aac8af0fba081455b8ab9152226fc52c8a63153e29cc51c835705120a1e24c83070b0108161028129140e288c5108a0f0f661dcc2f2891481370a1c15582a1055a25f4457837f18562e145108b7513622adc188806701360d54094882086ff1ed43b989111226245c45987db09da27a44df8a59149e298c1038357062246041bf8ab893d304a450389ed12da27a404d84a5226d25f6624897d18962e0c5b68b9b14322aa43da835706220dfc44583309fc70c8c32d86d5035e4c8c1c4835b06861b1c31587110e7618345ab4c578e2218aa59fc2cf0ab522be2dc85b7156d1f7627681ed915e1f743d889150ee62cfc0f68c569d533aa436742118cb61df433f82110d2a3f8a7d8c5ed0b2a11dc1e14ef98c7e14cc1f94e67809e4442176c2f305da0d0a65accb523fd2a4e025863f15253986331859d086132b60898fb0986314cc24084770c7e0f0c760856907f200448ea4b5b812a012c3454b038db6136a508c5871422445a516c321145901b604980eb024601b41a84ab18062100c233920893fb3be43188ef293c30b3c0a848b9878a014402b801a913b0b743ec4829803e061c0838cac8fa7014432182368b3f0b7c112455381b220a406d422187921b6c110451d93fa05944f043819cc20e04733440996b62d8c2048b6c88e312641ef85df040e1ed42a987d3108e227445c877908e2147439f841d097e167a288c7090a2111c61ef849908e12abe0ad815d160510261ef840894e329c4554870915612a7672f86311cc90e062898e6286ef24641bb838106fe2b9254ccebd1d963aac73380ef1cf925f6104820512f916f61048205182625f22dac5b50b7a16dc2dc8a9c8b7b16d454c85bf186116d62da85bb0b7a2aba937c6311d251bae009862707061baa936c7a10f4a1cec1dd86cea4d70df43084d879d423972439c87301fd2dae6aa80071ac513be24f85b509dd17862ef85e116d526be020807c83f7441c0fd499f933e361c4d2499f80ca01845024989935e26244b5899f06fe05643084ea9875a0cea6f1c6311bc523f632588fd2069138e7518ea909c63a7a0c4c129031114461bd851096cb17845b245418c1e18642a052658bea06ba931c66308610c5632d877d062a1d7c38886f6a4bf00d467441af8daa196c0d7489f8862227c1fd480b809e202a142c1130509359e1679141058a359c37d41b5807606d292ec095069544f6043913ca35f19840db863b001e0fcc56a843488ab099422a825888b3491c69c40af802a02bc22c80b4a24718a437d4ccf8c4a1bea63ac3f9199e0fda3f7c18f18e9031e3f780c69fcb044c28b8fe5235d31ee2e483c2917f144c26243e78232144c63d83e7117e1b9c8914d718c6a18dc6b8480b8a7a06da395c72b02da202c477525b8c4a496611c8219046e08c410b525786d219ba657c01522820b3c27d80a702a10af63208049057a32bc1a1525587ae0f64424525380920af26b7c27525a935a66b4862d1add493e1e280510035181e01280210c0d492601092478c6234fa922c40110f9490e25a8680882f196420b4d05804e00843188d04882f4884229826506a2122420b868099ab490c013802500423352921d2431a0200746c552438046007c66f50db8c6e)) (q (ReplayFast.packedGroup 6 0x1bdc191873b0cb619f40bc8765084e062600b8265242105e609c86d50efa1bdc2ad8323024a1cec306801307121ebc353922e82731b543be86f70ab60c8c092873b0c32184c32d867d002e06bc13291570daa1df400b865b0ebe05e409c41498932075a09cc1390daa156c3be86f70646005c32d867d024a2cc439d875f035e099405685730656218400983630e520ae4333873f068611441c3817d059e484484684290242006c0148149050e08441378189021e0a2c26488a5114e22b446788190e1a271c17282b1129a2e4c74f42b19af601246d2428b9b8a0714751418983123dea137c2e10222118a0c4d0bf1efa18c47bb41498292395c7708ee326223b920a4c3590292215c0c4913b06a906266cd913d1cc505264968ab31e4e366c91c890882731b542ad877d0dee0c8c00b865b0cfa0494598875f015a21841b1813902f20d0c228838702fa3c3a09cc77d0cb61b543af86f70ab60c8c092873b1662218433e801702f21df432d86d50ebe06bc0aa91a90c32156c00b8451042209949088139059e423405580ff0242338a09cc77d0cb61b543af855b0dee0c8c77d81af235203742289211059e423454c821f1b02071470b41258efa196c33e80130ab6005c1b186d50dee0c8c3808733029204941a187a30ebe06bc19584511df60e1c2b985c3241a02b4427821304de16843108457078649c477c914b096a0b3c38b8257010202ec0ed8cd51cb607dc5408b251a4a39c2078c91d123e211c407813916ea03c44f5818916a90a265b88ad3169e49ac5b1426f8ab61b543be86f7002e0d8c191865b0cfa1ccc0a4812506861e8c307826e816f0c4405b8aaf166e05645f6426f802e1b543be81af0b863224075845a83b703740be8265017637aa0a4c44b089e0f0c2cd87a1035d02ee06e81491bf607dc18180bb0252076c137414981ba08440a4821f0d7607146bc41498512283c0a489d285130a240948c32817707dc1818129146a25ec05d8a6084df28ac05e8974843f07dc094830283b707dc18180c3017e04a44b841258daa1df437b865b0cfa004c09287650ebe243c18a85ef0e260efa0ebc54d025904e62db8772825b1ed42db82c2824b05e400b40138ab6005c1b186d50efa1bdc191865b0c4e0f1c1e283c9024a04b40098509027205e61d6847282730c8c36a834308a20e240d787270e76184c301412d8cb61d943af85ef0b42184c30a85c30e7619f43cf82a70d9d049622484b1112d004e00b801301730e1c23940138daa1df42ad86f70646005c009862706c6196c33386e10e7e2cfc132821306b6075c33e85b5054e0d0c2288efb06de0e2437581af0ae605e4934886104ae4b6c03e870102aa1a1c41788f308be02e409681250632076c4af8951027225520edc5e907821e5a096c959129624fc4a489470bd2087c145826e824b0494495892f126e24c42aa849f03b504961e483c5024a04b41588381038a0e742728db4873b0f241e291551b9e372c6e1803d07390e061c08f8d1f1200f4897438189ca3da2158c3c9056207147ae84e51eb10ac61e48da709ca36a20bcc01300321b543be86f70dc205e422182b112ae24cc094892886b70c8c13283c9078e0d6c0d7838921f50d6e2e185a10c1e116a18cc93f128a24f449d81398aaa0f2c09c42c390a2211c3b942b19282254c4ad8957129e257410185e90f6a13ba0c4c54d031109661c98ae683fb1d7c3d387a301371b3c30c873a802f1b543be865b04b2026c1e383c905620c642fe80170eca243c2d040178562096404d83c707920c641ca85fd0cb61df433f82c30daa1bdc00980170ab60c8c1ad834305420ab406d81fc863306bc2e1917885631b543be86f704b2196c33f84b301360f141e484f1002600642ad832307020ac418c875f071e1c5417e431986b60e0c46f831918b50e06259865b0efa1b540c1817b0ae214443af835b07021142288c71510f113c62b18471035e1c4c4f744718b8617ac1e142b18daa1df437b809b0562110e1e483c50a8a158c99c8713035d0ac61588442889315b4208444381360f241e382590886170c2d0444384b2196c3be867f09661b5437b855b064606bc991835b07120d0c1c0c6c71d510ac604d862704b2196c3be867f09661b5437b855b0646183415887270e750dee7038e191bf203bc70d430386060dec59980bb17310dee05e80bf15d10c0e4d58989133507de0fb896912c6030c4b24211a12e26dc0b2815d1369026e12c82110136196c3be867f09661b5437b855b06461cec0fc83ad06061d7a09cc5b709e220543b940f1954a2b145208a6714ee0dec308409b84b208442ad877d0cb61b543af835b013612fc33f84b30dee0c8c2b8856301e23aa4363845106860e1c0be91e881e31b543be86f70e6604e412c8211035e156c32d875f01361b840784359810e36521aacf13060f18c478c40f18ac618342e1857306b60cac25f865b0cfe0c8c15c86670e7e0c1c222821706aa08f407882ab0c7a18ec228834304a216841c392ed08a610a400d802906b20e047708e5d227a365a1c0c029097e046415a911d10a6215c87488ab099227f41c0859f09ca3cc21acc5630ada15c42a5828706ae0d64418911d145e0816457820486b3402c08984c9114a43b48748b8f1f9e3f349228fca86af044c25f8a991ce642fc45a8ea50802) (ReplayFast.packedGroup 6 0x2e637080b886f7120c8d743618c721b221adc56d09290d660118e4086af007447c435388d62b3a193c3271e490cee04688d48663121486b4323821e317a18cc1170c8d0c5608b88448623198c1d1430380a2449a099c3c702650b9e0278f36826b041c09a42db8ada321a161c0350e410ac64628490855b0464159406d878e01b2152c039171d0a5608b9238852701248f1428b8dba465a144c031234d0a1e08e919c84df006431542598082446210fc65f119108460248aaa82ef01240bb42098ace2b52103c63d153508162fe8c6083fb18fc29441fb808a11e20fcc11106a507de08c82da83db1b543bf41e5822a20720cdc1110335076e0888ccc80eb12e403a8fe883af4b743e9418d85c23f7a0c5c031114a43b428a91a70313001c80a4179800e3e3a0a4c02f14bd04ee15782e682734cdc37c412d8be617d435b41258be617d435640f18976490a06ec56109720f0a05dc03d220102e627184e709d2415a05bcd7f1aa902ae17c8724814f0ab4481409d89ca24e204dc0b90ebd02062dd87b90cd648943bc406585be3cc2031cf1f05be3d4a029d0ed119900fe2b990f6802f0e148ee833a8027005c009803f054e014c256922280a7156c00b803f054e1b543be86f70646004c1b18343014e11441c3806300a612ec0fc886104260994439932e80c7156c00b83630daa1df437b8323007e0a9c1a180a70712196c03388cb256218e44174053802e00fc2ad83630daa1df437b8323054e0d0c0538389035e15cc195865b00ce199c370873f00a6037404d882f0c7218f431d873b10c22cc410986130a96270c040817d059e02ac2048265088a24b4181806513c6018c04e924d15b602fc0a48990813b37a47008d751bf239046fb406396b2264c03189e681371b543be865b0ab6005c1b186f7064600fc153834300ce014c00980a707120dbc33c86670dc21cfc367809b0c2a125c3808213015618ac38b82cf04ca111409289c302fa0a240788d95013a02dc3cb87990d1a2d9205bcb7716f617840eb409d969a291404e898e814f196c3be86d503f9019e1c983850ebd014e11e8017007e19e42ad83630daa1df437b8323054e0d0c009865b0cce1b8439f80dd016e1a1c3d3875f035e20bc19585730c7218f431d873b10c22cc4309854b02fa0b3c13284450b6a014c4cf8067050e029c0f6820506ae13b2033c0670ae602ec777412988d2228205dc23f005e367489e8ee680cf399411f8e5880a708f436a877d0dee00fc05b855b002e0d8c19182a706861e9c417863910c2020439d8613035e2cc432d875f059e099466a844502fa18ec2b9832b0cce1cfc02980151962019c68d8cfb1a1e345403284e514e1014e00b855b06c61b543be86f7064600fc15383430cb602dc3d3875f105e18e439d8613035e2cc4167823d10c2020433c826519aa11140be80dd0c7618f402985730656004c333873f086a006c08280671a2633946838a511a21019e11e86f710c2020406e828700ce33e41378cea816f08f400b803f0cf2156c1b186d50efa1bdc19182a70686004c32d86e10c561b3c30a86190e761c0419a87a30c7e1c5c3af81af065615cc1678265088a0494040817d0252335405b80bb1cb6076c033c23d010207dc5408b2500ce349469140b782fa08f404080dd1cc204b405b8d0b047e3bba05bc1f702fa037411e80a7043e2c940338e73080202da096c12d047e33a2096c37b1c3904a606e823d010205f47838d3f00ce07dc714406780ce2c92053c36301020844029889b0cde029c00d412584ae26bc93440ff8be21752079c5f5168d038614a86c28157080c104898080c30d841c182fa80b30e14573403f8efa196c33e80130ab6005c1b186d50dee0c8c33386e10e7e049439d88611662232c30c860d0a9604e412c81790312114c84680ad007e0184109830300b21a1c63087af071e05f44e182cf1cb636540e28ede80cb341c66b81c519f50186056823d01020184032820700ce038405580ff01e6177c24c812d025226ca079caa301e6310a094c2070bbe04b45618b9d0b7204a405f83a081ff2ad462a80f391821ad419840ab935a2ab46288c47186e12943da80aa81c3019c18886550946358c6948d4d1aaa238c07788130315019611e80810516129403289bd1436287450c8a0d0f7202ae2ef917480cb12941048065144a287c0f28a1280cb0194252829304121ee432a84a31ada358c6948d5511c6137c3fc886f0c3603cc205857d006e11b48954061815a01841458a051416281c5048a0304120ac201fc2a5015603fc1a1803f012a0e540704061840e02b409d82c300c218ac31e8c608277081c05682c300c20e5496382fb03f501860308c23134a308460e8c27172a2c8c3dc85bf027501862dc812900c226a46148c2d183e2e5c59487b502770df40ad916280c31ee403089991346261c24d837d0186269c10385df02b61fda030c2950622018409d84a703190b0e4bc8a95151a2a4454b8a8f0563129c0f2c5df03ad0166181805913222d845ae8b5f16b216fc1584059862a0b0c25287b500b245d4489889903ca2dcc2ef8b66862b26544c9837f132d0c0e5258a4912e629345278a530bbe1264104812c85872dbc5ba8b6916f216e415841498bbe0522158c5df03950a2e4b6896112d2259c1bf896e82f31df4092855b0daa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117436386750ec20c8477d4071890618ec09283a9076a0ecc0e6814f02a205ac1af836d03aa01c40b99167008a0fdc87f84b10ec21e941e14173a36e1d4429d8aca80e318ec241816b0cc22d6c21a8431001e166c1fb81b7078612dc2068ca50d6224348b3817304f61d5403891cc839b0ecc241863b0cc2482c3ba81a107ee06dc09d8e610862227c2e08ca509fe0ee42ad41a18c76120c905866103990496241863b0cc2049490581a1039b003c027834b18ba10d433d859b09fe0dec2a1840906c1068631d81250906482c3ba81b70cc20f1c09d8e6108621704631416fa00634dc0a48fba827718ec1fb920b096243fc10485c90a5a17d422e81af09fd04962418661029e05440b5877503ba19bc2e884308203120c33081250bde06dc007931681b30d3c13382a70d6102e6122824706850206122824705ae0b341a1407187261eec13c87590bde01c41158229045a18ac0e783c9246a25dc8f2818280e308b400c854d00e21d6403ac7550c5501c62aa854d0e7e047c00c801502aa0a741c98343068a486c114822d043a3174038860d0a961ebc35182790d3a1a7c31587570e9a06840f6808115de080c03a80b901b22ee45df8bbb173e2bc45de8bc10b5a0c242ee8375039a1af495d40d9802a317439f83451ee2036461a8c3f17d23104187813b0b6e21943bb40d98a8241a42c28a548173080c5ff8c01161e2e9c5eb8c051806301c2d685dd060a0de40e6877725761af444540758406005462e8aef0a961cfc1a280d900ea179c7b8816f020202e40d3820d093607bc2ba8579216908361b28a8483df080c1a292bb18362a245ef8c19061e0da41bc80e705222dfa05ccc09182a30442db80b88203179c0d9810082df2954003905e82030abc81a8e2d17b628c45f78bf708c2138495d4075840604040f7820d0bb205bc24d8499093a263403a8b28841b2d0c5a28b05061e1ddc432813a83df07bc59c85b71689080e3dc87b50f6e31620b7d2bb02de0c3c5a441ef8b5a16c459d416fa57621dc5848869027504065888b1516322c6c58b85b70bb21edc05c40d981b21edc0f78aef020208340b792ba83df126c24c849d176601d44ce416f8b6e16c45e141018bce176457a40d9978e2f3457b8bd517a216dc2ec82030f6a02e69138776810306842a586190c26046c08f815506860d1410e80d903de15bc0b7819702d6040416b921103b216f405c8329178e2f2c2888bd517a22edc60985df093202020f7c1a10a96046c08f815502fa27242b0852b01720ca45e38511179a2eb457b8bd5174616dc24c85d906e206cc3da81ee86531edc10686e317622e845d48af317862f1424c8371036616c4328915f1f3611a47d0420d97922f4c5d78af9174a2f3c2d6849b06e206cc2f381ee817302e437386e5184e2fcc6288c4f16763034157865103663df205cc511093208346298c1b17f20abc05c420d8f6a1ba45f88c4d18160c1409d85d90b6221ac30441eda2b20ca40be41a18abe32f206cc0d917722efc3718bc081b303642b18c3881b31b9c3748c4480e307b403886e10e7215542a6811b023e0554114822d03421b842818019002a486c1c985f50a7e1ebc351862b0e9a036410688b9017230e45dc85638dca30ea106c6e10a0628f410685851ce2454c7bb420d9d62454c82a40d9988230d43718c3e80e315542a6811b023e005414e83930686486c1158229045a0834038875122b2156c80d407193de05f403880d90e76156c8498f95210a38f4855914318d9156e36a87810df1083608d811f002a001c2b181a083db15542a6811b023e005490d822b045208b410680070ab6158c3a8817d00e2036439d81ed216a42bc2348e468ac717d48ac853f03da22e4836455b8c6e0836106811b023e055480886e10a06192c7b28ffd1d1a28f42c28c90850318bc7c7420d8aaa153408d8393045208b4140820d02fa17d43d7869f203515562fe820504f2483a140c11f243608ac11683f713de046c00a829d072608a40be807101b20a043d7869f210a422c2348e3c85030e4c3d282808a9b046c1c982290f560a5c30685f5034305f412481a08a8306cc57882af160114a6151917c8a4b1ccc964451d8c5a374a28cc08f011a35da181c051060514466128bb50dd230ba278d1dd0d610a4e04687d08497092c149449184da29f4143d151092101fe143807e8707043c1c144ef8ae60d62276c56508e1138e30c860f204a150207ec4b501f9137e1e38c7289771e0c33f44ada64a10dc22783c2890f121c1e144a789e61494269444783c6022c0c38447227e4cca248c08b006648b223cc491007211e2248c4911bf200bc6724491806a00cc24844a58bee03a42fd83fa89470c9497f4495875a0bf2248c02b1a1111e6019802d19cd11b604785851941118e94186cb07ed112604280230f95111616988e8831b0b740c64135888e1ffc09a40ad815a054a221c23f245110a64048e22882716441e1440b89ba004c47e44098c760f1436a922e87971be437e856910f10f06022853d24c209640c785fb18fd0efe02788c3030505d61c681748747176c3cd43a181a247f21c2c2090a32012c1c2439d85ee4512181c5c125d60c0a1cad1990e4d0dd61018374870b183c209438381163d221c0caa100250dfe01d88e486fb04445904347806a0d1a09dc3710275) (ReplayFast.packedGroup 6 0xfcc00780450fbe4c5c21a85c3024a168a060c6311c8500a60608029118d049630685eb08360fca080c017090618ec33086b1121a04048c14029802e01d4241863b0cc22d6c09281d50b2e16440d38a7b086a06b430c816b027647542b68029244246ac0ae42038f5609ec35b415d8c7605720d3c125090618ec007912107ee148c0d381a083df18dc7d941d5890619842188075024a13542968523025623ac63c41ad89064c5c2cb8661086a005c31d81a10c4212cc77c91b8824b120c31d920b024a003c98b859709960dea0d3c60f002e120c31d8661096212dc21a86b1121a4484299918283472c6c54481a7182906862cb84128277120c31d866123ea0fcc0078523262e11c421a40fda11e4242060c0c12026005c241863b0cc204ec1fb81b70ac214cc296812b0862164407e83c28257113c095413b827619842419221002e01d431d8b5b001e014498b84350b2e164422591d50786148c0b583f3235615b40aec1a10d6e243436386790cea09ec1d483ab02b906868c187ab0d620ea41d586790cea057647f821a8277120c31d8661241604940079317086a19ec2cb812b88960f0a092c4830c7619841fb81b70a5a132c10484308183404c00b84830c76198406084350862003c04985970b220fdc0db85610a66036407ec4b72371030600b8075090618ec33080c1036e0fcc00784b1262e165c10491d5005300a495f40c1802e120c31d86610a6614b429180c123ea003c98b8471096646e2060c52d00ea438c10488eb00e102f64118f6480e347cc80b4029a3061eac35883ad23dd005e03a84830cc22d6c0388017001e00a4028804f008a0d2c62e84350ae6049406080bd1e4e03f47648d65003e04ea07ed2211b9e3acc7c6911f1c6d02f60608125002e003c03a834b009e02f479e8409193502f606081250906005c0078c5d0ae601d41a5804500e22d6c05e8cf11a4e3594681911f2442338205ec017008a01d40388d050182049431d8483001e31742ca859b009e0d2c330843502560f0c0b5857316b61afc0d08051005204ec910840901fa33040b1818703de02f41068e48817b02f42748ddf223e3e9a09dc3611f4a39148638ec91fde042404581e305ca061c4f240c1824a18ec2418017001e31742ca859b009e01d41a58661086a04ac1e1816b0ae62d6c35f81a1008a014401480710276080c0ae81d509ca06b41b080c119ea384c7108e55030e145c0d18fe48183139468280c1030e087c69540c193aa28340f180c1195a3ed20d6c15d03aa139400b804500ea01c41018483001e0d2c027813b0c7631742ca859b0cc210d409583c302d615cc5ad86bf034200a4910840901fa08a405e8187035a087e045821e817b275450680bd12d508a611486311c2108a610f808717f907560ae8203090601d40388017001e0d2c027813b0c7631742ca859b0cc210d409583c302d615cc0d0804500522d6c1e381d52442102407e82291c1633b471e8d7d232a446c52d422999aa08a469191b317f63682114c08b223e32b41db8dd883ab057410181250906005c0078c5d0cc210d42b9804500522d6c1b08d57214638ec7c8801f03a905761148203090601d40388017001e0d2c027813b024a18ec62e85950b36198421a812b078605ac2b98b5b0d7e011402880291d6e3a0c6808def1ce2488404581e301fa33546c58eb524061f14072823f21d222b44b191df02ba1322114c07500e204945ad822b045237ca115c07500e20494116822b1ced08b600b804500ea01c46828203024a120c0078c5d0cc210d42b98029011632b411583611da908ae03a807104531024660420380ea01c400b804f153a120c03a8071002e003c1a5804f0276049462e857316b608a41018e028453120c03a8071002e003c1a5804f0276049462e857304523b9c101c631040508a6241807500e2005c007834b009e04ec0928c5d0ae600a40458203043f139470f884a8407013c7958203081222b452d8f2e841b390c17287d88347007c08684c3114622b43fe81a31c99080e022804f00a23b8c68791ad1c9e3bca0f7c051193907b617281ed0ec504963338483002e003c62e859b009e01d41a58661086a04ac31d812483db479c38741d5811632b20e6c2e5064504ae31d8619096612c41d3854307e5005e31d8661078e0e7c00b40d9878611742f58430802f120c31d83f7036e15843308b5b062204ac21884b101b2113c1e1841b043e04b42fa86750ec22b5c00b413b821a0a540898e5681b3120c330831102560364218412b890618ec1fb81b70ac219842cd91bc81b3120c31d83f7105619845ad84b10a1a04ac48d80d915ae13c2095c21b0c760c4424183f700ea01c43308b5b2262096c358890d0f4e1d54095827b0862085c1248baa80eb0054008868a80e3120c31d8661078e01c421a8431001e166c2ca83f7036e15841e184b700ea2432095cb7d025501c624180712442120c31d80710126317412181258cc20f1c03a92be80e318ec2418071024a07340ea813b001e068462e85952355075619085b2827707340928071090606dc09d876d238646aa0e6c125090618ec8db84b10c7646dc3a8852b083505ce01587e0824b01c4241863b0cc2011441583f7036e43fc2b084b102760a2c09283c3089e17441b0814d031e150a092c63b0c16087c09685f52356)) (q (ReplayFast.packedGroup 6 0x13c1cc85350b32135c1ba831b266a0eac8b545e58c6a38aa2f1c63120e1178666890108bbf417431a90788bbb18ec64040bba45202ec41c850921fa136c2b99236892311ac24845d98ae607a22eac61d1e1d174e833923720e1174602286dd073214d40c782590b3231fa12cc53504b114ee36e853a8b8f3d4c3198f508b8b0f147cc45c385a6444a2dfc7cf23910e0636a83808883110418c4531803a22821b9c035003a0394203823f1b7900a62ff86dd012600a42d1857906e5149e8468e610a4e14c409545bd8c6238d22ddcf67002e3dba2dccf79002e3e022dbccbb1ec916d67808a7d203116ce31f86008b63103c31044c182123aca121c11709ba130412145ad8c62371a06dc26901b51696017803519d9168e31f81628b2b022c5454197808a14ac0cb83748b0300bc92f4571916e40522a8c087011635e2114d29d045214b4291812a86e7167433187750aa206041b9860d0ae115f608a8109021e39722bcc6250b3a15e43318439264a0fc4240885a8af3148c47a45758e8e403a297c52f0d8a134a2b8c7af07520e243de456ba04618c4807456385be0d1a12dc04509bd08a6145929d0dba167433181e90a5a096c2e5876504521d7219dc26d067515862b0863f0c723e722b0cfb90c763e7a2afc63b1f2515562b983988a9b13ec0094101823e040201fc9d1007e45da2a5c0891b3d0d9608c81111dc900fe284803e81ab069417b804d01aa49841b285fb2429152636e849c8933319c24c88168a87126495243138226160c18945418a1215cc581453f95be471463342c78a6e0b1a29dc593238d147e17091a08a230b8401991a08a1b27c442b44a78db6184c30685a5094d140e3f585a889ff041c0858ee089e30f6444144e9a64e262a092c5330db607a43fd84d72426485c02281248987044c58944ab8232144c32b88a5254911f63a98535009e11f41fc887b24ce106a238c53508e1127e58f8834893b013c29a8399023e486224dc17f047a19a224cc45f0fe9122e289872e890f00743e2416b82d6086205dc46f04da02ea241c2df23421f4415c8839043208f42cf447b8c7e14f40278d83259215c439242c78c821b6c1e4811f24e20bdc581847b0e4d093e43d8259071a0bec1638c6f049d11ee2f792170eb218aa1bfc2e106fd11de99b817e86ff04441bf40598492010c9188059046911d665f8f8a873700d41cd44718dae047c0279219124d11860838f0488a71d6485b444f8b8a169203ac6db00e90f0629e92610782034412c444b8b262aea213ca5d102d104e2548c7a88131b743e043f7899620121f9c535023e1352050c0a121510ed616e8f30874f3cc431b8f5287473a845608d8686f718d489c43798be60f0a1bacc7f02f50dc61c6916a840318f410640fb81f6272c10082da863b1c8c18e872686df122c3f1436786da174a1b2c53d03050d8e24f851e86c30cdc15a434b895619c21a2c47b090d0a061c7828125450ca67df826d1c4d0c8608f8531008e07d418d41258c1e0492188c11f22650c2600a929c860b18fc36d8b030e4600448cc42a7854e4b8a181d0cb03050c064ee90428543189466782a10ded0b6e02283f485af1e4c65a42afa43e0a9e311874285430d9c3c6429fa2620a761b18266852b136c26a86d70d890a4631f86db186229e203dc045090a120421384530256103c1fc862509a615ac03d428182c61eba13dc095034210cc226810281bb0254025855301ba0fda12dc30101e64702121c76b02a108a601482288207154c081829f075a47e2116c12b0cba12b421a8477034108ae831879320b908a629980f2841b1b5c91741dfa5c6170c90f41018dba0f0c4ee853109b5036632184d70606136a056c0ad043501d632081e90a660c0c26b40178cc218ec241801701b2013c8db880b0ea214ec08084b700ea18ec9708549257d01d6241863b01b21d44295853b236e202c08084b707861424027882b0052005c03a8661089e10c444f85730b8e106c47b81df1d1a043426488a71032083210fc62f1f2908368a38f65172636c20efc63b01b2202c03a84830ea214ac29d91b7020212dc1e18661089e10c42e3804f113e106c47b882b03be08260128203804e36220efc075090618ec06c87510a5614ec8db880b020212dc1e18661089e10c42e3804f113e106c47b85c50ae62d6c41588f30052005c1e385090d8e12fc31d922f15ae1a0c10182db03be0ae41098079030a082410688571156132487281191cdd08367368e8b22760cdc74e4209821a139441f41df8dfe1b7a0eac6351e3506de3188e02835b00940108cd681b306b424180d9244232cc241866101b2024c53d9221035a377401481ad0286120c06c92211eb606b209dc0851b6d03660d68b5b036e036401983fe81b306b43188f6b035a120c00b8661005212fc09d878b036e044c04185091082205c31b858701b241420dbcc93035b3c047b28b5b1c46022c0148017203e078c09d8509228e11d20d3cdef003e33b20b5c23d054905761408f94825b00940108cd281b3120c31d80170cc200a425f813b0f16003c1fb8573086212c42ba85870ac22d6c2fb8687078e271408085430682182c2fa812d01b20a8433386790cea106c918914123ba09ec0ef836f12320e8c48e88470ee6068c0d581b3148104ee01484bf002e120c31d8661036e) (ReplayFast.packedGroup 6 0x175414180fb04fa3cb479887171e6519c608a8ee90c5a3b9a2eac0fb192511f630e8f0a87e7175478542838c760a0c36d849d01f63c041e2863b0db648bc24e8cb2850718ec07d83c505060fcc36b922f08e207521f9c28306df1a3439d42838c7603ec1e282830dae48bc23885ec850718ec07d8283020a045408586171dc614d4027836f1ce20fcc1ba817108f919be20c88868c2f0a0c08a8cb6874b18dc7d7428384fa3a1c0468035052620e480e803502d70e948f5859e82c33cbc3198f2a81f709f40b581610a660a0c337917701f6041408381e91d4e15cc0af40fb850605ac13e81610cde055401a8293107203ec12fc6171eb605be316905a81f7087429991770db618fc01a875706720b4c1118725047a095c0758219042e1bcc12f84d701f6004403c816e8cdf19bc08281e90ae6057c1d1905c8cdf1b6c299863f011a00d414988db0ce24174235826d0cdd19c601a829311b6023436d85330c7e0ce41d1846b0cdf11141cd43a38c6e41fa0b0c16b02aa09f414181610eaa041c803803504da19bc1119113047a0b141d1466f88d620e441a90fd11ae48dc349857313a219c43c9866e8eab09f40b58283006a0a4c41c82990eae0b948304299811a00d43e28895052620e43aa875705ca42041c5829924511d5631a871505ca41f20b0c27d02d60a0c0aa875502c11d5e01a8339044d1d563aa810f1f051d5601a8293107218dc8418c0f20fd0a0e141827c8ea318dc824474d8c6a436a3a3c2191656086a39dd05f0c5e41620b5c27d02d60a0c7fe46e38dc618b483946e38dc641ba397d01b0c5e4052141c08d041b0a0c3a5416b878a18ec0b586db245e332a0b5c3c50c7605ac31a868d041a40120b5c16b0c6a0f1431d922f1b5505ae13e86d702d61c8631b904e82d702343a582b9006a0444149883902d5032e046803508d6032a115c63b0d4d07b617281070735058604690611e26417411582e508d609b40f6839b02c217e238bc46b04da127c30e415fa46e0b0c446815f17c917ee29a811f1cce17ec3a941d583aa3c4a38ac08d0736177a33cc6790c6e33046b591a51e8d1b9e0468e228d6f18b47b046739efe043c78d43f38a6a064a13ec6b70c860fcc339827d0e2a1b9a2bec57d1cdd1c5631887139e26043c7bb46e58dae1a8c27d916f0dc919be3378f228ce319c479046e78ce609f478c810f1ef91b961678cb1224519ce35b827d0ce6190c3e1853500a204142d592c90c1a15be2b7837487e71f0c29a827d00a204142d58371a59215bc93392eb02f60dc41f9467384fa1adc339827d022a044477346738216044408280750c8618c472f862f0c5a3cbc79586d70d4645dc27d8b350ce6450235bc6bd04fa044408586e50d6e14d431886bb22ee3a0a372c27d022a3d7a13ec86304fa1b16362862d0c860f1436e89ff0c62405a364c62f0c624282362c643078a1b744ff90370c6a4052352c63520c11a86854863521b9185e8cd906e8a5f0b84191427d90c6107413e86c4894f1624596833711222154482861684fb0144321853322220a3c2d5827d094e106a13ec6430db60f14028862b00ea04742999111051e410429786a10d4a42dc13e82368a5f124c8c3852e8d8b1b1436486311c451b2671486c58d8a00ac43186430d921b9437384710b561bae3178d5a8dd3183424946e78066190c2d586748bf7124c8c385fb03260a52372c6430b563552364c6c510c618c401580330c861b2423885ab1a2d1b2601586430b5639ea362c6c50d923ff2371c62f20f51b26362829310ae218c36486cb0c8611c480e8f01228e47fa366c62f21591b2e317901a8d934054362c8631d0e1acc318808d0c6a190c23887c5112a0a4c42b86c904021b1486c90d31e960e2c2888cc71bc91b1604687c5112a0a4c42b86c5071640e2364d0cf219a3d0c8ff83371f55079e0f382b9056a0cdc7b946c59b6e037c15c83611ed51b0e3ca8e1a8d7b3f3c3188fca8d7718c43178fdc81ff0e6418892c701fe1d7a35bcef1022a3b72114c01704510a4600b82908d6b18fc55f45f9806a440a1cac63f0729064e733819286e702141b941978c1a065a278c3cf09e1165601a85948a5f1b6c29743058a660c12140c5f905010f0608d83c0834f34140d344478056111a256c65d09591ac66478f90870b159c1c2435b8c1a0d6a2f5c5eb22591ab636d921c805312fc01444ff821213fa1b2c11506c9152e047854a87ef17041fb420187920802353c3c91901146604485188d470f248b4469f82361fba20bc06d082d1a763208a68846700d41194061862e01820c9c11b03251a660108ab08d2f0cdc4698b2c85af162416b468d8c6e4022345d01f0c6a411a343d16d03ad19e67948d55234a3ad233ad1b51a1d19c60838eaa8cdf041c75646698222042c732466789ba4c5232ac32b1da519460448db68c97184c2b391aa8c8f36dc8788d3e8c4318bc6eb43c1878219b230dd02100ae404a308c51711a227cc452845f058243a486a46099c1e4042302d01b2446405a301c3c521f117f60438db28beb02448c740f38eba03cc3b245f38f8a2a0a281c503102117c604680851b9908be32d80130efa08bc33e45efa64603cc0d740678cb61b543be80668bdb3c2431a8f008bbb41942ee9070850f11ac1368287245117a6235883a8a7f119c29f45e78dba))) (q (q (ReplayFast.packedGroup 6 0x30e2c491251066079442b80c321fa2cb20d6c0211a1505be0d68d99003a343a0a2c063028a127c2578ad70d7a05bc83b863120c505be805855520b23ddc2c4833b20ba18bc82f86d70b8a05ba2aac0270d1a12843188ea4895f051403184af1b8641640118e9f0c5e417c25ec151228112be01285ac893f127c0a28063095e352c3188d4c895f007c0108e9f20b218b4317905b1fe6417a24fc14500c60fb61f68021004a337221ecd3100423f2a1f6cd4b003a370a0a2c145087a127c1f644a1823a32bc336449f83361a2a1f6c43d00c6248c16e8005000222a41f68151823a13ec4e882cf24ae054221ec2dd00c6000c13e843d08fb066c91e443d80c610f4222c841203910f6031821d07da1b5c21e85c5108240642da842908d6127a21ed241004a18d43188de087db1cbc1e5c0250c6e378a1d3c021003e08741e583a71d190f2e0cd8070874f1b5c27d8d668747348c0128cd88737336c0128d38871735c46ab86331ab50dd635b8f5e828b05141ba838b15ae3f821c5cad710050dd603192491fc2357c321801f213e3afc08e86e50d9905160a2837515ae3c347ef437580c6000c170827d15ae074e76d8f58828b018c0a281d3249235720e9c063083a007400f80211d7a3f7c6ec81d30c8601442528f9725d20d048a381e315790516031800305c209f40a28d2306a7492403142998dd635520a2c14500c50a4e3108dd084fb078c19b858903c906de16f88a880c7018c711806307fd06460db8dfe82d718c46f840ff81fe057e71e862f1c7103fe31884a081f716f471940cba3e61b24725406381f6018c31f85330dba023413e80cb08d609b4222810503d215cc1a98424819703ec03180cb045618fc2a483c500ba3d3431a8f2c8197018c299863f01f61b7413e80cb088a04142ec815e819703ec031863f04560f1402e85df04fa03ec031822b0c7e0f1402e808d043a0df46c9842881931b7429a811f009e0e642cc837519460284355865b0dba1df403080fe8143047c36e83990b32013c29a837509ae17440c8406380c609f41c580fb0dba02848308561229a0a62050c06304fa0e2c07d816b0cb61b74046821d019202843be806101fe3c3a050c0a10aaa0e9a064c2dd02220e6c825406384fa0e2c07d816b0cb61b7410e80c90526018c0ea80cb0a9a1df403080ff09fe3972030c06107950756789855520b9032e1d18555060d018e14980c904fa0e2c07d816b0cb6075416980cb00c61df418380ff8dba03fa065cf1301964172031c3a3019618dc0314293819209f41c580fb02d60f1436e89ff0e7e12fc16f8293022a042c21e855f07da153473c443d85be0234235826d0c3a17e441c883521fa235c2f492370d2616bc2c643ed8c6e3eda149c08d006a0874149839b10720fb411340c984fa0e2c07d816b0cb60f1436e89ff011a0b9421e81d50192401a21ec2e5043a04441be839b07db21b421440c9820a1b74046803508d609b40af91130ae620e441a91bf09b203cc3f990fd11ae14b41f883ed190603242f4869101c610ec35c84bc83ab00d414988390ead05ae1c580fb0dba09f40b5847d03aa10f42b0811502163bb429a91771cf911f60b5838b01f61b7413e847d095e15868408f210aab15543ad44af84fa03ec36e838b02d611f421e83dd022a171c2a483990ae61d6c2b0443d811a00d43e286a1112a032c2f48f51087a3cc223ec16b03ab0e2c13e81d502221a9483e41d5806a0a4c41c86a114fa0a64830416b871603ec36e808d04fa00d40b585c303aa14d408f804f0732135c8bb844b0ae616642f384f30eb60f0c20683f508be12bc212807d111a08f4874859f0bbd075623e867103a911f601a8293107211f40ea45c382aa0e2c13e85c3022219cc31a87128b870b94046803509061c520b5c5c3020a05ac07d86dd04fa08741e282830a6a013c1cc84d70b320dd465186ab0036093c0c8c1470322177610c8d2d0435170e0b5838b04fa170c16f85dd0196177a2eec2df03a905ae13e82e5071603ec0b581110dc5175631a8f7682d7023401a83c507ba0a4c1cd883902d6177431690788b8700d41498839011a0e6c38a874d0c2d0e2e11580fa86ab1fc47cb4283850618cc3178f4285073d3c3168f4681f709f407d8283071618fc29986db093a170c8bb83550c7e1b6c24e85330baa3cb472f810b0889175631f86db093a14cc7a284450c6219a2222c26d08d6023401a82930736236c22245c3850603ec1c5863f0db614cc046827d006a17542f1846b04da17ec08281e90ae648dc1a9c353111a1e4487485c30e4d17ee31f86db093a14cc25f8c671e6615cc2c48a3b1605178e31f86db093a3cb22eac0fb071618fc36d849d19290e2e141827d071617542fd8755124e15cc3ad85e28bf710742fd905c8eab1a342eac7550baa1074141838b04fa1d642fdc75b0ae617ec31283988eb709b401a9237058622340f090e915920c423acc1151f251d562ea82830716023413e8035052620e430b80cb806a02343e4879d0736032c16981e10621185e0b590a88bab0e2c29a828304fa185c49391770ae6175408586311d9a3b3c19d8ed08bab249c2b9808d006a1f1444a92370c62120c868438b850603ec13e85d51e423c8c78e846b04da2b4446d88dd21fa1f54914823d03aa03ac6cb838b1e251c5e08a8ee28bab) (ReplayFast.packedGroup 6 0x4c9422f83f1208619ec22e807b19aa0824318885c841310a41aa41ff8dba06642ce83990cc6005c063870105fe07540ff8e870319076e2ce84bf253a08a41f89262831b09fc2148701031a0a320eac1990b3a00a433186dd002e0f141cf8579002a4a7414585ef01e61bd410c871b043506e608a8337025905c60b88c7e834f009c0128d8c8333066402d8cd08333016c80841619ca605820b7c23f0b2905ae7ba904d021e1fb20b0d0890c5e422a0a2c0210fd904b601a8c8c81ff19740e740fb8222022c19b80c881f3022c19b81da819300cc85940c78cc61b740e740c39e7e3f52057c323014343ac3f840998c5e355203ac62f214d000e00280030002078c19e81b880c740640138e9680b7018c02d80a119aa028402d80c3013218fc2a48063078a047403a822b025a05bc07d805d07da02bc00e80211b4212446ea40af874612446b440a1813214cc31f80c30dba10741e2804503f61ab41fc911107f60edc08e89dd06024b9c1a583050a0e0e5437986ef21be1d8202dc0990186018c20e80a100b6157c02d841d01860264050863f0a92018c08e807503d208ac21e85550ae60ce419d8005015e00842ac905c815f353c69081e30585016e20e80c30132028402d80631a0a030c04c863f0a9210741b881a70b1a08ac057814509223ae400f8d58815f14cc31f80512082444437492c880b710740618099014218fc2a4853300c60f1408e917700ea07a42b9822b00b601740b080211a3218dc687405b80ba016c67480211c45016e002805b015e031c0108f9304da1562063cd711a4502be7ac80211a39016e02d84911ad2008480c405b83c6000c0008d2f0042016c7ed846b018e48da050c5330c7e1b741e2804503f61ab41fc911107f60edc08e8c9913ba0c04973834b060a141c1ca86ef0ec245cc1af835d015d02660318099014203240138e8a81933ff4050c09900c6032410480630132032424f80c30dba02844968535023e15241cc80d90c7615cc07c875b1baa008c75c40a1818608ac05080c30dba03fa07cce830046369a064c0990142030c0318ad701f2009c0b580c90c76152472d40c980c6009c72d80c90c6a3a520b5c06301f2030c0508ad7013208ac0b5419195fe0f3457e416b804e05ac7368e8109223a5a07cc0c30456030c0508ad70dba03fc7808063008a10a436e8003000214d408f8399032e15cc4ee840d01f20fd403e845f047a109444690e904463ef207fc04502aa2b5c17f827f085203fc0c68e2281ff4b1c25286bf22ca45fa04cc063013203fc25e83cb0e7503fe04c80a103222b5c061822b023a1b74250827d04fe03fc17f819913fa0c1c0ea4199851a0b0419c830f20ea42047c28199050e330c83e430f85ca2b8c0f18fa285833f4c3178fce851b41847bb905d1f960b943c740998142026414642998d763f62146c11d158e19b20b6d09d0c5e42aa04cc0a103222b5c17f80c3094203fc08e827d0456018c13f829901323b7c07ac47d1ea902662508c9303c608ac57780991f8e124482540998a76047402282e115c602648df84090b3213d41e1840d07ea2bf425483cd15fd0266170809900aa001400085090a4614b439a816d07862c1c160849701f21edc429898323fe0acc14680f5065a0ccc187933c853309fc2148f01031b3d940c681e315c509f62fb86bf237d0286031815f018602841a9827d1ff9028608e86dd0a6a0364050427d86a60474031827d0532190c372872e85333c047de83a71a7109f61a9815100c50496149801d0531032e3178dd08187018c00284bf018618fc29986db093a032c02286ad07f6047422f8ad704fa127c04c81251c7e38cc2538e0a824b18fc00280270c6a37b40928df484fb030c29986db0c7e032c02283fb00c6117c13e901f1ffa00142538f6484fb2b5c36d863f0a6601141fd845f0d5a047424e8005004e009431a8e8b023a1b6c25f81251d1239fc7348ed70922088476c4125894e361472b8e6b03362702065c41d018618fc03181250196069a092c0c30c7e1b6c24e853300c60014001812506e212bc2af858d04fa129c16e845f208205122c6cd051a46007c738455f9a0a352c00f8e9e895f34146af801f1d7d0dc66828d0f003e397a0afcd051a72007c74641459a0a34cc00f8e82824b1074061863f0197047409240c38186388c03180cb028a0644061855e828b030c03180cb0a6a069c8bb84af1c45030e03180cb028a057c1b880c28ac3008c6d8437195ae0f14027811f003614d4127802724dd09666c4819195ae14d412c866f10f5057e56b8fbd15ae0f14027811f003614d4013824f0c623a120a2c0cb009e047c29a81450c860dc4147414580c605140af80c3a28e3ff4002800300023d9480e901f05be030a0afc063019614d46829177004238320a8d15d073505160318d2f00423ef207dd2491a6600746d340cb828a06440a2815f15ae1b0c07d806302a2066c06591d10abf009c0b540cb80c605440cd84a1019505460a88d7b004a38ca0a8c49f000a000416e88a902a203fa24fc49f1afa008c6f7449f804e00946b9415f828a018c0af849f025a15540cd91d1004218c467945559c66008467544af804218dc67b412d825a35f400e8cec82bf018c0d3811d0c864924372815e893f339c0108e1a867734340108f12828b05140f2cc931e01)) (q (ReplayFast.packedGroup 6 0x13c0cc811f09be016c014808b001e005c0628eeb025a009c010802504b20e6a062c115066e37047e4904d004a158a05fc05b00520d040cc8017001e000c17f830704fe3bbc7878f0b1e220b7c1368337170d016e00780030052066400b842900b618fc36d849d1e01016e8a38ffd022a3ef480e803515b1003e02d8003001e047c649400f80b6014432180030332003c649407b8c62345a02dc003097e28f4028864300060664780800f8a6a399c3a987c315ae106c240856e80070664001800f1eca1b6c31f83c50c6a18ac32e8f6c801f0554001863f0a661b6c0578199002e00a403d827f0682078c062805b03d21ab426b85910b2e003c1488ef9241608b40d084b906f602fa063c3ab0f59016e0aa863f0a661b6c05787010682066400b805b097e0f14008811d0c6a29d41fd862b1862095c32e842d22722c54269923b0b9a172c140891906ee162c0d140bf95ca2c3c05f8984818b09fc1a08429228e2b92057d2c723120e34393407b8db614cc31f8199002e0144820828f14ea444456b835b0835000e03d8f730052000c03d901d015e04748058e9b004e3f1c07c9052815f00a4001807b203a402c087808b0066066400b80af0fa220e47e380f914fa4382057c1e302aa0bfc1a081990042009405782dd1b7e066412d80c71d5e17dc57d40af9a6a096c6d6407b82aa000c17f8199002e09fc01484bf07ba01ec057811d0c6a03147b180d9004e31f2062c1050066022c0628027004a341474a806d1b1102be1ee8199002e00a4001815500f60bfc13f80af01923d8c06cc34105c23d5406c8b8706fa027c31a819b2271036613685ba819300840128d9f04b6347a057c003006600a40cc80170116043c05780c58fa220e40628fbb06721d8a062c2e101f605ac7e440af83c603140cc80170052000c03d8021004a02bc69b804509be16b2057c15505fe0d0417080c7015e370414b80e90d7e46245ec8be10c1a0a541d5870322ee1ce45ee40c78332024c12d8eaf15f603a435f8481263610e2062c199002e00a4001815500f60bfc28485230a5a17dc062800f008a0fbc116892103c6036422680c703220b94170843c818b00a40cc80171fce05542fb852d0a4614241ee800300f60bfc13f803309be03646cf802502ae027c0c6811105c21444064814d02ba1f143e582b907e223bc38687290356333c0b380c483570d3431a8431025644e20c6cf871eae16e417283390f262e220aec1550332137c00b802900060bfc03d85090bee036404f81571b3e009401981110a220ae40a686a30c620b840aa815d0cf1053632e814c82bb0b8408891a3030a29941d985dc82af05540cc84df002e0bfc28485f701b2367c01283411fce09fc1cb83c507ba006c041815702ba3d5c73781ed0b71057601981110a221f4415c883904324ad410d823d21f60a941ba415782aa066400b82ff0a1217dc06c8d9f04fe0f740ab8f570b7209b41874157804a14b4291850900660444170851101921f2c8d181670572061427c8a65029618d41e1836906da44e4342855681b3078c0578025018f14bc0e68fba815f0d046e0825515f501ee214815505fe09fc1a0818d228e0a5c2fb8b91170e1c245c540038332000c80e86430c6a411432e86a30e41000e0148199002e014456b87410f52190c00181c3018e01ec964830d0c260d6c22f80af124219743518cb6815f18d40aa8ad71a0a190c02884a50682022c0f180af0fe209a463488f105fa0ea41f580d902ba15cc48c8703163206ac51f40d9820a048c89c80c91d8501ee063801515ae000c0cc80290c8601440e18d050e82142429184d1045a2484057807b08be113447340c795ae000c0cc80170052190c02881c31a0a137c06383f925920c3406c86870ace117c31486d709aa15cc536815d03de1a0433e826302ad057608781e315020e0c6e08357038a3abc67f40c780a2066426f8ad7000600a40e18d050a1201ec04f80c70cba05342ea8f7e829b04441bd80c8818f00a43218ad70006070c3518f83013e070c0aa82e1018b18c433c409f810a367a03dc50902aa2b5c0018199002e00a432180510386341425283410066022c08781e3015e22ec29783230f92117c43f82d30f3a4a1c96f823b07fa12c430a826903b2031403d81cb039e133c218407ba3161b5c351865d05361e3459a84dd069a0f6c56e86350c62027c6f0400382aa2b5c02886430332047426f800307f24b248b8815c8007190c0aa811d0dca01440cc84df15ae000c00b85090a4601ec06381d503b618a4266925b029a053c12283670426475c33f81ee83b7190c1e2862b0cba07ba0ead24900a2190c057852f08be4a1c96f84b10862072e32e8ffa8387451c0af8f650116043c0648ffc8007055456b80290332005c02887410f52190c08e91710dca137c39b800307f24b240aec19f0c95000e321805102aa04740cc84a50052451c1a084df249e1d04284852300f6031c0e584cd2356053430a81c325be117c0ae81e3015e2c6458e87050005072e0288643002e0f1431591c70cba10bc21583c30f0e0574231928703c612e458c8b1d162a2c5c58789cd161a2c6c4c2855d0bb61a242d7866b0395031e2c884cb235501ee25191668053066436e859d0732168c0f281ff033216740148663002e031c0ea85ff03b6005408e843718ba) (ReplayFast.packedGroup 6 0x231a007c00f004601cc060863b008a2b5c08b808f150618c492a8fcf190a38d2060cad7022e1614047863124aa3f3c71a85d3006a4412039c00f1ff9008e007800320ae18c4835400f808a000c1e28ad701820314011805700360344007863f078a017415c80ef008a2a0c42c80c900e60ae431f8a8310b203241e2805d02f638c2007c0c5008a008c0608ad7001e0ffc01a9255036106561ea8318801f0f1400180570036034415c81950c761e542c280f5033218c47fb8ff5001e3fe20ccc0130cce0e020cac3c51506216431880f50192488c7fc402395ae03040628195000618fc1e2805d038e161401181270e5d008e02e9147004506567118fbd008a00d40ca863b15064074069c8590faa034a0cac195112a2d2c80c41958faa406430e901c82f72a0c92a8ae081a731c42cf4071920201c2063cc6f07c103061e2800301562b5c06080c701a6049c6a240c78c7e0f1400180d300ba071c00186312182431413f83410652162419b8b8c8183000c05580c1078a011400180ab00ae006c56b80c701a6034404780031a8a18c448082cf21863fb48628ec7004e06e2069c0030b1d031e0018ad7078a011405580570036031c06880c1000604546a28631059e430c7f690c11d8e0b7c01387ec81a3037c04b40c78006163c05540b18c5e424a055c003202501ce77e92610782117c5358e8880470d04214827f1719003e23588928007008c08f85350006012c0078073090a1d0c15383f50c4a0e1426b40738156003c0cc8160801f01cc055800f02c101ce0078003004614d4025811f0d5a0344039400f804614d4001804b090a0abc00782a68157107405880ab03323a1a055c0ab1d0e02c6058841d03321cba058c72f0157000c01185350096047c35680b1043a1074039c0ab0dae249c26b87fb242e0fd40fa82e70622065403990c905f502c60588eeb083a031c068c023023e000c02583c50036008c29a828f061a047c001804b01a2034c0bd80770fa502c6058841d018e0a640ccc0ab0046047c29a800300961b5c49384d70bd6485a064c11506c1031e011811f0a6a000c0258643061a4b24246861325d60502058cad71f7902ae05f8003004614d4025811f0a9246fc36e84d70b2613cc23f83f50202188c25b84b120560312011c0030096032431f85330db607f4549917b07f202ac53c80230ada02c2011c003019218fc299874301561b6c1e2804b0c5645ec33283f903fa2a4c53c8ec10ada008c23a86ad023a1e1427b92c90dfa2b5c6c882b91ffe030c78185fd2022069c3a540ab81921b6c31f83c5000618ac32d85330e861824011c0030096032431f853307f245ec54986db004602ac53c856d259102ae36d863f078a000c025862b0a660fe496492eb0ada114c269402381921b6c31f83c50006012c31586ad023a0414549845f0a661d0c8bd81fd03f611fc0558a790cca02c427b878509a61bf46c885730572152c06380231dbe3bfc2538f108047109444888550072319c9258daf004a008c74f40c795ae074c36d863f0006012c2998a930d5a117c56b81050d7a129c7e440b1863a031c39e40ab81922b5c0018a9303f611fc36d863f078a012c31586ad023a0054299911103fa196c180885b0b9a104c18e80b10f46066414f876f256e02aa0ccd2b504320be435a41918112368a0c6c1c5105105ae0448db082cf404400b90188207040c25a855282bb14746e8414d8e4205b2064c0c9017e18ec1e286d7245e0312064c10f03ca03240a640f59f8a0a62064c0c9017d03763c9928e81b30aac94240c981ba0324311800300960254242921f03be10d42bc85970aa612d40d0852309e60fd4207856d0206488415040c98bc2037406c80f502ce03240ae41678dae274427d9177166a14b422740f581ea057642e81578c62407207ac15702ba023c07a854a82bb0444062816702223ef474680390336158424141578a9a031206ec1570dae000c04a84850e8614b406e859109ee10cc2e78b3482af178407c80d902ae0574064c0c9011e16da064c5b7022203240b3d26f004e18c47e0803909050576001811d108612f20abc3c52446031203ac75100e90366001848f01b2053203ac075213105364369018825b042c72b410fa00603ee3188ffc81f3331480e40d981b216da074c65d0c0103863188f6481b3038406c81e481c3190c001804b090a1d0c291852d01ba18542d5827a81b31b1408780d920a64074816900b066e023c2c480e115ae18d46a3850d03cd038608784231122225440d88550e91036636280c90d66072419b8793196a18c42c490268193451c80f8ffd05ae4042062cccb248102fe743872e815f18c473a405b98f201c2001c00300530ffc711400f87ea165c2d8400383320f140018029001e18fc36d849d1dc618d4315865d1dd1003e014800f0006016c76f8fa30332047c02784df002e14d47aa8f731ede367c16f8025068e042c31b8e6d22ee3dc202dcf650053003c00180290682016c05f863f0db6127477f863f0db6127429980af0332005c13f84bf022a18fc380801707ba3bbc7858f11006a09b419b883317162b9416981eb0e4e14843c888bd11320314570859511ba18d431886930d1e119407040c5804e008401289a11a16096c6ca40bf80b61acc05f805b018a18dc318904f10ba11c2062c115017e)))) (q (q (q (ReplayFast.packedGroup 6 0x36540128193006a37ea022c1430cc60f14064863f138a0a0a011c09300463c040cd80c48047089c331830701260464081804500464b8c90f85b3090a15cc2cd85b105b6138c198850909da02b426482b9115a216415691f10769008e10e866302320bdc780803905ba031418690151c46406c80e80231ec9040e00b8663028a4b8c04a804b243e12142cd8102828b04640a282f7878a032431f89c500b5089e049901108ea03bc78141ef8106180c13e41ad843a11e40d68192832f0ebc6fd41938fa220e41f98dfa828b0514042cdb1010a388a0a2c21d085211e480e82df044e20e40a887d08127046418383c50236013c00d8083028a210c049800f05ee40440b8902d204e34ec01085be82e3046c36c863f24c214f423d819305ea0e820b7c0210905052e12e8216828b0c1c1e2811b009e006c08c816f19a20c2c00b82fd028a0f040cb814b057236fc6dd81ef1af1051608d8017061605c46df8dbb1af2367c66d82df02890bf6183804f023605bc668830b078a006c17e819702960b3c74342fd8236334400b830b02e200941e2811b009e006c04181190b021f4441c8483207a351c7178443209505be8088307078a046c027801b02320c2c00b816f0782065c0a582b91c4640640f7901c8297063c08d8c6f029e052c2e6928a82df046c185801702dd05c6064817082df405469c81511eca388c0b7901882e3013c08d830b0cc60f1436c863f0a7a271417e847b02e2064a037c151203a388c16f806e8633163c07e431582360b3c8f08d66862300bc2434307860e15aa0c0c41724420d449678180860f08740628307061f02fc186c6d5058a0b3c3be80130df213f45668326860f031418683070db2196c10e82190436098c31880bf20621df400986f909fa0c9c29487a3035e1d7c2b9832b21be0e1c985869f1e0d0c1e183830d859e02fa183d0130db2196c10e82190436098c05f877d00261be427e83270a521e8c0d7875f0ae60cac86f838726161a7c7804305a03a404c32b9014860340547118db106e634e217fc119098d02d622b80b485570aac12842fd8db2182c2cd87a124fd0bee16f912505d20aca17cc23d01c90bde01a802f19dd0b9e3549117205d0b966f3862f1bc10826104854b08e909f628c827d1c490b5e829900d207e47246a441f99072215c0fc42a1800631d204fc09f05410a6601d8298849f0a1c12740e5803a03920e2c1f303890a0608a8696825b0a0408a812c813f022c04f42c38c5a1b22160c41d001d015e0018056832b49540ca42bfa226456c5a5413589ce04d20d5c11703550abe87a83d71105077e046846903bd0a9e0468469006e220c2bf87c518ce175c2a788950aee0d8c84342a58db6453a0bbc58502ed0a862a88e08853f183c2a34005822e04347384001800a00040d3c1a710f9076608f81d88533146c46c91fe852f14546c7429588de4062148c77d0d810a360469010849f093c7bb4287822a042c738428189fe15f20f3c469011a00dc0f3427f880e42220e9c08503a509f60428db284f711bc1f142798a2a0662096c111025909662c190fd1156150c21241d58dae0754475424381161f2440c85870356090c40b41ab811606aa072c02b010a03946de42579f6212b212ac46703d1093e0848e9e845b18f4353422b89f61bea0bac1750e8908a66558234841700ec28f4175809209e431e92ad0912198465c929302e9082604785fc83ff231c8094107820e00b40c3925083fb0f1c74c41fb87ca11820fac401080635820f8c2cd0df907161788275072d06ee0e281ba8383047c0e041ef8c3a442c8f841d780a2190c0eb82ab23ad04d615f813483db4a1c3ef92de83d72e4c8b08c16837300ac0dc41bf8ad21c8a097c12f037d07a656f854118cd079e2bf820b18cd070e1e4811f0385077e27891ba837b04640de41b9810a06e20dec587066e06f20edc6d709e6194a079c65b0dba46fc26c85ef01e6172c3a741d98a6e06940e092350739075637884da83a700dc2378ade839f1f14444851310fa0f3c8d84195832a0c520e6c04d05ee126c34e41cb878e070e04a90f2838314dc58141b9803a07c20d8c01d033106ae403911683470cdc0d141a7a25222fa0d1c5872279036e22f80e301b5068632e8095068a04ac21a41998062101c17140dd8b0603720bdcced006619d20bbc08d005603762138c6681a322b495240c9878a18fc02e40c1911e108a03bc5830845003e0078f6b0c62003c7b240738b061262037c035168247ac8d0405589ca0cdc508400f80aa003c8084055801e3342011c1e30a2e1caa007c00f0d663ff4007c00f004601bc0bb80730006015c8bd850911a2229c447858500aa0f1421186310c8d01ce31d80771f7901be011800f00e60f14022800300ae006c421805515ae030431f86310c8e03bc2c28115011e10fc424806f09ca1424749824f1e0d03060778585022a023c02283c51506216431a86370c6236dc81b903b1e0e10fc911884900de40fc2728509066e0adc42f8e9280e7008c56b80031f7a01dc312863f2032161408a901d018a1cbc16f80c1203e451c03940c18332004c3be80ab85722b3203bc585022a023c02283c5150627d440f8859018a1cbc911901f228e032415b912503820ae416982dd203a078410c8f0100ee4c3a039c2b7109a0372011c0ab0006) (ReplayFast.packedGroup 6 0x88481e4077818a15ac03b8023028a08249938895007a1efc04480cd2022404c7b280651fe1033601181450c6205a46db40898cb6008c05f8089060a1b543be80cd0025022631880891b6d05a604480be80ef08240118145007a4c9c44a88ad00ee02b67468db120263d940d1901e80ef18c481880ad00ee36220a1c4e5109104ee3be80e30025030641e8db08113008c318902320623a4c813803d09ca022421f80c10b4e07dc274903f0ae640f41489038815711cc47040218daa004c3be80ab221d003600680211a71033606680e2819303246d8406182d64042025d1ed05c90036011800d000602340108ffd001a01840108db1019200bc011813b0fa220e4025814280c300340108ffd00463a346d8901f000601848094143a02a472480e413b803e00746c44039a0a63a6c0d18f72801b00340108ffc801b008401182871b62032480780231d1a3354017800d0fa21f5c41c9015060208fc29881b1080e327c0a4877b00d2117c284806b05a609a401c8f0081c718e4360879f0b820fdc0df85008073038c0c280388193021c7b24061805e068c7b24039a20e31da010d2470d6604ec01080232172000c04680390c6236dc31881690286168c00b866300ae000c682821d1d0e332c81c903d1e0e1b54009877d05be013c03083471c52025490f873107ee11da01cc83d005e008c6828631019205a4813903d011200e20b4c0032061032631a80030c7e032481490331d2a44d404484e50f8a46c443f8169233d05c62ce81c082d3117c0b483da827720f401081710276008c682818100460234017863120621f1444a88ad004601dc27290270da240fa03bce9d00ee3a3a0c0c08919a104ee0108023027605c600190b882771acc046802f1a0a04ec3e8883902e218c481882d71d26068c7b541718c62408c31f8e8703fa332a010c83d248e008c0108109828a3a2c0848f62828b042c08a8e6c804300840118d050d6612fc0a2811f007a05c448481f915d905c663e8edf113a3daa0a2c403007a008c09d87d10f960b8c41c87ff0c6e18c42848e9320761b5c26b84db09ba15cc7b5910f05d20d6209dc087197500864638023011a04ec9238023107a100c01e8d050c6a05140b884e50c6208248ec8021115a21fc1de83db083e409a0b8ce8f1d2a022421f840b0f8a21fc1ed4145880600f493784e50c623dac8ca8087129a446c010887f077a117c1ed85730876498a09dc8c70d66008c41e926f0c623dac02a903e815b13941de82e708ea160c7ba4071880201c2046c08d1d160434800408d8232042c7484025811a0514056836680470094011813b015a02fa0b7c2172556275c03c40ad815a0b3c4e8814501be4b120a2c4fb059e31aa09dc025097a02fa066c3c90549031e088871680430084201933a80df0b3c3a3808c807304642414025804a404c4638025817e0b1411e82cf2282009401180cd1ffa046403780c71e0200e409d406f819a3ff408c8023017e0b1411e8d39005e01bc780813b85ba089441b88550267451c15b406f82320b1411e82cf004a046c0e5806f01be4902037ce231a7200bc10e8db1010a054403788fb026620e42148222819b02fc35980250286324c1678025019a037c06240cd8c62001c0e58e2922820b3c06386070c62001c0e5858102320b1411e80c5019a027c81184830fa2005c42e883903fa48a482540cd823204ec24187c50fa22d443df8889107209b43f280cd080608cc1f140cd9a8604cc6a340c7878e031a038c4031a7d009605f9141004a0994062402583fe043c2f080bf028a0b1411e914105460b3c10e811900e2001c06084dd029e0c94128818f107a0224012857b192503062c186d10c62229c0608db680e304642f080bf028a160c1679141043a4054920816b04c601c4007900f09564074369816f203218e432c826f019905be14284671e0246ec26e8314819b008c8a38a652616063c78040719b62046410e8d3900e20c4436988ad019a359a0a2c0230392407a066c4dd05fd02b616582610435024e0c0812309be48840668350811b047427d89e08047008c062854d017d019680884672031008e03280230d6501967fe8023843a0194011404584b6003a011c045061a008c6a29012808b0c64011c30700460114049805710860b0408c821d0b02012c0468265061a18dc45482df209d023602b8843015a02342f240ad80960b0402b88430b0202b2049c307008a008c0328145083a015c0f782c1023218d4049802f1a81051610e830e815b0464049c6351a8205bc8224065860e012e06480c4808b0c1c01183c5008a012c03285f510860244049901d1e0218447b24093819218fc7808f6508da0b7441c91df00b608f41624065860e008c160811902d60194038cd3902a24074017848280cb008c18382c1019234e40178092808b0c1c01182c1023216940388045015a4904132819b00ca22a2056c3c5076e388c80c8f0109223d92022c6e7058204640568044820734e471181b91b6102b616083c5076e087421486e702a20df4780409382a236c480b84411ec901c6183802305820f1410e811b009e006c0b8830f00e2388c80c901d1eca0b7c15f404580de36c2011c307044e005c04981190046015c0a1830b008a096c05685a3035902b66fd808b1dbd011600b814300ae0c2c08c8197008a)) (q (ReplayFast.packedGroup 6 0x22c429c83ad00ce016411441378a360b840fd40a985c202a2094c4070a0503ee29c92fd016628b408e828a81ef086410d8263017103c63138d6e81cf081c06c80632555038e2408b5281b30134139820706860bac06c40dba2de1cc487d821300ce08d206cc63d040e02e411c40d39f7e03460038fbc81770c5c4924081a2de02040a540b7823e076a059c80d25fa058c4ed407788320bc487d4063817243ec8c8405988a2016202bc2cd0171013e3128623026d000600081ce807b003401e400187a60f64000403d8c7a218a01acc8b1fad001600284c11f19008604a81a10b2212b2006c00d004201b4062402f8c9201da011c0130efa07f432e859d004613dc0d788670e3a0c22011c6d30e6613cc37b400d801a008c93780231d19009e31686351d6900362f08035004e003c05f8023043a00bc041800d01be03ac132803c805f00d4013800f078a008c10e8063001a037c0758265257208f48e983ad2006042c69f802f003e49dc2bd82d3202a015c783804f077e02ec00d4063806a009c0078003017e008c10e80b7009e003406f80eb04ca4ae4166823d23a60aa404683ad01660054031802f003e49dc16983bf017746341d08b52816f00d400680eb047a03ec031801f0af618c47804063804e003c3188d38801b009c007800c806b00d40478f6b006a18b4543403581b6097c0858027001e018c05b802f003e120c05d903d017e003c06882d305de00d205dc0b7003e08342f6406384be042c013800f017e02ec017801f047e120c93b82d300c618b482280d1809e1b4c31f853d0a4a1c9205dc62d1a81018e11f862d0c6215ec795403d859a03c2013c0270bc100d617a825d1151009e05f8021004e087401e803501a215d201ac03d017e00840138023043a15d432f877d0026037c1328063016a1a0c2e482cd0592140401a860d0f4e16840d7403d821e02fc0108027043a02ec01e80c501a3196c3be80df01d60994048867f05920aaa01ec0bf0daa008c01e9015206213940fb8ccb027640f201ec03d021602fc36a8023018a1df4009826501c606dc0ab40bb8042009c05d80bf00d2031205dc0bf0042009c06280b58d4e197c3be801304ca115433f84f30d2a27740d740918cb61df4075826508aa19fc12686ce80c7197c03140698cb61df405a80eb04ca036433f40638efa037c07582650cfe0b243638250804f15ac087802100d2009c577810b012207fc031863103be38a2031c10b01a2160c01e80bf202a388c65386e7203a18b4234910d0da6405c8dd84250a1e142c075826509ba13844468891047a22a487690e9164e0b6416a91db06920cbc202826b01cd009e05f86d7097e01a401e810f021600845778091004e018c665819b01d6099411e81b7198a088431890391c522c2c05d4063897e00f47118ca70dce034a013c0bf0dae12fc01e810b0046009c71180c5033603ac1328a3d047a06dc05d901d0442018a048d03f1c62407c2008027110501a6010806901ee024405f8023018a3b1406f40d38906083415340d1807a144c06980d080d3065c087810b00d2052400f81a3025105260858d4919d234f40ef812880d3065c01e80690c6240c40ca85b680d300840878459003e02440858149202a011c034808f1ec901a601e87bf21d201a20cbc10f021600840ce81970252009c92381a38806220c1ff412982161b9c69c801f202a04a4711419d829218d4318903703363c1a0a4cd39202a3c043bd87e903f101de87d8b3d00ed0086010810e81b7008412f4069807a1efc3f28407047e22840a480db00d104be19b8587021a06ac04587cb17c6206c09741978792047c0c9c04721dd02d632d920080db01b405a4181a02640440c0900e831f3d9404785f2830340747b2806509d505a60f58d5c82c718640ce40f1a3a60aa405940b58246024c1a880eb04ca197442180f11fd102b61e3865d0c5502ae01e9206813f09fc6a84077868643ec5fa405584823e2201cc265016900d61a1825d17e9008606080c50046003403b800f0112015401c85a3000602341ee840b013e008401a80ab017e16dc36a80130efa2b3415c910f10021ff442b88a3056a195417f40ab8c36338c71340218f9602fc2db87ff004100e601180550072031202ad26f1d1900e60068077001e008c0448003013e003c32e80170046000c0468039006a015418585b3243e015c2b98f652032407c80e914703d501567118e311c4e015470440398006008c0ff80bf090600e431f81fc80ef008c03b8089926a080c6d8407780ee00342b58089015a1674066803d004605143e88857018a051405f9323035e0cac1c480ab056902b605680cd8182021c2db40ad807a008c0a2820d0fa220e442b82fb01f2008c2db80cd0c623a346d88f01228e02b2066d03f1e0e36dc7498337015b13bc0e040898112027c05680c4813f027c06440ad8046102c01e8145264e1f44456883910ae0bec07c81630db202fc3be81ff05fe15cc99181af06561c448844089807a008c0568089013f027c67180071b6a021c7b44089804605149938631115a3a4c7b5903109ca445c81f4077841208340f28209004605142b5803d0fa220e442b82fb00ee047c0449011203a07a403282210189022608f82090046051401e87d11072215c17d8631018a082401e8089207a40e412a90268113) (ReplayFast.packedGroup 6 0x37405c827501fa037c06c801f097e009c56b8643000e00140aa8011020a058c30c92df08be040a07ec0a1003e001c91f40dd803e12fc10d836906d6098401386430236091c06c814b15ae02840438007000a055400881630c324bac02b92df0dfe054c058816b010a121480840d9803e0284003810704360364131923e81b3041c002801f000e009c56b80fd1a7200b406c86d30dc2190c08d8247014200640088105057a388c3168605202e407c07f80df202217c40a880dc820f009c07e8c6901b21b4c370801f0c86046c1238ad70142001c0028019059a0b3c05c82bd02be09dc71190190c5a181480b901f01fe0c4c80840fd81b2009c321811b048a0bb4166821b01b21b4c01386430236091456b801105da0dac0f886f925d61c6496440f7826a03da06dc1230585036608380a081a3009c043801f000e12fc00281550022071c4dc9147068212945008b1502b2056c41840a18312007a013c0a1004e007a050c0d1001a0282068c01f000a001c00c80d101b6036407e818b020e3e3c14b909f2176016a083c01f000e1b2a07ec01f000e12fc08340d9803e001c25f80fd01b2041e3758b6a81b3001404382e1003e145401d8007020a00540c584c90ae6036484d83e708be3e3c14b8a27213e317484440d9803e021c08280050a2a062c26482e10076001c3178407053203640d98f9481fb007c003816c81b7034404385ab1162092432082b9023a0532068c01f000a001c06880db0316348c00f84bf000a05548f488b081b7034400f8087000e036c07e85ab11620924320815681fb041c00f80050d36137400981050a2a13241ee8007082a34e400f84bf000e03f432081fd137103f6002801f0a2a0a24442885507ba021c00384bf02aa04142a280fd05a604ca083c179003d03f6002801f0a2a021c0038407027d036e91e80d1803e12fc002815502420b14124800701a2062c69c40d1803e00140038297203e007c002869b09ba004c06240a181a2007a043c01f000e3ff200fc00d03fe023c087886301fa16dc06d8005020a047c0988d3f207a190408d823d003e04bc092401f8c82007c0438db7033615c200fc11b047a007c002818700220414714831f088e078c0b983df0142041a098c11f000a00ec69f8137025f01c480a411f8b5622c412486410572047481e40db81b604bc200811f026222c412481578572047480e4131825e100469c412f800a18c408f8d3911620ae41bf901c823f18c432085ab1a71036e0028011080e036c09786410db6046c11e91f70fae22041448509023e0ae4316821b026208ec393839301ee47ea098c2f3239603dc6dc411f880e007c0028187020a047a097c407000a00ec09b8156823f47dc09287e70ffe215409881a90e0d0476002803b0022041428d837f12fe02a208dc01124b103f60ff811d1d2618c44ec40e3866e00ec2c4846721ce1f340b2828081b700140828087031a47ac092405580060152047c0030ad5019e167914102a61bec37f836d06ce1b54132878c80af067c2b2828e8073084c11c8231046d00d61fe818524650016006812f023e00e400280348073003400280d0804f001c807400f87760ecc13392b8800b043c0b4812f023e404c09780050072023c807800f023633543218011020a009c69c9011031e00ac7114027825e001401c808f201e02fc08f80110c8635bc10880d5023645bc0a58343059a03dc2ad8026807304bc0478005201e190c007811b002a015c7c7862f1f2a02041d482071ade1c7c0a4862d07d6183c30c80390d61015e097808f000a403c321800f0022046c51e90151a72057c808862f1506406c30f80811ade388a002c08f201e04bc08f80110236005400b8ad70c86075c07180db24823bdc091865d015a00a41238a7b08be001403382f10346015c147852b04ad015e1f48aea800b190c08f8ad701aa046c36f800504d24b5402b80f681b7190c242911503d9024e3169014804f26e491e815d0c1203f4541881f004e3adc85e90a4804f009c3168b93066e427a047c3dd025e047c008811b002a031451e8f65148e405404780931a7216ac918863d0c8201dc0c09019203a18bc0de901b01b6407a049c01f02f5023e7b2808f0192024c808417ba02a101c0188019020a48240cc80bf0a264074320812703fa01920b4c00715d904d69298028825f04bc6498a3c825f001c7804125805a37242d440c7818e1c4a002ccd5000a357c6a58d231aa6337c6ac8d01066e1da468780d50b0e05a2002c005005606e46e18dcf1bb636840978d8a81b304440da851b1fd501ee014800307522b5c41391850436075c15c80d904ee0d9463482d300f64684924812480f700ac019807b02f502c605881ad1aba3af485581351e6106b63178ebb1ab6473c797409184c62b5c321805100ee47341238090835700ac00e92b283470ea41c6839083431a0c33f84b3252d0676088820a815702ac43a8fcc8337494c040418d810e063208bc00d1f99022e19b808b022e3f0c12141978c4e16aa0cac5390492010c45892310b560ac414d829d0c82125411a4163a5924814150414ba4ea0ee414741498e3e014432192df092618341bc92c8827709642c18907182d02461c883be80cf091c32d80b921f612ea031c517015101668b890fb00c6085a017c6d50efa024401780430492))) (q (q (ReplayFast.packedGroup 6 0xdba017c3c90086006c12480eb217600bc01f804880a7003432d86dd079218ac31e8fd9025e1aea027c01309e61df41e492230a9a1674095804f01e5011e01883c9003a048c00486d7016e011c06880630642032428484ad0122027c1714047803a02dc36b8031001215cc0108061012200c400480610f92206400e86d7008e42246e68eb10332142403380dd03c206ec23a404b86823f9c0e2403f808e085c955821900ee08d402a80cf017500ee0068fbc806b041406e86130c1a01fa00ec0c5004e023c1e4800f001600a40368009003a00d444185e0806b0064013808f04420f2436d864113fe16ac007806d03ca4924808901f2032038c7b2401d804e023c00c86410b5600749248d39080e405200ec019004e023c1e486db0c8216ac007800b005201b400480710242404200cc3c9004e023c007800b03ca002403c801901f2146c062806d01be00a415c857f033a0dfc0fa828c80330f24013808f001e002c0f280092492031403680df00520ae480e851b05c200641bf82b300be214c0298d50801f009c01d801d006a00fc02582490086003c4589231255e065414e834f075a316c125403f8dae45bc05c803f00de335201fc249008601244589231255e05bc51680d9024900d601386410b56007401d8cd500de016c00ec02700760f2401a864100ba16ac03a9249003a356c01d8027006a19042d5924901320076013803b079200d4320805d0b5601d4924801d007e375a03ac02519a900fe01d8027006a19042d59249003a032a01ac027011e00ec0f2803f006a01d4924829319aa15340124075807600740f28027011e0e6c01ac8b10572006401a837e807f111401dc08f014a01f406681e50076002401f80750442019408d901080eb033403e80a5007e009c03a80a7840202fa03ac00903ca023c01d87bf21da029c36b807502c20ec40a640a7a022023c0f2803b0012024480c403f804e023c01f865d03ca03b44768857203a023c0f2851b05c247fc387832b228e1e4436e8766814b490403ec0c5014a03340608027011e00240f2803b0c621f2444787bf21da01f4813903d087e10841109038814b033405286db004e190405680c4814b0794013808f001200ec3df90ed198a01f60ce81b5057222c403840798492010c92d83c901ae000c2d588b124621904052807d00f2209406d80d3028e104414f806680ab09c413a8342809308b436e8249008648c432482c50166036c40680ff246605bc053822e807f1b6c32080ac804f003443140218b2e008200cc03b0a360062005c0490169002608a80e1022a3e3c0a28009022a002c07e84fb0749002e0a28025022a0e92004c10b022a11d400480af049d0026088811500123b9c0048631018d0026004800d022a3b6c013400980aa0454005800922e204c409a86dd045a02e401f8133059e08aa099c115026500fe7d68f8f007e0e9209ac115004a04d47d786371f1d04d608a8025026718c410f40078b560924312800680ab045402a4131858e070c0ec412f801a218c10080c4822f000c08b40a18a6e49c4050933502f9049637b86ff0c4a00e2025c04b003a0e2a048c46718ce2b7c284857300c5001600280908177001405d408b800a022a091c005032501160028044824300140f3411f800a075208ec005039903ce00280f2823700140f44113800a14fa083c0050895041600283028207001426f40ff800a497207ec00505150376002831a81b7001466440d9800a1e2206bc0051951034e0028ca281a3001447540b9800a32c205ac00521dd02c60028842815300143a240a1800a4bb2043c005253901fe002814080f700140bf4069800a053a033c00509ad018e00284da80af00140c1401b800a006a013cf59022a3f2a00fc0050615006608880a8802b044c13c4011816a01a2003c00300fd001600f84bf001a034c008800502aa009c32180d901721cb41d48c69071a007c25f811b048e052c56b8019002a058c309861925d6001c06b8c97017e018c06f91230dfe0e7c3c6400780c6001a019c0ad0cba1bb2003c0270172007c25f8ad7000a0554321801101b2058c30c807b0292046c123805725d6184c39683a90296001c00a821b010e019c89186ff0a0a083c3c6843701be00a42b9808519aa00cc656901c810f007c25f802701722b5c00281550c86004406c81630c3201ec0a4811b048e015c97586130e5a0ea4050808702a6036c0ee4087804e007c25f8ad7000a0554321801101b2058c30c807b0292001c050808701b6021203dc00502aa009c00f84bf15ae190c08d8247002203640b1805701721cb4122801700f64b8419f80d0810f036400f84bf004e2b5c0508087000e00140aa80b080f7009c0088643003e12fc002815515ae03640b192eb00f6037400b811b048e015c30980b90e5a0ea40508087000e037c13e8c650161037610d8011000a0554013864301b202e43968c69071e046c123814b22461bfc8a486770d5d01ee008801f097e009c3218039002e00140aa8ad70236091c06c816300ae186430980b90e5a31a41c78245010e001c00a813d0ee20214068845b0cbe01ec8a440b98172018e15c800502aa009c00f84bf15ae190c08d8247002203640b1805725d6184c0a580a1010e001c0828d39203a00b431780632036061c0338e8c8173009c321811b04d2) (ReplayFast.packedGroup 5 0x65c06b400b801215ac0068fbd202a34e406280bf019203ac7f9808100da08f4746901102521b9c78080f1001500260068fbd15ae01440079011020605446d881671a72190c1e290150c5a18bc06280bf0c0a03a401481fd203e02140158ffd203a04643c980090f8a1efc16988ef0fca1c2c326864f0355003e0068fbd15ae34e40288643078a0044007800b1c461b9c7b2802b1506031405f87c51fe6057a007c00d1f7a003c711848f2032190c80a801102d62b5c0a88d39078a18b43178605203e01cc0168f0101aa407405e813a801f00440b5800d1f7a2b5c0a88d390c860f1480a802b012601cc317800e802304647fe400f8c0a407a004d1cd047a31a413481b90f8e0392003c003206236dc051900280070314001856b0026009c087801d0012003c0088029006e405400c806d1b6202140038d39017e14c41008294800f007400488b1000e0ae4044914717c500660079011003216ac12480070c4a03ac0448120803334e48088469051a4054450802502bd0046013810f003a04c40098009001e0f2400580210022022480a8d390062101c00c8061241202fc10080648033004c1e4810f003a009c0088d39001e04c4010800b011202540ba9019008e02fa009c027021e007400483c90032002c0178011006a197404a8013017d00d63189039204e34fc3288698805f029c0134019804e043c017803b014e00a400e804d00120f2400c80348077492415d8088806b00dc098804d001e394431887c511b640fc81c903d111211bc13d8ad11a7e09a4124923100ee08d2017c00f004b009405f402180b20bc48b880e7009a012c0f980568033020c00d4013816e008408f40118046035a007c013001a003c00c801104ca48c407a400f801e18c4009800d0dba0f241b78fcf1c2a00ba00cc3c900120074020801b0032009c011c249007d0066041800f000600a404b8171010e149c00c850908be42c41e5922a8027003c743800f0cb61b741e4862b001a15343be8d0500264b5c0938023018600440c8803503820684131803b0ebe45cc23983ab070e028201ac01d025a00d201dc77d0f461c4487d82c90df100662ce808724ca013a009c013001e006435940358006030c7e880ab0226045a009c01309e61df4083854d0cb61b741e4862b000604043078455009e04bc07984cb03421914026807700f6218409c400f8cb61b741e48053007642ec00780bf0a9a004c3be801101e6132c2ce81a10086013401a82050135010e00c8ffc801f00ec02983c90492010c95788b1246203ac00d802f001e025c29c80fb14fe0b42007c3c900a600ec017804300360924075803f001e)) (q (ReplayFast.packedGroup 4 0x240138643000a16ac9244005804e190c2d58005004e005c009800f00123a1c31880290b6e141469f9003207e00ac0454005802e005401383c500123a1c3188ccb1b6e001469f4017801e002400b801982321aca00bc02700a2190c009800f0032002200ac02700a2190c009800f0012040c00a8017021a006631880290b6e16ac81381771a7d005e005802700a2040c02280150c86004c007810919fa3a3c73681771bd5005600480452491004e01380090026003c32180111d263dac80180ef19963c1c6b780588027007c0048cd1001202c441e8009087e003c31881431ed500160078e93021a0024272865d066a40f400983bd098a22fc26185730a1215ac783921f051e190c00b81d7000a38a41fe803305f20852009c00f021a0024452911b21da122c2b583d11c5200ac22440118c620022007c00303fd00260019013001a3ef4004800f0492031405f80eb058a0222007c00902a2057c005c0c51fe602fa004c0090ad600347de90150016003c69c8031080e00547808ffd02321efc17187e50a12144c08e901c801f000c004856b001a3ef42d5803d0c82003c01b8e2301520602007c003001215ac0068fbd0b56190480e8513007a406491882490016031405f8265058a36c404681d315be388c0548064801700347de80830016) (q (ReplayFast.packedGroup 3 0x142b5800d006202fc0078009009a002c11e82c504321a7410b808d0072189c00d8083000203e2005c0050ad600340188015017e45bc0078009001618c466590030232069c81e8641034a07f481382af1c5203dc16680548017003c00484e524de001e26e80050ad600340188015017e004c0078009059e45040348253030a01ac3eb88810c620f540058ccb0916001c07b903c801b003422c4015801a00142b580710011004e0069249001100360068863032e035c04180050ad6003c004801303a2324a009c00f00120064124819701ae020c34e80f9000a15ac0078009000200dc0cb80d7001200a40118cca800b) (ReplayFast.packedGroup 1 0x9c000800d017e00142b5800f0012000c162823d00223c1c003893880070044000800d000a15ac00780091d26027478340018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29908 : (runProg 6 (evenMask 217) (s29908,get4 s29908 0) p29908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h77 h82 h85 h89 h98 h116
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s29908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R (R (R Z7636 u21 21) u85 85) u89 89),(R u1 Z3 1)⟩,⟨Z777,Z5007,Z777,Z777⟩,⟨Z1821,Z5727,Z1821,Z1821⟩,⟨(R u48 Z2458 48),Z7059,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z193 u66 66),Z3642,(R Z7728 u89 89),(R Z193 u66 66)⟩,⟨(R Z1198 u85 85),Z5142,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2014,Z6202,Z2014,Z2014⟩,⟨(R Z2783 u114 114),(R (R Z7215 u21 21) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,⟨(R Z1412 u89 89),Z5250,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2184 u98 98),(R Z6754 u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2999,(R (R (R Z7333 u21 21) u85 85) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z563,Z4768,Z563,Z563⟩,⟨(R u32 Z1582 32),Z5481,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,Z6899,Z2311,Z2311⟩,⟨Z3191,(R (R Z7440 u77 77) u89 89),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R (R Z7653 u21 21) u85 85),(R u1 Z39 1)⟩,⟨(R Z957 u17 17),Z5045,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5768,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z7102,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z269,Z3683,(R Z7760 u98 98),Z269⟩,⟨(R u96 Z1236 96),Z5167,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2827,(R Z7239 u89 89),Z2827,Z2827⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3884,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u96 Z1451 96),Z5269,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2215,(R (R Z6782 u77 77) u89 89),Z2215,Z2215⟩,⟨Z3044,(R Z7351 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z617,Z4854,Z617,Z617⟩,⟨(R u32 Z1636 32),Z5591,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2343 u77 77),(R (R Z6936 u77 77) u98 98),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3249,(R (R Z7462 u77 77) u116 116),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R (R Z7678 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R Z1013 u18 18),Z5071,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1934,Z5830,Z1934,Z1934⟩,⟨(R u113 Z2616 113),(R Z7139 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z315,Z3739,(R Z7819 u116 116),Z315⟩,⟨(R Z1328 u18 18),Z5186,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2084,(R Z6566 u98 98),Z2084,Z2084⟩,⟨Z2865,Z7258,Z2865,Z2865⟩⟩,⟨⟨Z495,Z4232,Z495,Z495⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5303,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2237,(R (R Z6824 u21 21) u85 85),Z2237,Z2237⟩,⟨Z3108,Z7381,Z3108,Z3108⟩⟩,⟨⟨Z644,Z4916,Z644,Z644⟩,⟨(R u96 Z1655 96),Z5630,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3568,(R (R Z7695 u89 89) u98 98),Z158⟩,⟨(R u82 Z1138 82),Z5107,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1981,Z6034,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7179,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z352,Z3830,Z7851,Z352⟩,⟨Z1376,Z5217,Z1376,Z1376⟩,⟨Z2143,Z6724,Z2143,Z2143⟩,⟨Z2946,(R (R Z7296 u77 77) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z525,Z4733,Z525,Z525⟩,⟨(R u96 Z1549 96),Z5380,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z6857 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3154,(R Z7418 u77 77),Z3154,Z3154⟩⟩,⟨⟨Z724,Z4936,Z724,Z724⟩,⟨(R (R Z1786 u33 33) u51 51),Z5662,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2407 48),(R Z7022 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R Z7596 u98 98),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R (R (R Z7640 u21 21) u85 85) u89 89),(R u1 Z9 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5017,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,Z5733,Z1834,Z1834⟩,⟨(R u48 Z2471 48),(R (R (R Z7070 u21 21) u77 77) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,(R (R Z7742 u98 98) u116 116),(R u1 Z201 1)⟩,⟨(R u32 Z1203 32),Z5146,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,Z6230,Z2019,Z2019⟩,⟨Z2795,Z7226,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z411 1),Z3872,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1420 32),Z5256,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6766,Z2189,Z2189⟩,⟨Z3018,(R (R Z7338 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z588,Z4777,Z588,Z588⟩,⟨(R u96 Z1602 96),Z5531,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,(R (R Z6905 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3206,(R (R Z7444 u77 77) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z7662 u21 21) u85 85),Z88⟩,⟨Z967,Z5058,Z967,Z967⟩,⟨Z1906,Z5775,Z1906,Z1906⟩,⟨(R u113 Z2515 113),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3703,(R Z7764 u98 98),Z282⟩,⟨(R u96 Z1244 96),Z5172,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2831,(R Z7245 u89 89),Z2831,Z2831⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨(R u96 Z1458 96),Z5273,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2223,(R (R Z6787 u77 77) u116 116),Z2223,Z2223⟩,⟨Z3052,(R (R Z7356 u98 98) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z626,Z4864,Z626,Z626⟩,⟨(R u96 Z1643 96),Z5601,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2347 u77 77),Z6964,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3258,(R Z7472 u77 77),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,(R (R Z7682 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u82 Z1018 82),Z5078,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1950,Z5841,Z1950,Z1950⟩,⟨(R u50 Z2640 50),Z7156,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z323,Z3759,(R Z7833 u116 116),Z323⟩,⟨(R u82 Z1348 82),Z5195,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6641,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2876,Z7273,Z2876,Z2876⟩⟩,⟨⟨Z504,Z4396,Z504,Z504⟩,⟨(R u32 Z1521 32),Z5310,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2241,(R (R Z6828 u21 21) u85 85),Z2241,Z2241⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7386 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z4924,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5636,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2385 112),(R Z6990 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R (R Z7577 u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z164,Z3575,(R Z7709 u89 89),Z164⟩,⟨Z1148,Z5116,Z1148,Z1148⟩,⟨Z1990,(R (R Z6056 u21 21) u85 85),Z1990,Z1990⟩,⟨(R u50 Z2745 50),Z7187,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨Z2156,(R (R Z6736 u21 21) u85 85),Z2156,Z2156⟩,⟨Z2965,(R Z7302 u77 77),Z2965,Z2965⟩⟩,⟨⟨Z534,Z4743,Z534,Z534⟩,⟨(R u96 Z1559 96),Z5395,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R Z6870 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z738,Z4946,Z738,Z738⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨(R u48 Z2411 48),Z7037,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3357,Z7610,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3436,(R (R (R Z7644 u21 21) u85 85) u98 98),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5031,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5743,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2476 112),(R (R Z7076 u77 77) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,(R Z7749 u98 98),(R u65 Z221 65)⟩,⟨(R u32 Z1216 32),Z5151,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2024,Z6274,Z2024,Z2024⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7231 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z420 1),Z3876,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1430 32),Z5261,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,Z6770,Z2202,Z2202⟩,⟨Z3030,(R (R Z7342 u21 21) u85 85),Z3030,Z3030⟩⟩,⟨⟨Z594,Z4789,Z594,Z594⟩,⟨(R u96 Z1606 96),Z5541,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,Z6914,Z2326,Z2326⟩,⟨Z3211,(R (R Z7448 u77 77) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R (R (R Z7667 u21 21) u85 85) u116 116),(R u1 Z92 1)⟩,⟨Z979,Z5062,Z979,Z979⟩,⟨Z1918,Z5800,Z1918,Z1918⟩,⟨(R u50 (R u49 Z2525 49) 50),(R (R Z7117 u21 21) u85 85),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩⟩,⟨⟨(R Z295 u66 66),Z3708,(R Z7784 u116 116),(R Z295 u66 66)⟩,⟨(R Z1275 u17 17),Z5177,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u112 Z2067 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2836,(R Z7249 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z480,Z4156,Z480,Z480⟩,⟨Z1476,Z5280,Z1476,Z1476⟩,⟨Z2228,(R Z6807 u89 89),Z2228,Z2228⟩,⟨Z3078,(R Z7360 u98 98),Z3078,Z3078⟩⟩,⟨⟨Z633,Z4892,Z633,Z633⟩,⟨(R u96 Z1647 96),Z5610,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z6972 u21 21) u85 85) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,(R (R Z7477 u77 77) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R (R Z7686 u21 21) u85 85),(R u65 Z130 65)⟩,⟨(R Z1040 u116 116),Z5083,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1959,Z5848,Z1959,Z1959⟩,⟨Z2645,(R Z7162 u116 116),Z2645,Z2645⟩⟩,⟨⟨Z341,Z3763,(R Z7838 u116 116),Z341⟩,⟨(R Z1356 u89 89),Z5199,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2122,Z6698,Z2122,Z2122⟩,⟨(R Z2892 u116 116),(R Z7282 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z510 u66 66),Z4588,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1531 32),Z5338,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6840 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3138,Z7390,Z3138,Z3138⟩⟩,⟨⟨Z697,Z4928,Z697,Z697⟩,⟨Z1727,Z5647,Z1727,Z1727⟩,⟨(R u112 Z2389 112),(R (R Z6995 u98 98) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,(R Z7584 u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z184,Z3614,(R (R Z7719 u89 89) u116 116),Z184⟩,⟨Z1180,Z5131,Z1180,Z1180⟩,⟨Z1998,Z6118,Z1998,Z1998⟩,⟨Z2754,(R (R Z7192 u77 77) u98 98),Z2754,Z2754⟩⟩,⟨⟨Z377,Z3858,Z377,Z377⟩,⟨Z1403,Z5239,Z1403,Z1403⟩,⟨Z2162,Z6741,Z2162,Z2162⟩,⟨Z2985,(R Z7321 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z544,Z4751,Z544,Z544⟩,⟨(R u32 Z1573 32),Z5402,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6875,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3175,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3175,Z3175⟩⟩,⟨⟨Z749,Z4969,Z749,Z749⟩,⟨Z1808,Z5690,Z1808,Z1808⟩,⟨(R u112 Z2431 112),(R Z7047 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z7615,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R (R (R Z7648 u21 21) u85 85) u98 98),(R u65 Z32 65)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5036,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1869 u116 116),Z5748,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2481 112),(R Z7096 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z247,Z3675,(R (R Z7755 u98 98) u116 116),Z247⟩,⟨Z1224,Z5158,Z1224,Z1224⟩,⟨(R u48 Z2035 48),(R (R Z6326 u77 77) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2820,(R (R Z7235 u21 21) u85 85),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1444 96),Z5265,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2208,Z6776,Z2208,Z2208⟩,⟨Z3035,(R (R Z7347 u89 89) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z612,Z4816,Z612,Z612⟩,⟨(R u32 Z1628 32),Z5559,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,(R Z6922 u98 98),Z2333,Z2333⟩,⟨Z3234,(R (R Z7452 u77 77) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R (R (R Z7674 u21 21) u85 85) u116 116),(R u1 Z102 1)⟩,⟨(R Z986 u81 81),Z5067,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R u113 Z2612 113),(R (R Z7131 u98 98) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3716,(R Z7805 u116 116),Z300⟩,⟨Z1307,Z5182,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z6541 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,(R Z7253 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z488,Z4212,Z488,Z488⟩,⟨(R Z1490 u21 21),Z5293,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2232,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2232,Z2232⟩,⟨Z3101,Z7368,Z3101,Z3101⟩⟩,⟨⟨Z639,Z4910,Z639,Z639⟩,⟨(R u96 Z1651 96),Z5625,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2361 48),(R (R Z6977 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7484 u77 77),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z152,Z3561,(R (R (R Z7691 u89 89) u98 98) u116 116),Z152⟩,⟨(R (R Z1120 u18 18) u21 21),Z5096,(R (R Z1120 u18 18) u21 21),(R (R Z1120 u18 18) u21 21)⟩,⟨(R Z1971 u98 98),Z5869,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2708 113),Z7175,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z348,Z3823,(R Z7842 u116 116),Z348⟩,⟨Z1371,Z5205,Z1371,Z1371⟩,⟨Z2134,(R Z6716 u77 77),Z2134,Z2134⟩,⟨(R u113 Z2930 113),Z7289,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z518,Z4672,Z518,Z518⟩,⟨(R u32 Z1535 32),Z5374,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R Z6844 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3145,(R (R Z7413 u77 77) u98 98),Z3145,Z3145⟩⟩,⟨⟨(R Z719 u77 77),Z4932,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u50 Z1732 50),Z5657,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u48 Z2403 48),(R Z6999 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z7591 u98 98) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3618,(R Z7723 u89 89),(R Z188 u66 66)⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨Z2006,(R (R Z6186 u21 21) u85 85),Z2006,Z2006⟩,⟨Z2776,(R Z7198 u77 77),Z2776,Z2776⟩⟩,⟨⟨Z392,Z3862,Z392,Z392⟩,⟨(R Z1407 u89 89),Z5245,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2169,Z6746,Z2169,Z2169⟩,⟨(R Z2994 u114 114),(R Z7326 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z559,Z4758,Z559,Z559⟩,⟨(R u32 Z1578 32),Z5413,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,(R (R Z6889 u21 21) u85 85),Z2304,Z2304⟩,⟨Z3182,(R (R Z7435 u77 77) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R Z772 u77 77),Z4994,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1815,Z5705,Z1815,Z1815⟩,⟨(R u112 Z2435 112),Z7055,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,(R Z7622 u116 116),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R u1 Z4 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5013,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,Z5728,Z1822,Z1822⟩,⟨(R u48 Z2461 48),(R Z7062 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z194,Z3644,(R Z7730 u89 89),Z194⟩,⟨Z1199,Z5143,Z1199,Z1199⟩,⟨Z2015,Z6205,Z2015,Z2015⟩,⟨(R Z2785 u114 114),(R Z7217 u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z405,Z3869,Z405,Z405⟩,⟨Z1413,Z5251,Z1413,Z1413⟩,⟨(R Z2186 u98 98),Z6757,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3005,(R (R Z7335 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z564,Z4772,Z564,Z564⟩,⟨(R u96 Z1599 96),Z5488,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z6901,Z2312,Z2312⟩,⟨Z3193,(R (R Z7441 u77 77) u89 89),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R (R (R Z7654 u21 21) u85 85) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5046,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5770,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2511 113),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z270,Z3697,(R Z7761 u98 98),Z270⟩,⟨(R u96 Z1238 96),Z5168,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2828,(R Z7241 u89 89),Z2828,Z2828⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u96 Z1452 96),Z5270,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2217,(R (R Z6783 u77 77) u98 98),Z2217,Z2217⟩,⟨Z3046,(R Z7352 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z620,Z4860,Z620,Z620⟩,⟨(R u32 Z1638 32),Z5595,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2344 u77 77),(R (R Z6959 u21 21) u85 85),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3250,(R Z7463 u77 77),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R (R Z7679 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R Z1015 u18 18),Z5072,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1945,Z5833,Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R Z7152 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,Z3741,(R Z7821 u116 116),Z320⟩,⟨Z1330,Z5188,Z1330,Z1330⟩,⟨(R Z2105 u33 33),Z6598,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2866,(R Z7266 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z497,Z4236,Z497,Z497⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5304,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2238,(R (R Z6825 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3109,(R Z7383 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4921,Z671,Z671⟩,⟨(R u96 Z1658 96),Z5633,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),(R (R Z6982 u89 89) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3317,(R (R Z7573 u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3569,(R (R Z7696 u89 89) u98 98),Z159⟩,⟨(R u82 Z1139 82),Z5109,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1983,Z6035,Z1983,Z1983⟩,⟨(R u113 Z2724 113),Z7181,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1379,Z5223,Z1379,Z1379⟩,⟨Z2144,(R Z6725 u116 116),Z2144,Z2144⟩,⟨Z2958,(R (R Z7297 u77 77) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z529,Z4734,Z529,Z529⟩,⟨(R u96 Z1556 96),Z5390,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6863 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3155,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z735,Z4938,Z735,Z735⟩,⟨(R (R Z1788 u33 33) u51 51),Z5666,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2408 48),(R Z7024 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,(R Z7606 u116 116),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R (R (R Z7641 u21 21) u85 85) u89 89),(R u1 Z12 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5019,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1843,Z5735,Z1843,Z1843⟩,⟨(R u112 Z2472 112),(R (R Z7072 u77 77) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3658,(R Z7745 u98 98),(R u1 Z205 1)⟩,⟨(R u32 Z1206 32),Z5147,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2020,(R (R Z6246 u21 21) u85 85),Z2020,Z2020⟩,⟨Z2796,(R (R (R Z7227 u21 21) u85 85) u89 89),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1424 32),Z5258,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2191,(R (R Z6767 u21 21) u85 85),Z2191,Z2191⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7339 u21 21) u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4779,Z590,Z590⟩,⟨(R u96 Z1603 96),Z5536,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2316,(R Z6907 u98 98),Z2316,Z2316⟩,⟨Z3207,(R (R Z7445 u77 77) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R (R Z7664 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z968,Z5059,Z968,Z968⟩,⟨Z1907,Z5777,Z1907,Z1907⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R Z7113 u21 21) u85 85),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z289,Z3704,(R Z7766 u98 98),Z289⟩,⟨(R u96 Z1245 96),Z5173,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2833,(R Z7246 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z475,Z4124,Z475,Z475⟩,⟨Z1466,Z5274,Z1466,Z1466⟩,⟨Z2224,(R Z6788 u77 77),Z2224,Z2224⟩,⟨Z3054,(R Z7357 u98 98),Z3054,Z3054⟩⟩,⟨⟨Z628,Z4876,Z628,Z628⟩,⟨(R u96 Z1644 96),Z5603,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2348,Z6968,Z2348,Z2348⟩,⟨Z3260,(R (R Z7474 u77 77) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R (R Z7683 u21 21) u85 85),(R u65 Z127 65)⟩,⟨Z1021,Z5080,Z1021,Z1021⟩,⟨Z1953,Z5842,Z1953,Z1953⟩,⟨(R u50 Z2641 50),(R Z7158 u116 116),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z326,Z3760,(R Z7834 u116 116),Z326⟩,⟨(R u82 Z1350 82),Z5196,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2110,(R Z6662 u116 116),Z2110,Z2110⟩,⟨(R Z2887 u116 116),Z7276,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R Z506 u66 66),Z4488,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1522 32),Z5330,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R (R Z6829 u89 89) u98 98),Z2242,Z2242⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7387 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z679,Z4925,Z679,Z679⟩,⟨Z1723,Z5640,Z1723,Z1723⟩,⟨(R u112 Z2386 112),(R Z6992 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,(R (R Z7578 u89 89) u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z165,Z3579,(R (R Z7712 u89 89) u116 116),Z165⟩,⟨Z1154,Z5122,Z1154,Z1154⟩,⟨Z1993,(R Z6062 u98 98),Z1993,Z1993⟩,⟨Z2748,(R Z7189 u77 77),Z2748,Z2748⟩⟩,⟨⟨Z366,Z3855,Z366,Z366⟩,⟨Z1394,Z5230,Z1394,Z1394⟩,⟨Z2158,(R Z6737 u89 89),Z2158,Z2158⟩,⟨Z2978,(R Z7304 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z536,Z4744,Z536,Z536⟩,⟨(R u96 Z1560 96),Z5396,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R Z6871 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3163,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z739,Z4950,Z739,Z739⟩,⟨Z1798,Z5685,Z1798,Z1798⟩,⟨(R u112 Z2428 112),(R (R Z7041 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3359,Z7611,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R (R (R Z7645 u21 21) u85 85) u98 98),(R u65 Z27 65)⟩,⟨(R u82 Z920 82),Z5032,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1866 u98 98),Z5744,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2477 112),(R Z7077 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3668,(R Z7751 u98 98),(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z5152,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z6278,Z2027,Z2027⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7232 u21 21) u85 85) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z421 1),Z3877,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1431 32),Z5262,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,Z6771,Z2203,Z2203⟩,⟨Z3031,(R (R Z7343 u89 89) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z595,Z4791,Z595,Z595⟩,⟨(R u96 Z1607 96),Z5543,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,Z6916,Z2327,Z2327⟩,⟨Z3222,(R (R Z7449 u77 77) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,(R (R Z7668 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z980,Z5063,Z980,Z980⟩,⟨Z1919,Z5817,Z1919,Z1919⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7118 u89 89) u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3710,(R Z7785 u116 116),(R Z296 u66 66)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5178,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2837,(R Z7250 u98 98),Z2837,Z2837⟩⟩,⟨⟨Z481,Z4168,Z481,Z481⟩,⟨Z1478,Z5285,Z1478,Z1478⟩,⟨Z2229,(R Z6808 u98 98),Z2229,Z2229⟩,⟨Z3081,(R Z7361 u98 98),Z3081,Z3081⟩⟩,⟨⟨Z634,Z4899,Z634,Z634⟩,⟨(R u96 Z1648 96),Z5613,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2352 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7480 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R (R Z7687 u21 21) u85 85),Z139⟩,⟨Z1095,Z5086,Z1095,Z1095⟩,⟨Z1960,Z5850,Z1960,Z1960⟩,⟨Z2646,Z7164,Z2646,Z2646⟩⟩,⟨⟨Z342,Z3764,(R Z7839 u116 116),Z342⟩,⟨Z1360,Z5201,Z1360,Z1360⟩,⟨Z2130,Z6713,Z2130,Z2130⟩,⟨(R u113 Z2921 113),Z7284,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z511 u66 66),Z4600,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1532 32),Z5357,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z6841 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7395,Z3141,Z3141⟩⟩,⟨⟨Z715,Z4929,Z715,Z715⟩,⟨(R u50 Z1728 50),Z5648,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2390 112),(R Z6996 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7585 u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z185,Z3615,(R (R Z7720 u89 89) u116 116),Z185⟩,⟨Z1181,Z5132,Z1181,Z1181⟩,⟨Z2001,Z6134,Z2001,Z2001⟩,⟨Z2769,(R Z7193 u77 77),Z2769,Z2769⟩⟩,⟨⟨Z378,Z3859,Z378,Z378⟩,⟨Z1404,Z5240,Z1404,Z1404⟩,⟨Z2165,(R Z6742 u116 116),Z2165,Z2165⟩,⟨Z2988,(R Z7322 u98 98),Z2988,Z2988⟩⟩,⟨⟨Z548,Z4752,Z548,Z548⟩,⟨(R u32 Z1574 32),Z5404,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6884,Z2295,Z2295⟩,⟨Z3179,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z767,Z4971,Z767,Z767⟩,⟨Z1812,Z5691,Z1812,Z1812⟩,⟨(R u112 Z2432 112),Z7048,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,(R Z7618 u116 116),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3446,(R (R (R Z7649 u21 21) u85 85) u98 98),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5038,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5750,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),(R Z7097 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z261,Z3677,(R (R Z7756 u98 98) u116 116),Z261⟩,⟨(R u96 Z1229 96),Z5160,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z6330 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2821,(R (R Z7236 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1445 96),Z5266,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,Z6777,Z2209,Z2209⟩,⟨Z3037,(R Z7348 u89 89),Z3037,Z3037⟩⟩,⟨⟨Z613,Z4819,Z613,Z613⟩,⟨(R u32 Z1629 32),Z5566,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,Z6925,Z2335,Z2335⟩,⟨Z3235,(R (R Z7455 u77 77) u116 116),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R (R (R Z7675 u21 21) u85 85) u116 116),(R u1 Z103 1)⟩,⟨(R Z988 u81 81),Z5068,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R u113 Z2613 113),(R Z7132 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,Z3719,(R Z7806 u116 116),Z308⟩,⟨Z1310,Z5183,Z1310,Z1310⟩,⟨(R u112 Z2076 112),(R (R Z6546 u98 98) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2841,(R Z7254 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z489,Z4216,Z489,Z489⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5296,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2233,(R (R Z6821 u21 21) u85 85),Z2233,Z2233⟩,⟨(R Z3103 u116 116),Z7375,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z640,Z4913,Z640,Z640⟩,⟨(R u96 Z1652 96),Z5627,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2362 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z153,Z3563,(R (R Z7692 u89 89) u98 98),Z153⟩,⟨(R Z1121 u18 18),Z5097,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z1972 u98 98),Z5883,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2712 113),(R (R Z7176 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z349,Z3824,Z7843,Z349⟩,⟨Z1372,Z5206,Z1372,Z1372⟩,⟨Z2135,(R (R Z6719 u21 21) u85 85),Z2135,Z2135⟩,⟨(R u113 Z2933 113),Z7291,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z4688,Z519,Z519⟩,⟨(R u96 Z1546 96),Z5375,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),(R Z6845 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,(R Z7415 u77 77),Z3147,Z3147⟩⟩,⟨⟨(R Z720 u77 77),Z4933,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1734 u33 33),Z5658,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2404 48),(R Z7000 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7593 u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3619,(R Z7724 u89 89),(R Z189 u66 66)⟩,⟨(R Z1195 u85 85),Z5139,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2007,(R (R Z6188 u21 21) u85 85),Z2007,Z2007⟩,⟨Z2780,(R Z7199 u77 77),Z2780,Z2780⟩⟩,⟨⟨Z400,Z3863,Z400,Z400⟩,⟨(R Z1408 u89 89),Z5247,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2172,Z6748,Z2172,Z2172⟩,⟨(R Z2996 u114 114),Z7330,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z560,Z4760,Z560,Z560⟩,⟨(R u32 Z1579 32),Z5417,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,(R Z6890 u89 89),Z2305,Z2305⟩,⟨Z3184,(R (R Z7437 u77 77) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R Z773 u77 77),Z5000,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1817,Z5712,Z1817,Z1817⟩,⟨(R u112 Z2436 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7624,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R (R (R Z7638 u21 21) u85 85) u89 89),(R u1 Z5 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5014,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1824,Z5729,Z1824,Z1824⟩,⟨(R u48 Z2463 48),Z7066,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R Z7738 u98 98),(R u1 Z195 1)⟩,⟨(R Z1200 u85 85),Z5144,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2016,Z6214,Z2016,Z2016⟩,⟨(R Z2786 u114 114),(R Z7221 u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z406,Z3870,Z406,Z406⟩,⟨(R u32 Z1414 32),Z5253,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2187 u98 98),(R Z6758 u116 116),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3006,(R (R Z7336 u21 21) u85 85),Z3006,Z3006⟩⟩,⟨⟨Z565,Z4773,Z565,Z565⟩,⟨(R u96 Z1600 96),Z5497,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,(R Z6902 u77 77),Z2313,Z2313⟩,⟨Z3201,(R (R Z7442 u77 77) u89 89),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R (R Z7655 u21 21) u85 85),(R u1 Z42 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5052,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5771,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2512 113),(R (R Z7110 u21 21) u85 85),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3699,(R Z7762 u98 98),Z276⟩,⟨(R u96 Z1241 96),Z5170,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2829,(R (R Z7242 u89 89) u116 116),Z2829,Z2829⟩⟩,⟨⟨Z466,Z3886,Z466,Z466⟩,⟨(R u96 Z1456 96),Z5271,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2218,(R Z6784 u77 77),Z2218,Z2218⟩,⟨Z3049,(R Z7353 u98 98),Z3049,Z3049⟩⟩,⟨⟨Z621,Z4861,Z621,Z621⟩,⟨(R u32 Z1640 32),Z5596,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R Z2345 u77 77),(R Z6960 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3251,(R Z7469 u77 77),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3527,(R (R Z7680 u21 21) u85 85),(R u65 Z118 65)⟩,⟨(R u82 Z1016 82),Z5074,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1946,Z5835,Z1946,Z1946⟩,⟨(R Z2626 u116 116),Z7153,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z321,Z3756,(R Z7822 u116 116),Z321⟩,⟨(R Z1333 u18 18),Z5192,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6602,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2869,Z7267,Z2869,Z2869⟩⟩,⟨⟨Z498,Z4248,Z498,Z498⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨Z2239,(R (R Z6826 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3115,(R Z7384 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z676,Z4922,Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5634,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2377 112),(R Z6985 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,(R (R Z7575 u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3572,(R (R Z7699 u89 89) u116 116),Z160⟩,⟨(R u82 Z1140 82),Z5110,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1987,Z6036,Z1987,Z1987⟩,⟨(R Z2731 u85 85),(R Z7182 u116 116),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z354,Z3832,Z354,Z354⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2145,Z6732,Z2145,Z2145⟩,⟨Z2959,(R Z7300 u77 77),Z2959,Z2959⟩⟩,⟨⟨Z531,Z4737,Z531,Z531⟩,⟨(R u96 Z1557 96),Z5391,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z6864,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3156,(R (R (R (R Z7424 u21 21) u77 77) u85 85) u98 98),Z3156,Z3156⟩⟩,⟨⟨Z736,Z4940,Z736,Z736⟩,⟨(R (R Z1789 u33 33) u51 51),Z5671,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2409 48),(R Z7026 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z7607,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3433,(R (R (R Z7642 u21 21) u85 85) u89 89),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5029,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1851,Z5736,Z1851,Z1851⟩,⟨(R u112 Z2473 112),(R Z7073 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3663,(R Z7747 u98 98),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z5149,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,(R Z6270 u116 116),Z2021,Z2021⟩,⟨Z2807,(R (R (R Z7228 u21 21) u85 85) u98 98),Z2807,Z2807⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1425 32),Z5259,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2193,(R Z6768 u89 89),Z2193,Z2193⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7340 u21 21) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z591,Z4780,Z591,Z591⟩,⟨(R u96 Z1604 96),Z5537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2318,Z6909,Z2318,Z2318⟩,⟨Z3208,(R (R Z7446 u77 77) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R (R Z7665 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z969,Z5060,Z969,Z969⟩,⟨Z1911,Z5784,Z1911,Z1911⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7115 u21 21) u85 85),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨Z293,Z3706,(R Z7767 u98 98),Z293⟩,⟨(R u96 Z1247 96),Z5174,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2834,(R Z7247 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,⟨Z1472,Z5275,Z1472,Z1472⟩,⟨Z2226,(R Z6790 u77 77),Z2226,Z2226⟩,⟨Z3075,(R Z7358 u98 98),Z3075,Z3075⟩⟩,⟨⟨Z631,Z4885,Z631,Z631⟩,⟨(R u96 Z1645 96),Z5605,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2349 48),Z6969,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3261,(R (R Z7475 u77 77) u116 116),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,(R (R Z7684 u21 21) u85 85),(R u65 Z128 65)⟩,⟨(R u82 Z1027 82),Z5081,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1954,Z5844,Z1954,Z1954⟩,⟨(R u50 Z2642 50),(R Z7160 u116 116),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z333,Z3761,(R Z7835 u116 116),Z333⟩,⟨(R u82 Z1351 82),Z5197,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2112,(R Z6670 u116 116),Z2112,Z2112⟩,⟨Z2890,(R Z7279 u116 116),Z2890,Z2890⟩⟩,⟨⟨(R Z507 u66 66),Z4536,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1523 32),Z5331,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R (R Z6833 u89 89) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,Z7388,Z3132,Z3132⟩⟩,⟨⟨Z680,Z4926,Z680,Z680⟩,⟨Z1725,Z5644,Z1725,Z1725⟩,⟨(R u112 Z2387 112),(R Z6993 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7579 u89 89),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z173,Z3595,(R Z7715 u89 89),Z173⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨Z1995,(R Z6064 u98 98),Z1995,Z1995⟩,⟨Z2749,(R (R (R Z7190 u21 21) u77 77) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z372,Z3856,Z372,Z372⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨Z2159,(R Z6738 u98 98),Z2159,Z2159⟩,⟨Z2979,(R Z7305 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z538,Z4745,Z538,Z538⟩,⟨(R u96 Z1561 96),Z5397,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),(R Z6872 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3165,Z3165⟩⟩,⟨⟨Z740,Z4960,Z740,Z740⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨(R u112 Z2429 112),(R Z7042 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3375,(R Z7612 u116 116),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5034,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5745,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2478 112),(R Z7078 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,(R Z7752 u98 98),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),Z5153,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6290,Z2028,Z2028⟩,⟨Z2818,(R (R Z7233 u21 21) u85 85),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z423 1),Z3878,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1432 32),Z5263,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,Z6772,Z2204,Z2204⟩,⟨Z3032,(R Z7344 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z599,Z4793,Z599,Z599⟩,⟨(R u96 Z1608 96),Z5544,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,(R (R Z6920 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3223,(R (R Z7450 u77 77) u98 98),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R (R Z7670 u21 21) u85 85),(R u1 Z100 1)⟩,⟨(R Z983 u81 81),Z5065,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1920,Z5818,Z1920,Z1920⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7122 u89 89) u116 116),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨(R Z298 u66 66),Z3713,Z7800,(R Z298 u66 66)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5179,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2838,(R (R Z7251 u98 98) u116 116),Z2838,Z2838⟩⟩,⟨⟨Z483,Z4172,Z483,Z483⟩,⟨Z1482,Z5287,Z1482,Z1482⟩,⟨Z2230,Z6816,Z2230,Z2230⟩,⟨(R Z3099 u116 116),Z7363,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z637,Z4904,Z637,Z637⟩,⟨(R u96 Z1649 96),Z5614,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7481 u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R (R Z7689 u89 89) u98 98),Z141⟩,⟨(R (R Z1116 u18 18) u21 21),Z5091,(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨Z1966,Z5858,Z1966,Z1966⟩,⟨Z2647,Z7165,Z2647,Z2647⟩⟩,⟨⟨Z346,Z3820,(R Z7840 u116 116),Z346⟩,⟨Z1362,Z5202,Z1362,Z1362⟩,⟨Z2131,Z6714,Z2131,Z2131⟩,⟨(R u113 Z2924 113),Z7285,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R u32 Z1533 32),Z5361,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R (R Z6842 u98 98) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3143,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3143,Z3143⟩⟩,⟨⟨Z716,Z4930,Z716,Z716⟩,⟨(R u50 Z1729 50),Z5650,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2401,(R Z6997 u98 98),Z2401,Z2401⟩,⟨Z3328,(R Z7589 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z186,Z3616,(R (R Z7721 u89 89) u116 116),Z186⟩,⟨Z1191,Z5133,Z1191,Z1191⟩,⟨Z2002,(R Z6146 u116 116),Z2002,Z2002⟩,⟨Z2774,(R (R Z7196 u77 77) u116 116),Z2774,Z2774⟩⟩,⟨⟨Z379,Z3860,Z379,Z379⟩,⟨Z1405,Z5242,Z1405,Z1405⟩,⟨Z2166,Z6743,Z2166,Z2166⟩,⟨Z2991,Z7323,Z2991,Z2991⟩⟩,⟨⟨Z550,Z4754,Z550,Z550⟩,⟨(R u32 Z1575 32),Z5406,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2302,Z6885,Z2302,Z2302⟩,⟨Z3180,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z768,Z4974,Z768,Z768⟩,⟨Z1813,Z5697,Z1813,Z1813⟩,⟨(R u112 Z2433 112),Z7052,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R Z7619 u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3447,(R (R (R Z7650 u21 21) u85 85) u98 98),(R u1 Z36 1)⟩,⟨Z936,Z5040,Z936,Z936⟩,⟨Z1871,Z5761,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z7100,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z262,Z3680,(R (R Z7757 u98 98) u116 116),Z262⟩,⟨(R u96 Z1232 96),Z5163,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6446,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2822,(R (R Z7237 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1446 96),Z5267,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2210,(R Z6780 u77 77),Z2210,Z2210⟩,⟨Z3042,(R Z7349 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z614,Z4834,Z614,Z614⟩,⟨(R u32 Z1631 32),Z5582,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2338,(R Z6926 u116 116),Z2338,Z2338⟩,⟨Z3236,(R Z7457 u77 77),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3509,(R (R (R Z7676 u21 21) u85 85) u116 116),(R u1 Z104 1)⟩,⟨Z989,Z5069,Z989,Z989⟩,⟨Z1930,Z5822,Z1930,Z1930⟩,⟨(R u113 Z2614 113),(R Z7134 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z3721,Z7809,Z309⟩,⟨Z1313,Z5184,Z1313,Z1313⟩,⟨Z2079,(R Z6557 u98 98),Z2079,Z2079⟩,⟨Z2859,(R Z7255 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z491,Z4220,Z491,Z491⟩,⟨(R (R Z1515 u77 77) u89 89),Z5298,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2235,(R (R Z6822 u21 21) u85 85),Z2235,Z2235⟩,⟨(R Z3104 u116 116),Z7378,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z641,Z4914,Z641,Z641⟩,⟨(R u96 Z1653 96),Z5628,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2363 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z154,Z3564,(R (R Z7693 u89 89) u98 98),Z154⟩,⟨(R u82 Z1133 82),Z5100,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1976 u98 98),Z5887,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2713 113),(R Z7177 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z350,Z3825,Z7844,Z350⟩,⟨Z1374,Z5211,Z1374,Z1374⟩,⟨Z2136,(R Z6720 u89 89),Z2136,Z2136⟩,⟨(R u113 Z2936 113),(R Z7294 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z522,Z4692,Z522,Z522⟩,⟨(R u96 Z1547 96),Z5376,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),(R Z6846 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3152,(R Z7416 u77 77),Z3152,Z3152⟩⟩,⟨⟨(R Z721 u77 77),Z4934,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨(R u48 Z2405 48),Z7013,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7594 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3620,(R Z7725 u89 89),(R Z190 u66 66)⟩,⟨(R Z1196 u85 85),Z5140,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2009,(R Z6190 u89 89),Z2009,Z2009⟩,⟨(R Z2781 u114 114),(R Z7200 u77 77),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z401,Z3864,Z401,Z401⟩,⟨(R Z1409 u89 89),Z5248,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2178,(R (R Z6752 u21 21) u85 85),Z2178,Z2178⟩,⟨(R Z2997 u114 114),Z7331,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z561,Z4761,Z561,Z561⟩,⟨(R u32 Z1580 32),Z5459,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,(R Z6891 u98 98),Z2308,Z2308⟩,⟨Z3189,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R Z774 u77 77),Z5001,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R Z7057 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3412,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R (R (R Z7639 u21 21) u85 85) u89 89),(R u1 Z8 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5015,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z5730,Z1828,Z1828⟩,⟨(R u48 Z2466 48),(R Z7069 u77 77),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u1 Z199 1),Z3649,(R Z7741 u98 98),(R u1 Z199 1)⟩,⟨Z1201,Z5145,Z1201,Z1201⟩,⟨Z2018,Z6221,Z2018,Z2018⟩,⟨Z2787,Z7224,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z3871,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 Z1419 32),Z5255,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u98 98),(R Z6764 u77 77),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3009,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z567,Z4774,Z567,Z567⟩,⟨(R u96 Z1601 96),Z5521,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z6904,Z2314,Z2314⟩,⟨Z3205,(R (R Z7443 u77 77) u89 89),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R (R (R Z7661 u21 21) u85 85) u116 116),(R u1 Z44 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5057,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1899,Z5772,Z1899,Z1899⟩,⟨(R u113 Z2513 113),(R (R Z7111 u21 21) u85 85),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3701,(R Z7763 u98 98),Z281⟩,⟨(R u96 Z1242 96),Z5171,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R (R (R Z6455 u21 21) u85 85) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2830,(R Z7244 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z471,Z4056,Z471,Z471⟩,⟨(R u96 Z1457 96),Z5272,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2219,(R Z6786 u77 77),Z2219,Z2219⟩,⟨Z3051,(R Z7355 u98 98),Z3051,Z3051⟩⟩,⟨⟨Z622,Z4862,Z622,Z622⟩,⟨(R u32 Z1642 32),Z5600,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2346 u77 77),(R Z6961 u98 98),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3252,(R Z7471 u77 77),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,(R (R Z7681 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u82 Z1017 82),Z5077,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1948,Z5839,Z1948,Z1948⟩,⟨(R u50 Z2639 50),Z7155,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z322,Z3758,Z7825,Z322⟩,⟨(R u82 Z1347 82),Z5193,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6606 u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2870,(R Z7272 u116 116),Z2870,Z2870⟩⟩,⟨⟨Z501,Z4288,Z501,Z501⟩,⟨(R u32 Z1520 32),Z5306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2240,(R (R Z6827 u21 21) u85 85),Z2240,Z2240⟩,⟨Z3121,(R Z7385 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z677,Z4923,Z677,Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5635,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2378 112),(R (R Z6986 u89 89) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,(R (R Z7576 u21 21) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3574,(R (R Z7706 u89 89) u116 116),Z161⟩,⟨(R Z1145 u85 85),Z5113,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1989,(R (R Z6054 u21 21) u85 85),Z1989,Z1989⟩,⟨Z2734,Z7186,Z2734,Z2734⟩⟩,⟨⟨Z359,Z3852,Z359,Z359⟩,⟨Z1381,Z5225,Z1381,Z1381⟩,⟨Z2146,Z6735,Z2146,Z2146⟩,⟨Z2962,(R (R Z7301 u77 77) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z533,Z4741,Z533,Z533⟩,⟨(R u96 Z1558 96),Z5393,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R Z6869 u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3157,(R (R (R Z7425 u21 21) u77 77) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z737,Z4944,Z737,Z737⟩,⟨(R (R Z1791 u33 33) u51 51),Z5680,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2410 48),Z7028,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3355,Z7609,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,(R (R (R Z7643 u21 21) u85 85) u98 98),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5030,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨(R u112 Z2474 112),(R Z7074 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3665,(R (R Z7748 u98 98) u116 116),(R u1 Z212 1)⟩,⟨(R u32 Z1215 32),Z5150,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,(R Z6272 u116 116),Z2022,Z2022⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7230 u21 21) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z417 1),Z3875,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1426 32),Z5260,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z6769 u98 98),Z2200,Z2200⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7341 u21 21) u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z593,Z4785,Z593,Z593⟩,⟨(R u96 Z1605 96),Z5540,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2319,Z6912,Z2319,Z2319⟩,⟨Z3210,(R (R (R Z7447 u77 77) u98 98) u116 116),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R (R Z7666 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z970,Z5061,Z970,Z970⟩,⟨Z1913,Z5786,Z1913,Z1913⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7116 u21 21) u85 85),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨(R Z294 u66 66),Z3707,Z7779,(R Z294 u66 66)⟩,⟨Z1255,Z5176,Z1255,Z1255⟩,⟨(R u112 Z2065 112),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2835,(R Z7248 u98 98),Z2835,Z2835⟩⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,⟨Z1473,Z5276,Z1473,Z1473⟩,⟨Z2227,(R (R Z6806 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3077,(R Z7359 u98 98),Z3077,Z3077⟩⟩,⟨⟨Z632,Z4888,Z632,Z632⟩,⟨(R u96 Z1646 96),Z5606,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3262,(R (R Z7476 u77 77) u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,(R (R Z7685 u21 21) u85 85),(R u65 Z129 65)⟩,⟨(R u82 Z1029 82),Z5082,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1958,Z5845,Z1958,Z1958⟩,⟨(R u50 Z2643 50),(R Z7161 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z340,Z3762,(R Z7836 u116 116),Z340⟩,⟨(R u82 Z1353 82),Z5198,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2121,Z6686,Z2121,Z2121⟩,⟨(R Z2891 u116 116),(R Z7281 u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z509 u66 66),Z4568,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1530 32),Z5333,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6835 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3133,Z7389,Z3133,Z3133⟩⟩,⟨⟨Z681,Z4927,Z681,Z681⟩,⟨(R u50 Z1726 50),Z5645,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2388 112),(R Z6994 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R (R Z7582 u89 89) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z177,Z3613,(R (R Z7718 u89 89) u116 116),Z177⟩,⟨Z1173,Z5130,Z1173,Z1173⟩,⟨Z1996,Z6098,Z1996,Z1996⟩,⟨Z2750,(R (R Z7191 u77 77) u89 89),Z2750,Z2750⟩⟩,⟨⟨Z375,Z3857,Z375,Z375⟩,⟨Z1396,Z5237,Z1396,Z1396⟩,⟨Z2161,Z6740,Z2161,Z2161⟩,⟨Z2984,(R (R Z7320 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z542,Z4749,Z542,Z542⟩,⟨Z1572,Z5401,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6874,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3167,(R (R (R Z7430 u21 21) u77 77) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z747,Z4968,Z747,Z747⟩,⟨Z1800,Z5688,Z1800,Z1800⟩,⟨(R u112 Z2430 112),(R Z7043 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z7613,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3443,(R (R (R Z7647 u21 21) u85 85) u98 98),(R u65 Z30 65)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5035,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5746,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),(R Z7080 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3672,(R Z7753 u98 98),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1221 32),Z5155,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,(R (R Z6310 u77 77) u98 98),Z2030,Z2030⟩,⟨Z2819,(R (R Z7234 u21 21) u85 85),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1440 96),Z5264,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R Z6773 u116 116),Z2205,Z2205⟩,⟨Z3033,(R Z7345 u89 89),Z3033,Z3033⟩⟩,⟨⟨Z600,Z4797,Z600,Z600⟩,⟨Z1624,Z5547,Z1624,Z1624⟩,⟨Z2332,(R Z6921 u89 89),Z2332,Z2332⟩,⟨Z3233,(R (R Z7451 u77 77) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R (R (R Z7673 u21 21) u85 85) u116 116),(R u1 Z101 1)⟩,⟨(R Z985 u81 81),Z5066,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1922,Z5819,Z1922,Z1922⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7130 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨(R Z299 u66 66),Z3715,(R Z7803 u116 116),(R Z299 u66 66)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5181,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R (R Z6510 u89 89) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2839,(R Z7252 u98 98),Z2839,Z2839⟩⟩,⟨⟨Z484,Z4188,Z484,Z484⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨Z2231,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2231,Z2231⟩,⟨(R Z3100 u116 116),(R Z7364 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z638,Z4909,Z638,Z638⟩,⟨(R u96 Z1650 96),Z5622,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2360 48),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7483 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z146,Z3560,(R (R Z7690 u89 89) u98 98),Z146⟩,⟨(R Z1119 u21 21),Z5094,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1970,Z5862,Z1970,Z1970⟩,⟨Z2648,(R Z7173 u77 77),Z2648,Z2648⟩⟩,⟨⟨Z347,Z3821,(R Z7841 u116 116),Z347⟩,⟨Z1363,Z5203,Z1363,Z1363⟩,⟨Z2133,Z6715,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7286,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z517,Z4652,Z517,Z517⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R Z6843 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3144,(R (R Z7412 u77 77) u89 89),Z3144,Z3144⟩⟩,⟨⟨(R Z718 u77 77),Z4931,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u50 Z1731 50),Z5655,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u48 Z2402 48),(R Z6998 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7590 u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z187,Z3617,(R (R Z7722 u89 89) u116 116),Z187⟩,⟨Z1192,Z5136,Z1192,Z1192⟩,⟨Z2004,Z6162,Z2004,Z2004⟩,⟨Z2775,(R Z7197 u77 77),Z2775,Z2775⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1406,Z5244,Z1406,Z1406⟩,⟨Z2168,Z6745,Z2168,Z2168⟩,⟨(R Z2993 u114 114),Z7325,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z557,Z4757,Z557,Z557⟩,⟨(R u32 Z1576 32),Z5407,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,(R Z6886 u77 77),Z2303,Z2303⟩,⟨Z3181,(R (R (R Z7434 u77 77) u89 89) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R Z771 u77 77),Z4992,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1814,Z5700,Z1814,Z1814⟩,⟨(R u112 Z2434 112),(R Z7053 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R Z7621 u116 116),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3449,(R (R (R Z7651 u21 21) u85 85) u98 98),(R u1 Z37 1)⟩,⟨Z941,Z5043,Z941,Z941⟩,⟨Z1873,Z5764,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R Z7101 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z263,Z3682,(R (R Z7758 u98 98) u116 116),Z263⟩,⟨(R u96 Z1235 96),Z5166,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,(R (R Z7238 u89 89) u98 98),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1450 96),Z5268,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2212,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2212,Z2212⟩,⟨Z3043,(R Z7350 u89 89),Z3043,Z3043⟩⟩,⟨⟨Z616,Z4842,Z616,Z616⟩,⟨(R u32 Z1635 32),Z5590,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2342,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2342,Z2342⟩,⟨Z3248,(R Z7459 u77 77),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R (R (R Z7677 u21 21) u85 85) u116 116),(R u65 Z115 65)⟩,⟨Z999,Z5070,Z999,Z999⟩,⟨Z1931,Z5829,Z1931,Z1931⟩,⟨(R u113 Z2615 113),(R Z7136 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z310,Z3724,Z7816,Z310⟩,⟨Z1317,Z5185,Z1317,Z1317⟩,⟨Z2083,(R Z6558 u98 98),Z2083,Z2083⟩,⟨Z2864,(R Z7256 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z492,Z4228,Z492,Z492⟩,⟨(R (R Z1516 u77 77) u85 85),Z5301,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2236,(R (R (R Z6823 u21 21) u85 85) u116 116),Z2236,Z2236⟩,⟨Z3105,Z7380,Z3105,Z3105⟩⟩,⟨⟨Z643,Z4915,Z643,Z643⟩,⟨(R u96 Z1654 96),Z5629,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7571 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z156,Z3566,(R (R Z7694 u89 89) u98 98),Z156⟩,⟨(R u82 Z1134 82),Z5104,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1977,Z5951,Z1977,Z1977⟩,⟨(R u113 Z2718 113),(R Z7178 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z351,Z3829,Z7847,Z351⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨Z2141,(R Z6721 u98 98),Z2141,Z2141⟩,⟨(R Z2942 u89 89),(R (R (R Z7295 u21 21) u77 77) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z524,Z4732,Z524,Z524⟩,⟨(R u96 Z1548 96),Z5378,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z6847 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3153,(R (R Z7417 u77 77) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z723,Z4935,Z723,Z723⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨(R u48 Z2406 48),Z7019,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R Z7595 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3641,(R Z7727 u89 89),(R Z191 u66 66)⟩,⟨(R Z1197 u85 85),Z5141,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2010,(R Z6193 u98 98),Z2010,Z2010⟩,⟨(R Z2782 u114 114),(R Z7201 u77 77),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R Z1410 u89 89),Z5249,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2183 u98 98),(R Z6753 u89 89),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2998 u114 114),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z562,Z4763,Z562,Z562⟩,⟨(R u32 Z1581 32),Z5462,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,⟨Z3190,(R (R Z7439 u77 77) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z775,Z5004,Z775,Z775⟩,⟨Z1820,Z5725,Z1820,Z1820⟩,⟨(R u48 Z2457 48),(R Z7058 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3417,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29908 ok29908)
