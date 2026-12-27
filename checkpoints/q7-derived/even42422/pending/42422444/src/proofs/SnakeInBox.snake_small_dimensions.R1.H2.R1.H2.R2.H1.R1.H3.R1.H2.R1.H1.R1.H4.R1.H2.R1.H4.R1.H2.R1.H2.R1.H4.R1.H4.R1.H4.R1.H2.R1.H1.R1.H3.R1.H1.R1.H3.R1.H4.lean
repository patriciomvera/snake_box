import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25986 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 9371846788543219826704) (lf 1204357) (lf 1204357)) (node (lf 100067236446375) (lf 9372062994310682837068) (lf 100067236446375) (lf 100067236446375)) (node (lf 130306155323595) (lf 1125974681820938248) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192107241) (lf 1044926379994726438) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828892453707908) (lf 7896044218846057807900) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686377) (lf 909815644810723340) (lf 16174686377) (lf 16174686377)) (node (lf 14698586259) (lf 1044912087149379596) (lf 14698586259) (lf 14698586259)) (node (lf 114852675792889672121417788) (lf 1071964470836232242) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6641530511650192507012) (lf 9371729708147047514152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 137451705696443) (lf 1157516374034399258) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846119067) (lf 891794094777843732) (lf 16846119067) (lf 16846119067)) (lf 3408159)) (node (node (lf 85837127663781805736280084) (lf 9372026949020989390894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125984563269) (lf 1157552660737228868) (lf 178125984563269) (lf 178125984563269)) (node (lf 1958121) (lf 1125984577425588250) (lf 1958121) (lf 1958121)) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 7379508360984463310872) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034123428) (lf 9372063014101892137072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 6051171644292049518604) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 9224254833649393369126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 113261375783055) (lf 9372080982320913285148) (lf 113261375783055) (lf 113261375783055)) (node (lf 103366442524820) (lf 1157516373229092878) (lf 103366442524820) (lf 103366442524820)) (node (lf 14832803989) (lf 7305604285601620901902) (lf 14832803989) (lf 14832803989)) (node (lf 140204578693311) (lf 127551134302258) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 118208171548823) (lf 9371864816135868874792) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 1125988427864424474) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 7305649325995941199894) (lf 14832804045) (lf 14832804045)) (lf 3522857)) (node (node (lf 52228882882575) (lf 9371783759039157452854) (lf 52228882882575) (lf 52228882882575)) (node (lf 179226167328839) (lf 141300801110090) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621357445551554600) (lf 9076689881661633511450) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3482023))) (node (node (node (lf 900812294652559497) (lf 7379409283991684235292) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 846773498580074636) (lf 1157516372826439688) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405532717255) (lf 747674507313201164) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 108856349179946) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697059469) (lf 7379517371482252951582) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107989974287311014) (lf 1157515274120101908) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430036119) (lf 1071934784022134798) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 1126007667170377796) (lf 3449251) (lf 3449251))) (node (node (lf 7969822190145161576596) (lf 9371873825534146887724) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819325087) (lf 1157536166049300518) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 1107967979624480790) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 1318945) (lf 9371846811632964010042) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 1157560360137310318) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399271468) (lf 882795691481841700) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 9371720694350722990108) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 1125988426656464904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448785) (lf 909804095509250060) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 1107996566926999594) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801187861) (lf 8043708244528061857822) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 88520752709654) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 675621310784782356) (lf 1794139) (lf 1794139)) (node (lf 3293461) (lf 1108016358136643694) (lf 3293461) (lf 3293461))) (node (node (lf 102814874558611) (lf 9371783754641110941742) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564833) (lf 10805477418) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 9076536759274302636058) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539273)) (node (node (lf 99517145063557) (lf 9372062984415078187066) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663051) (lf 7453160220494521352200) (lf 1663051) (lf 1663051)) (node (lf 1648379043718479918) (lf 8560172045895129923620) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6862900443329807499280)))) (node (node (node (node (lf 11074084997) (lf 5829873772398985314328) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 9150666037728258162766) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 74774575726600) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107209818288) (lf 891803990382493734) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3154255887) (lf 9297996768450533867548) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 88520082227212) (lf 1482805) (lf 1482805)) (node (lf 14631469202) (lf 9224479999337111142412) (lf 14631469202) (lf 14631469202)) (node (lf 1153060609606779068) (lf 909835981346619442) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7822230220957885309060) (lf 7896026211044618059816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124077) (lf 141297579343898) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 891794097865015316) (lf 6241869901) (lf 6241869901)) (lf 3260709)) (node (node (lf 121506572230797) (lf 8043618184630142189620) (lf 121506572230797) (lf 121506572230797)) (node (lf 112713432342661) (lf 1107993271278157892) (lf 112713432342661) (lf 112713432342661)) (node (lf 2023663) (lf 1044919782925025306) (lf 2023663) (lf 2023663)) (lf 3178857))) (node (node (node (lf 84122371432581) (lf 7822320290746845429784) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 88520216551438) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 52232104534031) (lf 6051225687487578062860) (lf 52232104534031) (lf 52232104534031)) (node (lf 8121147447) (lf 9076707902657212792870) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 7895963155152276619294) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 141296774037518) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 7231862345302922264590) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105473) (lf 1108016358136594482) (lf 2105473) (lf 2105473))) (node (node (lf 819742003801809042) (lf 9150666016837537234984) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12684992669) (lf 1157536165915082788) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 82466727870486) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 86441664369572614550798358) (lf 9371864823832450269238) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14430101703) (lf 1157555961688080488) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803273) (lf 1044919783730774042) (lf 136905372803273) (lf 136905372803273)) (lf 3375481))) (node (node (node (lf 614413) (lf 7895918118056491204636) (lf 614413) (lf 614413)) (node (lf 1433647) (lf 882794046778015752) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 9076545758776975998988) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955258445950812216) (lf 130849266090026) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7674638256168252850312) (lf 7527109338470707314718) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 141297176625172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401625) (lf 8560172033800502018062) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 1107994367904088134) (lf 3383707) (lf 3383707))) (node (node (lf 2080612379) (lf 6863008546213539004462) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 141298385190950) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 7453376400973216923670) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 270353) (lf 8855364999165921312826) (lf 270353) (lf 270353)) (node (lf 128107132035269) (lf 141304022384756) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 90167738449956) (lf 139104127393965) (lf 139104127393965)) (lf 3359103))) (node (node (node (lf 112709673787525) (lf 8043564128240474112028) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703085) (lf 1157506477490077708) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 76973598982156) (lf 14027448525) (lf 14027448525)) (node (lf 139654890217658) (lf 127551134302250) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 99516071190675) (lf 8043744273325080887326) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1157533965952270358) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 7231817312605183361044) (lf 67626072629275) (lf 67626072629275)) (lf 3375385)) (node (node (lf 981871590655615122) (lf 9371846805035894243374) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548449) (lf 141304022384682) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 7305658335394219212826) (lf 2105567) (lf 2105567)) (lf 3359055)) (node (node (lf 98967590576260) (lf 8855365006862502707272) (lf 98967590576260) (lf 98967590576260)) (node (lf 13826097355) (lf 9224065665972369047560) (lf 13826097355) (lf 13826097355)) (node (lf 132507191861423) (lf 891802893958037540) (lf 132507191861423) (lf 132507191861423)) (lf 7379454313390888255504)))) (node (node (node (node (lf 13221601413) (lf 6198817661073102192664) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 9372081009808703979598) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 8560172030501967134728) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007733) (lf 1071947978161668134) (lf 1007733) (lf 1007733))) (node (node (lf 3154370575) (lf 9371864809538799108124) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 1157562552583929868) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 666610817961197582) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827243729007) (lf 1126008766681628722) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 47832447000599) (lf 7379535391378320605224) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 909815645750247450) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 6125012669280108625942) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 1302559) (lf 9372026952319524274228) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 1157552660871446598) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2023591) (lf 1107970178647736346) (lf 2023591) (lf 2023591)) (lf 3244397))) (node (node (node (lf 92919001391241) (lf 9372026936926361485336) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964965) (lf 725156514947497992) (lf 59926403964965) (lf 59926403964965)) (node (lf 61029271330831) (lf 7305604284502109274124) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826975031351) (lf 9076843010646034153510) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 44531361898505) (lf 6715398556030482104350) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 1157555955648282638) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 78068681359374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056881) (lf 1126035154961088562) (lf 1056881) (lf 1056881))) (node (node (lf 963870386419851410) (lf 9372062974519473537064) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341807) (lf 141298250973220) (lf 4228341807) (lf 4228341807)) (node (lf 8523604059) (lf 1044917583901704214) (lf 8523604059) (lf 8523604059)) (lf 3424565)) (node (node (lf 122606218076303) (lf 9371909859828724056118) (lf 122606218076303) (lf 122606218076303)) (node (lf 40136939708425) (lf 1157562558757945448) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621220008) (lf 9076870025646728658970) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473785))) (node (node (node (lf 352283) (lf 9297870667660967264284) (lf 352283) (lf 352283)) (node (lf 61026049810471) (lf 1157552656710696968) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 909804095509184524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058410315055288) (lf 909834881834975274) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220755) (lf 8043618172535514284062) (lf 1220755) (lf 1220755)) (node (lf 3825541145) (lf 1044923634168954900) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 9076707889463073259534) (lf 5973286937) (lf 5973286937)) (node (lf 3326217) (lf 1071967769774112842) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 9150404811357684154414) (lf 50031738724379) (lf 50031738724379)) (node (lf 1056831) (lf 17247387690) (lf 1056831) (lf 1056831)) (node (lf 778333) (lf 1107967979625021462) (lf 778333) (lf 778333)) (lf 3211591)) (node (node (lf 1319057) (lf 8043744288718243676218) (lf 1319057) (lf 1319057)) (node (lf 128106595131529) (lf 630578717441228808) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554371571884) (lf 891802890870865956) (lf 138554371571884) (lf 138554371571884)) (lf 3539327))) (node (node (node (lf 95118293049477) (lf 6863008536317934354460) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 738678858970333196) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9076680866765797359628) (lf 14027432137) (lf 14027432137)) (node (lf 2072701) (lf 1126029657402867754) (lf 2072701) (lf 2072701))) (node (node (lf 117110136283283) (lf 9371927861033094037534) (lf 117110136283283) (lf 117110136283283)) (node (lf 67624193450011) (lf 1157554856673509398) (lf 67624193450011) (lf 67624193450011)) (node (lf 16846135515) (lf 81367216242708) (lf 16846135515) (lf 16846135515)) (lf 3490073)) (node (node (lf 1286173) (lf 9298086850338686091310) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 141303082745906) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 9076545766473557393434) (lf 2105565) (lf 2105565)) (lf 3424599)) (node (node (lf 1324087980348211239) (lf 9298239987019668127816) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59928551710789) (lf 747672307753074696) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773255855) (lf 1044925281288912932) (lf 140203773255855) (lf 140203773255855)) (lf 7379508356586416799760)))) (node (node (node (node (lf 7231862348606289805445) (lf 6715371531134182948888) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 9372081014206750490710) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 909801899304763400) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007667) (lf 7453367402570055188518) (lf 1007667) (lf 1007667))) (node (node (lf 113810124972175) (lf 9150566931048665137180) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716973625493) (lf 725164211931660302) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 6051225688587089690638) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711704186634747966) (lf 1107996566926999602) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 87421443301523) (lf 9371783751342576058408) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107741) (lf 1157555956453589018) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 7305604289999667413014) (lf 14832853205) (lf 14832853205)) (lf 3326247)) (node (node (lf 34636696870927) (lf 7896044233139708969014) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 1157562556476244038) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 9076680874462378754074) (lf 66528037642313) (lf 66528037642313)) (lf 3375473))) (node (node (node (lf 756688309946753156) (lf 6420178592157042720796) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 90673421238059478307602444) (lf 725160912994074632) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 9224065668171392303116) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775308983) (lf 1071947978564812838) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82209907429036952849072140) (lf 8043564129339985739806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642742935) (lf 725162013311025172) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038151) (lf 1125977980355821582) (lf 14967038151) (lf 14967038151)) (node (lf 2105585) (lf 9076707919149887209540) (lf 2105585) (lf 2105585))) (node (node (lf 84628054252200188107210760) (lf 8043618180232095678508) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 141298384650278) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 882787994900512790) (lf 8523604047) (lf 8523604047)) (lf 3408193)) (node (node (lf 8191075032088930599054) (lf 9372080996614564446262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 1157560360003092588) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129722466349) (lf 747687701452734500) (lf 62129722466349) (lf 62129722466349)) (lf 3219847))) (node (node (node (lf 3020038157) (lf 8043537106642709839900) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176731410598) (lf 88519813791752) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092016033906830) (lf 1107962482066276364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523849851) (lf 108859436351530) (lf 8523849851) (lf 8523849851))) (node (node (lf 1220629) (lf 9371783745845017919518) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 1157560354097512468) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1071934784425279502) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 9224480033421971603530) (lf 3457297) (lf 3457297))) (node (node (lf 6107389979) (lf 8043618181331607306286) (lf 6107389979) (lf 6107389979)) (node (lf 96718788214909369626001440) (lf 141300800765994) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 7231862351899992031258) (lf 761937) (lf 761937)) (lf 3342663)) (node (node (lf 160532187643941) (lf 9371927876426256826426) (lf 160532187643941) (lf 160532187643941)) (node (lf 8560226109437932765320) (lf 666607514460258312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 1107975676205875236) (lf 69826572574767) (lf 69826572574767)) (lf 6862891436130552741904))) (node (node (node (lf 774704907479523460) (lf 7379535384781250838556) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686313) (lf 141296639754252) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 8560199054298754662412) (lf 16174948497) (lf 16174948497)) (node (lf 68727732019293) (lf 137447141703722) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 117108257235077) (lf 7379481348182792060968) (lf 117108257235077) (lf 117108257235077)) (node (lf 67623924883483) (lf 1157560354231730198) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967070875) (lf 1071938082556952596) (lf 14967070875) (lf 14967070875)) (lf 3440925)) (node (node (lf 33537051025421) (lf 9298140893534214635566) (lf 33537051025421) (lf 33537051025421)) (node (lf 9445588753034933305504) (lf 141304022384690) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 1044919782924959770) (lf 1777825) (lf 1777825)) (lf 3318163)) (node (node (lf 100617059377319) (lf 9372081006510169096264) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344237589254090412032012) (lf 74770146476040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111225898279995991999184944) (lf 91262820892710) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 9297996761853464100880))))) (node (node (node (node (node (lf 1196164) (lf 9371864802941729341456) (lf 1196164) (lf 1196164)) (node (lf 1384489) (lf 9372081008709192351820) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 909801896485994504) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057660081) (lf 1071947978161602598) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046286980976582788) (lf 8043618171436002656284) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686353) (lf 1157552656979132428) (lf 16174686353) (lf 16174686353)) (node (lf 14698602643) (lf 9076842996352382992396) (lf 14698602643) (lf 14698602643)) (node (lf 114852675792886373586534460) (lf 107759924707378) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7822230220957885309074) (lf 7379508369780556333096) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004373065261210) (lf 88521021145114) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407790235) (lf 909808493555761172) (lf 138003407790235) (lf 138003407790235)) (lf 3440927)) (node (node (lf 85837127663781805736280076) (lf 9372062977818008420398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521434181) (lf 1157554859760517188) (lf 178126521434181) (lf 178126521434181)) (node (lf 2023657) (lf 882790193923768346) (lf 2023657) (lf 2023657)) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 7379517368183718068248) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 9372081028500401651824) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197556295) (lf 8559928838321111941132) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528305913909) (lf 891803993469665318) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 6715371534432717832222) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101167217803412) (lf 88520215838734) (lf 101167217803412) (lf 101167217803412)) (node (lf 14295802005) (lf 8559982882616152113166) (lf 14295802005) (lf 14295802005)) (node (lf 9445881521099733975230) (lf 1108013059601662002) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782161559) (lf 8855364989270316662824) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 1157562553523453978) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 7453223278585886048278) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 52231030431767) (lf 8855337975369133785142) (lf 52231030431767) (lf 52231030431767)) (node (lf 118211393167559) (lf 1157560357721391178) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598065704) (lf 8560199061995336056858) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506545))) (node (node (node (lf 122893) (lf 7526983236581629083676) (lf 122893) (lf 122893)) (node (lf 1062952877965025444) (lf 88519813185544) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 113813078204559) (lf 7453232280287582666764) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144050661371592886) (lf 111055640870954) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 114910844559503) (lf 8043600158137004769310) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 747686058761961492) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16577650839) (lf 78073110609934) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 8560199086184591867974) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576584) (lf 9372026947921477763116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 1157552658723962918) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 7453367393773962166294) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 270367) (lf 8043699252721969889338) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 1126030759531855982) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091597) (lf 891802890870800420) (lf 139104396091597) (lf 139104396091597)) (lf 3473789))) (node (node (node (lf 42334217707533) (lf 6715398554930970476572) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 725157614727577612) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1044912086343630860) (lf 7583965257) (lf 7583965257)) (node (lf 8255135803) (lf 1126010965704917034) (lf 8255135803) (lf 8255135803))) (node (node (lf 1243039680132481045) (lf 8855364983772758523934) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416524441) (lf 141297310842902) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 675621311321653268) (lf 67626206978075) (lf 67626206978075)) (node (lf 3277079) (lf 1126030756914561134) (lf 3277079) (lf 3277079))) (node (node (lf 120407060603027) (lf 7600959373956556062766) (lf 120407060603027) (lf 120407060603027)) (node (lf 2105535) (lf 17247928362) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 9224110711864247484442) (lf 1827037) (lf 1827037)) (lf 3391821)) (node (node (lf 98967590600869) (lf 9372080998813587701818) (lf 98967590600869) (lf 98967590600869)) (node (lf 120410416455883) (lf 693629112224530440) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 882795694703280164) (lf 16175194287) (lf 16175194287)) (lf 7379409277394614468624)))) (node (node (node (node (lf 13221568645) (lf 6862891440528599253016) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 9298239990318203011150) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629963) (lf 1107960283043086344) (lf 130306960629963) (lf 130306960629963)) (node (lf 9445818464106941382832) (lf 909818389160411174) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 25840603766799) (lf 9371783744745506291740) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 141296640360460) (lf 29140480991253) (lf 29140480991253)) (node (lf 14631485586) (lf 666610813532012558) (lf 14631485586) (lf 14631485586)) (node (lf 9445872513899808129212) (lf 1071965570347876402) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237015) (lf 8855256902879259574312) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 882794047985975322) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 8560199058696801173524) (lf 8389369947) (lf 8389369947)) (lf 3309861)) (node (node (lf 8117414157133615939732) (lf 9371864822732938641460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111478853765) (lf 1157560357318737988) (lf 117111478853765) (lf 117111478853765)) (node (lf 1958087) (lf 1062934181702942746) (lf 1958087) (lf 1958087)) (lf 3211625))) (node (node (node (lf 110510650499205) (lf 7896107267041817853976) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342104577880981547) (lf 141302814277665) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 61028197556239) (lf 693631311247785996) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511255) (lf 9224281855247157641254) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 26939175854093) (lf 8043537107742221467678) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680279) (lf 1157536164438687758) (lf 34638307680279) (lf 34638307680279)) (node (lf 65427317907479) (lf 7305649321597894688782) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056895) (lf 1126030756914511922) (lf 1056895) (lf 1056895))) (node (node (lf 963857191877664914) (lf 9298239969427482083368) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091053) (lf 1157552658589745188) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 882787994900447254) (lf 16980353181) (lf 16980353181)) (lf 3277107)) (node (node (lf 86441664369572614550798350) (lf 8855364996966898057270) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661570236615) (lf 141302814376040) (lf 117661570236615) (lf 117661570236615)) (node (lf 136905372803241) (lf 9076843004048964386842) (lf 136905372803241) (lf 136905372803241)) (lf 3408249))) (node (node (node (lf 221199) (lf 8043492070646436053020) (lf 221199) (lf 221199)) (node (lf 26941189349415) (lf 1157532865501102088) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532684431) (lf 76969169731596) (lf 131405532684431) (lf 131405532684431)) (node (lf 113643749955258445145505848) (lf 7785037866) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252833928) (lf 7600896314765679738910) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 141297176690708) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 9076680867865308987406) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 1126008766682005574) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 7600878309163263246382) (lf 32437673631771) (lf 32437673631771)) (node (lf 516157) (lf 1157560355305472038) (lf 516157) (lf 516157)) (node (lf 17114587343) (lf 8560199059796312801302) (lf 17114587343) (lf 17114587343)) (lf 3293509)) (node (node (lf 1319071) (lf 9298086856935755857978) (lf 1319071) (lf 1319071)) (node (lf 114912455598217) (lf 1157562559697469558) (lf 114912455598217) (lf 114912455598217)) (node (lf 138554573168844) (lf 1107975676205809700) (lf 138554573168844) (lf 138554573168844)) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 6862999529118679597084) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 725162012774154252) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 1107962482066341900) (lf 14027448521) (lf 14027448521)) (node (lf 1144052860663316666) (lf 1108013059601661994) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 117108257235091) (lf 8855419026968287068190) (lf 117108257235091) (lf 117108257235091)) (node (lf 67624059232283) (lf 1157536164975558678) (lf 67624059232283) (lf 67624059232283)) (node (lf 104576584825608357357895706) (lf 7305604288900155785236) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3408153)) (node (node (lf 981886983952629915) (lf 8043708253324154880046) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105533) (lf 107762944606258) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 8560036932408750424090) (lf 1826977) (lf 1826977)) (lf 3391829)) (node (node (lf 1368103) (lf 9150512912042392404040) (lf 1368103) (lf 1368103)) (node (lf 14631403723) (lf 7231862342004387381256) (lf 14631403723) (lf 14631403723)) (node (lf 17114718415) (lf 909817292467552292) (lf 17114718415) (lf 17114718415)) (lf 7379472327789397770256)))) (node (node (node (node (lf 11074183301) (lf 6862900447727854010392) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 9372026969911710318676) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912724033677) (lf 7453376393276635529224) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 91267250143270) (lf 958515) (lf 958515))) (node (node (lf 5301854223) (lf 8043708243428550230044) (lf 5301854223) (lf 5301854223)) (node (lf 93091568025198314593337380) (lf 725160913396727822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045589) (lf 675618012249899022) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827243728991) (lf 1044946171204288562) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 47832447049751) (lf 8043618178033072422952) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 1157536165243994138) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 693636808805924886) (lf 8389369933) (lf 8389369933)) (lf 3227943)) (node (node (lf 17044242358287) (lf 9372080995515052818484) (lf 17044242358287) (lf 17044242358287)) (node (lf 112163609419908) (lf 1157554859894734918) (lf 112163609419908) (lf 112163609419908)) (node (lf 1630375) (lf 1125984577425653786) (lf 1630375) (lf 1630375)) (lf 3211631))) (node (node (node (lf 110511187435657) (lf 9372080980121890029592) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 1157502079175065608) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 7453178237092054122508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204444672215) (lf 9224416963235979001894) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44533509398537) (lf 6862972508620426952734) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633258007) (lf 141296774578190) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564384967) (lf 1044913185855193102) (lf 14564384967) (lf 14564384967)) (node (lf 2105599) (lf 891820486144081988) (lf 2105599) (lf 2105599))) (node (node (lf 1253401) (lf 9372080988917983051816) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 1157560355171254308) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 1071939182068580374) (lf 6376087583) (lf 6376087583)) (lf 3359031)) (node (node (lf 105014031999119) (lf 9150666024534118629430) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259986953) (lf 1157555961956515948) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1107970178648277018) (lf 1941613) (lf 1941613)) (lf 3506553))) (node (node (node (lf 614427) (lf 9371657643955939688476) (lf 614427) (lf 614427)) (node (lf 61026049810447) (lf 1157554855733985288) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781587041621250719886) (lf 1044912086343565324) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445854497302006923448) (lf 107759924707370) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10403111059) (lf 8855274911780210950174) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 1157552657516003348) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 8707908115977032499214) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 9076870052035007725642) (lf 3375377) (lf 3375377))) (node (node (lf 3959676955) (lf 9371765740242601426990) (lf 3959676955) (lf 3959676955)) (node (lf 499769) (lf 141300398063658) (lf 499769) (lf 499769)) (node (lf 778329) (lf 1125982378402938902) (lf 778329) (lf 778329)) (lf 3227975)) (node (node (lf 1351717) (lf 8855419042361449857082) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 630578717978099720) (lf 128107668906121) (lf 128107668906121)) (node (lf 1135039063399170220) (lf 909817289648783396) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 7379382255796850196496))) (node (node (node (lf 112710479093893) (lf 7379517370382741323804) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702697) (lf 1157515273583230988) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9224254819355742208012) (lf 16174948557) (lf 16174948557)) (node (lf 68727732084845) (lf 130849669234730) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86321931657349) (lf 9372026940224896368670) (lf 86321931657349) (lf 86321931657349)) (node (lf 32439015923739) (lf 1157555956185153558) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 882786895388819476) (lf 138003542139083) (lf 138003542139083)) (lf 3522841)) (node (node (lf 15944730714125) (lf 9371873826633658515502) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 141303216980018) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 84665751126042) (lf 1810593) (lf 1810593)) (lf 3539287)) (node (node (lf 161631296618535) (lf 9372026963314640552008) (lf 161631296618535) (lf 161631296618535)) (node (lf 42336231399437) (lf 747672308289945608) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788145326) (lf 1071946879053185060) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 7379517363785671557136)))) (node (node (node (node (lf 1122313) (lf 7379454317788934766616) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 9372026973210245202010) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 9076707886164538376200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389599349) (lf 8560172046994641551398) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198828687) (lf 9298140883638609985564) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996881045) (lf 1157509776159227918) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368581) (lf 693632410759413774) (lf 14564368581) (lf 14564368581)) (node (lf 115457138711704186634616894) (lf 1126010965704917042) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100615582834835) (lf 7600959370658021179432) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685107381) (lf 88521021751322) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 8559982887014198624278) (lf 14832853197) (lf 14832853197)) (lf 3424553)) (node (node (lf 52228882915343) (lf 8043618185729653817398) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 1044946175029739594) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66528037642281) (lf 9224254827052323602458) (lf 66528037642281) (lf 66528037642281)) (lf 3408241))) (node (node (node (lf 900803498022609028) (lf 6641539521041959993372) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577765) (lf 1157506477221642248) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 7305649320498383061004) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114783959) (lf 1107976775718043686) (lf 17114783959) (lf 17114783959))) (node (node (lf 82209907429036952849072136) (lf 7379508364282998194206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322647) (lf 1157507577538592788) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716439) (lf 891790796242960398) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 9224434994127162933316) (lf 3318163) (lf 3318163))) (node (node (lf 84628054252200188107194376) (lf 7600977387255553949740) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 882796797234806822) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 909809593067388950) (lf 6375989279) (lf 6375989279)) (lf 3440961)) (node (node (lf 8191210140627843104918) (lf 8043681238323460374586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 1126029660020228204) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792233005) (lf 7231871364596804927524) (lf 68726792233005) (lf 68726792233005)) (lf 3375485))) (node (node (node (lf 5167521805) (lf 6862963500321660567580) (lf 5167521805) (lf 5167521805)) (node (lf 1071953480082833550) (lf 141296371925000) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7583965263) (lf 1125976880844193804) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 1126008766681628714) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 8043681222930297585694) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 738678859641421846) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1107963581578510350) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 1108013059601760360) (lf 3490065) (lf 3490065))) (node (node (lf 87421711769747) (lf 8855274920576303972398) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564861) (lf 141302814277674) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 7305649328194964455450) (lf 729169) (lf 729169)) (lf 3424585)) (node (node (lf 160532187676709) (lf 9150666026733141884986) (lf 160532187676709) (lf 160532187676709)) (node (lf 8560262138234951729288) (lf 7453151213295266594824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 1125990074983792676) (lf 62129856700463) (lf 62129856700463)) (lf 7379400270195359711248))) (node (node (node (lf 918820095555379332) (lf 7527109337371195686940) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686289) (lf 88520081686540) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 909804098328018956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727732019261) (lf 1126035154961088554) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 117110136316053) (lf 7600842277067709333544) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001394393243) (lf 1125988427595989014) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003676356811) (lf 81371645427732) (lf 138003676356811) (lf 138003676356811)) (lf 3473693)) (node (node (lf 51129237069837) (lf 9371927869829187059758) (lf 51129237069837) (lf 51129237069837)) (node (lf 1613893) (lf 891820489163980868) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 1071941381091835930) (lf 2105553) (lf 2105553)) (lf 3375457)) (node (node (lf 11745435815) (lf 9371900864724097204300) (lf 11745435815) (lf 11745435815)) (node (lf 100344827939109294114947084) (lf 909801896485928968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279995991998988336) (lf 882796790993469478) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7822320286348798918672))))) (node (node (node (node (node (lf 9463472261) (lf 9372026932528314974224) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 9298140911126400680014) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 1044909887320375304) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445818464107210014928) (lf 91267250077734) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171471) (lf 8855274910680699322396) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 1157554856002420748) (lf 32439284441139) (lf 32439284441139)) (node (lf 14631485652) (lf 9076861010750892507148) (lf 14631485652) (lf 14631485652)) (node (lf 139105067180253) (lf 1107993268392067122) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7822230218758660702340) (lf 6863008542915004121128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004373065261210) (lf 141297579278362) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 7453367392674450538516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178789)) (node (node (lf 85837127663781805736230924) (lf 9372080992216517935150) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521466949) (lf 1157555959272161348) (lf 178126521466949) (lf 178126521466949)) (node (lf 1908935) (lf 891797393312727066) (lf 1908935) (lf 1908935)) (lf 3514795))) (node (node (node (lf 1188989886728896521) (lf 9371765728147973521432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8560118005452542083208) (lf 9372081032898448162936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435743043599) (lf 8781289767206029213708) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 9076689888258703278118) (lf 2023543) (lf 2023543))) (node (node (lf 113261375897743) (lf 6862945487022662680606) (lf 113261375897743) (lf 113261375897743)) (node (lf 103366241058964) (lf 141296773971982) (lf 103366241058964) (lf 103366241058964)) (node (lf 990910679573102740) (lf 693632415725469710) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 9445881521099197104318) (lf 1126029657402867762) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100615985488019) (lf 9150512894450206359592) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 141298250367012) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 738672810045767702) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 86440483642843358226989070) (lf 9150485880549023481910) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 13893181639) (lf 1157562556744679498) (lf 13893181639) (lf 13893181639)) (node (lf 16175145129) (lf 909811794909413402) (lf 16175145129) (lf 16175145129)) (lf 3539313))) (node (node (node (lf 221197) (lf 7600770212876601507868) (lf 221197) (lf 221197)) (node (lf 1062952877965025420) (lf 88519813251080) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609439694991) (lf 8707610877302113878028) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528440393833) (lf 127550328553514) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6493974569610265067656) (lf 9371765731446508404766) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107986675685179542) (lf 1157516373631746068) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061472918) (lf 1107963581577969678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 909835984165224518) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161560200) (lf 9372080991117006307372) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325175) (lf 1157554857747251238) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 882787998121885718) (lf 14967038159) (lf 14967038159)) (lf 3178821)) (node (node (lf 270365) (lf 9371864826031473524794) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 1157562559160598638) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 909817289648717860) (lf 139104396091565) (lf 139104396091565)) (lf 3506557))) (node (node (node (lf 42334217805837) (lf 6862972507520915324956) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 1157503178955145228) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1062926485121548300) (lf 5436416017) (lf 5436416017)) (node (lf 140204578660539) (lf 1062977062656868394) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1243039680132513813) (lf 9371873817837565493278) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16711622825) (lf 88520752775190) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 7453160227091591118868) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 1126035154961088628) (lf 3293463) (lf 3293463))) (node (node (lf 120407194820755) (lf 8855337970971087274030) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548473) (lf 141303753916458) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 747682203357724698) (lf 1827033) (lf 1827033)) (lf 3457357)) (node (node (lf 94569275629700) (lf 7600977402648716738632) (lf 94569275629700) (lf 94569275629700)) (node (lf 119860593524939) (lf 693629112761401352) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735759) (lf 9224254832549881741348) (lf 140203907735759) (lf 140203907735759)) (lf 7895918111459421437968)))) (node (node (node (node (lf 10000375941) (lf 7379400274593406222360) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 9372026966613175435342) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 121509793849485) (lf 1125974681821003784) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818463007429755056) (lf 1044926379994791974) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 43432789811215) (lf 8043681221830785957916) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 1107974028415385612) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 7231790287708884205582) (lf 1744981) (lf 1744981)) (node (lf 1153060608667254972) (lf 108859436351538) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 30238650343447) (lf 9150404808059149271080) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 891801247240732698) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 909808496374530068) (lf 6241869853) (lf 6241869853)) (lf 3326245)) (node (node (lf 8117414157133615939724) (lf 8855364995867386429492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 1157562556342026308) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958055) (lf 1071941381091901466) (lf 1958055) (lf 1958055)) (lf 3309929))) (node (node (node (lf 92919001325701) (lf 8043681219631762702360) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 141303082745889) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 693631311784656908) (lf 52232104501263) (lf 52232104501263)) (node (lf 69827109511223) (lf 8707908129171172032550) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44531361898509) (lf 6862963501421172195358) (lf 44531361898509) (lf 44531361898509)) (node (lf 65425170161715) (lf 1157552657113350158) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426780905495) (lf 747675606824828942) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056893) (lf 135247850012722) (lf 1056893) (lf 1056893))) (node (node (lf 963870386017198226) (lf 9372026945722454507560) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091037) (lf 1157554857613033508) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 891795194289405974) (lf 6376087639) (lf 6376087639)) (lf 3309875)) (node (node (lf 86441664369572614550765582) (lf 9371873831031705026614) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 1157560359734657128) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 9224416956638909235226) (lf 132506789159081) (lf 132506789159081)) (lf 3424633))) (node (node (node (lf 352271) (lf 8855148809891132719132) (lf 352271) (lf 352271)) (node (lf 61026184060967) (lf 1157533965012746248) (lf 61026184060967) (lf 61026184060967)) (node (lf 131406606491791) (lf 882782497342308364) (lf 131406606491791) (lf 131406606491791)) (node (lf 113643749955257345633878072) (lf 135247849472042) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10134659219) (lf 7822257243650597011486) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 909815645347594260) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 8560199055398266290190) (lf 5973385241) (lf 5973385241)) (node (lf 3211529) (lf 1044946172009840714) (lf 3211529) (lf 3211529))) (node (node (lf 50029859676187) (lf 7896026214343152943150) (lf 50029859676187) (lf 50029859676187)) (node (lf 516153) (lf 1157562554328760358) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 909809595886157846) (lf 14966972575) (lf 14966972575)) (lf 3342661)) (node (node (lf 1319069) (lf 9371873833230728282170) (lf 1319069) (lf 1319069)) (node (lf 128107668906181) (lf 5239505895649074839560) (lf 128107668906181) (lf 128107668906181)) (node (lf 138554573168812) (lf 1125990074983727140) (lf 138554573168812) (lf 138554573168812)) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 7379508363183486566428) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 1157507577001721868) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 1125976880844259340) (lf 16174948559) (lf 16174948559)) (node (lf 138555311210682) (lf 1126027458379579434) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 99516339626131) (lf 9150566932148176764958) (lf 99516339626131) (lf 99516339626131)) (node (lf 67624193450035) (lf 1157552657650221078) (lf 67624193450035) (lf 67624193450035)) (node (lf 12765696388745191309338) (lf 7305649324896429572116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3424537)) (node (node (lf 981886983818403986) (lf 8855364992568851546158) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515697) (lf 141300800766002) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 8781397861293667696666) (lf 1810649) (lf 1810649)) (lf 3424597)) (node (node (lf 30239724216359) (lf 9371873840927309676616) (lf 30239724216359) (lf 30239724216359)) (node (lf 14631420107) (lf 7305649318299359805448) (lf 14631420107) (lf 14631420107)) (node (lf 17114718383) (lf 9076707901557701165092) (lf 17114718383) (lf 17114718383)) (lf 9371720687753653223440)))) (node (node (node (node (lf 13221666949) (lf 7379409281792660979736) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 9372081013107238862932) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 8560181037701221892104) (lf 130306960629957) (lf 130306960629957)) (node (lf 1007735) (lf 1107976775717503014) (lf 1007735) (lf 1007735))) (node (node (lf 5301985295) (lf 8043744272225569259548) (lf 5301985295) (lf 5301985295)) (node (lf 93091568025198314593337364) (lf 1157506477624295438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7231799294908138962958) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827243663423) (lf 1071967769371164722) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1252047979033067543) (lf 8855274917277769089064) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094009373) (lf 1157552657918656538) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 693636809342795798) (lf 6241755165) (lf 6241755165)) (lf 3260711)) (node (node (lf 34636696870935) (lf 7379535399074901999670) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561655931012) (lf 1157555959406379078) (lf 116561655931012) (lf 116561655931012)) (node (lf 1108016365787725990) (lf 8560172040397571784730) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3244399))) (node (node (node (lf 110512261177481) (lf 6198817663272125448220) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 725157614459142152) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 8559982881516640485388) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672183) (lf 1062940779310055462) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 82208726765350394861289480) (lf 7379481342685233922078) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 65424633159703) (lf 1157560353694859278) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577667287) (lf 78073110544398) (lf 16577667287) (lf 16577667287)) (node (lf 2105597) (lf 8560199085085080240196) (lf 2105597) (lf 2105597))) (node (node (lf 13745439023113) (lf 7600842279266732589100) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341883) (lf 91270269976614) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 82471157055510) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 122606218043535) (lf 9372026953419035902006) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259970569) (lf 129753177555052) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930637) (lf 1125984577426194458) (lf 68727060930637) (lf 68727060930637)) (lf 3539321))) (node (node (node (lf 614443) (lf 6862945485923151052828) (lf 614443) (lf 614443)) (node (lf 61026049777679) (lf 1071945231127920648) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 1071933684510441484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058409375531192) (lf 1126007667169984554) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1237139) (lf 9150422816960100646942) (lf 1237139) (lf 1237139)) (node (lf 8120639513) (lf 1157554856539291668) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9224416950041839468558) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 1107996566927343690) (lf 3408145) (lf 3408145))) (node (node (lf 6107160603) (lf 7527109347266800336942) (lf 6107160603) (lf 6107160603)) (node (lf 499761) (lf 141300532297770) (lf 499761) (lf 499761)) (node (lf 778321) (lf 738675004102967322) (lf 778321) (lf 778321)) (lf 3260743)) (node (node (lf 29140078370853) (lf 9150566947541339553850) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769540) (lf 7453115184498247565320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 1044925280483164196) (lf 1957999) (lf 1957999)) (lf 7895891089861657165840))) (node (node (node (lf 112711552835717) (lf 8043600157037493141532) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702673) (lf 747686058225090572) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 7453376395475658784780) (lf 16174948553) (lf 16174948553)) (node (lf 68727732084829) (lf 1126030756914511914) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 117108525703317) (lf 9372080983420424912926) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924949035) (lf 88520753315862) (lf 67623924949035) (lf 67623924949035)) (node (lf 14967070923) (lf 891794094777778196) (lf 14967070923) (lf 14967070923)) (lf 3375389)) (node (node (lf 33537051025429) (lf 9150548926545760272430) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105521) (lf 17247928370) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 882790193923702810) (lf 1777873) (lf 1777873)) (lf 3359067)) (node (node (lf 161631833489447) (lf 9298276015816687157320) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551710733) (lf 7231871349203642138632) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856946281) (lf 1107975676206415908) (lf 62129856946281) (lf 62129856946281)) (lf 9371765723749927010320)))) (node (node (node (node (lf 22541666230281) (lf 7895963151853741735960) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 9372081016405773746266) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132620) (lf 1125974681821544456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121131061) (lf 8781532975879558823974) (lf 8121131061) (lf 8121131061))) (node (node (lf 95668115996815) (lf 9371927859933582409756) (lf 95668115996815) (lf 95668115996815)) (node (lf 846777897163456660) (lf 738678859104550926) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368533) (lf 693632411296284686) (lf 14564368533) (lf 14564368533)) (node (lf 115457138711704186097745982) (lf 1062977062656868402) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 118207768879251) (lf 8043681228427855724584) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685107373) (lf 141297579884570) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 9076491721079005593622) (lf 16980353243) (lf 16980353243)) (lf 3457321)) (node (node (lf 52231030431771) (lf 8855274924974350483510) (lf 52231030431771) (lf 52231030431771)) (node (lf 179225630408775) (lf 1157552661139882058) (lf 179225630408775) (lf 179225630408775)) (node (lf 62129453998121) (lf 8560181047596826542106) (lf 62129453998121) (lf 62129453998121)) (lf 3441009))) (node (node (node (lf 900812294115631236) (lf 6715326497336932417564) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130304812884133) (lf 725164211529007112) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 7453223273088327909388) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114783927) (lf 1125991174495961126) (lf 17114783927) (lf 17114783927))) (node (node (lf 82209907429036952849055752) (lf 8043591150937750011934) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135801968320663) (lf 725164212334313492) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038103) (lf 909805195020877838) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 9224444001326417690692) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 9371864818334892130348) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341855) (lf 1157532867514368038) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 1044917583901769750) (lf 8523603999) (lf 8523603999)) (lf 3473729)) (node (node (lf 8191210140627843104910) (lf 8855337977568157040698) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119310502125765) (lf 1157562559026380908) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868428) (lf 747687705881919524) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3391869))) (node (node (node (lf 5167751181) (lf 8043555121041219354652) (lf 5167751181) (lf 5167751181)) (node (lf 1071961176731410574) (lf 1107974028146950152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465169) (lf 882782497342373900) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 1044946171204288554) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 8043699237328807100446) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 1157515274254319638) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 1125977980356427790) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 1126027458379677800) (lf 3522833) (lf 3522833))) (node (node (lf 102815008792731) (lf 9150422825756193669166) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564857) (lf 141303082745898) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 8560027925209495666714) (lf 1056857) (lf 1056857)) (lf 3457353)) (node (node (lf 99517413531813) (lf 9298239979323086733370) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769480) (lf 675614713715015688) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438094895) (lf 7305793448880598712356) (lf 69826438094895) (lf 69826438094895)) (lf 8043483056850111528976))) (node (node (node (lf 918828891648401540) (lf 7600896313666168111132) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686381) (lf 882794047046451212) (lf 16174686381) (lf 16174686381)) (node (lf 14698602709) (lf 9076707888363561631756) (lf 14698602709) (lf 14698602709)) (node (lf 68727329366109) (lf 891820483057057842) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670533) (lf 8855220874082240544808) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001528610971) (lf 1157562553255018518) (lf 138001528610971) (lf 138001528610971)) (node (lf 16846119115) (lf 1107966880112787476) (lf 16846119115) (lf 16846119115)) (lf 3490077)) (node (node (lf 51131384569877) (lf 9150666020136072118318) (lf 51131384569877) (lf 51131384569877)) (node (lf 46734412161093) (lf 1157533969039278148) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 84670180311066) (lf 1712289) (lf 1712289)) (lf 3408225)) (node (node (lf 12282306727) (lf 9371927886321861476428) (lf 12282306727) (lf 12282306727)) (node (lf 100344827939109294114897932) (lf 1044909887320309768) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991730552880) (lf 891803990382428198) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 7896107262643771342864))))) (node (node (node (node (node (lf 10000343173) (lf 9372080975723843518480) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 9371927887421373104206) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 1071931485487251464) (lf 130305886871749) (lf 130305886871749)) (node (lf 9445818464107210014896) (lf 882796790993535014) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080514063) (lf 9150422815860589019164) (lf 2080514063) (lf 2080514063)) (node (lf 1378133375436881971) (lf 1157555955514064908) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14363033746) (lf 1125976880844800012) (lf 14363033746) (lf 14363033746)) (node (lf 139105067180221) (lf 1126007667169984562) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7822230220957683957892) (lf 7379517376979811090472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 88521021210650) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 7453376399873705295892) (lf 6241869909) (lf 6241869909)) (lf 3195173)) (node (node (lf 86322065875085) (lf 9371765743541136310324) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 141300398456900) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908903) (lf 909811792090644506) (lf 1908903) (lf 1908903)) (lf 3539297))) (node (node (node (lf 1188989886728962057) (lf 8043618169236979400728) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8560118009301034123400) (lf 88520082333708) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61029271330891) (lf 675616912738271244) (lf 61029271330891) (lf 61029271330891)) (node (lf 8523817079) (lf 909818391979180070) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 7379454321087469649950) (lf 1187857) (lf 1187857)) (node (lf 846777897163456660) (lf 88520215904270) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 9076491716680959082510) (lf 1761367) (lf 1761367)) (node (lf 9445881518900173848766) (lf 130849669234738) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 118208171532435) (lf 9150566937645734903848) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091061) (lf 141298250432548) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 747680004871340054) (lf 16980353229) (lf 16980353229)) (lf 3457325)) (node (node (lf 86441664234464075638292494) (lf 9371846809433940754486) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 14430052551) (lf 1157554862176436328) (lf 14430052551) (lf 14430052551)) (node (lf 15638012073) (lf 8781695098869074690074) (lf 15638012073) (lf 15638012073)) (lf 3252619))) (node (node (node (lf 352269) (lf 7822131141761518780444) (lf 352269) (lf 352269)) (node (lf 8707709976289488437388) (lf 141296371384328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532717199) (lf 8781397853597086302220) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306077753) (lf 129749620244522) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7674638256168252850316) (lf 7379535385880762466334) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 88520618491924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 1125977980355887118) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 9076707920249398837318) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 7379508373079091216430) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1157555957258895398) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 9076680872263355498518) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 270361) (lf 8043708259921224646714) (lf 270361) (lf 270361)) (node (lf 128106595147913) (lf 141303753916532) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 1062939679261016100) (lf 132507057627309) (lf 132507057627309)) (lf 3539325))) (node (node (node (lf 86321394720901) (lf 7379481341585722294300) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702993) (lf 725160913262510092) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 1071933684510507020) (lf 7583965201) (lf 7583965201)) (node (lf 139654890217690) (lf 1071984262045827114) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86321931657363) (lf 8043735266125826129950) (lf 86321931657363) (lf 86321931657363)) (node (lf 9150418326558640242840) (lf 882794047717539862) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626341195803) (lf 693635709294297108) (lf 67626341195803) (lf 67626341195803)) (lf 3326231)) (node (node (lf 837756402579759250) (lf 9150485876150976970798) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1548465) (lf 137449758998570) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 747682203894595610) (lf 1827025) (lf 1827025)) (lf 3490125)) (node (node (lf 98967322140804) (lf 9371864833728054919240) (lf 98967322140804) (lf 98967322140804)) (node (lf 119860593524939) (lf 693629117190586376) (lf 119860593524939) (lf 119860593524939)) (node (lf 140203907735727) (lf 7453376408669798318116) (lf 140203907735727) (lf 140203907735727)) (lf 8043492064049366286352)))) (node (node (node (node (lf 11074117765) (lf 8043483061248158040088) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678565896) (lf 9372062995410194464846) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 130305886871693) (lf 7453367386077380771848) (lf 130305886871693) (lf 130305886871693)) (node (lf 974965) (lf 1062940778772709414) (lf 974965) (lf 974965))) (node (node (lf 43433863553039) (lf 8043699236229295472668) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412501) (lf 1125988426924900364) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 7453151216593801478158) (lf 64327672045637) (lf 64327672045637)) (node (lf 2089087) (lf 1107994367903711282) (lf 2089087) (lf 2089087))) (node (node (lf 47830836387863) (lf 9371765736944066543656) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 1157533966220705818) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9076707892761608142868) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 9150539922645040398388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 116561924391109) (lf 1157536168196784198) (lf 116561924391109) (lf 116561924391109)) (node (lf 2023623) (lf 84670180376602) (lf 2023623) (lf 2023623)) (lf 3342697))) (node (node (node (lf 110512261111941) (lf 9371864807339775852568) (lf 110512261111941) (lf 110512261111941)) (node (lf 24741897609229) (lf 10805583988) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 7231817308207136849932) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528440148023) (lf 1044926380800540710) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26939175854089) (lf 8043555122140730982430) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 1157554856136638478) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856315822102) (lf 747675611254013966) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1056889) (lf 137447141703730) (lf 1056889) (lf 1056889))) (node (node (lf 963870386419859607) (lf 9298275998224501112872) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341815) (lf 1157555957124677668) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 909809593067323414) (lf 6376087631) (lf 6376087631)) (lf 3391797)) (node (node (lf 87421577519247) (lf 9371900852629469298742) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 1126027460996972648) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 9224434971037418749978) (lf 136904835670185) (lf 136904835670185)) (lf 3449251))) (node (node (node (lf 614415) (lf 9150296715071022415900) (lf 614415) (lf 614415)) (node (lf 25841409253391) (lf 909815644542287880) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 891789696731267084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315186392) (lf 137447141163050) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10403094675) (lf 7896044219945569435678) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 1157536164841340948) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 909805197839646734) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 9076843030437243453514) (lf 3293449) (lf 3293449))) (node (node (lf 6107144219) (lf 8855256906177794457646) (lf 6107144219) (lf 6107144219)) (node (lf 516145) (lf 10804936746) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 9076707893861119770646) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 1319065) (lf 8043735281518988918842) (lf 1319065) (lf 1319065)) (node (lf 119310502109321) (lf 5682227753418909384712) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957301805228) (lf 882795691481907236) (lf 131957301805228) (lf 131957301805228)) (lf 3506559))) (node (node (node (lf 112711552868493) (lf 8043591149838238384156) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 725164211797442572) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 7453367388276404027404) (lf 14027448465) (lf 14027448465)) (node (lf 139654822838458) (lf 129750157590570) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 117108525670547) (lf 9298140884738121613342) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1062938032812687382) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853195) (lf 747678905359712276) (lf 14832853195) (lf 14832853195)) (lf 3473689)) (node (node (lf 981886983952621714) (lf 9150512897748741242926) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515681) (lf 141302814277682) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 747682208323780634) (lf 1810641) (lf 1810641)) (lf 3359063)) (node (node (lf 1324087980348211239) (lf 9150566955237920948296) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1679437) (lf 7453223270889304653832) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 9224281854147646013476) (lf 16040714415) (lf 16040714415)) (lf 7379481334988652527632)))) (node (node (node (node (lf 13221798021) (lf 8043492068447412797464) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 9372026971011221946454) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 8560199052099731406856) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 1125991174495420454) (lf 974899) (lf 974899))) (node (node (lf 43433863667727) (lf 8855419025868775440412) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 1157507577135939598) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262711230484) (lf 7453160223793056235534) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 115457138711704186634747998) (lf 111058459639858) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1252047979033116695) (lf 9150422822457658785832) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107757) (lf 1062938033081122842) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 7231817313704694988822) (lf 8389369885) (lf 8389369885)) (lf 3309863)) (node (node (lf 52228882915351) (lf 7600896327959819272246) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561924366468) (lf 141300532674630) (lf 116561924366468) (lf 116561924366468)) (node (lf 1908841) (lf 882790197145141274) (lf 1908841) (lf 1908841)) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 6346391615862070296604) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238059478307651596) (lf 1157503178686709768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300615) (lf 9076491715581447454732) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130743) (lf 9076861025044543668262) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907356971112272592904) (lf 7600842271570151194654) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 1157562552718147598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 1107963581577904142) (lf 14564384919) (lf 14564384919)) (node (lf 2105593) (lf 909834884653596740) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107210772) (lf 9371765739143089799212) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309023) (lf 141298384584742) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1107967979624415254) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 7010483411371519295630) (lf 9372062982216054931510) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 99135754527527676485877768) (lf 141303082811500) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930605) (lf 9224480007033692536858) (lf 68727060930605) (lf 68727060930605)) (lf 3187075))) (node (node (node (lf 1155085) (lf 7379454319987958022172) (lf 1155085) (lf 1155085)) (node (lf 855780697969049742) (lf 1157555955245629448) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092566125265038) (lf 76973598916620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056315) (lf 909835981346619434) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 9297996769550045495326) (lf 1269907) (lf 1269907)) (node (lf 12416639145) (lf 141297177231380) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 9224434964440348983310) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 1126010965705261130) (lf 3440913) (lf 3440913))) (node (node (lf 50031738740763) (lf 7600896323561772761134) (lf 50031738740763) (lf 50031738740763)) (node (lf 466993) (lf 111061479538730) (lf 466993) (lf 466993)) (node (lf 761945) (lf 738675004639838234) (lf 761945) (lf 761945)) (lf 3293511)) (node (node (lf 160531650773029) (lf 9298140900131284402234) (lf 160531650773029) (lf 160531650773029)) (node (lf 7969930299079227113608) (lf 9224002615577585745928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574799) (lf 90167738515492) (lf 69826572574799) (lf 69826572574799)) (lf 5829873768000938803216))) (node (node (node (lf 112711552966797) (lf 9371765730346996776988) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 88520081621004) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 9076689873965052117004) (lf 14027399313) (lf 14027399313)) (node (lf 68727732084797) (lf 135247850012714) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 99516071190661) (lf 6862972514117985091624) (lf 99516071190661) (lf 99516071190661)) (node (lf 67623924949019) (lf 141297311449110) (lf 67623924949019) (lf 67623924949019)) (node (lf 16846151899) (lf 909808493555695636) (lf 16846151899) (lf 16846151899)) (lf 3391773)) (node (node (lf 51129237069845) (lf 9371909855430677545006) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105505) (lf 141303753916466) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 891797393312661530) (lf 2105561) (lf 2105561)) (lf 3539291)) (node (node (lf 161631833538599) (lf 9372062992111659581512) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551661581) (lf 747672312719130632) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991999184976) (lf 1125990074984333348) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 8043618164838932889616)))) (node (node (node (node (lf 40133852274697) (lf 7379481339386699038744) (lf 40133852274697) (lf 40133852274697)) (node (lf 6789194545579406164104) (lf 9298276037806919712880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707854109071898083468) (lf 5682236762817187397644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867093) (lf 882796794214907942) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113260302041231) (lf 9372026939125384740892) (lf 113260302041231) (lf 113260302041231)) (node (lf 103366442524836) (lf 1157515273717448718) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832804037) (lf 7231817309306648477710) (lf 14832804037) (lf 14832804037)) (node (lf 140204578889967) (lf 1071984262045827122) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100615985504407) (lf 9371846801737359360040) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107357) (lf 1157560354500165658) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 7231862349700968775702) (lf 14832853149) (lf 14832853149)) (lf 3506473)) (node (node (lf 34636696838159) (lf 9150422830154240180278) (lf 34636696838159) (lf 34636696838159)) (node (lf 179226167279687) (lf 1157555959674814538) (lf 179226167279687) (lf 179226167279687)) (node (lf 66527500509225) (lf 891797396399898650) (lf 66527500509225) (lf 66527500509225)) (lf 3457393))) (node (node (node (lf 900812294652502148) (lf 6862900449926877265948) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 738678858701897736) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 747674506776330252) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204310192311) (lf 107756703334442) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724190736521) (lf 6863008537417445982238) (lf 79724190736521) (lf 79724190736521)) (node (lf 855785096552431766) (lf 738678859507204116) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16577650887) (lf 1044913185855258638) (lf 16577650887) (lf 16577650887)) (node (lf 3416479) (lf 1107993268392460356) (lf 3416479) (lf 3416479))) (node (node (lf 7969714099905612644488) (lf 8855364991469339918380) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325103) (lf 1157533967026012198) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 82471157121046) (lf 14967070935) (lf 14967070935)) (lf 3506497)) (node (node (lf 8191210140627843072142) (lf 9150485882748046737466) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 141303217029230) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639371844329504812) (lf 90163309264932) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 9297933718055750565916) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 1157560353292206088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 891789696731332620) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 111058459639850) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801155093) (lf 9371864810638310735902) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1157516373765963798) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 9224480000436622770190) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 1126029657402933356) (lf 3277077) (lf 3277077))) (node (node (lf 120407194837147) (lf 9297996778346138517550) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564849) (lf 141303216980010) (lf 1564849) (lf 1564849)) (node (lf 663585) (lf 738675009069023258) (lf 663585) (lf 663585)) (lf 3490121)) (node (node (lf 95119098552453) (lf 9372026955618059157562) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 675614714251886600) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648386740367253582) (lf 7453367401470543560740) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 9371648630159615164432))) (node (node (node (lf 918828892453732493) (lf 7822257242551085383708) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879653521) (lf 891801246301208588) (lf 11879653521) (lf 11879653521)) (node (lf 14430150803) (lf 9224281840953506480140) (lf 14430150803) (lf 14430150803)) (node (lf 114852675792889672658288700) (lf 909834881834975282) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117110136348821) (lf 9150368779262130241576) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222637210) (lf 738678859909857306) (lf 104466222637210) (lf 104466222637210)) (node (lf 14698504347) (lf 1125981278890704916) (lf 14698504347) (lf 14698504347)) (lf 3359007)) (node (node (lf 85835946946058649289785356) (lf 9298239972726016966702) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463857270853) (lf 1157536168062566468) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 1107970178647670810) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440993)) (node (node (lf 12282355879) (lf 9372026965513663807564) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 74774575661064) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279994892218925104) (lf 909818389160345638) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 8043681215233716191248))))))
set_option maxRecDepth 524288 in
private def p25986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfe35986b7136e093448782d30d721ad42e585cd134226e4354857706ee0dc44a989af06fe3ed47db864d0c42261c2af8f071ec21fd400e882501f605127b0c57b06ee0dd47b04f07947629442518f068abf1acc35c89b504da1adc4db82d3134216cc354801b041e1c6c38e86c10d861e7437785ff0abe118c233813b134e1fd401988249f6f1aa435a86b313721adc4db89a1049a243c169895306fe26bc35c89b504da172c2d9857b0aee156c26384cf0bfe26c44d3879d070e1b0438d83a7041e006c1eb4fb58d661ae44da826d0d6e26dc16986b50b9617344d085b30d5215ec1bb83750f5a1ec436086c30f3a1c742ff820f08ce006c3fa8f6180de032a4a9c61f0996143c32684971ec21eaa1bfc24d0d721ad42e583ef0b9a08b44d086b30d6e26dc4dc89af06fe2b4c2518bab170218847da838486ff1acc4d786b7136e0fbc35a89b90d72160c2d883ad070e0dfc310895286ff0dfc7918b870c222e321bfc37f1f6b1d3438681da977f3c9c0fa4b5d8e161d2e3bc874a849b1acc7da86b90d6a17341b8824d1f45254e5e38f2316b9093635986b7136e269c26786b9136a118c35a89a10b6626e4354837506c618841678bab0c9a161c2c087ad16922efc360879d0bfe093412c89529f6b169c35986b90d6a17344d086b7136e26e41b88bab0c423e8e7a5898693431acc35c89b50d6e26dc2cc89a70b36243c2cb857b0aee0dd41b889a11f3b089c2c983dc93431acc35b89b70d6a26e435c89b50b36243c1b885cd1e96261c3108b750b32269c0178fb5042a3e747918fa313413ed635986b7136e1ad44dc89870c422cc41458f0115ad3e9635a86b313721adc4db89af0c3e1ae44da8599134e166c48780371f4a3d4c0828f049f671b1c3794fb1831e21da7d7cad90c8a2b4a7d6c36b06e20a827d5c37106d60a7a7d4c51703093e8e5e48b6305ea2dd27cfc62116623e8c56b4b5d8c2a2f22596cb5d150a08bc5964f058d660dac2b88377031e21dc56b8f9f1e0a000a7d2ca8b0d663e9c43b8fa5163a05cc0688ad69f4f15c41bb836b031e033c0c64fa58d6615dc1bb837106d6034c06782a102822b5c4c380db10493e8e1458b749e0b1acc2bb837706e23c1400489af028a03744124f9f96c62a2c359837506d63e7c5984fa1848a24da7cfc241045e24da7cecf9d1f063bd27cec6b30aee15c41bb837106d63e7400480131e0a003c0a28ad7031e26bc41280dd10ed3e765a48b750d660dd41b8836b16620a7c4c3828b15ae001c52d821f040a243a7cdcb5d176609445a24f99835e05a27cbc0250d971c3c3db86ca9e471ad435986670a023c3238cc7191e460e7a7cacbc51f2718645b94f918d721ad42e54f8f8d66152c2bf4f8d8b56195242fcf8d061a0c2442f4f8d90b60c5c4444f8b8d5e131c2968560958b2b140c24f8986c615a40de4f8781fe0a827c2c5610d361f243bd40ed864a0734076816303153e0e06b80029f031cbc14b4f558d6e3d520b0c16100053dfe13882449eef077414e4f6d88d615047bb8f6d0afe0f8c26d83969efb162c2284f7b870e148420d4f79819e000a306c6b90c193dde28c851b072d2afe5608abf06f13dd639c83589ee717d42f04f6d88d63db42bf4f7189b213742434f5b9eb60d627b7c1dd04513db61de84509ed70b0c2c882be9ed31b1c3c34f6783f20afa7b2c6c10f592b162b086f70f7e1df20bfcac502fd3d8e3df87249ec31efc3b547838d8a1e0c2b04f5f870e12927aec5130b7608e41fe87290ecf1e143b34f5b8e6e1f263e587c89eb3169c1144f578b4e0f7a7a6cf4d043d3d562d7865494e709e419181dd14e329cc53883789ea709e419181dd04813d460e783410aee0de27a7c185052e1be43d787309e9707747a54f4d8b0e08a27a5c323053d3d2615081e89e8f0e1c1ef4ac58dfa0d64362873e95872b0c5628378969f2d445a783789e8b37e43098e04966b2cd459b83789e870a6410981e68a4f19b435a85270d1937b66f6860f1bd52b265638ac906f10d060e78142836f072c1a081b69e7b034479e4f418f7e1bda79fc3590f3e1e8439e4f3d8946122279dc7bf0f353ce63e5876e8f331e643b4c7cb0ed13cde2c48e9498d7319c2c48c6a8e2b1c54371c7970dc53cd635c86b50d6628442ec8a0a9e67094412a8aa482cb15a41bb836302ca3cc606a81ba9e5f15ec2b880030016245e002841e922b0dd41b580170022091a488c6b90d6e245c488859912293cb63bc87569e5719145b14f2983e60764793c7050e1d1af635e87189e4b1c641d08f238d7a1d62790c7570ef21c5a78fc00b00053c7600980029e371ae435b859d0b3e26ca386c6bd0e193c660088409072d26ae2ee85d913553c5e0318a849e2b03340014f1384aa07da788c3af07393c3e00880029e1b1ad43598ef50cd13c2e06f8ad69e13004c0834f078d721adc2bd85770b0a0f5c2d84f058aee15c4009801709493c0e1578af89e03034400147058f6e1c1277fc00d00051cae3cb872a8c6318c44c14efd8f6e1d1277dc60f177d3be630782b515ed3bde5d1860f17413bc67788bbe9de73bcc5b14b2f84622cba77ac36b06c60bfa779c60f16c91d463dc87509de3183c5e047238f4e1c8a777c4c109151c463dc87109ddb108c1d04eeb95e609445714ee988c609b42ce85fc9dcf15ec2bb83a307a9) (q (ReplayFast.packedGroup 6 0x51400588c5843a07922fcc0570d661ae44da86b7136e03ac4d38599099e118c35482d50c9a1eb43608513038e1b5c43b806b0fea09bc05e451380ae1acc35c89b50d6e26dc07589a70b32133c35a89b90d52254c46285b50fea01bc4d444278d661adc4db80eb0d6a26e44d7861f084e0e540008011002a3c12213c6b50d6626e435b89b7135e187c35c89b501d6269c2cc824d0af615c41b884271352107c02b8bb70b6e24dc03780770fea21dc4d082d3059e3e8c48744278b6a0df45c140eb849a1acc35b89b70d7226d435a89b90bf226a42da80eb135e187c5db40eb8af6109c00d857715e20f742cb80eb06f61acc35c89b50bf226a422f86b5137216d428986b7136e1aa41b8836b15aa015c1fe87630eca1afc361879b0f8617fc1aa826904da1a0c49b890f0c42261c78780f11eed2bc6075824d0d661ae44da86b5137217e44d485b5084e006c35b89b706ea0dc41df8ba70b3612ac4874ad58d6617e44d48427003615ec1bb837515a903ae35985f91352109c00d857b06ee0dd40758ad581963e843fa40eb81d6109c00d85770af60f5c35986b9136a1ad44dc85f9135216d4126837706e22b540a28825026a2bc406a84c1025903ae0068427003615dc2bd83df0b2e1acc35c89b50d6a26e42fc89a90b6a1adc4db800301d603c431089868bf309342bd85770ae217e41c3841f094a26c60688efe8bf31acc35c89b50d6e26dc2fc890f0b360b4c213801b049a1ad44dc86a90af615dc2b8837706e226bc30f84cb0a1e19343d586bf0ed626c42db89371ec21fd400e8825028a0d0406c80cd09320dec20f8ee780ea000a4d8c6b50d6626e435b89b7135e187c1268bb68bf309342fc89b1176d294e069800281d71acc35b89b70d6a26e4354800d01d6000c07880ef130e21dc16789529363093435986b7136e1ad44dc857b0aee15c430f8621135e261c1c384a5083e00344d645f9884e006c12686b30d6e26dc35c89b50d6a26e42bd85770ae216dc7e389371ec21fd42fc841f07be015c03a80770b2e21dc4d089af01d6231431084a5130e26b6078800281d7109c00d86b30d6e26dc2bb837706e2134c412814501d6000a462c6b50d6626e418c85170d7226d4233826f03921adc4db86a906ee23124d0c6b50d6626e418c85170d7226d4233826f03921adc4db86a906ee187c26588c58c9a1eac3d686bf0d821bdc36b877f030602e42b08147033602147c488c48bf31acc35c89b50d6a26e42db89371f8e109c00d86b7136e1aa42bb857106ee0dc41b5837b070e26bc30f84cb0a1e17e42cb864d0f561afc3b5849901b2051441280dd134117e6213801b0af615dc1ba83711f3912ae2c98226884f093435986b7136e1ae44da86b513720dd41b885f90b2e166c487842714a608a42db893703ba261c3108a5a884f1acc35c89b50d6e26dc2fc859b121e165c12686b513721aa47df8fbd006e00d441287f5038e134c2338fa51352144c2da8fa100ae02f436a86d70db21b6c35f86c10d861b143b186ed0f021e8c1fe83fb027215842fd837b084e26b477389b10c8612ac5dc4fa18d661ae44da86b5137216d4126837506d62a140318fa09f4b1acc35c89b50d6e26dc2fc859b121e00d43fa8037104a00bc7de8fbf049a15ec2b88fb9083e0e1c7dd8fa5126e017c43b8fc99f4e000a7ddc6b50d6626e435b89b7135e187c5454fb98d661ae44da84670d6e26dc26981c70ae20ddc1b58057017a1b5436b86d90d7e1b0436186f70dda1cf43c0813b027203640d1887717273e0c0c541a382161ad435989b90d5215a41bb83630a2e0c642b0818306b2068c0a381bb118917e612686b30d7226d435a89b90af615c42fc85b70b6a24dc4d48fc717263eec20f805700de01dc3fa8877039209bc28b8319145a1b5435f86f71f7206127e3c6b30d6e26dc2bb837706e20b541678fbd104a261c7dac145068203dc78a4b938d661adc4db89af0d6a26e430f8a5b0d661adc4db89af09961ad44dc861f0d5219343d686c10dae1ae44da85f90b6a26a42db8937049a15ec2b88fbf145a107c1e88baa945b015c03787f503923ed22fcc24d0d661adc4db86b9136a1ad44dc86a914a62e9c1e383d11f7e17e43ce86c10f5a3ef451689af0c3e132c3264a2d8d661adc4db824d14a63ef45d383c707a22e0c5c983ad091a28b42638fc5873e3f0e1c18fc19dfa1d3a7dec2d305aa243c01b8824945b09345298ba7078e0f4435986b9136a3efc2fc879d0d821eb43768a2d0d6e26dc35a89b90d5215dc2b8864d0c9618847de84a5130e04e407d88248bf3093435986b9136a1aa42bd85710ad217fc2fc845f08b6119c2ea89a9135a1fd420f80bf08ad3efe136826f121e00d43fa4fbd8216189412686b30aee15a45d383c71726131425689b09f77093435986b9136a1ad44dc8387135216d452983d1174d3ee62bb85711f6f03642524fb588ce02f27d8c26f08ce17fa783c3130d05268643b8077031d254e18c85170c9a1a0c2afc7ab06ff1efc3de424d8d721ad42e585cd134216cc35986b7136e26d44dc86a90ae20ddc1b5824d121e0b4c136837f01b2157c4a9864d0f561eb435f86c10f7a1e742ff855908ce1a0c3fa831900de3ec24a9c37f01b21ae435a85cb0d661adc4db85770ae2132c26789af1ebe269a2afc6b50d661adc4db861b1371) (ReplayFast.packedGroup 6 0x27fe59f8b5504a22e524fecb53170a094459e49fb94b60ec45c340218b3a00824c3c319030924863108f06849b24841268b7d07662e0236ac37106c62bdc5a48b75057e1b5248fc6b90d66247c2cc8986923f1ae4359891f13e5279e1ba83711edd0c5e2cd8316938b15844dac6ed0f5e1dfa361c6c30db1262e35a86b3142a15ec2bb8b8306fa27e41ea85870b06262a4d7c015072d26a609d87bf030924de1598076924309341da89208b771ae435a86b30b7624dc511498b96e22ee41b88363135d261e2cf892c923f166c48f40218042294249ec6b70d6a1acc512862f143124de2dc89448b771ae435985ba92430ec45c848df8d721adc2d886b3144220c449689f30b3e008c528489196ee3c0c5a545bb8b6a16ec4a148778c423c2a149c6b30d6a280c1498f910d7227fc43b85b70bf224f243bc2931f221adc3598a010d6a280c1b8836b053e261c5db482f87a20e4a401c3850e4b2d740ec46d5855e01da363c6c70db9144e1ba82930d663e4435a8a030d7227fc1b58247127a16dc5964317803a2942149c6b70d66280435a8a030c360a4a176c0f105410a4e35b86b314021ae44ff82931242166c49b42938a26015c0e986b30d6e280435a8a030d7227fc35482ed13ce133c2318599062e24f40ee898b0c420c4c167864d0f561afc397829313522eaa18bc2690b6e0c5c11c85ff1e761c92176c51300ae074c35986b514061ae44ff8877003600d440181c904de119c05e86d50d7e1c94176898b03ba24f42db831704710bb63598877006e20bc01a88030d6e280435a8a030c420bb243bc513001e1acc35b8a010d6a280c1b8836b10ee188430f898b13f607747c3808090ef144c007805703a61adc3598a010d6a280c2bb837706e221dc40188df1122020428b831903ba262c16789b701b2036c4da49b7838a3d3a46fc5131f221acc35a8a030d7227fc03589b690ef3e4435986b514061ae44ff887703ba26da43bc6b90d6627fc233826f0392144c02b81d30d6e280435a8a030d5215dc1bb837113160c4c16782ed105e051406c82970e5e1cc435f86c10daa1ce437c80b906b221dc7d4889090ef02143598377030e3e2446f819916390bb635b86b314020b3c35a8a0306261ae44ff826f0392144c00781d30d5215c41bb837106d60d8c2698a2d01b2036c448818b14961afc39787bd05260bb41ac873b0d821eb4324862502c2000c4e280d3050a0b0c03b42ed8d661ad450186a910ee237c0ae815f138a27f4176850b0cfd21de359833310ed292e35b86b314020b3c35a8a0306261ae44ff826f03921aa439c835902c2000c4e2815b0666237a516c6b70d66280426982cf0d6a280c18986b913fe119c13781c90a26015c0e986a90ad20ddc1b182970e5e1afc36a86eb0e7202e409b8359010a042c0cf81bf11bd144e7c8837506d6091428986b30d7227fc7c886b5140626de49e85b7176d144e35986b714021ae44ff89b70b32279c2cd8921145a200c7c886b5140615c41bb836b0c42187c4c589fb03ba078449e8513112203fc0c74a2d8af60ddc1ba8035019526de35986b714021ad4501861b126f24dc4d48b74936b051441749af934e2d124d4c37106c6161c2c18b49178e269e16089a1856201da4c3c621131524de35986b514061adc500861b175524561c0890f96ba075a43bc16113891efe37b87bf0dd520962cd8baa8feb1b0c3cf475b800a091a2fcc37506d6090a289c171045a16dc02f80831509109e35c86b717562cc410e85b0849b293452583af14a1068e32683b90f621e843ae40f586ea0dc4110822701d7002400140778d721adc35a86b30d5215dc2b889b9136a26dc07589a708c6133c2cc842701ea20940e382d500ee24dc13485b70bfe1e7436086ed0eb6068c09d85130771068e0d180570d6603d441280eb134e15ec1bb83750036007c06587f483471acc35c89b501d6269c23186b7136e166435a89b900ee24dc2db86a904d217fc3cf86c30f021cf43ce86c10dda1e6c35f87250dee09345db8621130e0c5c07a882505aa071c21384cf06e20dac11c81d3054e036407f8137034621da03bc6b30d7226d435b89b701d6269c2cc824d0d6a26e41ba836b0bf218844c38077135216d45d382430d721adc0ee85b08a270dec7db40778d661adc4db80f5104a0b540e380eb134e133c35c89b508c6144c487805700ee01bc43b87f504de28b436a86d70db21afc36086c30dee1bb439e8781034604e2487c5130d661adc4db86b5137217e4310898701ea209416a86b9136a03ac4d38599099e118c126857b0ae20dd41b5841f048e0dec0e981dd0772243c3b0826d041e1b1c39045f98d661adc4db80f5104a0b5435c89b501d6269c2cc84cf08c6093435a89b90d5215ec2b88bb70c9a16d43d889a90d861d7428983b90bf20dec20f45138d6603d441280eb134e006c00f8f610fe903d621386b30d7226d435b89b701d6269c2cc84cf049a1ad44dc86a906ea0dac4d089af122a036407d80f5130e21dc18982cf0c9a144c3d582470d7e074c7c04915849a268421385770ae20ddc1b884a50282245456ac0d5000526be21386b30d6e26dc35a89b906e20dac310898701f60a824d0c4270d661ae44da86b7136e03ac4d38599049a1ad44dc85770ae20ddc1b8836b126e16dc5d38bb70c42261c07d84a5054e))) (q (ReplayFast.packedGroup 6 0xdac1ab826b04ce24b44a181dd053a1acc35b86b914421aa408d813d01de1932057c6b30d7202ac4c887ab0e721ad45118319038a02dc35b8a210d5215ec1bb83750242048c4798077059a0cdc1ac80af023604f407d80cb14262014265826b04ce1934496894301df165c4f340af8d661ae405589910e02071405b86b7144215ec2bb837706ea0dc40a280af01de201401880c7023a16c40428ad3150605cc0d240ef816e1ae4359826b04ce24b47a98942815f1ae43598033006e2014135892c81571ce438086eb0d6a1acc35c8a230632071405b86b714421aa42bd837706ea188416780ef1062041c2a984c7099e285c4f98af70242048c4798077066e0d640d68085018e201405786b90d6615dc1b8834f04d602ac49681ad006e23cc0908340815f1acc35c86b71442041c26789f3098e285c2a986eb01de20c416787390e021ad45118319038a02dc3548a6d0242048c4798077066e0d640d6826b015e24b401b8a32820f1acc35c86b714421ad45118621016e041c545411d806200cc48f410786ee0dc435986b90d6e288437580ef106215dc08380d902820b3c35a8a230c421aa43d586490e721c0418c81c5016e15ec1ba8173024a285c090812311e601dc19b81a506b20214055811c824b1df438086b50d661ae45118517038a02dc35b8a210d5215ec1bb83750c5e01dc08f88f30a6e15840d38085015a04760638804820f1acc35b86b914420b3c35a8a230c421aa43d5864d0dd603bc4188ad7023a1ad435986b914461adc510862115ee165c35986b70d7228841448171016e15ec1bb837506e204f406680cb100a01842898107123e3c7411441078af615dc1ef8015070e041a08ec5970d661adc35c8a21059e1ad451186210632145c05b837506e229a453689b7027a074c5198229041624b2077c2cf038a134c06d8136816f1ad435986b914461adc5108057023a20c40e384d305aa02dc4c880ef055a03bc22586b30d720494479811d1062071c2b8837706d6143c0c5814702c20c4c00189df0f76058c19986c914361bfc29981a88a1f03bc35a86b30d72288c35b8a21016e2644310844b0006033457b43138d6a1acc35c8a230d6e288405b89910c420c4c22586a902c2000c4ef81631436142c32f867e81df1ad435986b914461adc51080b713221884225812511e6047441882d509a6015c354837106c6042c08680770586189432487ab0d7e1bdc14a889f1f0603ba14ac1c70a2e036c4c340ef8d661adc35c8a21023a20c416a84d30d521ad451180b713221884085812511e6043403b837106c60b0c31286490f561afc3de872f0626112c2b8837706d6062c06c8295000603bc58e8a130a1e19fc32b82f7057d1bb67d78ad6816f02dc2c386ec8e3b1e8438e4757838e26a2376c6b30d72049447986b714420474418837106d60a8443b87570dd921de2258f148ddb0dc41b182c300ee043457b8aed0c8a2be20aec7af0dd9049635c86b30d6a288c35b8a2106e20dac1b1815d0eae0b0c0928003001e003414e8f9f13211d5e2c880b68e7727ec5cb46bb801a3de20aec0b70b2201dc35986b70d72288408e883105aa134c0e380570d6a288c2b8837706e20dac3ab8003001e0034002829d1322188443b810b02ba062c156c89f0a2e036c4c387bf026d057608586b50d661ae4511836b0eae000c0068371001e0a744c883130d76001435b8a21023a20c416a84d3038e1aa42bd837706ea06bc064880502ba04dc5658a9514761bb415680af0d820a1639d835882bb1ae4359875700060dac0068371001e0a744c8811d10621ad451180db113e01c4039815d02be0a4c2e989df143619ac2dd865f050a3a9243bcaf714b604d456b475781ae15a41bb83631e61056e2b8837706d6056c0c546bb96ee1ae4359837106d6003c006829d16662b641458990857f0c0c4ef40b7816e112c56a40b788961acc35c811d10620dc41b580b700060afc15086b90d66264435a86b30d72288c35b8a210c421b5215fc6b90d6615a41bb837106c6033c15f444b8d661ae408e88310d6a288c35b8a210aee15c41b8836b001e003400884a5054e284c43b8990816f02dc56f86b90d662b8c35d8a970eae2604775844b0be51d5e1ba83630b16096235dc6b90d660dd41b18085049e095c4c040b795be1ae4359837506c602dc54b825716ea2b8a05bcadf15d204745c18249163e021435986b70d72288408e883105aa134c0e380570036001405f8139100a00e401d86ed04060eb436081f30dae1c5c05b86bb08ba1d5c1ce4b1f86c60dd412c8581163d2e0e56f86b30d7204744c08b83163e16047754b83810a1acc35b86b91442047441882d509a6071c02b801b017e04e440286ed04c61b0436b80b496eb093c4c04b53838e04ec05e8b498dda1ebc36b42bf837623cc08682bf00ed2cf650980ff13212c7e2bd857706ea0dc411383dd11bd28b62748a1a823b28b40738a4b0005046e35a86b30d72288c35b8a210c3e188450980fb1321039e35c86b30d6e288408c80e7023a046c06988f3113e285c03b86430c5e2c7c0a58ef513bd2cb61298b468e671f2c3994af18c420a844c84a4b8aee0ddc1b8800d000a0512516c37506e20dac1b18a4b1ea1039e2b8837706d6039c51680d30315292e0028003145b0ddc1b8857701a20502500c7850de1) (q (ReplayFast.packedGroup 6 0x288435485770ae215a41bb837106c6187c265811f028e06ec479814d1436141432b867f0f821b043b6849701b2037408c411f8d661adc35c8a2109961ad4511861f013202ac08583190a2e071405b86a90af615dc2b8837706e20474418814101b2060437c86fd0d821b143b687c509321a0c1bd841b05260fdc545411d8996071416a80dd01cf04ec3df81808137001c001409981ce1ae4359809909fe286a04cc6b90d660474055810b0ad214bc506836306ee14cc47981bf0d6a288c28b80e7028e0f842aa80850132201404d898104c6047c364877509da195c27080d702e205b41b58300823f02ac08586b50d661ae451183190a2e07141ba837106d60d8c36986f50176060400d81351ea220c208ec6b50d661ae4511811d13be197c08f411d823a0dac1b1830082470dc41b18f6a823f039c0a383e10d6a1acc35c8a230632145c0e286b714421aa41b8836b09d61dd436486f50f76060433f80d915e1047627086b50d66199a08cc1411061039e055810b0d721ad4359856906ee0d8c0dd88f301ce286c0a681190cce2c8a08cc6b50d661ae4511836b06c6195c32f82be81cf02ac08586b30d7215dc1bb837101ce0464418814102362c7208cc6b30d721adc51080e70d6a288c0578a130c3e2c72057c6b30d720d8c2b480ab02160ddc0dd80af11e5041e18c85170cfe157c32440e78d661ae41b185690156042c1bb81bb11e6052c4ef836b09fa0c0a057c10f08fa285a056c6b90d6600540058389071a27cc50980af020d02ae35a86b30d72288c28b80ab0d7e02b435486b714421ef408c80ad016e1ae4359837506e20dac1b182471286039c08e8a71046229e208ec0e70d661ae405b836b06ea02b41238943046608d459240e78d661ae405680ab0d7e1ef435a8a230a2e1adc51086a901cd04662d980e792423eac4c840ad8d6a1ae408c85cb0d721acc35a8a230d6e288418c80ab0d7e1ef428b86a9023216cc341861f142624844c880e7015a00242bb8571070e26b4252411981ce02b400480ab0d7e1dac35a86b30d72288c28b80b70d6e28842bd857106ea0dac08c841f06f60e1c509861f0996126406e8831006e09140f241198526047414980b706ea0dac08c8a84823b02dc35c86b306ea0dac032811c823309142dd40e7815a002405586bf0f7a1ad435986b914460c6428b80b70d6e2884354857b0ae227cc0738a130c3e1a0c2d98395083e0a4c1be8b8681df10742dd829281cf02b400486b30d7203bc08c899101b620c40738002823b09144a140e786ee0dc406c857701ce050208cc0ef01e303647d640ef815a00240e980ab0d7e1cbc35a86b30d72288c18c86b7144202c44c880ef042a08747d680f101e903be35c86b7007e247c2d880fb15a502c631082cf052d02b605586bf0dee1ad435986b91446145c0e280b70d6e28842bd837706ea032c40280ef1426046431089910162261c02f894303ba02b44f988df01f6041a056c0b70d661ae42bd837506ee032c40286b51446145c0e280ab0d7e1bdc08c86b7144218844c880b1130e018428980ef142615dc0568f4681631ae435980ef142615ec1ba8377016e032c40287630dee1ad451185170aee15c41b880d901620514252883106f60e1c149806108c204741fe41198d721acc05586bf01de284c2bd837506ee02dc06588050f7a1bdc35a8a230632145c354857706e21a0c2d9811901b2051441880db132202c405683df070e0a4c030811d8b7628cc0ee801d125902c635986b906ee0dc42bb80d9028a20c406d89910af60dd405b80cb100a27cc46f80b103ba017c4a141198d661ae42bd837506ee02dc06588050d6a288c28b81c50ae2261c0308513083e0e1c4f984a3020f1acc35c857b06ea0ddc05b80cb100a15dc1b881451476007c41840ef8d661ae42bd837506ee02dc06588050f7a1dac37b86b514460c6428b81c50d6e288435485710c3e132c34185b3015e261c24c806106f6107c28940af8d721acc2bb837706e2036406e80ae81631acc35c857b06ea0ddc05b80cb100a1ad451183190a2e07142bb8371030a28cc06c801f015f051441840ad8d661ae42bd837506ee02dc065880501561afc3b186f70d6a288c18c8517038a15c42b480ad06f60e1c149806108c2060c1fc81471e1a0f845488505145902b62bd85770b0a0f5a055c6b50d661ae45118319038a02dc35b8a210af615dc2b8837706ea1bac0558991015a20c426982d5027204dc00d80d901ba032c5098805003a007c49689f3015e074c0ee894300be1294133837b070e0a4c2308f5c815f0dc41b582a6815b15dc1bb8371015a050408d8af6815b1eac05b86b30d6e1ae451086a90af60ddc1ba80af142e131c05688050196047409e8031006624b42d882d315062b4c3258173024902b635986b70d7228840578a17098e1df438086b51446145c0e280b70d5203bc1a682d3059a24b403b8107023e04f447985370ac206b405880ad146503be3d586b30d7202ac4c886b7144202bc50b84c701de1df439c87010d6a288c18c8517038a02dc354836b06c60d647d6811b027a19243178077023e23cc29b83330ac2277c17f8147024a069c0588a32820f0ddc1b88577028a1acc35b86b91442131c3be86b51446145c0e286a9006e00b44f984650ac214dc4798119000503be35c86b306e2) (ReplayFast.packedGroup 6 0x26c04c86b50d661aa41bb857b0aee15a41ba8aad07aa2e441fb81270bfa119c22d845f100e284450180c708121142093c57b0aee00c41ea800b1756026c00d86b50d661adc512837106d61e7c3d287a10e861c840938833006e24cc169820f03a609b409e829795a60a9c148899284db0ddc2bb837107120502093c6ef0f6228ac5c886b50d661adc51286a90aee15a416a84d30c9604e431284ad02160a5a04dc0990d6a1acc136826f126600d4403403180361ad435986b7144a026435489f908c6133c04d8127106604f41f98bab155a2e44569831307721d7c3c287a307ee17f4774826f126600c440343f78d6a1acc2bd85690baa10bc22b8a1086271ad435985770ae20dec24a831287e71acc35a812710661adc35c85b1043200c440383038b0206062bd856906ea0d8c18141278136042c35a86b30d6e28944fc84cf0132118c00d86b90d52071c16a81390de21bcc3c287430f661d8432683b906f6049c2d8821d03020df635a86b30d6e28942bb857106e20dac15384a51326188c50a41278d6a1acc35b8a250d520b544fc84cf0036026c08581c702721bc43c287b30c96026423186f30e861d841db87870f460ddc2bd856906c62ab41be856107e610b425488f51422286409381bd08a2115c27f85d507d617dc2d98f2e87e72ab435a86b30af615a429d85330336284450e8b1509fe11421bec0990d6a1acc4fc846300361adc51284cf0216071c16a81390de61d0c3b083b906f61aa437887850f6619342bb8571091e28542528181800e3c5204dc6b50d6627e400d83770ad20d8c0df88f507e620cc04d8bab155a0df4576409b8d661ad41f9883313f2006c35c86b70b62086410e844b07f2026c35a86b30d6e289416a80990d5215dc2b8837106d60a9c4c983f703022b5c1bd80df06250fe635986b507e620cc2b4836306ee06fc47a89f900360fe4213444b8d6a1acc2b4836306ee06fc47a8fab01a2264c36a83f707f32b741be8a9e87ef1ad4359856906c60ddc0df88f505222aec54a837d83420df21f9c6b50d6615a41b18377037e23d40e1809913f2118c00d86b90d6e1aa42bb83710282001c1c485b104320874018880704de0fcc05d86db0f0a1e8c1fb85b31f610fde54f86b50d6617e44a28aaf04622a921f9c6b50d660dd41b1808b04ae26121c4c6b50d6615a41b18377037e23d45568aed03263de458a437d83861ad435986b7144a133c04c859908c61aa42bb85710ad20b540878a19098a189432587ad0f621ecc3d787a10f0a1dfc3ae86f10ac20ee409d849306f60d0606c8313894a2852181c45704be1ad43598a11013226142ed86b50d66284435c89850be6023c55842c38f0a1b6a15fc26f08ce02e2156c1bf034223d214bc4c5143103de35a86b306e20d8c07b4235862e24ca0d6c3f7083e280a0d1c2d305aa24cc01b88328303118c2cc84cf034503de1618181137103a607480f70005008601089f8815b1ae435a80ad0525069e04c86b50d6616dc02f88a083031ad4359893d030228620d2c0cf1e3906363c286fc8303044457c40af815e2274445815710a502be05788d9029a27620afca83162a05cc56941258056032a08fc387083d046e06a8eee81cf039c08d82f705f22d4208dcb6905e62de208cc1571645039e5828b2305ea2c22032c6b90d6a0a4c2e985bb00c902de79f85fe8163026435b86b313c2166c48c40af82a2052c47840658d660dd41b58a85048a02bc3ef80650fd902be030806310c102ae5a18bad05622dba04cc36b016e15c41bb86b30d72026444f818f0156001c7e440ab815e02dc54580ab0d661ae42bd837506ee02dc0658805015e15c41b58099113e06340c7857714b602a455980b11062007c4f980e7002a106c1eb844307da057c04f40e78d661ae405b80991f92227a058c0b70d661ae404c889f1f4e0dac2b88377031e03cc00140af86d602dc2b883770d661ae404c889f031e1ad451186b71442187c3108b3c81571acc35c857b06ea0ddc05b80cb100a02ac1b585710132227c0c78fa70006004c12040ab852602dc35c86b50d66250c2e985bb1e2d026605b86b50d661ae451186b7144215ec1bb837506e20dac1b180ab021602c40658f51100a20c404c829300c228cc00e892d151618844c88f53015b174c2dd8a8481331acc35b86b914420dd41b1836b06e202ac08580b11ea220c416a84d30af60ddc05b80cb100a026435a8a230632145c056861f0c42284c4c880af1ef627cc46f801f1466039c02f80d91eee250a056c57b016e02642b8841b015a10742d986b30d6e1ae4510837506c60dac1b880ab021602c47a8883105aa134c1bb80cb100a05c435a8a230d52296c4a98a8b026a007c00e859700be2b5c4f9892d12863dec4f3810881df048c10040b18d661ae400d8119142602c441886b51446145c18c80af0d6e288426982d501ce036c078899081cf071407340b1815e0264055810b0d6a1acc35c8a230632145c0e280b70d6e2884354857b0aee15c41bb837506e20dac0a0811b01f603644c881810df21bf436086c50e621f14058868303a616cc12380ee815f0264055810b016e1ae4359857b0aee15c42b4837706e20d8c0a381bb11e6053450d80af1062050408d84a315162e1c5d0841b07e60a4a08cc0990156042c35a86b30d72288c18c85170d6e)))) (q (q (ReplayFast.packedGroup 6 0x2641bb857b06ea0dc41b5820303ce07940d38833062e201c065806f1e1e0bb41cb41a786ee15dc1b88fb483470bcc4f141a18d6a1acc35b8a2501320dd41b882291266166c0af402b921e0e0a010c02b0b0a00820cfc6b50d660ddc2bb857106e20dac153814506fa12944c9883315ae037c50a40218d6a1acc35b8a250132067c2cd893300420dd41b8802b0b2608820cfc02102bf2eac59586b50d660dc41b5829f16de0a344c9412797562cac35a86b306e20dac14b40a98d6a1acc35b8a2509a60b541b883631432043c29b8af7026e1ba43e5876f09621894322893d15da26e42c382c680d70b4c1074021804200ce0098f008043074c01586b50d661adc512809906ee15ec1ba837106d6008440380c9018e002403589f90b32109c0548585006502a61c9806f1e9101ae35a86b30d6e289404c83c1078e00d401988251265008601586b50d661adc512809906ee15dc2b8836b00420024035818f114202a41e083c7094a00cc50a8bab15ae2a2c070859b00be264c49981dd128902a635a86b306d615c41bb8021001201ac0c788a10132029c35b8a250aee0dc44fc803b007a16640a0821d14a6057a035c01b0132119c13781c900560e6435a86b30d6e289402b80bd0dba1b643a187a10f0e1d84377806b13f2166426783b680d7006c01586b50d661adc51280990d520ddc2bb85710ad20d8c1e083c7094a285426580a900662acc5d58b870b3612444998561006e20cc56a82d5055a04e2019c6b50d661adc51280a906262e04322858f1715008601586b50d661adc51285770ae20dc41b5802100ae003c01989f900d62b5c09383bf094a060650a817d8c4600c2093c6b50d661adc51280a98b1e1bb2035c6b50d66015c01989f906ee0dc42bb81451066029c01586b7144a02642b8802f1142037450a84a5077e01ac11a40338d661ad41bb83710aee051441986b7144a026400f812714b60c4c51d40218d661ad41bb83710aee051441981d3005602642b8836b031e00cc45080dd01b628544c984a50152017c0308945140607741c389330b0a0082054c37b0d6a1acc35b8a2501320dc41b18a33024e00744fc8933070e29cc05640318542264a015c6b30d6a15ec1ba8377005603244038577006205f41ee403180621acc35a857b06ea0ddc01580c9100e1adc512809913f216640c08aad14a202a454141818d661ad42bd837506ee00ac064880702fb161c181403394d228ec0548a94806300ac35a86b306ee15a41b1803111ea06fc0de8a530d7600ca018c9b10061020e204807a80631ad435980311142015c2bd837506ee00ac06488070d6e289404c857706e20514419808306f6049c4fc83dd02fa00742d3893282fb00ac35986b50af60dd41bb80c9100e28dc526808b011a0fdc4c28a110bde295a093c4d308ce09bc0e48599003e02f41dc86dd0e861d82041c6b30d6a0ddc1b88577028a20cc2bd857107ae12944fc8a15003e037451d40338d6a1acc2bd85770022003c1eb837d0e7627e2018c6b50d6615dc2b8803100060044006807300e212941fc8944806303441bb857106d6035c0c5402f86ee15c41b580d9172500ae35a86b30d6e289404c83770af615dc2b8836b003600ac2cb85990b3627e4499809b07aa00dc01a802f1066201c0e382d509a6119c01880bd16a61b6c36e86d901b21e143a187a10e7e1e1c377813900662e4c035c0d90d6a1acc1b8836b1142037406d8a1513260e1c15381dd010500ce35a86b30ad20d8c1bb810b037e23d406c86a90ae20dac532818f033e0684450835902fa1582018c6b30d6a026435b8a25005616644fc859b126600d44038037106600bc2bd85770b2e0f5404d801b06ee15c41b58057006208540c085d5006603640c788a100be036c4a281dd132500ce02b809908ce1ad435986b7144a20cc26982d5038e1aa409d86f10f0a1e8c2fd8fc91142069c0308945140607741c38993024e28543118ad68063015c04c86b30d6a1adc512802b0b3227e42cd8933006a201c01b8833005e15ec2bb859707aa00c4019806b1f56049e0828fa7021101ae02b86b50d660dd41b583871406018c120894480671ad4359837106d62b5c1538ac113260a3456540318d6a1acc1bb857106e20dac06c818f054e228406d899280571ad435986b7144a00c40d180310136049c1e8826d0d661ad401588070392006c01987850db602ec05e81ad0f4a1d0c390879f0f421ec437886b7144a1aa40358933006e087441984d30276193406c837c835b015c04c86b50d661aa42bd85710bfa17fc1fb85b3035a2df2035c20d03d60c0a019c6b30d6a00ac4038031024e0f44136809b00361adc51280990d521c7c3d185fd0baa06040f5821912660b4c106402b8062049c1e8809b00361ad435986b7144a0ddc2bd83750056031c01a803300ae24cc41982d3038e134c1c483f3142a0fe44a2806b114203741a0813b06221bc44c987851f561c7c0e9820e87f31acc35a8a0301321ae411685b90ba6262a1f9c5770ae23c0425243898d6a1acc35b8a2509a6015c2bb857100de01b4001894511420c541a08a1501a212921a0c0dd0a221d5a136c01b0d6a1acc35b8a2501320ddc2bd85770ae20dd42ad855908ce117c4038a03018e00d4019806f00da015c4998833128a228416983150eae03741a041278062) (q (ReplayFast.packedGroup 6 0x18bc4bb442d835e0292213c37506c60f1c12c86b70d660dc41b583010582109c34880991306166c48080d701e9109e5a38b7305620bd44a443f98f721e4a1fbc37106c60b04055807687eb26744cf859b12090fce5e0825116950f6e79281f687b315dc2b480d7091605bc0d784c4878f1624189826c877f287c495859f13e10ede2bd857707aa3c7c1ee4389968a2ee41588b708627185430c8b76855b198432f8020846b15c42b4837506d60d8c1828505076e08d45b48b59160a13a41568b5f0626164c2c78259077e2d92189cb5f16b21ad4359857b0ad22d5422784230712281c32e8a04855b16241e342358ae215a4282836b06c60c1435a82ad00aa2e9458982f907b22e7411a8313043108d65cf837506c609640fd8591046a02c21eccb9f06ea0d8c2c3858304b22e8c1dfc69104310ede2b885690a0a0dac1b18305076e2da45ac8b0509d20ee45af82d307b20efc4e343d98af615a4227858f078f18545b243bf85a61acc79a865d140d0ee62c48ef2876f0dac1b18305055a01542b885690a0a2e945898b9f05f209441698b4106fa0e2635a86b3138e273432d89ca862f19644eb42ad80aa0c5a10cc6b3004225ec32f896082331acc4a0857b07c215c420e86b9127624fc49a85d905d9025e1ba808506c609741f085710ad20dac18285050232025c4ab89c704a60ab204bc3e10ae215a42828377010a3e2421582ad11a2025c4ac411987c215c42b4850506ee02147c486b50d660a5c129842b043225cc4b8896b0cba04621bec57b0ad216342c9844e862f162477b431392b2196c4af4303842a0792176ca8707ea2eca169c5dd0bb60262156cb1909d22f1214bcb1905f22f12136cbcb0c1e2f22132c615174508d63488ba2845f023404788b884331ae435988e511c6176445b420d96d218445b141ab8af615a47be81aa837b258c4f685d913d106b62b88577094a0dc41b582a70d6e2b3c5ce8ba316fe2ca45d08291092a19144c741ab8d721acc1ba83630be6163412b41a7803e099c02f8b52834703f41948126833f09ec06341818a861a9a0bec9510c6225d20b1c3d90aea0f6a0b0c4710a3615fa0afc6b10bf904860e78121037d056e13285fa824f07340c7411d86321a02084c00b105d040e0848001020503de26b854508d615fa078c1c900c214540c240ad838a0c5402f818481370a341488d0080630b542698561136a04da017c0071e01008604d8021015a3c02010c0ad0042021435a86b301320ddc2b8836b005e006c05f8003100e00c40e4826f08ce02ec45086d3031605840ad81630f96051c4f188f5143a1bfc1998533035500be1b8836b0d661ad42bb802f0ae2129450a86b7144a05f435986b506ee0dc42bb8145106600bc2b884a5142a02b41b58a5b15ae037409a88a115ee294c0c540ad805e0014007800d033d026e01786b50d660dd41b5809b015a0024003824106fa25145988a8b045e2d8a056c09b00361ad4359836b06c6000c7d388a1015a0bfc4f1866901cd00c601786b50d6615dc2b8837106d6129450a80f101c200c2078c6b50d6615dc0178571094a285435b8a2506e20dac0be8ad6815b00bc35a86b30d6e28941bb85770ae20dc41b5814701a6033c0a084a5054220cc50a89930a220c4408e40a9975209445a1409b8d6a1acc35c83770af60dd41b580cb100e026c05485cb048902a635986b51406251403180ac813715ec1ba8377019600bc010857106c6106c20f809b088602842c5859304b1026e2d980990d661ad42bd837506ee032c403846704de07240178021010a1adc51286a90aee0d8c1eb89f90b3209347d885870b021e8c12c8785130a1b6c4fe89ff076202ea017c02f0d6a1acc35b8a2506ee15ec2bb857106ea0dc41b5800b0022005c00a818f01960a9c0a288a1100e264c41980db15ae28ec311801f142a0e2c4fc402f805e000a01bc71903e900be068802f006e1ad435986b7144a0ddc2bb837106d6026c56b83d1028a20cc0548180805f00dc35a86b306ee15dc1b880d901360f440a288330152285406e802f114102a623f80d50b0603da04dc0370d6a1acc1bb857706e20e542c1847f01aa03dc0a08832806f008404286b50d661adc51280990af615dc1b8836b0152049c50a84cb01e216642cd89f912660f7401a80370036026c40388330392119c05d82d50db21e84377813b01b2037c01840f181e22b4c0a1c0151e0103c635986b5024e285435b8a251756188c0788992824f050c0af81a3024e069600b80028347050c0af81a1802a000a0afc15f01a22b4a0afcbab0d6a1acc1b8836b01b206b20a1c0a90042021435a86b30d6e289404c857b0aee16642cd89f912660f741c3838b006a006c04d8a030006201c22f81c901761b743a1878708fe120450c8a1d0a123e2a054c0990d6a1acc35b8a25015227e42cc815f002e000c06b80990d6a1acc35b8a2513f2166458a8b6f0d6a1acc1b58363034502a635a86b30d6e289404c837506e20f04054859b095624ca054c3c10342005c35a86b3034e24cc1b881bd01b228ac35a86b306ee15dc2b483630006069406681bb15da02a40a1883281531ad435988f500420e641b88363021a02a44dc83a31ece02920d1cb5b05fe068a0decbab0d6a1acc1b8836b15a606b61508b6f051e264a0d3c1a1002e1ad435986b7144a) (ReplayFast.packedGroup 6 0x120e2c98587076d0f1e35c83c70906167c2cd89e889071ae435b8a090b3a27aa23fc021009e2e72238c20903e9118e160845b92961adc35989730c5a25ba1fbc6b50d6613f433341ed8d721adc35a837d03da0ac4316892f12520fdc32d8b7881f3000c07c812a88a30bd4219444f8d721adc47d896f0b3625b2225cbad058205f2216c37106d60a7435c86b70d6a28245058f9f1319109e5c8842f1751063e35b818e878f1ae435b848e855b1ad4359836b06c60c0417f85030ccd08661e382ad1729063e0c7821911fe166447c43f7924e166448e43f387e6093c12a8b5e87e72cb459b43d996b6093c5a1406d86ee15ec1ba806d018d0f1e215842f171d0ab62128b9e84cb163c1b18371058216142c583a709820834132837d05590efe35b86b308590ee61698752837b1ae435981bc85a71e9c3ca426d8e221d1a079ca4b06ee15c41b580f2831f1ae435b818e84cb2d345d8837d04972de41578afc80433c8c010420d878e2b7c44882b31671026604c83f680430084106423581321ae435b82350cba24444ed859f137908d635c86b70d6a0efa04cc6b70d66026448f847f0b3a27da10cc59b0b3a259a0c7c97d11fa167c4b2406989fe122a010c06904ca08d401085930b1e08640c7836306e20b045588aa1156a2aa434889a084332adc0c7c443024b13fc1f64021846a0994034836b06c60c0401081250b22063c125826d06ea0d8c12e82191569092e11a826500d20dac1b18301004204940c7859104da092a156c44b1759092e2bd856908ae2aa417a8164831f16441368ab0824b16441368ab68153034c0d78130804308d4132806906d60d8c180837504b23e540c780210b0602a435a86b305a6092c35c86b5055a0bd4092865d12fe25e42eb85f512e22dc41f185ca824b1ae435b86b50d6615ec2bb8099130617d42cc812516e10b4e010823504ca01a41b5836306020dd412c8f95031e160c05486b90d6a094459c82f5077217644ee865b09fe274a054c6b50d662dbc05482f5049725844af865b09fe2562010c23504ca01a41b5836306020dd412c818f1f2a0dc42ca82c10b2e008410c8b7705ea0e2421942198d2213fc10c402186c60dc4160837504ca09641b5830100d208d41f083f304a21a445508b39004201dc17a82b304962b7c1f182c781a606bc0b7418f9f2a0ddc2b8836b156e2d342388b9916f209b42c182d3031e160c5d886b90d6e1acc32184a707b2253c15782c715f90f6635c86b50bae17d41d08bbd0e9e172c20387b707de2e343a28313875e0e02169cbb10d721adc35a86b30af615dc04c89830bea16645de8125824a25a2136c4ff07b1063e320812301a606bc0018167013a04ac03380f381e6063a034c26d00d216441894293978215dc2b484c508a109b6034859104d9049616985ca80d309941498069024a0dd41b182590b2e0dac18286b90d6e1ad4359837101ce109c4af895d12b6258432d859b12b223dc11082270012000c216c48301aa048c321442784ca04947c982510c322ce21dcc5970d6e1acc2bd85770132278401085f50b323e6c4e082d3880e0f520b2c2d30d721acc4e485d9139904960288b2280d30dd41b1826504b20a4c2cb836b060a08d4359859500d22adc5588427153501a61bb857b0ad20dd41b1844307da0fa405080a5037605942608003075601a409242938526161c2c883b885270a4c2c1842c85270dd41b1826504b20dac182823507c2039c136824b0712113c0288b008043026401086b90d6a172c14985b51f350e261b1837105821ae435a86b312c2257c4ad89490cb625641f185cb12aa16d41c4444f87e6094477d424b86c60dc416086b308660fcc1258b470d220b4c4e644338d721adc359895712c225744ad89490c5a175c5e0424b86c60dc416086b90d520fcc128824b16e60ac403b899d132e1a4c22d85fd0f3210ca213c2f915422ad4799869112c1099611a842704c90df635c86b706fa3c6c4d1859b134910b60288b14884f111c1f684ff0b1a0d8c2c4837105820dac180858101ce0ee4216842706262d32216c58d0b021ae435b837506e226744cf859b0b3224144ca80f5044e059401a809e884f162c2c4858d0b020f1c06a800301ea0edc48882070412109c1588b270012291a213cb330012297a1e3cef911210ee61898bb086fb1ae435b890b121a16644834265956e162430a8ab4846b1adc359823504ca2a945b48b5907722d7c1e385870b2616441be8b5b16aa2d9421186911e56283a1e3cb5f16b215ec2b4837506e20dac1b18b3504b20f1c2c78b55089e108c2168ae30d720dd41b8836b06c62d3c09182af00ee26ac4a543c796be2d943488b6506ea0d8c1b8836b166a269c5a742c7835e118c04e4265846a01545558ba5058e164413242c7878e2e7c2bd856906ea0d8c12c8b4104a20b1c2c7844f085a2bac5d2836b06c60c045b6812305ea0abc4a442c7878e2e7c5a0825106ea0d8c12c8ba517460b1c2c2842717390b1e2bd85770ad20dc41b1844f085a1314163817c89232dbc17a8956891f248c4928599123511fe35b86b3123e24c2238cbc504a22d32231c0d30ae20dac00181670252019c079812682fb1adc359817c88a32e545798b73095a0bd4159899888972ea45768b6f0d2224da0bec17d089618b4315894c88971acc35b817d00ee))) (q (q (ReplayFast.packedGroup 6 0x29404f851384ea032a287c37f1ee913b6246848689d3140406b848a89c306ec05244cf84fa07b223fcf5b07b10d761e8847e868b123424441818cda19a41a28180864319bc333832103710b6e19381b885930b6c0be42c585920d7416244c78ce21a3c33344b181a212842444497892e1222255c4f109ee15fa254c0110725126633681b906b606aa24bc001072d124e2fa85a0892305a40e681890afd120e10281d688ff002c1ca446380220e541c984d50a4215fa22dc3b3073d0bf617d82fd06f10a6e14d81e8865b14ac1968126882f105c1cb44598462082c0eb4453865606e218ec31d048911463c187ce889f005c0f4444b86ee10ce3fa825e81f3033407c41c7838a2b120bfc1c502fd069e23281a6820f1ab40834031838e00c2216c6ad12a50d06266834082b71ac40ad411d8d5a0472213c6af1241106e35b8f8c87ef1abc32643f58d5e192a0c1c1c5030506160e2818487e71aac34d43d98d561a721e3c6ab0d2d07263558698816b072405a43bf8d5e192205ec1c9017902e60e480b8876f1ac42ff413b838e04ea09bc1c7026d04e60e38138874f1ab433f43898d5a1a0a1bec6ad0d010dde35885fa86eb1cd437343718e6a1b421b5c7790dc90d8e3bc86e086b31de436743058f421d92176c7a10e4d0b063d78770857f1e5c36f42ad8f4e1e4214bc7b90f150a4e3dc86cc84cb1edc3c442618f0e158212fc7810ac1096e3bf856084af1df42b0424d8ef615820e1c73f06b106a639e83588347070c0d440bb839202ea038c071034506063598180833f07440cf40838022020a125c017072908d60e482be84331ac47d8420d85ba3d2a0fec0131e85032e0e880ca818b074406240c983a203220c5c1cd0315031e0e880c6837f072c0df41bb839606ea0fdc6b90c1507b635c860883bf1ae430341bd8d7218120a2c1cf028904fe0e7813e8283073c0a041b98d6a1a320d6c6b70ca906ae35986a6831f1adc329417d8d6e19420b2c6b70c9d048e0e581b882431acc35241198d661a8a07ac6b50d1503ce35a868881db147c07640ef8f5e1c6a074c6710cd9039e1ac85611ed21d02058c73706b102ae1ac87430e81026605f807c812f11642b3845280ef096c1af826080db1d4438340659f860e72016c4ad074100861ba837106d60d8c010808500da00b42c585850b26163c12f8221044e03bc1608009041a000c06b8f2307e60bfc0738948805b01b401080850d721ad42bd85710ad201dc2c3858d03f6115c01680d7024a000c241821900ca08540ef8017001e1734126841b037a27941768b9e80cb15a42bd8021010a01dc2c6845700da07f40fd802d024a08642c881ed08b6035c00184930b0e1ae435a857106ea0dc41b582290016001c002841b035a10b412081270b9601942ec8bb302322cbc5af402d86d60d8c79183010ad215ec010808500ee163422b806d03fa07ec2c883770aee0dd41b88f8901ce10cc0b28b5f178a025c1498b9f01aa04c409483ed000611f4079802d028a3d340748f0880ef0084042857b0ad20dd41b5836304ae3c8c18080ab0b2e03bc03b812308ae0fcc04c8219024a02c204cc6b50d66255c4b98971129619741258b4c80ef3c8c055859701de0dac1b18301004202142bb85690b1202640d584c500ee039c034c0d700d103be03680d501e901de1b1837105821adc2bb8569041a131403b89990c56267a036c021010a15ec2b4837506d60d8c03685870b1a164c22b825d1e460c0409080ef0906063c5ad842709222ec2077c37506c60084042806d0b1a0974077412180da16342c38021024201b42c985690af60084042858d08ae05f406b8125090608641e3417d86d60d8c791830100da164c2b4857b004202142c684570b22039c0b28ef082432d6c1298ba880db0084042837506e20d8c12b806d1e4602ac2c585850b1e09941f9844a8157008405583f30ad215ec042845706ea0d8c12b86b50d660dc41b583010242049410c897312e2255c23f865d0b06118c5e5412186d60d8c180802101560fcc2b4857b010a115c1ba825701ce04844ab40ab86ea0d8c010808504ae1ae435983710b0216242f9809916860f645c880ab058210841ed84a702f907b65d1805516c9048601080b181622e642178bc4816304841b58363060a0ddc0428f8901620a5c17c842f161d04865aa842f16bd02c61f9837506c6021412b8093116501b61ba83630042021412b837106d601b404c83f3031e02c41d2858f16ca0b045bb8f23060211445e540b186ea0d8c010808504ae01b404c83f3031e165c2bd856908ae1654227821907da0efc1db409986ea0d8c010808504ae1ae435985890be606ac5b28b4b16ee0ab41fb824f17960bd41c4406d86ea0d8c010808504ae0dc431282c100da162c1f9818f074e05f2036c3f50c4a0d8c1b882c10b2e0dd4010808504ae15a42ca81ab055a0fdc05880e700d213fc1f5816f02da0edc090806d0132063c1be81ed0082125c3168b3f14820ecc24c40b1804202142cb86250b2a06ac1fb82ad07ea0d8c1b882c106ea095c35b80b1076e063c1be8911092e18b411a859d137d0fd6312836306e20b0435c86b70d6a1acc1b580d501ae083417f866901ce0fd224cc6b70d6a27d432d89ee892f2da41278b4c89270ddc2bd837501920014063448f88120fa2077c0d501dd) (ReplayFast.packedGroup 6 0xdbc0e881cd06d2073c3a787551dfa1cac34b84950fb600640f086a714ce004c1c1848d053e040a34bc7550e561d443a781ff002a29f41b7836906e60d8434b8a6701be29c40048a310d7200640f086a7850e29ea06fcefd0e0a0e0c06f81d88d2f0dbc1b4837306c2004c3648a70850f036c143449583a2073c101801d008228c20ffc1d1039607340e787d3101a20540f880190d7e208c0ff881e852729ec30b8a8c83c300040e581cd05d2052c0b38a6e803307c400085790ad607440e581cf055204a453580190406010451885910b262a342628a7f095a1a9c00e882a803300040e781cb055204a4535849503e2005453e8019042a004c0f08a3114ce04d401388210526038434b40198002073c0e582a9025229ac00a8a7d06de07441b4837306c229c400c8a31000e299c0bf87d3102a1b04089882b08fa20a407081d90e0e1d44155c0870d9a298a0bfc0dd01b6191a00cc01514fa0d841b9836f06d229c400081cf03960aa40948a6b003600643648293004e009408682cb022205fc14f88ba82ff1b243a880d90002073c0e582a9025229ac51381cd05120c44081848d0056099c3668a63009605fc1558a7a8d9b07440e5809f084229dc1cd805514fe110c54046c9839a073c38387470d9112560e581cf114e043440d41f1802a29f4000836f03a2072c1b4837306c2073c53a81f1008228c424a8a67002629c410287e9114e206c35f86cd03de0aa4086812914d51b360e681cf0e2e1c3c3a587050d930e0c0ec848d0512040a35fc1d103961b2224ac1cf002a29f42bc857301b21afc24a46c1839e072c40a8001039a05a4416814d14dd1afe0f881d1039e01045188a75002a036435f80010396037409a8a6b0256129c366801d0d811b362bc81d10ae61b1625287fa8d7f036400a8a7d000215e40e58573039e0aa40948a6b026a12562528a89092a20a20f8ca750002072c0e786bf14ce07c4154812914d60abc53d41f1840607440e581cf0d8a1f4c40a81f10d930924045809d14c507c600a8a7d06de0da41b983610d9228c40048a7103e21c5c387874b0e0a0e0c07081d88d93009c36581ee8d8b080c00a8a7d00020dbc0e5836906e60d840e780dd01b6191c5388009146204d4535812b094e1b06260803714fd1afe1b783730026001c10f46b98036005453e836f03a207341b981cf0fb6203400e88570d6a092435b82a903f2087c53a801303c207bc533886d0e2e037c2fd46b7839e073440681cb108200040948873021a29aa35ac1cd039621040e886b70fb50056000836f03a2072c0e68373039e005c0058011002a299c51886b50fb621044068135003a29ac42b8129043e07e435bc09d0d72219a35ac00b002228c435b82030d691ade005801114620054533801700020dbc0e881cb06d20dcc0e786b7026a036c5358129053a1fc445d8903043e07e404e89470d73022c53146b78022005400b86b88d6b004400b80150d6a1adc35cca6706c20dcc1b7836914e2073c14e8a7b0516208235bca6706de07441b480db003a0a743f846b594ce0dbc1b481cf1036036c14e89028d470ed432283830d46168a359c00f047e07a2354c3b10bf911de0d782c701a6059c28f8126833f00e401f8477033d1a9e3f2810d0fa91a962178f1082bf09bc233815e85af0b542698139169202ea139c2d704e607e411341bf8a9e06fa11ec23d04760a92351c74b0f191a7622183e88d37111c1f446658cca1096212842b085e3a22212ce95084a3a2a332ccc11976108c65e45438a86199408c455f802e0e5c1f5855f09b6150428c846b06f1058629f81608d3314a409346978e8e0e0a34ac525024d19660f482dd03c9086e004821b03cd11d623a81fa864f0c9c32c469380120854347437186e20092347c1e50646079a1b8c3710e991a361d883808d1704d4013468989fa122a0b0c4d702c11a0e24a83828d0307440e78009042a00e233fc30102cd09de23685e904ee07ea334c3af0b420e74796878c8cb317442e6847388e607ea0dec47503790dd608b83a106ea1d6232ac4d50ca715141bc465189fa0faa04cc0bf000a026403d83298652062a31bc63705910be606a84c3090d0b961728f548307145c1bf8f411ec60df40c182f9046d0b3e1678621077d193e20383e88b6308242d185b103e9040600681008a371efc09b44a9883212a2231c51b0a42122213dc08100f609ec06440218042118a248c021092112ae01084aa85fb008417e41618042058207bc02101ed15fe0108f6c86f300842bf42a580420de2151c2a506ca0a8a326c3ef08420fa2325c5f911dd19260a688888c8f1c941c1464388860fb2320c53d067a3e12318c58704b118be44788dd0296270a316c0d70a0205a2305c837115e05444564609817e00ea303c183046a1b0c37d4605800a3e0a2ffc00f000517f625682b5006d17ee3a583828bf3275c0a5889a8133001404c45f79eca096a2f9c205006d17be46788bf0222204a2eec65b11b1176e31383f28607002418145d9840e07ca2ddc29103b116c635e878e8b3f081c0fa459d84aa07ca2bdc70503ad095e1bf82568aef19144d9457186e21d622b4c3af070215867e0839c838b09bc23383190a2e07143e287a306fa0e241bb83b70c8e1a540e145058a3214122afc0170725156e19482448a57140406b8488814b)) (q (ReplayFast.packedGroup 6 0x138c0e581c1039a15f41b984d3092a1e0c2cb87b30f4618341df867306ee234c0a6888482bf195c2b58361062e04842ea81190c4a15cc1b480f503a2072c0e0857d06e6073c0af860d0a3e0bac46887f713ae209c4ea89d30d5a0c6416a84d304de119c17b86c71f6602ac0cc819508c708d40b9813685d707440e581c105d60bc4266814b11da23bc3f3846311d5147e0e881c1039a073c441889b11321f74407889705d60bc4231c6ad05aa134c137846701560bde3da87a5077e19cc1bb415f8cae15ac1b0831702321894090857306d203d40e581cd0b2e118c17b82eb05e2147c0af85379132052c476415f899a18940e881c1039a1abc16a84d307ea1ea43d887b50e661fd40558541092a057c0a5853b0a6e065c3ee8893112a0adc13185f10c7e218a0afc5d503a2072c3f3815f04c623ac2f388b88a8317540e881cb0a82052c3f3815f08ba23ac2f288e08a8317540e881cd0fba057c22e88970bca224a28fc57306d2195c07a81cb039a146c44d86750cf22ed228dc14b0a2e23ba266c1cb039a073c40b814b101d125635782d509a617dc1fa44638baa07440e581c1039a073c46887f713ae220c41389d50d5a145c16a84d307ea1ec43d987f502be274c2f289c70a7611743c144178afa0dcc2d5860c862f072c0e68317015d0e6e05d86c303510c5e2b983690cae03d417482e1062d0ba60e581cd0cc2197432542e18396073432d82bf8c92235a15ec4090022123c1f5869d0afe0e4a155c6170c2637d214fc51f06510a7626e8144852f0b840d64293880e0faa143cfc3073509061f5846907d9087e14b870683ff128c4d741f180023e620f7c011082d078620483e683b711a4231848b0caa12220d1c49b0729059e15f8708829f001400141498c9e15041f540e180fe090c0e881cd001e01ea06fc1d103960376221809e811319cc58d40879e4e075a00cc08703a2072c0e680dd0112006402880470292038400780df00f5052627f8a6e81c315e40e881cd06d215f41b9808301c2090c207807b0d3a00141eb8015029213fc585414989fe040e58683b11479006600c808681c307440e581cd00fe037e1f1809e803313f400c40dd810e012c02684ff160502260438aa309fe014454c4087810e072c0e6836906c2035c316867e810f00dc5ab8051162100de0298055160500665b3861116c100562bc81d1039a15cc0e780150032003401b87db0fa6021c06e86c4810f07440e580370fc6073c3e981cd0fb60064006800106c2021c06f847d01121fec55c8511099a04a4070814f0292068c55e853d02ce040c400414983a2072c3f181cd02921f6a0eac15d0509053e38087031e8205740c28353026d040e31f854281c30d2c1a6851b0309037e0e881cb0fc607343ed81690ffe053455e408986de0064006836906c20dcc0078abf000a28e401b8089040a2b0c105858715a102260e881cb0fc6073c3e9810d0fe60dbc1b987e9043e07e404e87ef01222a4a043c1d103961f8c0e787d302561ff40878ab8806f000400c800f001a001401b80870112072c0e680e101be05a446d814f157903860008019001e00340028037010e02240e581cd01be05a40a48abc811328e400e836f039607341b981cf1082215c10f808903f204a4439810d157102260e681cb1082074404e808910cd037e00c800d006e0dbc1b4837306c22b240288055157a13fc5664087839607340e7880d102a0524043408981162a4a043c1cd0032003401b800103962af40b484ff159a01545634037806e005400c800f001a073c0e6880d0af215cc04380e1094a20a2043c36f06d2073c1538820806f006400280150002072c0e78087149204d400e8ae7025604a41548089094e292409a8ae7167600dc2608b7a8113073c0e58129057a2dac30b8b88810f00640e881cd0002003c00680050112037c06d80dd07061d3438681db045a01fc081801d03a2072c0e68087146a027c521805100aa28f452783e302d1021e1b781cb06d2021c14e88ba81bf000400c800f001a0014081801d01120dbc0e6836901be2912081c08906de072c0e6836906e6073c0bf884110ae087c08181f9025221cc086829d039a21b41458ae4820707340e5884101120dbc0e88369013a219c0458aa701bf0a74145886c81130dbc0e881cb039a0dcc0e78a3f026a007456d81290112210442b821f03f2027406f88668113073c0e58a3f026a2b6c094801d06de07441b980db0112240c45d821f03f202744a380df81162a72044c36f06d20a7200cc1d10396037c3f181cd108207c400c88c103fe125445381f9116a02740448a6281bf00040e581cd01be0ba40b3815314dd037e08181ff002a29f40e881cd01be1f6c00c80dd14f60a1c2fd872c81bf040c0ff801514fa0dbc1b4837306c21afc24a81d514ea07c435b86b9055228c40f780090e1e037c53841d583fe1254081801514fa0dbc0e8836906e60d840e781d514621a040208a7102fe1ad40fc86b683ab040c0f081ff0002072c0e7813514d604ac25382aa820707840ff80010396073c533800714621ae40f8810303aa29ac09482bd0525075608782aa8207299c009810303a21fc41b78369053d040e0038a31002a29f400981cd039e0a24081848d03aa0dc41c141d586c20dcc1b7836914e207440ea82410fd507860ff801514fa) (ReplayFast.packedGroup 6 0x280411a8193026d0676137819c806309bc26982d5063200c40cec19d0336065c0e182c31402118a018c3190a2e119c13784d305aa039c1308199032a1b1c11a8173006102c6077806b039e209c0e6888303a21fdc0e588d1016615e41b781c106d215cc05882d10596244c4cd8417025e274c0578467037205f417285f90c4a26ec28b84d10c8103be03581cb11a207341b485730d5a0cca058c06b08a20e6c05881cf104e073444181d10fee072c46880b30af20dbc0e083690ae60dcc0e18f75050a0b0c164837f01de26ec18b8913003a06e40d685f90b2e16a428b811d041e274c0e984670b6e02f449c8057048d0c5e0358451073602c418b4451839623440e6833d066e02bc097899a873707340358883039623441b4857306320cce0dc85f8862f073c41381cd110607443fb85790382070c16482e513750b2650082c309a20ada058c1d10fee09ac1378913082e274a035c0b303a2072c0e081cd099a02c40a5830b0fce01ac2a9855d0992134426988e911b623b40518107015e07240ea80ab04d609bc45582c111d507562bc81cb05a20b9445541c98af20dbc3e883f30c4a05f2083c57906de18cc0be40a3839607341978335118604bc057406b839602c40a581d10fce0c2c26680b306de07040e68369020e22ac00e826b05a2072405780a311d61ac4233815f065e230c09788ed0b3607545a980bd01b2036c36b88bd01de01ac0e982a683ab0b44135801d039607341b4837300ae017c0b9860b0276091c37781d30e3a01aa0afc2d104d600740e1815f05860752051c1d103961f9c0e0857d06e607b42f282cf11c2028c45c845d045e0cc4514839a8393133416881d10396052c3f3826b003a0c2c0e0857d06e61aac19a815f0156070c0b987d1058602f42aa846707b223ac2ea81ec820f072c058814b03a21f9c26680b3038207341b485730392041c1a682cb05aa230c476841711d6119c09780af041a189431c88e90a6a0fcc3e787830372146a106c579059104be2bc86350591041e058814b039602cc0e6820d065e0cd446180af05e623bc083856b06c204ba083c1cb0c4a18d4476861b020d0bce1b4857303710b3e2be83730bce07b2106c0b1029607240e881cb0fce02cc0e081cd06d215f42b98373041a098c13788b911d607b416085d50bd2179c46d88e1015e19bc232853901ea0f6428d8450841b02c40a581c903a2072c3f3830b099a15e40e082850386057416182b711b6083417288ec841b02c40a581cb099a07443f381c103920c2c142815d03860b0c15b88db058223ac05587c706d215cc0dc80b10616052c05981cb039a146c477811d074e18842db88bd041a182a160c57d06e616b430642b7803e119412dc13b03ab05cc05e41c983961ac435788eb082e23b2058c1cd06d215cc05881b91135057e00e826b03aa04ea074c01b07b902c60e581cd10960ccc266830d0162226416a84d301d21ab40e681d10fba072c42580b30ad607042be837306c22eec0af8119015e14f40e485970c1a225c13785f508fd07260e581cd109614f435681d10fba07040e4889704de119c05580e70f6a19f41fb41c983960734425853d0d5a07443ee81c10afa0dcc0f685d507b21f343e787d11eca02ac1fb82630cfa21a43c185e908ba224a0afc6ad039a07443ee80b3039607042be862502be165c1fa87a90f6a1f24055826704c609bc42e8869112e133c2f385d5039202ba0afc62501662eec35681cd03a21f740e0857d06e618345d7889704de166c2db80ab10b221743da82cf041a21ba058c671099a15e41b780b10cd606b40598bbb039a07443ee81cb02be225c2da85b70c5e217412d8a61003e007444685af10b1096e0e8857d0ae6073c12d85af07a2245c01c425b83a20da41b981cf008200ec10e875a82bf07340e887dd039e105c2d488590082007453040b18ce215ac1b080b1025f19b408c40b1861a1ab40e581cd10960ccc0e887dd099a02cc0e0857d06e6073c31286350c6621d4097810d05962bec34f81ed112e2b8413782f301621ccc15b40b38ad6072c0e683690ae60d840e7865701ea0c5c08c815f0c6a18cc09780b3092a133412d814b0bf22254160887484b7072c0e7812f0ae60da432b80f511de230c474811104b512560e581cf025e15cc1b4865701ea23444eb89d113360b06089825b95de19cc57a40b38cae15ac1b081190c4a04842b9836901ea072c0e081cf09c6139c17582f7057e1ab4059814d06a217bc46784c904b60b0425740b38d5a072c0e7812f03a207040e6883f0fb221c4440810d05960cdc26484af15de1dcc79c867b1f6602c412680b302710bae0e581cd0929057e18b857306d2195c07a81cb039a057c175849582ae054432f885085d7195c2b583610232189409081d1039a1504175849506a205343ec846708ba22142f2887c892b0bdc26982d50ae60da432b80f5057e1ab427384e303a207040e6857d06e612543c185970f6618341df867701ce147c0a687d904de221228fc1d103961f8413788d285d715cc1b4865701ea0afc17b856b06c204842ea81190c4a147c17545418396073446a814d110d0afe0e581cd057d147e0e881cd06a2053419c87d910ca119c2f3888486a307440e587e108ce117446985e511950bde0e581cd039e202c0a6881285d70d3c1a6835109ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c31789cf003600741c38f57122504de0e887f7039e209c0788939034e26ec02f8267023e072c46880dd0af2070405687570df2063400e815d122604dc172819501c21abc0e140f1823e07443fb81cf104e072c46880dd002a15e41b7836902b203bc356851700620d5c135826f1226274c20d85c701c2270c31084d308c201844c481dd054e03640c281c70df2065c0ae813680630564077851703a21fdc0e588d1002a16cc2b5857d0062274c2e389c308c2018407886c3060a02e41fd8085011602341f08959138e17a422a40f183a21fdc00a815901de00c44e985c71386018408f81cf104e0dbc1b486fb01e20a5406c810385422622018c5170d5a047c0e887f7039e209c0e588d101ba00542d9857906de07040e6803108ce03840d684510b2e08643d187a50fea0b0c05581030596244c06f82e5025e26ec05784d10a7a097a0acc11f03a21fdc0e78827002a17142e489d31386018428a81590df6061406c817501b626220bac36f06d20a820acc1d10fee119c13780150b6615ac2be86c3060a1fd411a83fb06ee021421583e10baa11544e3411f81ba00541a98355062a05e41888175063224e44c489d70b8a274c08f81d10fee119c0e78827002a16cc2bc80bd16a60b0c26987a301c20edc2cb8296823f24e44c481d10fee073c413836f06e6006c00e801f122626ec0ee8f58816f09bc23380b68233119c219821881eb072c0e68897029623aa011c1cb039a03742b58361023202bc2bc836f031e133400a81d1039e18042d585a90082047c07a801d00461ffa08fc1cb039a21640a588aa8207007416880bd02f202aa07aca6114ba1a4452a40e181ba03844ea40ef81ba072c0e6864a81c3072c0e6853681bf03740e581cd133622fc0a6887081bb072c0e6816b01dd02c625f848a8113111c1f640838afa0dcc1b085e30c6207ea03ac26f06ed01ae1378467089500de20783ea802b0a1403581cb039a05ac590857306d203d400a806b039607340b58b03162e074458d86730ff20bd4583401580d6072c0e6816b002a00dc58883ef07d500560e581cd02d601ac58b8b0303a20054116823104662bfc537800f00f1005603581cb039a05ac581801500aa2c4200ac1cb039a05ac0358b17160602240e8836906e60054122805701062c2c03a8a3d01ba14cc0be83e1010a02c406f8b0d0d1a1d2439182ad045617042df8159046a1b1c3bb40dd80d6072c0e6816b00ea28f458b81d106e60da400a824501062c2c02b8b030af215f40268a9901be2c3408183d70d1a22343a482ad0b8216fc28b8607061626ea03ac1cb039a05ac0358b0306e60da400a82450486038403a817d039a074404185790afa073c06f8609007208741ea4015839607340b5806b1606047c0e881cb039a015c0418079000a005406e817d809a2a6200acb0b0af215f408183d7002902c60e881cb01610566285865f09d5038603581cb039a05ac58180e1023f011c53740e183a207341b4837301c103be58d8613160d02261428088816702cc32f865d11e102ce2ee88d08113072c0e6816b00d62c8458b8089039607340b5806b164215cc1b480f511de198c46b40b184920272035c06b02b201ac05981d1039607040e683690afa15cc1b982f7016220fc3f080ef02aa150416a811f0aaa119c22e88d3119607b40be85e90372175405788b3057e0cec131831908fd047e03582f702aa150426982d501de072c0e680b1107e14340e887e1016607042be8373023e02bc298878304c21f3c3638fb3038a07b42ea83d9069e0adc12d88c7003a0b0445241c580d60bdc0aa854109a607040e581cd016220fc28680ef023e02bc29887830f8a1ecc3e782d501660da42b98247038a175433783d9078e03d41a58645074e0afa123c62707e907160e581d101621f8403582f7039a20fc0aa854109a603bc28681c1023e02bc29888d30f0602cc1b485730372072c0e680af057e19ac0e285f51785047e03582f702aa150426982d501de072c0e680b1107e14342b581c106d215cc1b082470f061ecc08f81ab0c4a0efc0dc861b057d047e077806b05ee05542a084d303960734058883f0a1a070412382611f661b1c3c187b305aa07443f0857d06e617ac46583330c1a0b3c2cb82f311660fdc15f8263011e187c15b80b9119a047c4634333839602c4077806b05ee05542a084d3039a20fc28681c1048e09847d986c705aa07443f085790afa147c2c082b704b6231c00d858b07b9096e7d986c704b5091e03581cb016214bc46585eb048d0c5e0e583a30882231c2cc8b9a850b0da42b9820e848f15ac1b4857306c20484107c1b90cd905f62be83730bca07b2077c1cb01620da42b986ad01dd047e0e581d10fc2073441f857d0ae6015c030811f119105562bc836f035a160c0be40ef8372235a058c15500d7072c0e6806b11a2083c4e980b1067a0ce405782cf12b102c60e6806b1106072c468857d06e6083c4e981ed05e617e418c85170baa073c41380b113aa134c16a80ef03a21fdc05981c1048e02bc29e83d90f9e1f443c180ab08ba098c4e385e912b1091e2be837303da07443fb81cb11a2070416785e512b2271c131853b08ba039a107c1cf00d6209c05889d501de073444181d10fee072c46881c106d215cc0188332833b0674233826f01ce070c0bb817b0586) (q (ReplayFast.packedGroup 6 0x143403a88a5003a02b405780b301be118423388c911a6171c2e1860b0cd60c5402f8a8f06821d5c20c8fb7119902b60e58075114a07443f080a30046037400a856b06c202b4230846706a2232446981210b8619b2056c2f7039607443f0801d04d6073441f850d05aa134c35785b30ad607041b0825b0f4a098429788cb011e234c05a85e501b5023e2cd821880eb072c0e887e101ba00540e6857d06e601d428f826704c6182c45985c71192118405985a50bce07ea03ac0230396073441f850d03a21f8405180dd05ee0b5426986af002a16cc0e08075015e14c404788c7015a037c059846108ce117446488d31196171c2e182770c160afc459831506fa0cec28740b381ba008c0e581cd015e037c298883f0a1a028c17b84d30d5e00542d981c106d215cc3c187c5023a02cc15f40df86d215cc32b80f305c102b60e581d10fc207042cb85ad0159023e00f846504b6098203ac0230396073441f850d03a21f8405180dd05ee0b5426986af002a16cc0e08075011e165c2d280ad8232234a047c1cb039a20fc0e887e10af207042be8373015a234c0fd80b50baa0d442f388cb049a098445987690d8e3ecc12d808f086a0adc00d839907ba231a056c5b30ad60dbc0e0837306c2119c03582610baa096c0d5801b0b22089a03ac1cb01ba008c17b80a3002a16cc2b583610aaa1394297852d1196233c05680b511a601d405cc63b035501d60e581cd107e07443f082d509a615e42be85d5062e01d43d187a50592096c07488c6816b15f41b985e503f502b60e585550b66165c05683b70b4a234a056c59705ee0b54269856b06c21e747b283f50c4a16040d540a381ba008c0518151039605340aa88d48147008c06e8155039607342a08157109d020e0c9819b138a04e2030c37306c217c412e4023839a008c44180dd0396054c4254031815e1794090402381ba00542d981d1039600c4266814b0fce020c0568023069a0bc405180e109a60184077851b023a1f043e1815d0d8602e409d8173009602d205cc0dd0062052c0e581d10fce133404180ad00460d3400a85b305e2018428d80ef023a1f1416488db0f861fd419888b9065e230c00d801d115609cc2cb85ad043203d2030c0dd006213340a58083015a008c05180e109a6072c0e68335015e0cc445c832f11860bbc0e887e7061600542d9856b038215f406f80f508ce03c430585c911ba018428a81030f460b0c3b3878301720fec214808507c223842f88454820707440e587e708ce0dcc1b083b700ea166c2ea88ab03f20962078c46700be08dc3948f6305861e6c05e83b7003600742cb82731155037e0e581d10fce07342e185c511ba01fc0308a76815b07440e580dd0062052c3f38015039a1ac435680f511de170c2e288dd00fe0184513408383a2072c06e803102961f9c13780f504c6020c45c402383960374018814b061613340e081cd06d215cc01185530992134c26888e901c2236c08381d5015e02ac0e4865701e60ba2011c1cb01ba00c40a584cd002a16cc0e680ad05960b5446180e1025e02bc06f80ef0a3619ac174811d0f8a1eec3e480230a6a23a431c820c804707440e580dd0062052c3f381c10f06119c1f980f50c4a008a06fc3690ae602ce33780f2815b07440e580dd0062052c3f3830b099a00542d98579038207342be81a901563dd40e182ed060a1fd43e38f4114020b2446d80f102be037c05680e70a3614540bb85110c5e04ec47385c300360e1c07a83df0b2e02da056c0dd0062052c0e588ab11b607443f3830b002a16cc2be83730aa2040c1bb80f50b5a07ec05680ef06fa02cc2f285e7045e2382056c1d103960374018814b0fce0c2c26680150b6607342e285c30c16237402f8239015a05fc1fe4103810a072c06e8031029615ac2be85d5086223841d2845681bf0704018830b1eea03c405587c703521fd436181d1039603740a587e7002a16cc2b581cd06c2037c05c855100be0184305862f0b92171c07780f506fa01d432b80b30baa0482078c1d103960374018814b0fce0c2c00a85b3039a1184233862f01ea170c2e380ef0c16017c0c140df8352039c361817b017100c60e788270206038426986af01e2047c0e887f70396234406e81c10062274c1378467033a06640ca8339066e0b5c4ac80df0036007400f89131376169c13940318396234406e856b039a15f41b9836100620cf419c80af12b2179c0fd80db8b0606aa018c1cf104e040c07084d30d5e03c406d811f03a21fdc00a85b3038207342be8373026e165c0fd8159015600c43e3893900be2a2403f85c301de145c1c44159839e209c08180e109a61abc06d811f03a21fdc0e588d101ba00542d981c1039a099c131893912b205642e385e701de270c05785170712118429e8256826f1abc2d9842d07ee275c3da85c50156099c49c410381e2036c08f81d10fee073c41380dd002a16cc2bc836f0382114451781ad0b2e02dc4e9841b0b52244c020801d14b103c60e7882705aa038416580df0af218da06dc1cf104e15e406d82cb05aa037c31b80e081b70da40e7882706de03c406c80db020503c60e887f701e224e4133811f039e209c06e81c1026e15742ab84d3015a03840c68451038504de0e887f701e224e402f8267039e209c06e8579039607342be81a7137604dc2ac85150a22) (ReplayFast.packedGroup 6 0x70606b8d5c836f035468b4071836e01c433741bf81ae035468d41b98c26035c6d241ad8c2639a20d4c6131bd5069e3098e5e833b184c67d419b8c2634320ccc6131b49065e023819580a230b20c7c0d5031b184c69a41858c2634920c1c6131be105fe3098d5e82fb15340dd417b8c26315a0bcc159040e05de387870502bd05d606b8d72810f081c04385d880bf00ec01f827f00bd05ce3098e5282cf184c70f415f851607620aac3b102a905766df86191b990566157859e82af02fc03c41558ac21a320a9c6191bc905466ea82091b710536328814b8c22376a0a4cde30c26373a09dc619183904e63088c0c826f0ed41058914825f186466a40e382ce038a090c3b10d05047e26c813e823b0ec41ce4119875e0a1a083c35b06be040e12180e880c3018401e40238bc2008c2ec40f59b52014473440f1870a1d1c3a483f9055a177c26385bc81df0d1c0dd40ed875e1c1477e826503ae0c4c2dc85a081d301e403e85290315039e0468379086e0fa2070c43f0119037e1da820b0c8d037626a84a481b70d64385408181da0202046c40301190366194807c818f02e424840bd87da090432940bb8ac6159425240b98ade15d425240b78d3e199a05ac0b519220a2c66140b5851a0a4464540b38a3214841f540af875e0e7a056c4b7090d02ae27e86510147076c1f6408f87620814323408d881a0de2045c4fd0ca200dc2068320810b157c1f44083880e052203ac22506da088a038c349037d01ae292807080c70ed41c1406185c6050202fc46f018d00c6217825507b5008e1698712803f1474079401d801e08fc0f240158396073406e8031015e008c00e815702a2007c00a852f108a14b4424856b06c217ac05c401f86d215cc32b80f305d5005606e8023003a05440ab81cb039a005401880af065e20f419888390bda15ac1b0863d035500560e581cd01ba00c405780a3004600740a881cf02ae202416a84d303a21f5c35780150b6615e42b581c10afa0d8402f87a500c2182c1848267003e156428585090a0e214442188470b86213405b83770b2e16642ea884103560e1c2c783d4803f1f1c2d981cb03820734130837d003e2142030c1cd03a2072c3eb81c100c2098423084671086171c426406183960734031405f81460374011801d02a2072c0e781cd02ae202416a81d10fae1abc00a81c100c2182c02f80638a16142442885c91085017e06e81cd0396008c00e81570382028c357815103a21f5c0e7880905aa01843058031015e134c00a85b30ad60dbc1b9836100be214400f825f0fea1714426826f00d6046404780e70baa165c41a8307035620ec0ee85910441018618482670155017e05180dd004600740a881cb039e07340ab880905aa134c0e887d70d5e00542d981c1061a0df405587c504de099c3c1884d0c1611842e388428063028c06e8023003a05440e581cf039a055c40482d509a607443eb86af002a16cc0e086610a620cd401888510a160c341be87c50f8e1e0c055846108ce099c421884d0b8e182a018c01d066a008c2988661014603740a881cb039e07340ab880905aa07443eb86af002a16cc2bc81c10afa00c428485071086211c2e185c9109a182c1378309016e02ac2cb85990fa221041ec83f3070e175c31583d5108a0e8c4244031802a0374011801d02a2055c00f83350a62198405181cb039e073440484d30d5e070412687c90bb5007e0e681d103961f5c23084671086170c426401d83a2073401180dd00be05343ec82f700c61424283887f0062007400f88548063005406e802300c6142c15f805f029a0734284887b06d215cc079850710fe07443ec8031110a028c17b85b301060214045808d10ca21f4030866e803f073443d81d10fb2007c03a85a710f1020e0e881cd0fb2119c13782d509a615e42b980bb0dae0b0c0ae87a30276086406c8599094a0e1c43c407583a207343ec85790afa006c00f8f4710f1018e0e881cd0046037402f814d0fb200c4442846704de14cc05182f705aa134c35780150b6615e41b781c10afa0dcc056811904c221542cb85990d8e21e4031801b1f39018e04180ba806307440e6802301ba017c0a687d90a66028c17b82d509a61abc00a85b30ad6072c0e08361016600c442a807504c2097c3c186c71f660c143e280bd10b6099c031887b0b8602d415f885f0cae196c07380af067204842f38864817b02cc0e881cd0fb20bdc16a84d30b660dbc1b483730b8a0afc213886b03ba0a9c06c813b0036007c11485ad10f1018e0e881cd0fb215e42be826700c602f41fe801b003e0dec43c85ad07bd02d605985b3039a171c2e1885f06fa0afa03ac02301ba017c0a681cd006221540e887d901460bdc16a86af002a072c230845d08ca21ec43e88790b8e16b442d80b504ce02bc19e80df00e900c600a80dd0046053405981d1039a1f6429980a305ee0b5426986af0ad6072c0e08361015a118422e887b10fa170c15f80db0cae196c01840db829a07340e887d903820bdc29980b3015a118443d85c3057e171c42f801d04d616cc03a837d032a1f040ae8138816707342858509057e170c43d40ad803a09ac04182610d8e02ea03ac1d1039a1f642d981c10ab2118443d85c70b86217c15f80ab0f8e0df202fc0a301ba008c17b82d509a600542bc81d1039607342b987e1107e))) (q (ReplayFast.packedGroup 6 0x95e03a82e68137095c746809b1ba10a0e14182d687773b843098ea8871b0e3467143b986ce09621dbc60f1a7d0e9e68882b11a39095e12b828b051a342212bc25719d90e7e027804d1c8509f621e82f48373151c0dc41fb84fa07ea1aec3891822081c5fa424b879e092c26e803a81f70ec41cf4007800e3e0a037c4fd07c90106084835d07a20bac159821d00de010416f80fa874b0bfc24240358952106401a4081801e0204001417d817e05f21cdc3af09250e4615781de824304845ae85ba806312b415a803085a710bc2ce82550e260b4c2f040ef8ca213f41f783ed084215a2050c09f01de02821c6c28b052234fa1c4cbeb1bc208246dd437f840a081c5fe41e383ca078c009813080430044010437d88760eec1d542d587fe0bd20d1c2d5034605921bcc20706c10bce21b82f28203061c080437386e6300214fc4b900fb127c17a407b80f60a7c03e43778c262ffa1b9c61117fd0d5621c83e8863f0d541cf42c7821e0b1c18f812686df148417a42ad885e0ab20e4c05500a20722193c2a5047a0c9c0f440ad893a02b206dc4ff08120ffc20284a309360bd406d854900d1036e0b78169063e1a62012c0db0049009e2b8802686d3185c3098db286c32efc0ec43118c2e0c421acc6190c263b5a1abc6190c263b921aac4a709da0e0a1a9cf2d0e960e74326838086a318643098ec0869f128c295434d869a353c2608ec6869b12fc2618d48869313f424441118692044219cc4d707460ce21a5c49f092d0d1e3098e22837733ac68c8d5b1b3a36140bc8d6882270e440008488819b033477f41118a9e06ea087c1f114a50436088810d103a044c40c410d821a043c48441119152204408888a2868312ec245433d84aa094465c42e58c9e0a4c17b82e48677126c17a41dd8416077422c433988d60f7219bc40901090cd615a84ad02290cce23582f4866337643078dd6845308a4709432f9a9a348c1468d3a82a30544102820b1c190ca6662831b8c26336a0bbc17703e90c6630c8e7a862f393418ac6131ced0c463098d50861f186476b414589e60faa098c36706da0a82095c12b026213740a2430d835e04aa185c055008e310a184c1f70e2a045a183c3c9072500861c984130041005600a8486860b3c940f942cf84121a8a00ac015059d09a600a826885a3005416840bd802a02f2051c0150145058600a816083ab00540ea40e1802a0382055c0150155023600a808c857b005415e423d802a08f2042c0150109008600a802085ff005425542fd802a0bf207bc01501ed0bde00a857e85eb00541bc42a5802a0a9210cc2191b910bce1ff83e8814b06c405242d9835e02a4095814585b20512178c4bf09d10bbe20385ca839b00040e642ed800212041cb42eb80122312174cf9703e90b962038392839b0e3424441cb8c8a16c200cc0d51dcd00560e581cd06d20d8400c801505ca18b417f42e5802a0da41b08300859b0ebc7e240fb89ba03ea134c4d50a460de2132c2790ab508de192812682b7081c1d785690cd20b941ce806508be1d3c3ac870504ca1af40ec85a303ea07cc18782cd0996188c02e815b0f6218a41df415b84d20bb43fa823704a2056a172c5690b7219a2171c25103e504161ac874b004e0e0c099848d0209067e003813d033d077e23882090d96077a0a0c2051e5103ee07d814085c3005c0f3417d813a05f405042d788f207ea16ac4df02c9028e05183ea859f0b3c1ca42d184823e3c1f6416182c2101407b83ec859f0e5c0b08488859710241c942c98b0a163c73542c3876217ca0dbc0d7036d0b061288cd8857f01440258cb2856f09b403142b3843a00240f342ad9ee60ee41ce4081800200dc207823f01021aca153c3490355064e0c982551161085e10b81e4806b000411f801d006a01f214bc04318690a565df81d6851f185474c41db8b26163c0ed8e0a850f184c71d40e381c607620cec2b303390a1606880d719cd0a0630b8d0e84e7364c3088d8e81e303c42c7858504e609fe751860f1d4109ce2c2858f0c26185c76d426b998e184466141b9868606aa0cecd1d055e35c20bac19d19e103c60dc81750b16163c139858f01ae17d4078826b0c2a364c0288e4e81e319441f780f084ef09ac30786151d5d09ae75886111d5906e60ba86190c2e184c2c5858f1dc2163c06b85f503720fbc0788db700a239ea078c4fd07da10841d48485091a03c20dcc6510d3a36dc0258cde82eb06e4135805302e909ce754826f8c1e3a9a135c1b9038707e40e142679d32098e3078e9684c33a6c3088e96837306e42c780530c2e035c02a8d7e837306e430b858f00a2398212fc0d71ac109760288dca84b7184c6c24257851e37a2126c6131d89091e30b8d36848739643098e4082ff05fc6ab423986360a8211ac6171ced08ce06b8c9c845f36e43098dbc845b08ac70986171c7508ae30982298c1e3852113c60f198908963088e908447184c65742219ba2184c6f4421f9c16184c71342198c2636fa106c6131cb107e602981ed80a2390a0efc3b50d15077610f849283b7185c71441d5889210ec1bc41d18a92027a0e7c50307d507260238c3281cf011c63040e181c213ec27980e681c30fb407083ea838f0abc78941bd841207ca0bac05502e900f60ef81bd05060a0401e41c581ae035468a40238bea008a0e1c0d71b0d) (q (ReplayFast.packedGroup 6 0x382078c0310156026c06b80d101aa07ac0dd86170b063682018c25d0ca2102405580d709fa00dc04d81c50466362c6c180f11b0a03bc6c485810b0636340188d908643184c652425d8162026c190804d04b90d0e30b8ca68643026c6158043193501ce5298073021d0afe1a1832084bb011c60f420f808a012c610414787620d4a04dc35d057e023427e80890156026c0d581eb00020e642ca84b5090a0dbc03a80d5028e022c088863d09ba15d412e820f00a20dfa107c4fd07da108432883ef01de05540288bfc835713f401b856d0356083c045436f817e106a0d5c5650b0606ac0454145856a12b41de408d828a0fa41f684fb0119051622281c1011a051215fc36f06ba026c15f80d101550afe1c98651081202ac06a804b057e332464a817919190afe07782be872702d41cc84fd07da09042c1858108ae1514242848d00960f5427e83ed084219441f780ab01aa0e140288747196e324c3a8802c86df0144124c04b1961062e21082490609032613d818b01910d76022805102f6312a17bc61718b10b461ff8521080e13f416841618a8e0c82091c0fb1f821072086c40906aa097205ac0110812123c1f582f70725026e04d865109fa0fb412080b5075210fc19d8484816b163c2c580e109fa046c0f582c50c8616140a380ab07da090406883a9087e1214091848d0166129426e82d100be01d405a83f701bf0d7408640b58096011405a80de81c313f4070808b006e0fac2b28342813713f40f5842b085a02ac04583eb000203441f68409013617ac2a583a70b2a0dbc21840cb82c2032a216c051085910c631d848486df0fbc24680b304960dbc26e88030406081c102803f18290e9e1d38e7c885b0114627442b89fa160c2c0842b011600dc1f583ed0a960d0e0d5835b0686149a215c583008a31dc30b8c5e874b0dbc26283a4873b36742c78daa836f33a40bc81b680c304cc030417f885606640bf839d087210c42198591085910c602a8d751ae6050c67381791a261144214c0d51e1d0fe606a83f8873b115402a8d73073a35942c886171afd0e761cc8431073a1624214445588aa163c12d445580aa10a2218c0551af110ae21585830861109e2138db088a3012402a8c2a885310a46bf43a1884615a21abc7510239082e105870b0f1a0e841ab444d89e212c2223c413072504fe2238be8826b04d409f881a889736b430c8d8888932fa430c8be4888f053c61c427384e6110630c86131b69056e103815a873b081c6bb8d7b02b70ebc211839d02b615ec3a7443d9b0218446be408784a2108c0ad80868877094403144399b1210de3098da884b7096c6cf44359afa184c6b94433885610c61b48d90885b359c3098d6e8857185c3078d8e8853183c6be44278c2e363219ac133066910761d88382856f12347e24027826a009a0ecc0fb00da076214cc2b708e1018e031826d037906660cc8d8684370a6410d43cf84aa0ab2173c3cf05cd038e6b186111abd018614580e28077018401d441b89ba136c01d42d1883e107424d82d106410dbe234836e88230abc1de440f9cc2094476943bd9e4a07d209fcf71027d0cae236864e803f0bbc149801f0b9d070621c81c0803f0cac00f431d877a0c720dac0d5097a06d409542e580220b921a5c4ef06950f8e13a83ea877b126c1de838e863b0bcc18e8275087e10421e2c0d502550cee290833a8747002c7c1432381aa04b2098c49b04e9028e09883230489017e221843f07c6103c20083c50146121400084dd00bd08e622786590471083e1ad8343041d01f626a807c8227106c25c84b305aa10dc1d1829f04ea044a20dc4b909660b5418ec2f304ea0f9213cc2790639106607b82a6882f035c1c441d18a8a07421e5c1ef05e90d7e24f848883df127c0f74333864206e424c42e787960bd2065c001072901be16a849f00de0ccc1c940a18142032c289835f09c10b5620282d480d701ac17344158a7e15141f2441186960bd2205c4110796002c1c94403882a127c278849687f30bd417f84bd09150e2627f80a286bb0d741c483f90416386a13ac4f504e91006205840105e90ff60218bce87f70ad40ef43f9840a0e221bfcd2b1b820dfc08641d9840a0762152c21104260a921fbcd450c1e351a1fac35700da116a1d0c61d0b45037e61180df179903fe07f869486eb31a43088c6c8613186464341f78c2e3212058c0d70155025628080b08127103c34d409181220c2404a8374812302443ac80930741024635e809103ed097e34385cc84bb3c64153848f0166136c0e0c44505e905860b084848307060c0e0858304be035c30b8d568307060c2c1825d0c2e01446df4183830637521f9c4b509090f7e3098dc887bb183c74743db80a2011c6184227844e330a1ecc6130c2e3b221ebc6131d6d0f5630b8cca87a30ac413843a78c263aca1b0c6130c2e3afa13ac4ef05e909c6102836081d309c413a80e886af082c0ec419d833a0e9a16cc0d305b102962b380a4833b042c0ce424b89b63d7a080c00b0495036e06b80da819f033c080430d8c2e0d5a056c0d101590b2e069830c854f004416542098a9e0a9a013c3b30412009c22d43c79b120abc6b543bf80a201546d142a39b3618446cb42578546095a047c28b011d062e1b3818a865b185c62442e7865a174216bc613196909f604f844d04f9) (ReplayFast.packedGroup 6 0x63401680551d11077e023818d8486016c720824d031a312c77f8003002233c42c78e3f03be0ad4726424d805a083e0248e4280b7016c01f802d041e34f4126817f09d214ac253848d04e2001c1a78bdf024634e2138c2cd1a720e8c5ef838d07e90936107802d00a634ea107c05b017a00b41218207041e062e0bf850109d214ac25380f70315083e02d824300a2081c05e802d041e09c4126828d82fe1404274852b094e062a138c0cd1895093601680531c85083e05e802d00ae01141074243807e00b474980551c89083e0bf81ed8a0214ac0dfc0f7058d06de26084e905c5016e02d802d036e05fc2808055037d075e1db8d40837f390408d8d28836f014c02d4137823613c4260837d037d01760db8c8280b700b40f6817f1a76083c74440599d46162474f4025840e00b47288bfb076a016409b81d700b6009202cc05d00b20dc41c041d998c6053c60241c398f2053c60b41b78c1e32020c6c30517f105ce60d814f18f903c61788c0280db014c078403f805a00fc0788053007e00b403680f181ae05fa036c02d00da01440d3406d807e00b40e1403f85aa00b4274852b094e123401f8007069e01b4078818d00aa0ddc0918172831b161402a820c81ef294c07e810e81e300b416a84e90a56123401f8007069e01b42c284a701e201541a98e3e81e33a342c183dc80db1614253806d049a03c409183d681e316141268c0f18320a340ec406d9cfe090c601403f85aa14ac28080bd005a01b401f8f1f0b02050402a80f1033603dc1028177055e06720a0cf0f058d03c66818c031d2e3a541488251028100fe03682d5017a00b402a84e90a561234253850101e2063401f81b705160764607820502ee062c1578d4283b3129c0ec80f6836f34140918bda807f0b0c14584e9036e0abc1388c13012a00fa0dbc1b707a20d32161cd07012a0a020c6c52b091a13a42538e7f18060634121c1231d11063604a826681e3053c073804701e101b616a84e9094e14ac28080bd005a090c1618f1f0b020cd40368377040a062c0c682af082205dc2118cf880db33c45fc8e4b1c9208142dd806d1dd90b0e12182d509d214ac2538501017a00b419a834306ba0ddc102818b06d20abc161817719e50da66958ce1051607620c5c1af14a6043c1638067013a062c04f435d85aa14ac0a784e9094e090c0168335068601240bd4343891a38fc1a1814f06a7048c5fc43438092312a19ac1a71c850b1e0878525058d090e2c28242860b053c62542f1829e3182171c05302fd0b56016817f00a600b40bf8051034e07e2136c05103e7011462840fb890e129c07d411d884604741714105876208140a081f30512041438b41b98cce06e433642339cfe3c3c63041c59c7e3c3c62540cb97ba053c61340bd805a032c0bf80d7017906ee72e8cf702f234ba05ec1c5005a032c0bf80bd046609b40dd805505ad06ee28084e91e7a06ec667860f09863342136c233038a184c2c1861719b508ce026804f038a00b40d340bd84da00b40e2823300aa02f2136c23305ae0712119c04d005a08cc0278e508467013c119425d99fa0bc467a4233805a032c0bf8233038a097414584e9094e053c5fd81d907a2395c04a8e6084bb08cc01680cb02fe1aec67b4233809a00b4021804f18a1083e26084e8838f162460341c5838e00b4065817f038a32fc2748cb1041e330c30785891989083e25382071982094411384bf1976199418241c5809e07120e3c1c70b06089a0e3c583009a05120e2c02d1c86013465e41bf89360fe2065c053005a012c06541bb991e325c666817919790476790811c836f1614609412b8256121a0d5c6171d9d06763098d4c8307185c6a741459c9a04463078e4a81ef184c60c40f18c2631ea06fceb90c1e3ada065ccbd017b184c667408d8c2e02263098ed4807f185c60d402d805a13f401f80e101560fac06b8409011202f40654089807e02ac01681830b2e13f41f5840901ae034406a800101c207ac04680890b2a12d4242808b06de1374088863d00ea03c401880df1a3d03c66e88d2119da37741c88bec817b13f401f83eb081202ac01680bd0062012c65440bd807e0384016804b195500fe27e802d007e02ac32180d7013602f4065cd5b0062356205ec4fd007e02ac04d8643005a02f40188148817b011461d403f807e00b405580d71852010c64c409b89fa000432883ed05a2101424280f7072900fe016820e806303bc0c1402d816200c405584fd07da1114068864301120904328802d013607ac05e803f0b2a032c19d83f305a9032e0db8d94817b00c427e8643013602ac06a80d1005a07ac01f81bb01de10da01fc58306d100b60588031013613f4055865107da0904321800101aa0714222802d1b060cec065402d9b0a10841f781550ad22f946c485831b220e94016814507a61d54101803f0dc60cd2018c09b04ba13f4055865107da035c1f78409084200c407080bd1942327c2b48ca30b060d0a05ec03104ba02ac04d80d70ca2102406880bd036e185c6ca85831b3102f612e80e101e200c4055809b09fa035c32883ed08420fbc0f58569017a06fc1e380910c2e129c6d584850b1212346d3838504da071a05ec03104ba02ac328840d07de035c06a84fd013607ac2c081ab0b0602f40ce8485091a0e143a387111e26109a070c58b0b1e)))) (q (q (ReplayFast.packedGroup 6 0x37b4075811f1d9e306c2078062823f017c03584c10b16161408d80d5090e123408a858f026e037c08f8165000e37b4075860f1d9a3b4421d8c1882cb046c08a81da823f017c03584c101aa163c2c2811b0b26121c2468137022a037c72f8e5d1bfe3984167800717f603ac6e2411580d6035426084e9022a01ac26084e902360b8a08ac5ff01fd03ae03580d501d501ae2c7806a822301540248c58820b01540248c3e81e30c2c6ff40c380aa0124626406b8b0a01aa050c055036d01ae2c5859301e201ac07880c3020a02840c54105828a030e0788593030e01ae03581228143017c22182f30356190c15e84f5014101ae02f8f83002e035c0d083a31e1e0b1427485010a5612cc25c811f020a073424f838b02ca075412b833300d605b417e8603018611ea078c11103ae04440b98115028a048c06b811b00aa3a4c02380f082e704440b981230236062e02a81f9033105ce0888144822b164c088822881bb13a4280852b01ba1a140dc40fd81ae13a4280852b01fa05b2088c3110b26061c0888617022a0abc02a80470246035c295811b091a3ae4767829902e5061e088816780a210ca08dc05f088613f41f641138c2639e2088c6170629038618b80b38c2e044202fc58f0166017c11340b3825a017e0c3805f0b1e044c18e84090336048a038c6170631017e2c78123030e162c2c980e109fa161408d858f00e2105c1f583ed04820ea4242848d0166107c02f818b038601340b3418b9a56014468b407180e2061c2c284fd01c2164c1cc841707d60fb412083a9090a1234059841f00be062c0e181c5059201441ce41c5838a012c1578d908317012c6cc4071830e13f408d858501c2162c2c98625058a105c038818b07d60fb412083a9090a1234059841f00be070c15a81c500960a5a0e2c29900960ff20e1c043009a30fa0c5c0770c4a185c0c541bb835a02220dbc0510331067630c8e42830f06740c381ad8c2e098a0d5c31d02260bcc00583c107560e5421f833a834f001c091419d830e163c044c0891d31066e04d868881fb03f429280dc832718643098ee28323374c30c8dee831f0a3c74d418d8c32185c76c418b9d0a360c7408e07056a064a0c3c58f009e089c027812c8307185c13741799d0e05de3088e8282e3079c13281e882cf34c46998bdd04aa018a0afce530c2239520adc58f0245056675386111d55052e72581358c22393a099c14b1bad04b630b831a82470c3413b411d82ce381a08bc6171c6d045630b828680b3186402c406f893601ba035c0fd00d5043e24d83e2803f101c00f40e986ce03a2085c40905a1041624d829e81ff014c22840e5880e1742067c4050695032e290824a817b0c9407f400783a6001a056c6191cd9025630b8e30810f016470b4061844632b202dccb50c2232e202cc6131c7900fe30c86131aa5009630c861319b9003630c8e32800f001c012800d007e06b2003c025007e00b402a805900c2016c274852b069e001c253848d1d6a048c60b4061807e00b40128055001a342c02d84e901ae01846a584c3035501861578177040a011c0e1405b804a00fc01683be80b3015401f8025005a3b0c006858f0355009605e802d00b6016401280611a5e03340f6802d02fe018402d8059004a34bc06681f280c3009402c8061005a33da012c0bd010e009406681ed010e0094066802d039100960438025040e02f401680510519021e012805900c2016c0168ce500a205fc2748007094e0cbc1fa8be0804b033c01680cb012a113405683f9098202f40ea83ab07860df4066808700b2009462840cf810e01640168e56812b016403080948197021c02c805b005a34ba043c02d001a016c0308059010e025406680cb023614040e440cb808e31d204ac00d005a341c2c78280810f35242c7818280b3081c05e802d010e0164029818a80b3021c02a805b001a01641d980951a6e0ac40e58d3480b3016c02a80590092032a04ac05b00aa01840438ce100b20684695815b0b1234ca043c087005a06dc02a820d0019021e02a805b001a34b42c7824680c3016402d800d005a021c04a820702be1c1c3a88617051605dc1548061094e0d3426183f5015e306c78f8eb880c3121c096848d00c10256006802d0339021e02a800d040e057c38583630c2e0a2c02c805b017a00b4029804902fe1404274852b094e12340728171021e34dc065809507ea34b202cc00d00b2063c02dc00d005a016c0d3808700b600340ac871706d63cb4157861302f200b4029804902fe13a42538117032218b430b8c57030e053c12e845b17b1021e02d800d021600fc016808701a206ea043c05b001a05e4029828480b700340ac871706d60abc1bc82890c2605e4016804700aa01440bf84e9094e04540998c7b019e066a006c00d005a035c0fc817e80b300b406b805102fd003602c800d048600b402a823280b3003412181c4801b090c0c6839900b600fc01681eb06f6077c02c8207075e17f408e814f00ea058c04380550bfa3a6409a800d020a094479b4135821604d468140879806302c04381c6823b31840438c6a80b307647498205023a1aa402c4243808e09320efc18d00b600b40ef8207075e390c2fe815b1c9a162472441df807e39120c6c27100b6090c0c681df005a0154078c0f118c23bfc7878d030b1e39fc1fd8e9884e3) (q (ReplayFast.packedGroup 6 0x412061c0c301be072c00b80e702e2312c037820e81cf030c06f81cb002e088c03780e68447030c110c04706e9072e71f81b7808e3172061c0c3002e184c0db817100de072a0fdc0491cbd06de06181fb002e01bc30981b683f718643098047190d04962c48ee48187184c06f8e5301be030c0fd8051008e04920fdc619008e31ca085c04718e1030e06f81de8137077c061406f8216026c037834882db01440238c2e820b033c00b84ff020a028c11b80d302d904ae261812a83e7316c0228d808187030c72840e780aa039a0b5c66f041205aa042c4070109037e06f81f300be07ec720420d80a236120ffc001015507ee0238c5e83e7017c30981f301be39640fd80b107b507ee023805518e907ce06f816700be06220f8c4fd021d037e06f81f117a22f4c30c8bd700a201545e780b117a907c606f81f1008e01245fd413b827604e20f8c1f10162011c0228be283e3011c1b940df83e2037c0f9815b01fd07ce0f981fb00aa31820fdc61900aa31fa06fc3b101be07cc0fd8067032d07ee30c806700a230e20f9cc5b0c32312a0f8c1f102b603fc06fc4fd0ca2037c1f641f1808e05c2033c0d700cd05e61a8817883cf01340b8415d80aa05720efc055008e31ba04bc09708f507762c18122837b01441394089811206f20edc05104b507667218049189607640a78bf883b3056c0ebc1f90869075672f81cf809e32d20e6ce5f1cde2ffc21183f102a906de02a81b68397397c0248c568393093c16040f381e61a920dbc04718f5067e0cf81e482e306840a5415d86b20982079cf210b39036606c847506ce03ca07fc15d01fe0662082c1e905c205c413c816c81a7005c11c40c781a6031a078c10501e106ae012826a80e7034c039406d80da012a01bc0370095066e2c4833081131af4044418f80be05860b0818b801608820b0c58902370aac198403180be00c2072c6111cb1010e026804318b10366177832b01c902263a687590235012e07b804b0b1a002a032c6130611012e2c880650096089a032c18b0097036403280890c0a01340258d7281b3019406c86190c260194026804b0086058421e860518b505860588d7c824b02c461740d9809a012c027804302fe18146284089809a0222037c49f09fa066c0b0806e8113010c625406581120724027858d0356036407b80890732063c0e583b1024a1094032848d0a560982092c1b7024a1d1c21083568397035c1c48e7e831f06ac06b8389180504e609c8c0881b3013c04480f703560364026814a81b302c4274834f1d2e300c2538d0305220fd406c40898316013c0c786170b2202220c7c1ab01620094026818e836f13fc06b83450839063e30980b1031d06ae0db81ab038f071c0268c9c8393330c30785911989071e02881b6838b101c0ff41b7835635cc0d5824881b3161c74940c98192036413d41ab835606dc19041c38c32335a0dbc05103560b5a0d6c6191cc506ae026804b086906a630c8ee28343184c0c741918c3239520c7c6191cf104ee309813a831b186461c418b8b2204b20c4ce910c223a320b3c05f0221053627f80d700d20d7c20c81e08223184c0a640f780be027c052ce8d0b220f7204fc05f0b220f62046c407039d01b62c8803680cf13fc0a9403780ce00dc1f0806c80cf019c0a28055006d019e30b8123006e019c0a7811080cf0f84171805f09d214ac7c180c709aa131407585490a8a027c03380a4806f03dc01b826701ee023401bc12309fa02c40868587006e059c0cb8d73008a312a0b3c6130162059c0a0c05f1cb2394c0778e6881ef062c0c4861304cd031e274852b0a0206bc0f684bd096e03dc0a080c6831706240d68ed48313017c2c6818901aa048c27e865107da090422283a50ada0afa0c4c0ab0245061e0058de682b70ec40ad4169831a063a03fc28300fd039607281fb05dd0576029826c829b18647654039817e001401c41498766077209bc5d50265043e06a810e8267002c02f8220821b02ac086809a82370ebc18f40db81b604ca08ac0d7029e130c17c81af019a0f12010c01101ae005424d8021091613e41e5807d88260c1a010c4bb00fa0082018c64f0106007c19584568017045408d800b026e035c6aa803100a6371209bc05101ae00c40bf411b822a057406b814d01ae04da08ac115043101ce00180730235045602a81148017002c0a44115822a05a40c8817317de053c0238c3c82e70ec40ad80a082d3105c0a680ab026d05961d881538916054c244415b89d214ac0a9c4a7056d05360288d56826f18640288d6280e713fc03981f0823f1644091411b89fe06fc24441158016377c6e780ab02a501ce039818900d20f9c25b81c081bf10841f7815480fb0f2403e400b81be002c6df410f8986122a075c47d098a15240b4400b80aa037c0058dd281bf0f7c02a81a90017037c00580df01d6042e203865081d7101c3278293003e0bb4195827502620e3c1e68339090d037e07580df0812194406d40df81d6037c04d80da81bf037c06d819b09fa0d24085849f082a164419940eb9bae03ac204814c81d718446ed809b0155037e11780df005a036e30c86131bed002e203800b0816043c1cb406b81b601aa06fc02d026501ae0e083e680c7371c0038e7080bf056c02f806b01aa13042438137091a046c2c2858f0b16045406f8165000e) (ReplayFast.packedGroup 6 0x1fe05e816a80f3013c2c6859101b900de02786bb00f200dc06b852b0a0213a42c384b5017212942e980b70a4a01fa03cc00f0d66174432c86870541013e081806d011a017c0a184e9094e041402783a30106160c2c48079001600c430980cf1c1a2fcc14883f4809f032c027821e8107050c295849b080613a406b805f018e020c07582fb1e1e049a082c05f0cae021406480cb068d040e00b8f828203183c712404f809e018205ac613188101be08681ff016a01ba041c05f0a5613a4041849b098903ee00c80ba814b029470440f581ea00ec00c81bb0b22382a07ac01901d20154059c0b30b223932069c0e9043d028605081d68147034c78780a3044503a602a8df8819f01b467740c980fa382205dc6130061026630880308107035c27c81b102dd00c6041821f00623814058809881070154702403180b2384a00fc031080e033c1aa8083003e0bd406480ba80230714008803505c9036619f83b90601030e10982a5047a097a009c01303fa08f406181e480b7036402d402581b2009206fc0d90355036e27f80d702860a4c0a6810481ab03540d240d981b6164406c40db8652185c11340d980c2032e00c8007031d02160428dfc81930f3406c403b83fe00ea021c043196d02ee203849b071d00b600c802c817302ec05c84888177122424580bb04d1030e152823d05350306181823b042a00742c3800904360c9c10a8009033e04f415c81b3025102fe0d0800700320862053c45305b6113a042c0191b86001c72d402180be00160028613010a388c3098e050c262fdc04c80211c6a38e40a48e2e813301446b740858c26388c3098e050c32184c5fb80511ade021402a8e1902b638aa042c0d7016213fc0b28e20805f01340278dfe800b074c0028613195e01347024005817e00147c1802f029e0354042810702f90216074825906b6040a040c00702bd01f602f803c80f7006409b8df2807b00f4040803d00323742015c2050762120c0158707091a1d4407d403d80fa01ec042803d000e06f406b8067029e0ec409c403d810a001c1ba807d008a00f203ec07d0109022e00c818e810b00640cd800a8103001c0c4407b809a01ea03ec00702b901ee03d8019031e001c0d5407b80f6069c00c833080f701ec03e8019005a05e203ec14300fa004401a407d803200b4110406b819e13fc244849b00d501ee0ae8079800e00642c4818a80830be4261810f036a0f140d785048073006406d40338c2e186464440278c3231ca00cc05f00f6009c00c80790186010419b803309fa022c328824107da152c1f7842108ae184c7298e5902aa2ffc01c814080f7006403c80c3008213f404585eb07d901e601380191c8201e402083371c7e03bc0a24079804e00640208c4b016201146b94041804e05c201ec41704e5009e00c80270102030c01e804080770cdc03740278032009c01d816700be02c40ed403b804e00ec30980c300320104019839901de022c05884fd0ca20fb412083ef0842152c2f5815508ae014407a803917cd01060138079018500ee00c8027018600ec02f8613066e3aca01dc019004e030c01d80b1066e184c0288d968077009c061803b003100d601a8f188077003c01986130c2e18641a881251dbe102478c80cf054e05347718035075a00ec0d583cf1db9009e00c8041004e00cc02f807d011602c427e865107da09041f784210a9617ac22b820d0ad20554028807b17c901f603c804080f700e46c44079801e01447c1827280830064110803d8162065a013c019004e00f40bc80b100a2360a01ec337003100ee03e8109019100d624d814d019e10240e081e10262030403d4027836e00640198085032d006611b83350032009c11b8613039d00661078027003208dc0078033006a1acc00e823f04060b74150832502ae01e4053861300be394c72c8bff07620ba41578053047100d601382370032017c107800f0066184c30b8e6f1ca639dc72c83f10b1239cc0e684231f0600e42b480f4804f08dc0b8805f1c82006471f81d901ae075a00cc237066a017c00c8027046e184c0ea4027846e0e7c6584019846e00cc0ba8019043a083c007803303de10a401380bf1f06040401d809901be0b9c1c381d10909009e11b820f0c26185c73b8e5917fe34d40298435004213a40138e688033087411b8e41046e392c107800f006607ac2148d2903f23c7c00c8041006a032c722803d1c9a068c1628e471c9217d415a857683f308dc1078bf9016639340fc8d73004213a40138e44847335f45298d34843b08dc0b84039801e0874159868f00720b7c1504237841e003c7c180a0846703542ff4027894e009a020c041029d032e06a80d703de003c05f8099020200ec13e80df01960b9c2a484848083035406b81ef001e02fc04c81010076037c06582e70976121200cc04105d6006408441459c8a160c0a2422f9afe011462c4223889e09e417040e78c22316a06fc1ef09ee0bfc17384468187017c073861318ae039c11180c30c26002406f80b1008a35f2111c17101cf083c0618223001201bc02380e68447030c10786190c2e088c023822f191202c40288c36845f039c058858300a230bc0778c3481cf186400480e684471864004804707b602c4073420f8186002406f41cb989a01146ba40e780a23e0c61c40df9f0603fa042c08501ae))) (q (q (ReplayFast.packedGroup 6 0x2f46324021803e00740018591017a07da008c0190006383c0088c44803f00741bd8003001601b400f80391c1e311401080e88073000c003803900b6391a01cc007000601f401b804d0385007e0018e651d3a38b401b804d19a500760238045003e012400e401f803e011421a401f814a012400f402d8c2239d200fc01f0c1e015c01681bf021e010a016c0091c8602c40b8401f808a011c6be802d0092397c0588e790c2a39dc087801e803b00e400e84ff033900e60cc84fd087900b627f81fa803f0024725401d8a0200b2009c0190006018a007c61900fd000e0078013003a007c00186190072021a00ec01f00be00740098058803f000c0358041003e18640018112803f007c0358617008e18640018589191201cc0498052803f01ac00f806f0006016c03cc03700e7013406f405b840e00dc30c805b1caa03cc73a406f804e000c0568027006e000c30c804d19a901ae0e9806d00b30164035401f818e007a012c05f01ca021200fc06f003e000c0f3802480b3000c02c401f803e01be009806b800601a2020c07d0295007e00180090246000c0a18589003e0102009c5910006048a007c00f00be000c088400f80be3a34112800380be000c0b0800f000601b4037801302fe001c041401184660022007c0110007004c00181ff001e03fa027c61300f900460c7806d000e08b40358073009e001c036801300be160c03c84fd016e030406184a7096a123420083e5084200446b481191ad501ae003804f00da01ac0f880798092087a039c06d000e0472027c18f000e01b408e818f009e01ae003806d0459013e003806d0062004c0278613000e359c62080cd0021013e003806d0062160c02780070169013e00380310172184c5f9807f00d633ba008c011009d01c65f980b9188101ae0a8812080d305c403e809680cf1844077402b83a601b401b802a80a7001c038805502d101461178051008e30da01bc029003202bc0054029804e00dc02980190016001c014800905f21234261806700d2001c028806b017226c430c83731caa023c67f406b800e18640f940298012164426182f9022a3e0c0d780a9059603e406482bb0052027406c825906ce11da034c007087a094402386190546112c04480c480cf001c0048143013e126c0338069008a1102034c00700c9019e1d182d880a7164405d40378012164401b8e0300a635b408a80730615014e01b859100a2380a01bc01901ae002a016c4ff1cc500ae07580f1043e02e45f883b100a618640678d650a02021a013c5870176009c005800703b9009e00c858701750026008806d017a009c0088047001202ac2c88070801300b4013804700920044015806d01fe3e0c0048bfb02b606b2016c01100da00dc01680b3013500de059808c805b009c008806d01b6011c0558190804f05ec001801100da005c01681df0156009a016c011005601b4004861900aa014401683b1006e02ac0338c38806f01540b98c7e805b2f540558bd68057017c1ec8591002302fc05d80dd017602fc01b82af002200ac03484a7012201ac06f402b805a01e40d04011802202ec05f8037005600640c78619005a0abc75d8e550462011c14a8c73040a038a015c0bb017e00b40158171005a011c03284ff005a0344071c0b9027500ae00880bb017e00b400c80fd008e01440c680b901c618642248daf046200aa07ec02d0341004605f80bb006e03f430c82af0032063c3098011005a040c10281f50e2e051c76041038172307207ec619005a184c64380471cf103ae30c80ea817f02ec05f80bb0032063c003861300aa0c3a077c21f01d702ac04340e9822e383a03fc05f00fd02be003830c8147081c1d780ed07361d3c3c680af0e96129c051838281bb00b40b340d7800e064a059c0170005028e24680b28003000405140d180020592015c001005501ae000806a819f00040a9408980020222064c0010255031e0008f1e818b000409f40c380020d02060c001069100560008014817b00042ff40ab800202aa05cc001029d02de00086888167000424340a580021222050c0010251027e0008f0e8007000400140998c22021a04bc099010d02360b681ca807f032c19e40358032087a000c001006a01f402f803f003900d601a80010c2618640038e790002035c01a800700f3014422040358002006402f818b0b12000400c82aa8003000401a80790b22184c028823480f301e406b843280f3164401ac0bb0003023406b8079016600042c380d101ae071c0508051032e00d46c48d8301de364c30a85911b21023602f80a5013e02ea041c053043d01fe0648e4080f3359c027c0511bf100fe0038170807b0db41b282450cb100de01b8613006216441884037803207ac01b8185000e00fa01bcd2700fa34a2009c037002600f42c18587045100f60098587017600de00c800700be062c2c08012803b006401e8dbe8027004c05880cb043e02ec074401381ae02c42c8806d00fe004c0418036802701b400e804f00be13a42c6850100f214ac2508013037212dc06081bf07f217242e28163018a025a01bc591009e01b400e858d01fa00dc0f4408385fa07f403c40138a0201e429581fd0026127417e84c50d4219ba03fc23b0422078a01bc52b0a0201fa00ec6bb047e003c00e86b3006e085c32c821105420d6c061858d08e5) (ReplayFast.packedGroup 5 0x1040028008801b001400c8009806208ac2c180008007000c002c5870001000e012800300be0f6403e81010061000e02f807f022201fc004810f00be13f402a800280030004002807f01f6017c000800500fe003c09986130062001c7654005800203da001c21f006a001c0c34001802200040018005001a0024009400d81aa012a002c0110b2200141b0800d0c1e0014741400d800a3a12001c11f00210006008811f0022003404f800300da004c00b8143001200a401e80150002127c053801b003a0a7410a83030d263dfc100401d81420c8c104847d0cd5006e006801100da005c00a849f0026000c0538143000200a40c0401381ea01b2006c011001a001403680bd00261854008806d017a003400281770052042a009c047013602ac6394011803a004400d80050026381c30880870076034a00ec6130025004600986130036000c70780110036007410f800d001638340a4804900e1007600980210037004c027800c802700c4006807900f9004600680050022004c2c88e1d003201f40058619000e3af2009c011001a004c00d85910061006e03e807b000e06a2009c00d0c26010c03680f502b100460c183ba801b003400580191e8a1644070400d801a00140e9806d002200c410380031ce639bc2fa82d301be00dc7254011803600440098061013202ac01740138c22032c65c803f002610bc011401b9c06001c0164011802202046fd4011813e004400d804900cd006e00380370269004661f800701cd003673486131c89001602f8011003a0014733800d1c020064005801f00ee32cc12a801b01722ff200dc01906f6006c10283b102c601d447c401f800a00440068e010032002c0158e44801b003400e4005803a0014006c0bd00d9001600f8011000a02ac006804d006e04ba002c0330016007c00e8011000a003401b804d00aa3332002c00300be001c0028094806702f400e401f802201f470680110b2209fa00ec011003a017400e801118a6318c014804d1845004601c8011003a007c019804500fa3102022c033008a311c01b804d1849011601983af008a014c0308029065900ce62a8053187d007e01c801d003e312c2c882f6803f00e41d78011003a00cc633801f18c2033c27f81948067007401c8591001201340198617025a07b402840538032028c005404380fa384201cc011007202f4021404584a60ab2021c00b00da00c4003820701da1c3c2ec806902e200dc0e44039802202f4005803900da019c003861300d100e61d783f106260e84309874b041600e2020c1eb000e01a201cc0b9180d00860558098803f0fc41d04011803a007c00880030042)) (q (ReplayFast.packedGroup 1 0x1c03e800500c9000e0458001800600c4309860f00023852002c0bd0002000c1168001034e046a000c5890001000e2c680018002000c013800d0016) (ReplayFast.packedGroup 0 0x1019605c402380010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25986 : (runProg 6 (evenMask 217) (s25986,get4 s25986 0) p25986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h67 h85 h89 h105 h115 h122
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s25986 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4867,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z983 u67 67) u81 81),Z5815,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1953,(R Z6828 u85 85),Z1953,Z1953⟩,⟨Z2867,(R Z7572 u85 85),Z2867,Z2867⟩⟩,⟨⟨(R Z298 u69 69),Z5142,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1245 96),Z6070,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 Z2116 105),(R Z7024 u122 122),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3182,(R Z7693 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z506,Z5339,Z506,Z506⟩,⟨(R (R Z1514 u85 85) u89 89),Z6300,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u105 Z2340 105),(R Z7239 u89 89),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3462⟩,⟨⟨Z694,Z5583,Z694,Z694⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6548,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z7433 u85 85),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3761⟩⟩,⟨⟨⟨Z160,Z4981,Z160,Z160⟩,⟨Z1037,Z5870,Z1037,Z1037⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,⟨Z2959,Z7596,Z2959,Z2959⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5192,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1356 u89 89) u122 122),Z6120,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u105 Z2169 105),Z7073,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨Z3253,(R (R Z7720 u89 89) u122 122),Z3253,Z3253⟩⟩,⟨⟨Z545,Z5389,Z545,Z545⟩,⟨(R u96 Z1549 96),Z6346,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),Z7311,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3515⟩,⟨⟨Z742,Z5662,Z742,Z742⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6620 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7459,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3830⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5063,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1142 u85 85),Z5980,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2015,(R Z6960 u89 89),Z2015,Z2015⟩,⟨(R u115 Z3045 115),(R (R Z7634 u85 85) u89 89),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z383,Z5248,Z383,Z383⟩,⟨(R Z1408 u89 89),Z6180,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2230 105),(R Z7124 u89 89),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3333,(R Z7767 u122 122),Z3333,Z3333⟩⟩,⟨⟨Z614,Z5487,Z614,Z614⟩,⟨(R u96 Z1601 96),Z6420,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R Z7351 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨Z777,Z5716,Z777,Z777⟩,⟨Z1848,Z6696,Z1848,Z1848⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7502 u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3876⟩⟩,⟨⟨⟨Z262,Z5101,Z262,Z262⟩,⟨(R Z1200 u85 85),Z6026,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2045 48),(R Z6984 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z7665 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z478,Z5287,Z478,Z478⟩,⟨(R u96 Z1452 96),(R Z6246 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R Z7176 u85 85),Z2295,Z2295⟩,⟨Z3418,(R Z7849 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z650,Z5541,Z650,Z650⟩,⟨(R u96 Z1646 96),(R (R Z6482 u85 85) u122 122),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z7409,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3660⟩,⟨⟨Z923,Z5751,Z923,Z923⟩,⟨Z1871,Z6771,Z1871,Z1871⟩,⟨(R (R Z2810 u51 51) u53 53),Z7525,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4904,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5832,Z999,Z999⟩,⟨Z1957,(R (R Z6836 u89 89) u122 122),Z1957,Z1957⟩,⟨Z2890,(R Z7579 u89 89),Z2890,Z2890⟩⟩,⟨⟨(R u5 Z303 5),Z5146,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1307,(R Z6090 u122 122),Z1307,Z1307⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z7036,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R Z3207 u122 122),(R Z7697 u89 89),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z511,Z5357,Z511,Z511⟩,⟨(R u32 Z1521 32),(R Z6308 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R Z7262 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3493⟩,⟨⟨Z706,Z5603,Z706,Z706⟩,⟨Z1751,Z6562,Z1751,Z1751⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z7438 u89 89),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3793⟩⟩,⟨⟨⟨Z178,Z5014,Z178,Z178⟩,⟨Z1041,Z5883,Z1041,Z1041⟩,⟨Z1992,Z6932,Z1992,Z1992⟩,⟨(R u57 Z3003 57),Z7610,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z354,Z5202,Z354,Z354⟩,⟨Z1360,(R Z6128 u89 89),Z1360,Z1360⟩,⟨Z2206,Z7085,Z2206,Z2206⟩,⟨Z3264,(R Z7728 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z559 u67 67),Z5412,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1559 96),Z6372,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R (R Z7332 u85 85) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3533⟩,⟨⟨Z747,Z5679,Z747,Z747⟩,⟨(R u115 Z1808 115),Z6660,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2671,(R Z7476 u122 122),Z2671,Z2671⟩,Z3858⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5067,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1148,Z5990,Z1148,Z1148⟩,⟨Z2021,Z6969,Z2021,Z2021⟩,⟨Z3075,(R (R Z7639 u85 85) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z404,Z5259,Z404,Z404⟩,⟨(R Z1412 u89 89),(R Z6188 u85 85),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2249 48),Z7131,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3341,(R Z7794 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R u5 Z620 5),Z5521,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1608 96),(R Z6440 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2434 112),Z7362,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3635⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5728,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1856,(R Z6708 u122 122),Z1856,Z1856⟩,⟨Z2780,(R (R Z7509 u85 85) u122 122),Z2780,Z2780⟩,Z3880⟩⟩,⟨⟨⟨Z286,Z5110,Z286,Z286⟩,⟨(R u32 Z1216 32),Z6036,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R (R Z6989 u89 89) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7675 u85 85) u122 122),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z488,Z5298,Z488,Z488⟩,⟨Z1466,Z6260,Z1466,Z1466⟩,⟨Z2315,Z7192,Z2315,Z2315⟩,Z3432⟩,⟨⟨(R Z666 u69 69),Z5550,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1650 96),(R Z6492 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),Z7414,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3680⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5764,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6792,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2823,(R Z7536 u122 122),Z2823,Z2823⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4921,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z5837,Z1016,Z1016⟩,⟨Z1962,Z6842,Z1962,Z1962⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7584 u89 89),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R u5 Z314 5),Z5164,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1327,Z6100,Z1327,Z1327⟩,⟨Z2154,(R Z7050 u122 122),Z2154,Z2154⟩,⟨Z3222,(R Z7704 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z522,Z5363,Z522,Z522⟩,⟨(R u32 Z1531 32),Z6318,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z7294,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3500⟩,⟨⟨Z724,Z5649,Z724,Z724⟩,⟨(R Z1760 u97 97),Z6580,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z7442 u89 89),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3813⟩⟩,⟨⟨⟨Z184,Z5053,Z184,Z184⟩,⟨Z1102,Z5954,Z1102,Z1102⟩,⟨Z1997,Z6937,Z1997,Z1997⟩,⟨Z3018,Z7621,Z3018,Z3018⟩⟩,⟨⟨Z360,Z5223,Z360,Z360⟩,⟨Z1375,Z6156,Z1375,Z1375⟩,⟨Z2214,(R (R Z7107 u85 85) u89 89),Z2214,Z2214⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7732 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z564 u67 67),Z5416,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1574 32),(R Z6392 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2404 48),(R Z7337 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3566⟩,⟨⟨Z765,Z5697,Z765,Z765⟩,⟨Z1822,Z6672,Z1822,Z1822⟩,⟨(R Z2680 u114 114),Z7484,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3862⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5071,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1161,Z6008,Z1161,Z1161⟩,⟨Z2025,(R Z6974 u85 85),Z2025,Z2025⟩,⟨(R Z3101 u122 122),(R Z7644 u85 85),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z5263,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1430 32),Z6210,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z7150,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3359,(R Z7812 u122 122),Z3359,Z3359⟩⟩,⟨⟨Z628,Z5529,Z628,Z628⟩,⟨(R u32 Z1631 32),(R (R Z6452 u85 85) u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2456 48),(R Z7395 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5738,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1860,(R Z6719 u85 85),Z1860,Z1860⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7513 u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3886⟩⟩,⟨⟨⟨Z290,Z5127,Z290,Z290⟩,⟨(R u96 Z1229 96),Z6046,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),Z6999,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3158,(R Z7681 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z495,Z5306,Z495,Z495⟩,⟨Z1482,Z6276,Z1482,Z1482⟩,⟨(R u105 Z2327 105),(R (R Z7227 u85 85) u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3437⟩,⟨⟨Z671,Z5564,Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z6516 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z7421,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3719⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5784,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1930,(R Z6806 u85 85),Z1930,Z1930⟩,⟨Z2833,(R Z7554 u122 122),Z2833,Z2833⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨Z87,Z4940,Z87,Z87⟩,⟨Z1025,Z5862,Z1025,Z1025⟩,⟨Z1969,(R Z6860 u122 122),Z1969,Z1969⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7589,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z335,Z5184,Z335,Z335⟩,⟨Z1347,Z6110,Z1347,Z1347⟩,⟨Z2162,Z7068,Z2162,Z2162⟩,⟨Z3233,(R Z7710 u89 89),Z3233,Z3233⟩⟩,⟨⟨Z539,Z5372,Z539,Z539⟩,⟨(R u32 Z1535 32),Z6336,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),Z7298,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3506⟩,⟨⟨Z738,Z5657,Z738,Z738⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,⟨Z2645,Z7451,Z2645,Z2645⟩,Z3826⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5059,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1121,Z5962,Z1121,Z1121⟩,⟨Z2007,Z6945,Z2007,Z2007⟩,⟨Z3035,(R Z7627 u122 122),Z3035,Z3035⟩⟩,⟨⟨Z377,Z5230,Z377,Z377⟩,⟨Z1403,Z6170,Z1403,Z1403⟩,⟨(R u105 Z2226 105),(R Z7117 u85 85),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7746,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z590,Z5459,Z590,Z590⟩,⟨(R u32 Z1580 32),(R Z6408 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z7343 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3615⟩,⟨⟨Z772,Z5707,Z772,Z772⟩,⟨Z1844,Z6684,Z1844,Z1844⟩,⟨Z2750,(R Z7490 u89 89),Z2750,Z2750⟩,Z3868⟩⟩,⟨⟨⟨(R u5 Z250 5),Z5083,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R Z1196 u85 85),(R Z6018 u122 122),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2029,(R Z6980 u85 85),Z2029,Z2029⟩,⟨(R u57 Z3106 57),(R (R Z7657 u85 85) u122 122),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z459,Z5267,Z459,Z459⟩,⟨(R u96 Z1445 96),Z6228,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),(R Z7167 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,Z7817,Z3395,Z3395⟩⟩,⟨⟨(R u5 Z638 5),Z5537,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1642 32),(R Z6464 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),Z7401,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3651⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5746,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1867,(R Z6752 u85 85),Z1867,Z1867⟩,⟨Z2796,(R Z7520 u89 89),Z2796,Z2796⟩,Z4757⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5138,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1238 96),(R Z6056 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),Z7010,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3166,(R (R Z7686 u85 85) u122 122),Z3166,Z3166⟩⟩,⟨⟨Z500,Z5330,Z500,Z500⟩,⟨Z1486,Z6288,Z1486,Z1486⟩,⟨(R u105 Z2334 105),(R Z7234 u85 85),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3454⟩,⟨⟨Z679,Z5579,Z679,Z679⟩,⟨(R u96 Z1658 96),(R Z6532 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R Z7428 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3756⟩,⟨⟨Z967,Z5788,Z967,Z967⟩,⟨Z1946,(R (R Z6818 u85 85) u89 89),Z1946,Z1946⟩,⟨Z2862,(R (R Z7567 u85 85) u89 89),Z2862,Z2862⟩,Z4857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4875,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z989,Z5816,Z989,Z989⟩,⟨Z1954,(R Z6831 u89 89),Z1954,Z1954⟩,⟨Z2882,(R Z7574 u85 85),Z2882,Z2882⟩⟩,⟨⟨Z299,Z5143,Z299,Z299⟩,⟨(R u96 Z1247 96),Z6080,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2122 105),Z7025,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3184,(R (R Z7694 u89 89) u122 122),Z3184,Z3184⟩⟩,⟨⟨Z508,Z5342,Z508,Z508⟩,⟨(R Z1515 u89 89),(R Z6302 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2341,(R Z7240 u89 89),Z2341,Z2341⟩,Z3463⟩,⟨⟨Z695,Z5585,Z695,Z695⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6552,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z7434 u89 89),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3762⟩⟩,⟨⟨⟨Z161,Z4992,Z161,Z161⟩,⟨Z1038,Z5871,Z1038,Z1038⟩,⟨Z1989,Z6895,Z1989,Z1989⟩,⟨Z2962,(R Z7602 u122 122),Z2962,Z2962⟩⟩,⟨⟨(R Z351 u67 67),Z5196,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1357 u89 89) u122 122),(R Z6122 u85 85),(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u105 Z2171 105),Z7076,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨Z3260,(R Z7721 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z548,Z5393,Z548,Z548⟩,⟨(R u96 Z1556 96),Z6348,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),Z7312,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3521⟩,⟨⟨Z743,Z5668,Z743,Z743⟩,⟨Z1796,Z6624,Z1796,Z1796⟩,⟨(R (R Z2652 u50 50) u51 51),Z7462,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3831⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5064,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1143 u85 85),(R Z5982 u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2016,Z6963,Z2016,Z2016⟩,⟨(R Z3048 u121 121),(R (R Z7635 u85 85) u89 89),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z389,Z5253,Z389,Z389⟩,⟨(R Z1409 u89 89),Z6182,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2231 105),(R (R Z7125 u89 89) u122 122),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3335,Z7770,Z3335,Z3335⟩⟩,⟨⟨Z616,Z5505,Z616,Z616⟩,⟨(R u96 Z1602 96),Z6428,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),Z7354,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5720,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,Z6698,Z1851,Z1851⟩,⟨Z2774,(R Z7503 u85 85),Z2774,Z2774⟩,Z3877⟩⟩,⟨⟨⟨Z263,Z5103,Z263,Z263⟩,⟨(R u32 Z1209 32),Z6030,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z6986 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z3124 57),(R Z7666 u85 85),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5288,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),(R Z6248 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,(R Z7177 u89 89),Z2305,Z2305⟩,⟨Z3427,(R Z7850 u122 122),Z3427,Z3427⟩⟩,⟨⟨Z651,Z5543,Z651,Z651⟩,⟨(R u96 Z1647 96),(R (R Z6484 u85 85) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),Z7410,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3672⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5752,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1899,(R Z6781 u85 85),Z1899,Z1899⟩,⟨(R u115 Z2820 115),(R Z7528 u122 122),(R u115 Z2820 115),(R u115 Z2820 115)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4910,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,Z5833,Z1005,Z1005⟩,⟨Z1958,(R Z6837 u89 89),Z1958,Z1958⟩,⟨Z2891,(R Z7580 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z308,Z5147,Z308,Z308⟩,⟨Z1315,(R Z6092 u122 122),Z1315,Z1315⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),(R Z7042 u89 89),(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨Z3208,(R Z7701 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z512,Z5359,Z512,Z512⟩,⟨(R u32 Z1522 32),Z6310,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7266,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3495⟩,⟨⟨Z720,Z5624,Z720,Z720⟩,⟨Z1753,Z6564,Z1753,Z1753⟩,⟨(R u115 (R u113 Z2613 113) 115),(R Z7439 u89 89),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3794⟩⟩,⟨⟨⟨Z180,Z5015,Z180,Z180⟩,⟨(R (R Z1064 u17 17) u53 53),Z5930,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1993,(R Z6934 u85 85),Z1993,Z1993⟩,⟨Z3005,Z7611,Z3005,Z3005⟩⟩,⟨⟨Z356,Z5203,Z356,Z356⟩,⟨Z1372,Z6140,Z1372,Z1372⟩,⟨Z2208,Z7086,Z2208,Z2208⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7729 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z560 u67 67),Z5413,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1560 96),Z6380,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),(R Z7333 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3559⟩,⟨⟨Z748,Z5683,Z748,Z748⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6664 u122 122),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2672,Z7477,Z2672,Z2672⟩,Z3859⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5068,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1149,Z5992,Z1149,Z1149⟩,⟨Z2022,(R (R Z6971 u85 85) u89 89),Z2022,Z2022⟩,⟨Z3077,(R (R (R Z7640 u85 85) u89 89) u122 122),Z3077,Z3077⟩⟩,⟨⟨Z405,Z5260,Z405,Z405⟩,⟨(R u32 Z1419 32),(R Z6192 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),Z7135,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3351,(R Z7795 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z621,Z5524,Z621,Z621⟩,⟨(R u32 Z1627 32),Z6444,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2435 112),Z7371,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3639⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5730,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1857,Z6712,Z1857,Z1857⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7510 u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3881⟩⟩,⟨⟨⟨Z287,Z5116,Z287,Z287⟩,⟨(R u32 Z1218 32),Z6038,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R Z6990 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3154 u121 121),(R Z7676 u85 85),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z489,Z5303,Z489,Z489⟩,⟨Z1476,Z6264,Z1476,Z1476⟩,⟨Z2319,Z7193,Z2319,Z2319⟩,Z3433⟩,⟨⟨(R Z668 u69 69),Z5561,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1651 96),(R Z6494 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),Z7417,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3708⟩,⟨⟨Z936,Z5765,Z936,Z936⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6796,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u115 Z2830 115),(R Z7543 u122 122),(R u115 Z2830 115),(R u115 Z2830 115)⟩,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4926,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,Z5849,Z1017,Z1017⟩,⟨Z1963,Z6848,Z1963,Z1963⟩,⟨(R u57 (R u49 Z2902 49) 57),(R (R Z7585 u89 89) u122 122),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨(R u5 Z315 5),Z5167,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1329,Z6102,Z1329,Z1329⟩,⟨Z2155,(R Z7056 u85 85),Z2155,Z2155⟩,⟨Z3223,(R Z7706 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z531,Z5368,Z531,Z531⟩,⟨(R u32 Z1532 32),Z6320,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),(R Z7295 u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3501⟩,⟨⟨Z735,Z5652,Z735,Z735⟩,⟨(R (R Z1761 u97 97) u114 114),Z6584,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7443 u89 89),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3820⟩⟩,⟨⟨⟨Z185,Z5056,Z185,Z185⟩,⟨Z1105,Z5956,Z1105,Z1105⟩,⟨Z2001,Z6938,Z2001,Z2001⟩,⟨Z3031,Z7622,Z3031,Z3031⟩⟩,⟨⟨Z372,Z5224,Z372,Z372⟩,⟨Z1376,(R Z6160 u122 122),Z1376,Z1376⟩,⟨(R u105 Z2217 105),(R Z7112 u85 85),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7738 u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z565,Z5417,Z565,Z565⟩,⟨(R u32 Z1575 32),Z6396,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2405 48),(R Z7339 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3572⟩,⟨⟨Z767,Z5702,Z767,Z767⟩,⟨Z1828,Z6676,Z1828,Z1828⟩,⟨Z2734,(R Z7486 u122 122),Z2734,Z2734⟩,Z3863⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5072,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1164,Z6012,Z1164,Z1164⟩,⟨Z2026,(R Z6976 u85 85),Z2026,Z2026⟩,⟨Z3103,(R (R Z7649 u85 85) u122 122),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z443 65),Z5264,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1431 32),Z6212,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z7158,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3392,Z7813,Z3392,Z3392⟩⟩,⟨⟨(R u5 Z632 5),Z5531,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1632 32),(R Z6456 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),(R Z7396 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3645⟩,⟨⟨Z883,Z5743,Z883,Z883⟩,⟨Z1864,(R Z6720 u89 89),Z1864,Z1864⟩,⟨(R Z2786 u114 114),(R Z7514 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4741⟩⟩,⟨⟨⟨Z291,Z5128,Z291,Z291⟩,⟨(R u96 Z1232 96),Z6048,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),Z7000,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3163,(R (R Z7682 u85 85) u122 122),Z3163,Z3163⟩⟩,⟨⟨Z496,Z5309,Z496,Z496⟩,⟨Z1483,Z6280,Z1483,Z1483⟩,⟨Z2329,(R Z7228 u85 85),Z2329,Z2329⟩,Z3439⟩,⟨⟨Z676,Z5565,Z676,Z676⟩,⟨(R u96 Z1655 96),(R Z6520 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3724⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5785,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1931,(R Z6807 u89 89),Z1931,Z1931⟩,⟨(R Z2837 u117 117),(R Z7561 u122 122),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4839⟩⟩⟩,⟨⟨⟨⟨Z141,Z4942,Z141,Z141⟩,⟨Z1029,Z5865,Z1029,Z1029⟩,⟨Z1972,Z6861,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7591,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z346,Z5185,Z346,Z346⟩,⟨Z1350,Z6112,Z1350,Z1350⟩,⟨(R u105 Z2164 105),(R Z7070 u85 85),(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3234,(R Z7711 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z541,Z5374,Z541,Z541⟩,⟨(R u96 Z1546 96),(R Z6338 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),Z7301,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3510⟩,⟨⟨Z739,Z5658,Z739,Z739⟩,⟨(R (R Z1787 u3 3) u33 33),Z6606,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2646,Z7452,Z2646,Z2646⟩,Z3827⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5060,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1134,Z5964,Z1134,Z1134⟩,⟨Z2010,Z6950,Z2010,Z2010⟩,⟨(R u115 Z3042 115),(R Z7630 u122 122),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z378,Z5237,Z378,Z378⟩,⟨Z1405,Z6172,Z1405,Z1405⟩,⟨(R u105 Z2227 105),(R Z7119 u89 89),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3326,Z7762,Z3326,Z3326⟩⟩,⟨⟨Z591,Z5473,Z591,Z591⟩,⟨(R u32 Z1581 32),Z6410,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R Z7345 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3616⟩,⟨⟨Z773,Z5712,Z773,Z773⟩,⟨Z1845,Z6686,Z1845,Z1845⟩,⟨Z2754,Z7491,Z2754,Z2754⟩,Z3873⟩⟩,⟨⟨⟨(R u5 Z251 5),Z5091,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R Z1197 u85 85),(R Z6020 u122 122),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2038 48),(R Z6981 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R Z7659 u85 85),Z3108,Z3108⟩⟩,⟨⟨Z471,Z5272,Z471,Z471⟩,⟨(R u96 Z1446 96),Z6238,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R Z7170 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R Z7840 u122 122),Z3397,Z3397⟩⟩,⟨⟨Z645,Z5538,Z645,Z645⟩,⟨(R u96 Z1643 96),(R Z6472 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),Z7402,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3654⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5747,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1868,Z6756,Z1868,Z1868⟩,⟨Z2797,(R Z7521 u89 89),Z2797,Z2797⟩,Z4758⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5139,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1241 96),(R Z6058 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,(R Z7013 u122 122),Z2079,Z2079⟩,⟨Z3167,(R Z7687 u85 85),Z3167,Z3167⟩⟩,⟨⟨Z501,Z5332,Z501,Z501⟩,⟨Z1502,Z6290,Z1502,Z1502⟩,⟨Z2335,(R (R Z7235 u85 85) u122 122),Z2335,Z2335⟩,Z3455⟩,⟨⟨Z680,Z5580,Z680,Z680⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R Z7430 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3758⟩,⟨⟨(R u115 Z969 115),Z5801,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1948,(R Z6821 u85 85),Z1948,Z1948⟩,⟨Z2864,(R Z7568 u85 85),Z2864,Z2864⟩,Z4861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z4900,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5830,Z992,Z992⟩,⟨Z1955,(R Z6833 u89 89),Z1955,Z1955⟩,⟨Z2887,(R (R Z7575 u85 85) u122 122),Z2887,Z2887⟩⟩,⟨⟨Z300,Z5144,Z300,Z300⟩,⟨Z1255,Z6084,Z1255,Z1255⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z7029,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3192,(R Z7695 u89 89),Z3192,Z3192⟩⟩,⟨⟨Z509,Z5352,Z509,Z509⟩,⟨(R Z1516 u85 85),(R Z6304 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2345,Z7249,Z2345,Z2345⟩,Z3488⟩,⟨⟨Z697,Z5586,Z697,Z697⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6556,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z7435 u89 89),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5001,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1039,Z5872,Z1039,Z1039⟩,⟨Z1990,Z6897,Z1990,Z1990⟩,⟨Z2999,Z7603,Z2999,Z2999⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5197,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1358 u89 89) u122 122),(R Z6124 u85 85),(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R Z2188 u122 122),(R Z7079 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3261,(R Z7726 u89 89),Z3261,Z3261⟩⟩,⟨⟨Z550,Z5394,Z550,Z550⟩,⟨(R u96 Z1557 96),(R Z6356 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),(R Z7317 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3528⟩,⟨⟨Z745,Z5669,Z745,Z745⟩,⟨(R u115 Z1797 115),Z6628,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u115 Z2661 115),(R Z7465 u122 122),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3832⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5065,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R Z1145 u85 85),(R Z5986 u89 89),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2018,Z6966,Z2018,Z2018⟩,⟨Z3054,(R (R Z7637 u85 85) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z400,Z5257,Z400,Z400⟩,⟨(R Z1410 u89 89),Z6184,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2240,(R Z7126 u89 89),Z2240,Z2240⟩,⟨Z3337,(R Z7773 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z617,Z5508,Z617,Z617⟩,⟨(R u96 Z1605 96),Z6432,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),(R Z7359 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5724,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,Z6700,Z1853,Z1853⟩,⟨Z2775,(R Z7504 u85 85),Z2775,Z2775⟩,Z3878⟩⟩,⟨⟨⟨Z267,Z5104,Z267,Z267⟩,⟨(R u32 Z1210 32),Z6032,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6987 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3147,(R Z7673 u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5291,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),(R Z6250 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,Z7180,Z2310,Z2310⟩,⟨Z3428,(R Z7852 u122 122),Z3428,Z3428⟩⟩,⟨⟨Z657,Z5547,Z657,Z657⟩,⟨(R u96 Z1648 96),(R Z6488 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z7411 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3675⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5753,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6782 u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2821,Z7530,Z2821,Z2821⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4911,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1014,Z5834,Z1014,Z1014⟩,⟨Z1959,(R Z6838 u89 89),Z1959,Z1959⟩,⟨Z2892,(R Z7582 u89 89),Z2892,Z2892⟩⟩,⟨⟨Z309,Z5152,Z309,Z309⟩,⟨Z1316,Z6094,Z1316,Z1316⟩,⟨Z2136,Z7043,Z2136,Z2136⟩,⟨(R Z3210 u122 122),(R (R Z7702 u89 89) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z518,Z5360,Z518,Z518⟩,⟨(R u32 Z1523 32),Z6314,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R Z7269 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3496⟩,⟨⟨Z721,Z5628,Z721,Z721⟩,⟨Z1756,Z6568,Z1756,Z1756⟩,⟨(R u115 (R u113 Z2614 113) 115),(R Z7440 u89 89),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3799⟩⟩,⟨⟨⟨Z181,Z5016,Z181,Z181⟩,⟨Z1095,Z5934,Z1095,Z1095⟩,⟨Z1995,(R Z6935 u89 89),Z1995,Z1995⟩,⟨Z3006,Z7618,Z3006,Z3006⟩⟩,⟨⟨Z357,Z5211,Z357,Z357⟩,⟨Z1373,Z6148,Z1373,Z1373⟩,⟨Z2209,(R Z7096 u89 89),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7730 u89 89) u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z562 u67 67),Z5414,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1561 96),Z6384,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R Z7334 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3560⟩,⟨⟨Z749,Z5686,Z749,Z749⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,⟨Z2673,Z7478,Z2673,Z2673⟩,Z3860⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5069,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1155,Z5996,Z1155,Z1155⟩,⟨Z2023,(R Z6972 u85 85),Z2023,Z2023⟩,⟨Z3078,(R (R Z7641 u85 85) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R u65 Z434 65),Z5261,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1420 32),Z6202,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),Z7146,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3352,(R Z7805 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z622,Z5526,Z622,Z622⟩,⟨(R u32 Z1628 32),Z6448,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),(R Z7374 u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5731,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1858,Z6713,Z1858,Z1858⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7511 u85 85),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3883⟩⟩,⟨⟨⟨Z288,Z5117,Z288,Z288⟩,⟨(R u32 Z1219 32),Z6040,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z6991 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7677 u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z491,Z5304,Z491,Z491⟩,⟨Z1479,Z6272,Z1479,Z1479⟩,⟨(R Z2320 u41 41),Z7206,(R Z2320 u41 41),(R Z2320 u41 41)⟩,Z3434⟩,⟨⟨(R Z669 u69 69),Z5562,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1652 96),(R Z6504 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),Z7419,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3710⟩,⟨⟨Z941,Z5767,Z941,Z941⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6797,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u115 Z2831 115),Z7544,(R u115 Z2831 115),(R u115 Z2831 115)⟩,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4927,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,Z5852,Z1018,Z1018⟩,⟨Z1967,Z6850,Z1967,Z1967⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7586 u89 89),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R u5 Z316 5),Z5178,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1330,Z6104,Z1330,Z1330⟩,⟨Z2156,Z7058,Z2156,Z2156⟩,⟨Z3226,(R Z7708 u89 89),Z3226,Z3226⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5369,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z6328,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),(R Z7296 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3503⟩,⟨⟨Z736,Z5653,Z736,Z736⟩,⟨(R (R Z1762 u97 97) u114 114),Z6588,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u115 Z2626 115),Z7447,(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3821⟩⟩,⟨⟨⟨Z186,Z5057,Z186,Z186⟩,⟨Z1114,Z5958,Z1114,Z1114⟩,⟨Z2002,Z6940,Z2002,Z2002⟩,⟨Z3032,(R Z7624 u122 122),Z3032,Z3032⟩⟩,⟨⟨Z374,Z5225,Z374,Z374⟩,⟨Z1380,Z6164,Z1380,Z1380⟩,⟨(R u105 Z2218 105),(R (R Z7115 u85 85) u122 122),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7742,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z567,Z5423,Z567,Z567⟩,⟨(R u32 Z1576 32),(R Z6402 u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R (R Z7340 u85 85) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3613⟩,⟨⟨Z768,Z5704,Z768,Z768⟩,⟨Z1834,(R Z6678 u122 122),Z1834,Z1834⟩,⟨Z2748,(R Z7487 u122 122),Z2748,Z2748⟩,Z3864⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5077,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1167,Z6014,Z1167,Z1167⟩,⟨Z2027,(R Z6978 u85 85),Z2027,Z2027⟩,⟨(R Z3104 u122 122),(R Z7651 u85 85),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z5265,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1432 32),Z6216,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z7162,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,(R Z7815 u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u5 Z633 5),Z5533,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1633 32),(R Z6460 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2458 48),(R Z7399 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3647⟩,⟨⟨Z894,Z5744,Z894,Z894⟩,⟨Z1865,Z6723,Z1865,Z1865⟩,⟨Z2787,(R Z7516 u89 89),Z2787,Z2787⟩,Z4745⟩⟩,⟨⟨⟨Z292,Z5133,Z292,Z292⟩,⟨(R u96 Z1235 96),Z6050,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),Z7001,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3164,(R Z7684 u85 85),Z3164,Z3164⟩⟩,⟨⟨Z498,Z5312,Z498,Z498⟩,⟨Z1484,(R Z6282 u122 122),Z1484,Z1484⟩,⟨(R u105 Z2332 105),(R Z7229 u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3451⟩,⟨⟨Z677,Z5574,Z677,Z677⟩,⟨(R u96 Z1656 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R Z7424 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3733⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5786,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1934,Z6808,Z1934,Z1934⟩,⟨Z2841,(R Z7564 u122 122),Z2841,Z2841⟩,Z4848⟩⟩⟩,⟨⟨⟨⟨Z158,Z4946,Z158,Z158⟩,⟨Z1031,Z5868,Z1031,Z1031⟩,⟨Z1974,(R Z6882 u122 122),Z1974,Z1974⟩,⟨(R u57 Z2950 57),Z7593,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5186,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1354 u89 89),Z6114,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u105 Z2166 105),(R Z7071 u89 89),(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3235,(R Z7718 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z542,Z5377,Z542,Z542⟩,⟨(R u96 Z1547 96),(R Z6340 u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),Z7305,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3512⟩,⟨⟨Z740,Z5659,Z740,Z740⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6608,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2647,Z7455,Z2647,Z2647⟩,Z3828⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5061,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1139,Z5970,Z1139,Z1139⟩,⟨Z2013,Z6951,Z2013,Z2013⟩,⟨(R u115 Z3043 115),(R Z7631 u122 122),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z379,Z5242,Z379,Z379⟩,⟨Z1406,Z6174,Z1406,Z1406⟩,⟨(R u105 Z2228 105),(R Z7120 u89 89),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3328,Z7765,Z3328,Z3328⟩⟩,⟨⟨Z593,Z5480,Z593,Z593⟩,⟨(R u32 Z1582 32),Z6412,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7347 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3617⟩,⟨⟨Z774,Z5713,Z774,Z774⟩,⟨Z1846,Z6688,Z1846,Z1846⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7498 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u5 Z257 5),Z5097,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R Z1198 u85 85),Z6022,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6982 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R Z7661 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z472,Z5280,Z472,Z472⟩,⟨(R u96 Z1450 96),Z6240,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R Z7171 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3399,(R Z7841 u122 122),Z3399,Z3399⟩⟩,⟨⟨Z647,Z5539,Z647,Z647⟩,⟨(R u96 Z1644 96),(R Z6476 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z7405,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3656⟩,⟨⟨Z920,Z5748,Z920,Z920⟩,⟨Z1869,(R Z6767 u85 85),Z1869,Z1869⟩,⟨Z2807,Z7522,Z2807,Z2807⟩,Z4763⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5140,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1242 96),Z6062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2110 105),Z7014,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3175,(R Z7688 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z503,Z5336,Z503,Z503⟩,⟨Z1508,Z6292,Z1508,Z1508⟩,⟨(R u105 Z2338 105),(R Z7236 u85 85),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3456⟩,⟨⟨Z690,Z5581,Z690,Z690⟩,⟨Z1723,Z6536,Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R (R Z7431 u85 85) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3759⟩,⟨⟨(R u115 Z971 115),Z5810,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1950,(R Z6823 u85 85),Z1950,Z1950⟩,⟨Z2865,(R Z7569 u85 85),Z2865,Z2865⟩,Z4862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z4903,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z5831,Z993,Z993⟩,⟨Z1956,(R Z6835 u89 89),Z1956,Z1956⟩,⟨Z2888,(R Z7578 u89 89),Z2888,Z2888⟩⟩,⟨⟨(R u5 Z302 5),Z5145,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z6088,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7035 u122 122),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨Z3193,(R Z7696 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z510,Z5353,Z510,Z510⟩,⟨(R u32 Z1520 32),(R Z6306 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z7257,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3489⟩,⟨⟨Z702,Z5597,Z702,Z702⟩,⟨Z1749,(R Z6560 u122 122),Z1749,Z1749⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z7436 u89 89),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5007,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1040,Z5879,Z1040,Z1040⟩,⟨Z1991,(R Z6920 u85 85),Z1991,Z1991⟩,⟨(R u57 Z3000 57),(R Z7609 u122 122),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z353,Z5198,Z353,Z353⟩,⟨(R Z1359 u122 122),(R Z6126 u89 89),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2189,Z7080,Z2189,Z2189⟩,⟨Z3262,(R (R Z7727 u89 89) u122 122),Z3262,Z3262⟩⟩,⟨⟨Z551,Z5409,Z551,Z551⟩,⟨(R u96 Z1558 96),(R Z6360 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),(R Z7321 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3531⟩,⟨⟨Z746,Z5671,Z746,Z746⟩,⟨(R u115 Z1799 115),Z6656,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u115 Z2664 115),Z7475,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3854⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5066,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1147,(R Z5988 u89 89),Z1147,Z1147⟩,⟨Z2019,Z6967,Z2019,Z2019⟩,⟨Z3067,(R (R Z7638 u85 85) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z403,Z5258,Z403,Z403⟩,⟨Z1411,(R Z6186 u85 85),Z1411,Z1411⟩,⟨(R u48 Z2248 48),(R Z7127 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3339,Z7774,Z3339,Z3339⟩⟩,⟨⟨Z618,Z5511,Z618,Z618⟩,⟨(R u96 Z1606 96),Z6436,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),Z7360,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3633⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5727,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1854,(R Z6704 u122 122),Z1854,Z1854⟩,⟨Z2776,(R Z7507 u85 85),Z2776,Z2776⟩,Z3879⟩⟩,⟨⟨⟨Z284,Z5105,Z284,Z284⟩,⟨(R u32 Z1215 32),Z6034,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R Z6988 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7674 u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z486,Z5293,Z486,Z486⟩,⟨Z1463,Z6254,Z1463,Z1463⟩,⟨Z2311,(R Z7190 u85 85),Z2311,Z2311⟩,Z3430⟩,⟨⟨(R Z665 u69 69),Z5548,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1649 96),(R Z6490 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R Z7412 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3677⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5760,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6790 u122 122),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2822,Z7531,Z2822,Z2822⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4916,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1015,Z5836,Z1015,Z1015⟩,⟨Z1960,Z6840,Z1960,Z1960⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7583 u89 89),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨Z310,Z5160,Z310,Z310⟩,⟨Z1317,Z6098,Z1317,Z1317⟩,⟨Z2153,Z7045,Z2153,Z2153⟩,⟨Z3211,(R Z7703 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z519,Z5362,Z519,Z519⟩,⟨(R u32 Z1530 32),Z6316,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),Z7270,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3498⟩,⟨⟨Z723,Z5635,Z723,Z723⟩,⟨(R (R Z1759 u97 97) u114 114),Z6572,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u115 (R u113 Z2615 113) 115),(R (R Z7441 u89 89) u122 122),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3800⟩⟩,⟨⟨⟨Z183,Z5028,Z183,Z183⟩,⟨Z1101,(R Z5943 u122 122),Z1101,Z1101⟩,⟨Z1996,Z6936,Z1996,Z1996⟩,⟨Z3009,(R Z7620 u122 122),Z3009,Z3009⟩⟩,⟨⟨Z359,Z5217,Z359,Z359⟩,⟨Z1374,Z6152,Z1374,Z1374⟩,⟨(R Z2212 u41 41),(R Z7104 u122 122),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7731 u89 89) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z563 u67 67),Z5415,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1573 32),Z6388,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),(R Z7335 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3564⟩,⟨⟨Z761,Z5692,Z761,Z761⟩,⟨Z1821,Z6670,Z1821,Z1821⟩,⟨Z2674,Z7482,Z2674,Z2674⟩,Z3861⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5070,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1160,Z5998,Z1160,Z1160⟩,⟨Z2024,(R Z6973 u85 85),Z2024,Z2024⟩,⟨(R Z3099 u122 122),(R (R Z7642 u85 85) u89 89),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z5262,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1426 32),Z6204,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R Z7149 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3357,Z7806,Z3357,Z3357⟩⟩,⟨⟨(R u5 Z627 5),Z5528,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1629 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),Z7375,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3642⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5733,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1859,Z6716,Z1859,Z1859⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7512 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3885⟩⟩,⟨⟨⟨Z289,Z5122,Z289,Z289⟩,⟨(R u32 Z1221 32),Z6042,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),Z6993,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7679 u85 85) u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z492,Z5305,Z492,Z492⟩,⟨Z1480,Z6274,Z1480,Z1480⟩,⟨(R u105 Z2326 105),(R Z7216 u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3436⟩,⟨⟨(R Z670 u69 69),Z5563,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1653 96),(R Z6512 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R Z7420 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3716⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5780,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1924,Z6798,Z1924,Z1924⟩,⟨(R u115 Z2832 115),Z7545,(R u115 Z2832 115),(R u115 Z2832 115)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4932,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,Z5859,Z1019,Z1019⟩,⟨Z1968,Z6857,Z1968,Z1968⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7587 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z320,Z5183,Z320,Z320⟩,⟨Z1333,Z6108,Z1333,Z1333⟩,⟨(R Z2159 u41 41),Z7060,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3232,(R (R Z7709 u89 89) u122 122),Z3232,Z3232⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5370,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z6330,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),Z7297,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3505⟩,⟨⟨Z737,Z5655,Z737,Z737⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6592 u122 122),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2628,(R Z7450 u122 122),Z2628,Z2628⟩,Z3823⟩⟩,⟨⟨⟨Z187,Z5058,Z187,Z187⟩,⟨Z1119,Z5960,Z1119,Z1119⟩,⟨Z2004,Z6944,Z2004,Z2004⟩,⟨(R u115 Z3034 115),Z7625,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z375,Z5227,Z375,Z375⟩,⟨Z1383,Z6168,Z1383,Z1383⟩,⟨(R u105 Z2219 105),(R Z7116 u85 85),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7745 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z588,Z5453,Z588,Z588⟩,⟨(R u32 Z1578 32),(R Z6404 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z7341 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3614⟩,⟨⟨Z771,Z5706,Z771,Z771⟩,⟨Z1843,(R Z6680 u122 122),Z1843,Z1843⟩,⟨Z2749,Z7488,Z2749,Z2749⟩,Z3866⟩⟩,⟨⟨⟨Z247,Z5078,Z247,Z247⟩,⟨(R Z1195 u85 85),Z6016,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,(R (R Z6979 u85 85) u122 122),Z2028,Z2028⟩,⟨Z3105,(R Z7652 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z5266,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1444 96),(R Z6224 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),Z7166,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R Z7816 u122 122),Z3394,Z3394⟩⟩,⟨⟨Z634,Z5534,Z634,Z634⟩,⟨(R u32 Z1636 32),(R Z6462 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),(R Z7400 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3649⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5745,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1866,Z6730,Z1866,Z1866⟩,⟨Z2795,(R (R Z7519 u89 89) u122 122),Z2795,Z2795⟩,Z4751⟩⟩,⟨⟨⟨Z293,Z5137,Z293,Z293⟩,⟨(R u96 Z1236 96),(R Z6054 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),Z7007,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3165,(R (R Z7685 u85 85) u122 122),Z3165,Z3165⟩⟩,⟨⟨Z499,Z5329,Z499,Z499⟩,⟨Z1485,(R Z6284 u122 122),Z1485,Z1485⟩,⟨(R u105 Z2333 105),(R Z7230 u85 85),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3452⟩,⟨⟨Z678,Z5576,Z678,Z678⟩,⟨(R u96 Z1657 96),(R Z6528 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R Z7425 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3741⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5787,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1943,(R Z6815 u122 122),Z1943,Z1943⟩,⟨Z2861,(R Z7565 u122 122),Z2861,Z2861⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨Z159,Z4969,Z159,Z159⟩,⟨Z1036,Z5869,Z1036,Z1036⟩,⟨Z1976,Z6886,Z1976,Z1976⟩,⟨Z2958,(R Z7594 u122 122),Z2958,Z2958⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5189,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1355 u89 89) u122 122),Z6116,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u105 Z2167 105),Z7072,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3248,(R Z7719 u89 89),Z3248,Z3248⟩⟩,⟨⟨Z544,Z5381,Z544,Z544⟩,⟨(R u96 Z1548 96),Z6344,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),Z7310,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3514⟩,⟨⟨Z741,Z5660,Z741,Z741⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6616,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2648,(R Z7458 u122 122),Z2648,Z2648⟩,Z3829⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5062,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1140,Z5974,Z1140,Z1140⟩,⟨Z2014,(R Z6959 u85 85),Z2014,Z2014⟩,⟨Z3044,(R (R Z7633 u85 85) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z380,Z5247,Z380,Z380⟩,⟨(R Z1407 u89 89),Z6178,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u105 Z2229 105),(R Z7122 u89 89),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3331,(R Z7766 u122 122),Z3331,Z3331⟩⟩,⟨⟨Z613,Z5484,Z613,Z613⟩,⟨(R u96 Z1600 96),Z6416,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R (R Z7350 u89 89) u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3618⟩,⟨⟨Z775,Z5714,Z775,Z775⟩,⟨Z1847,(R Z6692 u122 122),Z1847,Z1847⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7501 u85 85) u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3875⟩⟩,⟨⟨⟨Z261,Z5100,Z261,Z261⟩,⟨Z1199,Z6024,Z1199,Z1199⟩,⟨(R u48 Z2044 48),(R Z6983 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,(R (R Z7664 u85 85) u122 122),Z3115,Z3115⟩⟩,⟨⟨Z475,Z5284,Z475,Z475⟩,⟨(R u96 Z1451 96),Z6244,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),Z7172,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3417,(R Z7847 u122 122),Z3417,Z3417⟩⟩,⟨⟨Z648,Z5540,Z648,Z648⟩,⟨(R u96 Z1645 96),(R Z6480 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2469 48),(R Z7408 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3658⟩,⟨⟨Z921,Z5749,Z921,Z921⟩,⟨Z1870,(R Z6768 u89 89),Z1870,Z1870⟩,⟨(R (R Z2808 u51 51) u53 53),Z7523,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4767⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5141,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1244 96),Z6066,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2113 105),Z7015,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3181,(R Z7689 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z504,Z5337,Z504,Z504⟩,⟨(R (R Z1513 u85 85) u89 89),Z6294,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u105 Z2339 105),(R Z7237 u85 85),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3460⟩,⟨⟨Z692,Z5582,Z692,Z692⟩,⟨(R (R Z1733 u33 33) u50 50),Z6540,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7432 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3760⟩,⟨⟨(R u115 Z980 115),Z5813,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1951,(R (R Z6826 u85 85) u122 122),Z1951,Z1951⟩,⟨Z2866,(R Z7570 u85 85),Z2866,Z2866⟩,Z4863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25986 ok25986)
