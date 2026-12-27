import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25303 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 693631316616495116) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 8707610884998695272474) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974473) (lf 130850071937134) (lf 1974473) (lf 1974473)) (lf 3424599)) (node (node (lf 112711552966797) (lf 9076870017950147264524) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855234388183685070992) (lf 9076680879959936892964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1925315) (lf 6198817661073102192664)) (node (node (lf 100615985504407) (lf 8560199055398266290190) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107357) (lf 8560235097389424853030) (lf 12685107357) (lf 12685107357)) (lf 140203773485231) (lf 7231754255613330292744)) (node (node (lf 99517413531813) (lf 1107966880381845524) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1044942873474957380) (lf 57729259987013) (lf 57729259987013)) (lf 140204243271870) (lf 9076680864566774104072))) (node (node (node (lf 11208302727) (lf 7748380185467472363532) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 882790197547794458) (lf 130304812884109) (lf 130304812884109)) (lf 64327135043605) (lf 3244399)) (node (node (lf 96217938911367) (lf 675618017618608142) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 8707809048879858073636) (lf 103915996881045) (lf 103915996881045)) (lf 16577781959) (lf 7895963155152276619294)) (node (node (lf 84122774184073) (lf 1071934784425279502) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 1107976775986495526) (lf 12819325087) (lf 12819325087)) (lf 1007733) (lf 7453151213295266594824)) (node (node (lf 100617059360903) (lf 7453250300183650320406) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 945864781184254022) (lf 120410416455883) (lf 120410416455883)) (lf 3522833) (lf 1044909888126124040))) (node (node (node (lf 1188989886728896521) (lf 7453367388276404027404) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131403519221931) (lf 1044919784133427226) (lf 131403519221931) (lf 131403519221931)) (lf 118211661586583) (lf 963877532842246168)) (node (node (lf 9731956873) (lf 8560027918612425900046) (lf 9731956873) (lf 9731956873)) (node (lf 16577388711) (lf 90168141709348) (lf 16577388711) (lf 16577388711)) (lf 9150666052579047833768) (lf 9371846801737359360040)) (node (node (lf 119859250954395) (lf 7748380189865518874644) (lf 119859250954395) (lf 119859250954395)) (node (lf 104466222612656) (lf 7748542331546732412970) (lf 104466222612656) (lf 104466222612656)) (lf 7986667575) (lf 6272631650169745866760)) (node (node (lf 92919941079177) (lf 8560199059796312801302) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871749) (lf 1062960570519355466) (lf 130305886871749) (lf 130305886871749)) (lf 3309861) (lf 7748272099076415275020))) (node (node (node (lf 352269) (lf 9076707888363561631756) (lf 352269) (lf 352269)) (node (lf 8781505959783715651726) (lf 7231889378995314442276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 120410684874907) (lf 1144027568137027662)) (node (node (lf 117108525670533) (lf 7453250295785603809294) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 8781532975879558823974) (lf 16711622837) (lf 16711622837)) (lf 1639371844329504812) (lf 7600977394952135344186)) (node (node (lf 86441664369572614550798350) (lf 891794098267668500) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8412670170696942895236) (lf 9076861027243566923818) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16712122552) (lf 9076545756577952743432)) (node (node (lf 8560118009301034123400) (lf 82471560314902) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13893197967) (lf 1071972167820623954) (lf 13893197967) (lf 13893197967)) (lf 3522881) (lf 6051207673089068548108)))) (node (node (node (node (lf 10000343173) (lf 7305649320498383061004) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 7231889373497756303386) (lf 97318390292645) (lf 97318390292645)) (lf 5839167571) (lf 3375457)) (node (node (lf 918828892453732493) (lf 1107962482335334412) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1491124) (lf 8707755005684329529380) (lf 1491124) (lf 1491124)) (lf 15638241445) (lf 6715371531134182948888)) (node (node (lf 118209782161559) (lf 909805198242299918) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 9076743931454231822374) (lf 16980091061) (lf 16980091061)) (lf 8855513644349823500462) (lf 8707493781512778776584)) (node (node (lf 810742502202318980) (lf 693636814174634006) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13490512069) (lf 1071964471239229508) (lf 13490512069) (lf 13490512069)) (lf 1056895) (lf 891787501197901832))) (node (node (node (lf 13355835527) (lf 747674512145039372) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 891797396399898650) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14295908500) (lf 3277173)) (node (node (lf 927828394321764486) (lf 7231817309306648477710) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638307581975) (lf 945846089889234980) (lf 34638307581975) (lf 34638307581975)) (lf 1908841) (lf 7379517371482252951582)) (node (node (lf 84122707067016) (lf 1107963581846962190) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114325175) (lf 8781532978078582079530) (lf 17114325175) (lf 17114325175)) (lf 1007699) (lf 6272568599774962565128)) (node (node (lf 1035927981128999046) (lf 765694407810039830) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1053955576194228418) (lf 1044943973389238342) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 3326229) (lf 1062924287038291976))) (node (node (node (lf 92918464454789) (lf 882782500563746828) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015105904807) (lf 9076870025646728658970) (lf 105015105904807) (lf 105015105904807)) (lf 118211594469526) (lf 927848737299611694)) (node (node (lf 11879456909) (lf 9076536752677232869390) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 7453250308979743342630) (lf 135802505322647) (lf 135802505322647)) (lf 15906726059) (lf 9298077842039919706156)) (node (node (lf 86322065875085) (lf 7305676346494193844244) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 9076707904856236048426) (lf 1728707) (lf 1728707)) (lf 140204310192311) (lf 8560027915313891016712)) (node (node (lf 101716168335497) (lf 8707809041183276679190) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906480269) (lf 9076870052035007725642) (lf 15906480269) (lf 15906480269)) (lf 3227943) (lf 9076437672385918910476))) (node (node (node (lf 614415) (lf 8781596011980690964492) (lf 614415) (lf 614415)) (node (lf 3288719377) (lf 8560054952304818077732) (lf 3288719377) (lf 3288719377)) (lf 14698496154) (lf 981902379597906006)) (node (node (lf 954848893111279748) (lf 765690009763528718) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1531963) (lf 7453376409769309945894) (lf 1531963) (lf 1531963)) (lf 8855504637150434525356) (lf 78073513123854)) (node (node (lf 105014031999119) (lf 8707809040083765051412) (lf 105014031999119) (lf 105014031999119)) (node (lf 1468220762757857351) (lf 1071950177990721578) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8523833435) (lf 7453250292487068925960)) (node (node (lf 1342104577880981547) (lf 7305649328194964455450) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131405532717255) (lf 115456909148242) (lf 131405532717255) (lf 131405532717255)) (lf 3227973) (lf 8707538819708075819020)))) (node (node (node (node (lf 11074117765) (lf 8781388846397831544844) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 8707628899397204787226) (lf 95119232770189) (lf 95119232770189)) (lf 119861130453186) (lf 3514795)) (node (node (lf 25840603766799) (lf 666610817961197582) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 891802894360690724) (lf 64324987297813) (lf 64324987297813)) (lf 1062977070777794724) (lf 7600842268271616311320)) (node (node (lf 819742003801809030) (lf 945833994858676238) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1564735) (lf 1044926381203193894) (lf 1564735) (lf 1564735)) (lf 1974385) (lf 6051171642093026263048)) (node (node (lf 1026919682631049348) (lf 7305658333195195957270) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13490512009) (lf 1107993268660912196) (lf 13490512009) (lf 13490512009)) (lf 3514795) (lf 909801899707416584))) (node (node (node (lf 7305658333200028598407) (lf 7748398199865981878284) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 909811795312066586) (lf 25841409253391) (lf 25841409253391)) (lf 48934106488855) (lf 3539321)) (node (node (lf 1187857) (lf 9076491716680959082510) (lf 1187857) (lf 1187857)) (node (lf 12416639127) (lf 1044925281691566116) (lf 12416639127) (lf 12416639127)) (lf 136904835899593) (lf 9372080983420424912926)) (node (node (lf 1269787) (lf 693635714260353044) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 7453376411968333201450) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8389566549) (lf 675614719083724808)) (node (node (lf 31338833174565) (lf 7748515298953851863062) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 1107994368172539974) (lf 59928551710789) (lf 59928551710789)) (lf 3293463) (lf 74774978920456))) (node (node (node (lf 6198790635083801870468) (lf 8707754992490189996044) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131404458746027) (lf 1107970178916728858) (lf 131404458746027) (lf 131404458746027)) (lf 5973401685) (lf 963877534855512118)) (node (node (lf 1243039678521868309) (lf 7453232281387094294542) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639529) (lf 8781415882289246978086) (lf 8120639529) (lf 8120639529)) (lf 1071986469458493610) (lf 7527172397661583638574)) (node (node (lf 86321998758028) (lf 765693308298412052) (lf 86321998758028) (lf 86321998758028)) (node (lf 178126521434181) (lf 9076743933653255077930) (lf 178126521434181) (lf 178126521434181)) (lf 1117028512710705334) (lf 9076536749378697986056)) (node (node (lf 128104984289445) (lf 945838393307840534) (lf 128104984289445) (lf 128104984289445)) (node (lf 52232104534087) (lf 1107996567195795530) (lf 52232104534087) (lf 52232104534087)) (lf 3244331) (lf 6124985642184786214924))) (node (node (node (lf 1155085) (lf 8707908114877520871436) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 9076563786369625047076) (lf 11879702697) (lf 11879702697)) (lf 8523604047) (lf 7822104113566684741648)) (node (node (lf 30238650343447) (lf 8781532962685419290638) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325099) (lf 9076689888258703278118) (lf 12819325099) (lf 12819325099)) (lf 69826572574767) (lf 90168611520548)) (node (node (lf 104464276177038) (lf 1044916485195890708) (lf 104464276177038) (lf 104464276177038)) (node (lf 118211393167559) (lf 7453376426261984362564) (lf 118211393167559) (lf 118211393167559)) (lf 68727329366077) (lf 8781415865796572561416)) (node (node (lf 102266259734699) (lf 738675009069023258) (lf 102266259734699) (lf 102266259734699)) (node (lf 1071970524325265550) (lf 1062977063596425320) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3162439) (lf 6125012663782550487052)))) (node (node (node (node (lf 13221798021) (lf 6272640659568023879692) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 765696607235948570) (lf 97318390243469) (lf 97318390243469)) (lf 64327135158293) (lf 3309929)) (node (node (lf 5301854223) (lf 6272568603073497448462) (lf 5301854223) (lf 5301854223)) (node (lf 12685058213) (lf 909817292467552292) (lf 12685058213) (lf 12685058213)) (lf 15638257831) (lf 9371873814539030609944)) (node (node (lf 963870386419851398) (lf 9076842997451894620174) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341871) (lf 9076870032243798425638) (lf 8523341871) (lf 8523341871)) (lf 16175194289) (lf 8559928836122088685576)) (node (node (lf 161631833538599) (lf 9076545764274534137878) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595131529) (lf 909835984165224518) (lf 128106595131529) (lf 128106595131529)) (lf 3293449) (lf 945830696323792904))) (node (node (node (lf 40134926016521) (lf 765688910251900940) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 945840592331096090) (lf 61026049777679) (lf 61026049777679)) (lf 52232641372183) (lf 3383707)) (node (node (lf 10035244966473436872712) (lf 7231862345302922264590) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12819292327) (lf 1071946879053185060) (lf 12819292327) (lf 12819292327)) (lf 9150666052579048063176) (lf 9371729708147047514152)) (node (node (lf 120409073885339) (lf 9076536755975767752724) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 8781541985277836836906) (lf 1564849) (lf 1564849)) (lf 13724936103172250435636) (lf 8559982879317617229832)) (node (node (lf 57727112241161) (lf 7748524306153106620438) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 945866980610162762) (lf 59928551661581) (lf 59928551661581)) (lf 3178789) (lf 6124958620587021942796))) (node (node (node (lf 7379454317793767399558) (lf 7748542315054057996300) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131404458745999) (lf 7748380198661611896868) (lf 131404458745999) (lf 131404458745999)) (lf 67626072694859) (lf 1080973874818842696)) (node (node (lf 117108525703317) (lf 9076545759876487626766) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639129) (lf 7453367402570055188518) (lf 12416639129) (lf 12416639129)) (lf 62129722466349) (lf 9298086850338686091310)) (node (node (lf 1302559) (lf 7748515297854340235284) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1044928579823796266) (lf 125908377182341) (lf 125908377182341)) (lf 113643749955258445145505848) (lf 7453232278088559411208)) (node (node (lf 128104984289417) (lf 1062931983217033238) (lf 128104984289417) (lf 128104984289417)) (node (lf 61029271330887) (lf 8781713144053909782610) (lf 61029271330887) (lf 61029271330887)) (lf 3473719) (lf 8707529812508821061644))) (node (node (node (lf 86321394720901) (lf 1062926485658894348) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 8560172045895129923620) (lf 11879686289) (lf 11879686289)) (lf 1925349) (lf 6420241635954756255760)) (node (node (lf 1252030385236410391) (lf 7748524301755060109326) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1548349) (lf 8781559997477323096102) (lf 1548349) (lf 1548349)) (lf 1648379043718479918) (lf 5682227753418909384712)) (node (node (lf 1351717) (lf 1071938082960162836) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 8781596042767016542276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69827243729007) (lf 7453367386077380771848)) (node (node (lf 128655344124075) (lf 7231871359099246788634) (lf 128655344124075) (lf 128655344124075)) (node (lf 1695889) (lf 1108015258625015916) (lf 1695889) (lf 1695889)) (lf 3293511) (lf 8559982881516640485388))))) (node (node (node (node (node (lf 1597575) (lf 6125057699778824273932) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 747682208323780634) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646737) (lf 1108016358405095534) (lf 1646737) (lf 1646737)) (lf 3490135)) (node (node (lf 774704907479523460) (lf 1071933685316304908) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550856885) (lf 882795695105933348) (lf 12550856885) (lf 12550856885)) (lf 128658297356482) (lf 6420178589958019465240)) (node (node (lf 118208171548823) (lf 8707773007988211138574) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091067) (lf 8707809049979369701414) (lf 16980091067) (lf 16980091067)) (lf 131407411798191) (lf 7305541231908302716936)) (node (node (lf 99517145063557) (lf 6272586621870053474326) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 1044942873877610564) (lf 40136939708425) (lf 40136939708425)) (lf 17114775742) (lf 882780301943144456))) (node (node (node (lf 13355786375) (lf 8560036924712169029644) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 7453376403172240179226) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 102762974726248130400632852) (lf 3285391)) (node (node (lf 113810124955783) (lf 6051225688587089690638) (lf 113810124955783) (lf 113810124955783)) (node (lf 846777897163456660) (lf 8781596025174830497828) (lf 846777897163456660) (lf 846777897163456660)) (lf 16577781927) (lf 7379481342685233922078)) (node (node (lf 101715094462613) (lf 1071934784827932686) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325179) (lf 7305793452179133595690) (lf 17114325179) (lf 17114325179)) (lf 958547) (lf 666607519426314248)) (node (node (lf 819750800968704134) (lf 7748398205363540017174) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 129206509478091) (lf 9076743949046417866822) (lf 129206509478091) (lf 129206509478091)) (lf 3195157) (lf 1044909888528777224))) (node (node (node (lf 1188989886728962057) (lf 7748515293456293724172) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 97318524477583) (lf 1062934182240288794) (lf 97318524477583) (lf 97318524477583)) (lf 135804116164759) (lf 900827138461597726)) (node (node (lf 11879456911) (lf 8707601871202370748430) (lf 11879456911) (lf 11879456911)) (node (lf 16577388695) (lf 1107975676474867748) (lf 16577388695) (lf 16577388695)) (lf 9150666052578913616040) (lf 9298086847040151207976)) (node (node (lf 119859250970779) (lf 747678909788897300) (lf 119859250970779) (lf 119859250970779)) (node (lf 1614019) (lf 8560199070791429079082) (lf 1614019) (lf 1614019)) (lf 69826975031351) (lf 7231862342004387381256)) (node (node (lf 128104447402149) (lf 909809595886157846) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713566560397) (lf 9076861044835752968266) (lf 112713566560397) (lf 112713566560397)) (lf 3326245) (lf 8559928838321111941132))) (node (node (node (lf 614413) (lf 909804098730672140) (lf 614413) (lf 614413)) (node (lf 8781505959783715618958) (lf 7305676355290286866468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14698561738) (lf 963886881576763476)) (node (node (lf 117110136348821) (lf 7748398200965493506062) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 882796794214907942) (lf 12416524441) (lf 12416524441)) (lf 1639378441399271468) (lf 9150512912042392404040)) (node (node (lf 87421577519247) (lf 909808496374530068) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670172895966150788) (lf 1062942978735964202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16712007864) (lf 747672313121783816)) (node (node (lf 8560118009301034107016) (lf 1107967979893473302) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16040714439) (lf 9076870056433054236754) (lf 16040714439) (lf 16040714439)) (lf 3547567) (lf 6124994649384040972300)))) (node (node (node (node (lf 11074084997) (lf 7453223273088327909388) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 7305676349792728727578) (lf 97318390292621) (lf 97318390292621)) (lf 120410953392339) (lf 3440993)) (node (node (lf 918828892453707908) (lf 6272559595874242691086) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1523892) (lf 8781541981979301953572) (lf 1523892) (lf 1523892)) (lf 15906676933) (lf 7379454317788934766616)) (node (node (lf 100615985488007) (lf 8560235084195285319694) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 945847189400862758) (lf 12684992669) (lf 12684992669)) (lf 9372026984762365821102) (lf 630578722407284744)) (node (node (lf 1026919682631073957) (lf 8781388851895389683734) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128106595147973) (lf 1071964471641882692) (lf 128106595147973) (lf 128106595147973)) (lf 1056889) (lf 8560199052099731406856))) (node (node (node (lf 11208417415) (lf 7231889365801174908940) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 9076689881661633511450) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 117112082825364) (lf 3252619)) (node (node (lf 927837190414786694) (lf 7748326143371455447054) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 65424633159703) (lf 8781695104366632828964) (lf 65424633159703) (lf 65424633159703)) (lf 66528037642281) (lf 7600959365160463040542)) (node (node (lf 101165338640532) (lf 675621315750838292) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819226783) (lf 882798993238163498) (lf 12819226783) (lf 12819226783)) (lf 8389599349) (lf 7453160220494521352200)) (node (node (lf 1035927981531652230) (lf 9076563778673043652630) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173263995074) (lf 1062958371496099910) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 3162391) (lf 9076870015751124008968))) (node (node (node (lf 110511187370117) (lf 9076680866765797359628) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 1071941381897699354) (lf 96218744414351) (lf 96218744414351)) (lf 135254360342678) (lf 954870335063883822)) (node (node (lf 1220629) (lf 738668412401909774) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 7748398214159633039398) (lf 135801968320663) (lf 135801968320663)) (lf 16040943819) (lf 9371864818334892130348)) (node (node (lf 103914386186389) (lf 7748398204264028389396) (lf 103914386186389) (lf 103914386186389)) (node (lf 1613893) (lf 909820591405088810) (lf 1613893) (lf 1613893)) (lf 1144050661371723990) (lf 8707601867903835865096)) (node (node (lf 128105521160359) (lf 8781596017478249103382) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886822541) (lf 1071967770176766026) (lf 130305886822541) (lf 130305886822541)) (lf 3260711) (lf 639588121087950860))) (node (node (node (lf 352283) (lf 945832895347048460) (lf 352283) (lf 352283)) (node (lf 3288702993) (lf 8707628904894762926116) (lf 3288702993) (lf 3288702993)) (lf 120410617757850) (lf 5829855753602429288464)) (node (node (lf 954862087250813060) (lf 9076563774274997141518) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685107371) (lf 7748524314949199642662) (lf 12685107371) (lf 12685107371)) (lf 9298240007368015970476) (lf 78073983614990)) (node (node (lf 87421510402190) (lf 8781596016378737475604) (lf 87421510402190) (lf 87421510402190)) (node (lf 179225630408775) (lf 1107978974741299242) (lf 179225630408775) (lf 179225630408775)) (lf 8523833403) (lf 7748398197666958622728)) (node (node (lf 102816082665643) (lf 7748371185964799000602) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 1108000965242306642) (lf 113813078204559) (lf 113813078204559)) (lf 3260741) (lf 675616917704327180)))) (node (node (node (node (lf 13221601413) (lf 738667312487628812) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 8781415875692177211418) (lf 130303739125925) (lf 130303739125925)) (lf 1744981) (lf 3539297)) (node (node (lf 43432789811215) (lf 666610818363850766) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 7748542328248197529636) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 16040927463) (lf 7600896311467144855576)) (node (node (lf 963857191877664902) (lf 9076743918260092289038) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228341807) (lf 1062940779310055462) (lf 4228341807) (lf 4228341807)) (lf 62129856946281) (lf 6272532570977943535624)) (node (node (lf 1368103) (lf 7453232285785140805654) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 7748542346939895201862) (lf 128106595147913) (lf 128106595147913)) (lf 3547567) (lf 8560235080896750436360))) (node (node (node (lf 1122313) (lf 8560054939110678544396) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 8560235090792355086362) (lf 61026049810471) (lf 61026049810471)) (lf 65426781003847) (lf 3187075)) (node (node (lf 9346855575561) (lf 693632416128122894) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577405111) (lf 1062939679798427684) (lf 16577405111) (lf 16577405111)) (lf 136904835899561) (lf 6420241649148895789096)) (node (node (lf 2080612379) (lf 9076491719979493965844) (lf 2080612379) (lf 2080612379)) (node (lf 96718788214909369626001440) (lf 7748524317148222898218) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8389566517) (lf 6051225685288554807304)) (node (node (lf 22542605918217) (lf 882787998121885718) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 8560235117180634153034) (lf 42336231399437) (lf 42336231399437)) (lf 3326231) (lf 1107960283312078856))) (node (node (node (lf 7379382255801213173892) (lf 891789699818504204) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971407) (lf 6272640672762163413028) (lf 131403384971407) (lf 131403384971407)) (lf 5973401625) (lf 900827140340645946)) (node (node (lf 1243039680132481045) (lf 7748380186566983991310) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8120639513) (lf 765703203903062054) (lf 8120639513) (lf 8120639513)) (lf 1941613) (lf 7600959373956556062766)) (node (node (lf 103364630364308) (lf 9076563777573532024852) (lf 103364630364308) (lf 103364630364308)) (node (lf 178126521466949) (lf 945849388424118314) (lf 178126521466949) (lf 178126521466949)) (lf 1144050110474928310) (lf 738665113867026440)) (node (node (lf 101716168319113) (lf 1044917584707518486) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028197556295) (lf 8707908153360427843666) (lf 61028197556295) (lf 61028197556295)) (lf 3309867) (lf 7231790286609372577804))) (node (node (node (lf 1946296333) (lf 1044912087149379596) (lf 1946296333) (lf 1946296333)) (node (lf 11879702673) (lf 765702104794087460) (lf 11879702673) (lf 11879702673)) (lf 8523603999) (lf 7379409277394614468624)) (node (node (lf 47830836387863) (lf 882783600075374606) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325083) (lf 891803993872318502) (lf 12819325083) (lf 12819325083)) (lf 62129856700463) (lf 115457378910290)) (node (node (lf 270367) (lf 1044916485598543892) (lf 270367) (lf 270367)) (node (lf 8486466157489772093634) (lf 909834884653596740) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2072812) (lf 765686711228645384)) (node (node (lf 1053944579064430763) (lf 9076536759274302636058) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695949) (lf 127551537053800) (lf 1695949) (lf 1695949)) (lf 3211591) (lf 6272586616372495335436)))) (node (node (node (node (lf 7231862348606289805445) (lf 7231871351402665394188) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 7305793443383040573466) (lf 130304007577741) (lf 130304007577741)) (lf 64327403610181) (lf 3342697)) (node (node (lf 5301985295) (lf 7453160223793056235534) (lf 5301985295) (lf 5301985295)) (node (lf 12685058197) (lf 9076707901557701165092) (lf 12685058197) (lf 12685058197)) (lf 16577847527) (lf 7379454319987958022172)) (node (node (lf 1253401) (lf 1044913187063660558) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 1071947978967466022) (lf 8523341855) (lf 8523341855)) (lf 16175177961) (lf 639585921662042120)) (node (node (lf 100617059377319) (lf 747680009703178262) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012041) (lf 9076707920249398837318) (lf 15638012041) (lf 15638012041)) (lf 3326217) (lf 9076743914961557405704))) (node (node (node (lf 40134926082057) (lf 9076563773175485513740) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 8707908122574102265882) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 65426780905495) (lf 900827137522073616)) (node (node (lf 79724190736521) (lf 7305649321597894688782) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292311) (lf 9076870031144286797860) (lf 12819292311) (lf 12819292311)) (lf 9150666052579048063144) (lf 7896026211044618059816)) (node (node (lf 120409073901723) (lf 738671710936793108) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548473) (lf 891806192492920874) (lf 1548473) (lf 1548473)) (lf 2023543) (lf 693629117190586376)) (node (node (lf 57727112224777) (lf 891795197376643094) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980293) (lf 1044946172009840714) (lf 13758980293) (lf 13758980293)) (lf 3195173) (lf 6272532573176966791180))) (node (node (node (lf 7379454317793767399556) (lf 8560199054298754662412) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7010555477762724118670) (lf 747687705881919524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 50033349713947) (lf 1144024269602144328)) (node (node (lf 117108257235077) (lf 747675611656667150) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622839) (lf 7748515307749944885286) (lf 16711622839) (lf 16711622839)) (lf 68726792233005) (lf 9371873826633658515502)) (node (node (lf 17044242358287) (lf 882786898610257940) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670172896167502018) (lf 9076843012845057409066) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905775456441) (lf 7748380183268449107976)) (node (node (lf 6789194545579406164104) (lf 9076870023447705403414) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197523471) (lf 1062964968565866578) (lf 61028197523471) (lf 61028197523471)) (lf 3522871) (lf 666609718449569804))) (node (node (node (lf 95118293082253) (lf 9076861010750892507148) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 8707745998485074772004) (lf 16174686381) (lf 16174686381)) (lf 1876163) (lf 7379481334988652527632)) (node (node (lf 1252047979033067543) (lf 891790799330131982) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074925) (lf 909818391979180070) (lf 4094074925) (lf 4094074925)) (lf 1648386740299874350) (lf 6051162634893771505672)) (node (node (lf 160531650773029) (lf 1071938083362816020) (lf 160531650773029) (lf 160531650773029)) (node (lf 8486466157489704943750) (lf 945863681672626244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 115457138711704186634616894) (lf 7748515291257270468616)) (node (node (lf 1417261) (lf 7305658335394219212826) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 129750560309356) (lf 1679561) (lf 1679561)) (lf 3342663) (lf 8707556834106585333772))))) (node (node (node (node (node (lf 13020217476) (lf 6272631652368769122316) (lf 13020217476) (lf 13020217476)) (node (lf 59927477723173) (lf 9076545766473557393434) (lf 59927477723173) (lf 59927477723173)) (node (lf 1974417) (lf 135248118464628) (lf 1974417) (lf 1974417)) (lf 3539287)) (node (node (lf 918820095555379332) (lf 1107962482066882572) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12483739828) (lf 7748524313849688014884) (lf 12483739828) (lf 12483739828)) (lf 15906709733) (lf 7600770210677578252312)) (node (node (lf 100615582834823) (lf 909805197839646734) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685058221) (lf 8781596026274342125606) (lf 12685058221) (lf 12685058221)) (lf 9372026984762366017742) (lf 7748263089678137262088)) (node (node (lf 125906229469349) (lf 693636813771980822) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 1062957271984472132) (lf 57729259986953) (lf 57729259986953)) (lf 17114710206) (lf 7453376393276635529224))) (node (node (node (lf 10134610055) (lf 747674511742386188) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 7748524308352129875994) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117112149942421) (lf 3309935)) (node (node (lf 113811198828687) (lf 6125012664882062114830) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 945846089486581796) (lf 1499191) (lf 1499191)) (lf 15503777959) (lf 7527055295275178770462)) (node (node (lf 101715094462601) (lf 1107963581578510350) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 7453367404769078444074) (lf 12819292335) (lf 12819292335)) (lf 1007735) (lf 666607519828967432)) (node (node (lf 1035927981531660455) (lf 8560054944608236683286) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314784459) (lf 945864781586907206) (lf 129207314784459) (lf 129207314784459)) (lf 3277077) (lf 1062924286635638792))) (node (node (node (lf 92919001325703) (lf 8560172032700990390284) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221927) (lf 1062934182642941978) (lf 131403519221927) (lf 131403519221927)) (lf 135804116066455) (lf 963877533244899358)) (node (node (lf 97316510998665) (lf 8781388847497343172622) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015642742935) (lf 7231889380094826070054) (lf 105015642742935) (lf 105015642742935)) (lf 16040960235) (lf 9298113868637915480104)) (node (node (lf 15944730714125) (lf 747678910191550484) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 8781559999676346351658) (lf 1630403) (lf 1630403)) (lf 140204444672215) (lf 7305649318299359805448)) (node (node (lf 97318121824393) (lf 9076707893861119770646) (lf 97318121824393) (lf 97318121824393)) (node (lf 130305886871693) (lf 1062960570922008650) (lf 130305886871693) (lf 130305886871693)) (lf 3162407) (lf 8707502790911056789516))) (node (node (node (lf 221199) (lf 8560235083095773691916) (lf 221199) (lf 221199)) (node (lf 8781505959233624260750) (lf 7453250307880231714852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 120410617757850) (lf 981901280086278228)) (node (node (lf 117110136283269) (lf 8560054940210190172174) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622825) (lf 9076680881059448520742) (lf 16711622825) (lf 16711622825)) (lf 9298240007368016167116) (lf 9371873843126332932172)) (node (node (lf 105014032031895) (lf 9076707892761608142868) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 1071950177588068394) (lf 1630279) (lf 1630279)) (lf 8523849851) (lf 7231889363602151653384)) (node (node (lf 1400875) (lf 6272631660065350516762) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 1071972168223277138) (lf 13893165199) (lf 13893165199)) (lf 3178821) (lf 7231799293808627335180)))) (node (node (node (node (lf 13221568645) (lf 7748371178268217606156) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 7748398207562563272730) (lf 130304007577771) (lf 130304007577771)) (lf 117661972979906) (lf 3473761)) (node (node (lf 1171471) (lf 7748299121773691174926) (lf 1171471) (lf 1171471)) (node (lf 1523894) (lf 891802893958037540) (lf 1523894) (lf 1523894)) (lf 15906676901) (lf 7895963151853741735960)) (node (node (lf 118208171532423) (lf 8707809036785230168078) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091053) (lf 8707908129171172032550) (lf 16980091053) (lf 16980091053)) (lf 9372026984762097385646) (lf 630578722809937928)) (node (node (lf 1026915284316102788) (lf 9076536757075279380502) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 110514274869385) (lf 1107993268392460356) (lf 110514274869385) (lf 110514274869385)) (lf 3350935) (lf 909801899304763400))) (node (node (node (lf 13355901063) (lf 7305676342096147333132) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 891797396802551834) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14295793812) (lf 3449251)) (node (node (lf 927837191354318991) (lf 8707556835206096961550) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11437512784544570728470) (lf 1044925281288912932) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1621357445551554600) (lf 7896107270340352737310)) (node (node (lf 101165338640520) (lf 6051225691885624573972) (lf 101165338640520) (lf 101165338640520)) (node (lf 17114325167) (lf 9076680883258471776298) (lf 17114325167) (lf 17114325167)) (lf 8121131093) (lf 675614718681071624)) (node (node (lf 1384489) (lf 765694408212693014) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 1107994367904088134) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 3211543) (lf 1071931486293049352))) (node (node (node (lf 92919001391241) (lf 882782500966400012) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403384971431) (lf 1107970178648277018) (lf 131403384971431) (lf 131403384971431)) (lf 135254360244374) (lf 963877534318641198)) (node (node (lf 46732801155093) (lf 6272640660667535507470) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 8560054953404329705510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040943787) (lf 9298086849239174463532)) (node (node (lf 103914386186381) (lf 8560054943508725055508) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 8560235099588448108586) (lf 46734412161093) (lf 46734412161093)) (lf 1144050661371723958) (lf 8781388844198808289288)) (node (node (lf 128104447402121) (lf 945838392905187350) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062962225558880396) (lf 1107996566927343690) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3309863) (lf 5682263784414951669772))) (node (node (node (lf 614427) (lf 9076743917160580661260) (lf 614427) (lf 614427)) (node (lf 7583703057) (lf 8781415881189735350308) (lf 7583703057) (lf 7583703057)) (lf 6241820749) (lf 6420151563962208682000)) (node (node (lf 954862087519248516) (lf 765690010166181902) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107355) (lf 8781541983078813581350) (lf 12685107355) (lf 12685107355)) (lf 9298240007367613317292) (lf 945838393777602582)) (node (node (lf 104464276209814) (lf 945837293393559572) (lf 104464276209814) (lf 104464276209814)) (node (lf 179226167279687) (lf 93466676592682) (lf 179226167279687) (lf 179226167279687)) (lf 68727732084845) (lf 8560054936911655288840)) (node (node (lf 129205167038635) (lf 8560027925209495666714) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717199) (lf 1062977063193772136) (lf 131405532717199) (lf 131405532717199)) (lf 3293509) (lf 675616918106980364)))) (node (node (node (node (lf 11074183301) (lf 9076536751577721241612) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 765696606833295386) (lf 103915460059277) (lf 103915460059277)) (lf 64327135158341) (lf 3178857)) (node (node (lf 43433863553039) (lf 5682272792713718054926) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622757) (lf 8707773020082839044132) (lf 12416622757) (lf 12416622757)) (lf 16577798375) (lf 7822320290746845429784)) (node (node (lf 963870386419859607) (lf 945833995261329422) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341791) (lf 1062940779712708646) (lf 4228341791) (lf 4228341791)) (lf 16175194349) (lf 7453124191697502322696)) (node (node (lf 161631296618535) (lf 7748380190965030502422) (lf 161631296618535) (lf 161631296618535)) (node (lf 15638012101) (lf 8707773038774536716358) (lf 15638012101) (lf 15638012101)) (lf 3178761) (lf 8707809033486695284744))) (node (node (node (lf 22541666230281) (lf 8707628891700623392780) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810447) (lf 945840591928442906) (lf 61026049810447) (lf 61026049810447)) (lf 47834326425623) (lf 3219847)) (node (node (lf 82208726765350394861289480) (lf 6125057700878335901710) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 9076861023945032040484) (lf 101717107859607) (lf 101717107859607)) (lf 136905372803241) (lf 7379481348182792060968)) (node (node (lf 102815008792731) (lf 693635714663006228) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 8560181056392919564330) (lf 1564861) (lf 1564861)) (lf 7852433461) (lf 6272586614173472079880)) (node (node (lf 57727112241189) (lf 882787998524538902) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 945866980207509578) (lf 59928551710733) (lf 59928551710733)) (lf 3424537) (lf 5682236762817187397644))) (node (node (node (lf 7379454313395251101828) (lf 9076689873965052117004) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131404458746023) (lf 7231871364596804927524) (lf 131404458746023) (lf 131404458746023)) (lf 5973385241) (lf 954870335869190202)) (node (node (lf 1243039680132513813) (lf 8560036925811680657422) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639157) (lf 9076563787469136674854) (lf 12416639157) (lf 12416639157)) (lf 68727060930637) (lf 9298077843139431333934)) (node (node (lf 103364630364300) (lf 765693308701065236) (lf 103364630364300) (lf 103364630364300)) (node (lf 125908377215173) (lf 8707908131370195288106) (lf 125908377215173) (lf 125908377215173)) (lf 2039929) (lf 6272640657369000624136)) (node (node (lf 128105521160357) (lf 9076843001849941131286) (lf 128105521160357) (lf 128105521160357)) (node (lf 43435743043599) (lf 1044950570056351826) (lf 43435743043599) (lf 43435743043599)) (lf 3359023) (lf 7453151215494289850380))) (node (node (node (lf 3020038157) (lf 9076842996352382992396) (lf 3020038157) (lf 3020038157)) (node (lf 16174686383) (lf 7305793448880598712356) (lf 16174686383) (lf 16174686383)) (lf 12987084340327049003040) (lf 9297870661063897497616)) (node (node (lf 47832447000599) (lf 882783600478027790) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550758555) (lf 7748542329347709157414) (lf 12550758555) (lf 12550758555)) (lf 69826438094895) (lf 5239505895649074839560)) (node (node (lf 270361) (lf 1062930883705405460) (lf 270361) (lf 270361)) (node (lf 7896134315035445444742) (lf 9076707919149887209540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2072764) (lf 9076563770976462258184)) (node (node (lf 128654538801323) (lf 738675009471676442) (lf 128654538801323) (lf 128654538801323)) (node (lf 1695945) (lf 1108013059870212200) (lf 1695945) (lf 1695945)) (lf 3227975) (lf 7231817308207136849932)))) (node (node (node (node (lf 9597689991) (lf 7305658327697637818380) (lf 9597689991) (lf 9597689991)) (node (lf 103915460010125) (lf 882790197145141274) (lf 103915460010125) (lf 103915460010125)) (lf 64327672045637) (lf 3244397)) (node (node (lf 43433863667727) (lf 7748308128972945932302) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148056213) (lf 909817292870205476) (lf 12148056213) (lf 12148056213)) (lf 16040911047) (lf 6715371534432717832222)) (node (node (lf 13745439023113) (lf 1062927585170522126) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 1107976775718043686) (lf 12819325111) (lf 12819325111)) (lf 16175145137) (lf 639585922064695304)) (node (node (lf 100616656707719) (lf 7231889371298733047830) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044945627757707400) (lf 909835984567877702) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3375377) (lf 945830696726446088))) (node (node (node (lf 1188972293469110281) (lf 765688910654554124) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 97318524510375) (lf 1044919783730774042) (lf 97318524510375) (lf 97318524510375)) (lf 103367511432038939215151126) (lf 963877532305375248)) (node (node (lf 97316511015053) (lf 7453223274187839537166) (lf 97316511015053) (lf 97316511015053)) (node (lf 16577454263) (lf 1071946879455838244) (lf 16577454263) (lf 16577454263)) (lf 8855486620552901755048) (lf 8855337967672552390696)) (node (node (lf 102265185861787) (lf 7231871355800711905300) (lf 102265185861787) (lf 102265185861787)) (node (lf 1548465) (lf 9076689890457726533674) (lf 1548465) (lf 1548465)) (lf 8523817079) (lf 9076491713382424199176)) (node (node (lf 97318121824421) (lf 9076689879462610255894) (lf 97318121824421) (lf 97318121824421)) (node (lf 15906480331) (lf 9076843030437243453514) (lf 15906480331) (lf 15906480331)) (lf 3227941) (lf 7231763265011608305676))) (node (node (node (lf 122893) (lf 8707773006888699510796) (lf 122893) (lf 122893)) (node (lf 8781505959783715651750) (lf 9076545771971115532324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 67626072694811) (lf 963882483530252364)) (node (node (lf 117110136316053) (lf 7231889366900686536718) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 8560172046994641551398) (lf 12416622761) (lf 12416622761)) (lf 1639378441600868428) (lf 9298140893534214635566)) (node (node (lf 34636696870935) (lf 882786899012911124) (lf 34636696870935) (lf 34636696870935)) (node (lf 7822338331541218279556) (lf 1044928580226449450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16712122600) (lf 8781397851398063046664)) (node (node (lf 8560081976655523119240) (lf 1071939182874443798) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893198023) (lf 9076861049233799479378) (lf 13893198023) (lf 13893198023)) (lf 3350935) (lf 666609718852222988))) (node (node (node (lf 112711552868493) (lf 1062926486061547532) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 8781532974780047196196) (lf 11879653521) (lf 11879653521)) (lf 1925351) (lf 7600959357463881646096)) (node (node (lf 1252047979033116695) (lf 891790799732785166) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107381) (lf 9076707902657212792870) (lf 12685107381) (lf 12685107381)) (lf 132507192090799) (lf 6124949611188743929864)) (node (node (lf 160532187643941) (lf 1107966880113393684) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 9076743947946906239044) (lf 1646665) (lf 1646665)) (lf 140204310388927) (lf 8560172030501967134728)) (node (node (lf 24741897609229) (lf 7453232287984164061210) (lf 24741897609229) (lf 24741897609229)) (node (lf 1974477) (lf 1108015258893467756) (lf 1974477) (lf 1974477)) (lf 3490133) (lf 693631316213841932))))) (node (node (node (node (node (lf 9463472261) (lf 7231862344203410636812) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 747682208726433818) (lf 59926403915789) (lf 59926403915789)) (lf 1728595) (lf 3318163)) (node (node (lf 918828891648401540) (lf 76974002176012) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12483739828) (lf 8560181053094384680996) (lf 12483739828) (lf 12483739828)) (lf 15638241477) (lf 6420223625954293252120)) (node (node (lf 118207768879239) (lf 9076707889463073259534) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 945847188998209574) (lf 12685058205) (lf 12685058205)) (lf 9372026984762366017710) (lf 8559919828922833928200)) (node (node (lf 99517413499013) (lf 9076491721079005593622) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1062957272387125316) (lf 57729259970569) (lf 57729259970569)) (lf 140204243271870) (lf 891787500795248648))) (node (node (node (lf 11208351879) (lf 9076545758776975998988) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 8560181047596826542106) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14295908548) (lf 3178869)) (node (node (lf 783713206245908614) (lf 6272586617472006963214) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 31339772698647) (lf 9076743930354720194596) (lf 31339772698647) (lf 31339772698647)) (lf 9076870068535266164902) (lf 7600842271570151194654)) (node (node (lf 101715094446217) (lf 78073513803790) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292319) (lf 8560172049193664806954) (lf 12819292319) (lf 12819292319)) (lf 974931) (lf 6051207670890045292552)) (node (node (lf 1035923583082487942) (lf 8781415873493153955862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 981897982156300482) (lf 1044943972986585158) (lf 981897982156300482) (lf 981897982156300482)) (lf 3293461) (lf 9076861008551869251592))) (node (node (node (lf 110511187370119) (lf 8707745985290935238668) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221903) (lf 1071941381495046170) (lf 131403519221903) (lf 131403519221903)) (lf 135254360342726) (lf 954870334929666092)) (node (node (lf 9731940489) (lf 738668411999256590) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 7305676356389798494246) (lf 135802505322663) (lf 135802505322663)) (lf 15906726091) (lf 9298239969427482083368)) (node (node (lf 51129237069845) (lf 7231889370199221420052) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663171) (lf 909820591002435626) (lf 1663171) (lf 1663171)) (lf 136905775308983) (lf 7748371176069194350600)) (node (node (lf 128104984289447) (lf 909809596288811030) (lf 128104984289447) (lf 128104984289447)) (node (lf 13758931085) (lf 1071967769774112842) (lf 13758931085) (lf 13758931085)) (lf 3211559) (lf 639588120685297676))) (node (node (node (lf 352271) (lf 8707809035685718540300) (lf 352271) (lf 352271)) (node (lf 3288719405) (lf 7748398213060121411620) (lf 3288719405) (lf 3288719405)) (lf 14698561690) (lf 1117009268907638868)) (node (node (lf 810733705035423876) (lf 8707628892800135020558) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16711622809) (lf 882796794617561126) (lf 16711622809) (lf 16711622809)) (lf 9298240007368016167084) (lf 945833995731091470)) (node (node (lf 105014032031887) (lf 909808496777183252) (lf 105014032031887) (lf 105014032031887)) (node (lf 47834058006599) (lf 9076870034442821681194) (lf 47834058006599) (lf 47834058006599)) (lf 69827377979451) (lf 7305676339897124077576)) (node (node (lf 3154485291) (lf 7231862351899992031258) (lf 3154485291) (lf 3154485291)) (node (lf 16040714383) (lf 1108000964973854802) (lf 16040714383) (lf 16040714383)) (lf 3195205) (lf 7748308127873434304524)))) (node (node (node (node (lf 10000375941) (lf 8560027917512914272268) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059301) (lf 8560054946807259938842) (lf 103915460059301) (lf 103915460059301)) (lf 119860996235458) (lf 3490145)) (node (node (lf 5301739535) (lf 8559955861018387841038) (lf 5301739535) (lf 5301739535)) (node (lf 1482805) (lf 9076689887159191650340) (lf 1482805) (lf 1482805)) (lf 15369543845) (lf 7379481339386699038744)) (node (node (lf 118209782210711) (lf 8781596013080202592270) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 1044926380800540710) (lf 16980091037) (lf 16980091037)) (lf 9372022478413690945710) (lf 5682236760618164142088)) (node (node (lf 1026919682362613892) (lf 738672810448420886) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 107760327753796) (lf 15638012103) (lf 15638012103)) (lf 3482023) (lf 9076707886164538376200))) (node (node (node (lf 13356032135) (lf 7453250294686092181516) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 909811794909413402) (lf 1433647) (lf 1433647)) (lf 1761367) (lf 3506553)) (node (node (lf 927837191354310790) (lf 693632415725469710) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416639143) (lf 9076843009546522525732) (lf 12416639143) (lf 12416639143)) (lf 1621361843598065704) (lf 8043708244528061857822)) (node (node (lf 101165338624136) (lf 8559982885914686996500) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325151) (lf 882798993640816682) (lf 17114325151) (lf 17114325151)) (lf 8121131061) (lf 9076473698983914684424)) (node (node (lf 26940786663461) (lf 7453367393773962166294) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 108859839381574) (lf 1679437) (lf 1679437)) (lf 3277079) (lf 1107960283043627016))) (node (node (node (lf 110511187435657) (lf 7748524300655548481548) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904783) (lf 84670583570458) (lf 105015105904783) (lf 105015105904783)) (lf 1108003719927611542) (lf 927848737836482614)) (node (node (lf 1243022086335823893) (lf 7231871352502177021966) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825655833) (lf 8707628905994274553894) (lf 3825655833) (lf 3825655833)) (lf 15772246187) (lf 9371873825534146887724)) (node (node (lf 103914386137229) (lf 8781415872393642328084) (lf 103914386137229) (lf 103914386137229)) (node (lf 178125984563269) (lf 945849388021465130) (lf 178125984563269) (lf 178125984563269)) (lf 1144050661371592886) (lf 738665113464373256)) (node (node (lf 97318121808009) (lf 9076743922658138800150) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 111058862637130) (lf 1695823) (lf 1695823)) (lf 3326247) (lf 6051198665889813790732))) (node (node (node (lf 614443) (lf 945832895749701644) (lf 614443) (lf 614443)) (node (lf 11879702701) (lf 765702104391434276) (lf 11879702701) (lf 11879702701)) (lf 6376054863) (lf 7600743184681767469072)) (node (node (lf 1237015) (lf 7748515294555805351950) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 891803993469665318) (lf 103916399583387) (lf 103916399583387)) (lf 1957999) (lf 90168141053985)) (node (node (lf 104464276209806) (lf 945837293796212756) (lf 104464276209806) (lf 104464276209806)) (node (lf 179226167328839) (lf 1107978975009751082) (lf 179226167328839) (lf 179226167328839)) (lf 68727329366109) (lf 8707628889501600137224)) (node (node (lf 129205167055019) (lf 8781388854094412939290) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 9076861061328427384936) (lf 131405532684431) (lf 131405532684431)) (lf 3342661) (lf 6051225687487578062860)))) (node (node (node (node (lf 13221666949) (lf 738667312890281996) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 9076563780872066908186) (lf 130303739125901) (lf 130303739125901)) (lf 46734814781461) (lf 3211625)) (node (node (lf 3154370575) (lf 6124994650483552600078) (lf 3154370575) (lf 3154370575)) (node (lf 12416622741) (lf 8781559996377811468324) (lf 12416622741) (lf 12416622741)) (lf 15638257863) (lf 9298086838244058185752)) (node (node (lf 963870386017198214) (lf 1044913186661007374) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228309039) (lf 1071947978564812838) (lf 4228309039) (lf 4228309039)) (lf 16175194345) (lf 7748272096877392019464)) (node (node (lf 161631833489447) (lf 747680009300525078) (lf 161631833489447) (lf 161631833489447)) (node (lf 13490495625) (lf 8781560015069509140550) (lf 13490495625) (lf 13490495625)) (lf 3211529) (lf 8781596009781667708936))) (node (node (node (lf 40133852274697) (lf 8781415867995595816972) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123585063) (lf 9076743924857162055706) (lf 61027123585063) (lf 61027123585063)) (lf 65426781003799) (lf 3359103)) (node (node (lf 10035244966473436872716) (lf 6272631653468280750094) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 135802102669479) (lf 1062939680201080868) (lf 135802102669479) (lf 135802102669479)) (lf 136904835670185) (lf 9150368779262130241576)) (node (node (lf 120407194837147) (lf 8781388850795878055956) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 8707755008982864412714) (lf 1564857) (lf 1564857)) (lf 66528305913909) (lf 7305604282303086018568)) (node (node (lf 26940786663433) (lf 7453376400973216923670) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625468997) (lf 9076743951245441122378) (lf 59929625468997) (lf 59929625468997)) (lf 3473695) (lf 6051171644292049518604))) (node (node (node (lf 7379454317793297612932) (lf 891789700221157388) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 7305658340891777351716) (lf 131403384938639) (lf 131403384938639)) (lf 8120901657) (lf 963880284506996808)) (node (node (lf 99516339658901) (lf 747675611254013966) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639145) (lf 765703204305715238) (lf 12416639145) (lf 12416639145)) (lf 68727060930605) (lf 9371864819434403758126)) (node (node (lf 103364630315148) (lf 7453367392674450538516) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111478853765) (lf 8781695107665167712298) (lf 117111478853765) (lf 117111478853765)) (lf 66528440393833) (lf 7231871349203642138632)) (node (node (lf 128104447385737) (lf 1044917585110171670) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556239) (lf 1044950570459005010) (lf 61028197556239) (lf 61028197556239)) (lf 3506485) (lf 7748299120674179547148))) (node (node (node (lf 5167521805) (lf 1044912087552032780) (lf 5167521805) (lf 5167521805)) (node (lf 11879686313) (lf 7748515306650433257508) (lf 11879686313) (lf 11879686313)) (lf 1892581) (lf 6420223621556246741008)) (node (node (lf 47832447049751) (lf 7453376396575170412558) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844155546) (lf 8560199068592405823526) (lf 855787295844155546) (lf 855787295844155546)) (lf 1648386740367253550) (lf 5534653800828964536328)) (node (node (lf 270353) (lf 1062930884108058644) (lf 270353) (lf 270353)) (node (lf 8486430125394151096454) (lf 909834885056249924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980476092) (lf 765686711631298568)) (node (node (lf 128655344107691) (lf 6272640667264605274138) (lf 128655344107691) (lf 128655344107691)) (node (lf 1974479) (lf 1071986461874438252) (lf 1974479) (lf 1974479)) (lf 3260743) (lf 7748326142271943819276)))) (node (node (node (node (lf 10134560903) (lf 7453232280287582666764) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 9076680874462378754074) (lf 130303739076749) (lf 130303739076749)) (lf 51132995510293) (lf 3211631)) (node (node (lf 87420906365063) (lf 675618017215954958) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 8560235096289913225252) (lf 101716973625493) (lf 101716973625493)) (lf 16040911015) (lf 7379454321087469649950)) (node (node (lf 84628054252200188107210760) (lf 1062927585573175310) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 91267653337126) (lf 12819325103) (lf 12819325103)) (lf 974965) (lf 6272559592575707807752)) (node (node (lf 127005875314855) (lf 7305676347593705472022) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 8781596043866528170054) (lf 1663051) (lf 1663051)) (lf 3457297) (lf 8707908112678497615880))) (node (node (node (lf 1188989885655154697) (lf 7305793435686459179020) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318524510351) (lf 9076843004048964386842) (lf 97318524510351) (lf 97318524510351)) (lf 135804116164807) (lf 954870333587488792)) (node (node (lf 9731956877) (lf 7748371179367729233934) (lf 9731956877) (lf 9731956877)) (node (lf 12282290327) (lf 1107975676206415908) (lf 12282290327) (lf 12282290327)) (lf 9150634525732254580904) (lf 9298059825442386935848)) (node (node (lf 119857371906203) (lf 7453232284685629177876) (lf 119857371906203) (lf 119857371906203)) (node (lf 1515697) (lf 891806192895574058) (lf 1515697) (lf 1515697)) (lf 66528440148023) (lf 693629117593239560)) (node (node (lf 101716168335525) (lf 891795197779296278) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980237) (lf 1044946172412493898) (lf 13758980237) (lf 13758980237)) (lf 3260709) (lf 7453124193896525578252))) (node (node (node (lf 221197) (lf 909804098328018956) (lf 221197) (lf 221197)) (node (lf 8781442908838841073806) (lf 747687706284572708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 67626072629275) (lf 963883583041880142)) (node (node (lf 99516339626117) (lf 7305676343195658960910) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 8707745999584586399782) (lf 12416622745) (lf 12416622745)) (lf 1639378441600868396) (lf 7896107283534492270646)) (node (node (lf 52228882915351) (lf 891794097865015316) (lf 52228882915351) (lf 52228882915351)) (node (lf 8412634141899923931268) (lf 1062942978333311018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905708339384) (lf 747672312719130632)) (node (node (lf 8560118005452542083208) (lf 1107967979625021462) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16040714443) (lf 1062964968968519762) (lf 16040714443) (lf 16040714443)) (lf 3440961) (lf 5682272791614206427148))) (node (node (node (lf 112710479093893) (lf 1071933684913651724) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 882795694703280164) (lf 16174686377) (lf 16174686377)) (lf 1892547) (lf 7822320286348798918672)) (node (node (lf 87421443301511) (lf 7748542316153569624078) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685107373) (lf 909818392381833254) (lf 12685107373) (lf 12685107373)) (lf 140203773485263) (lf 6272523563778688778248)) (node (node (lf 160532187676709) (lf 81372048687124) (lf 160532187676709) (lf 160532187676709)) (node (lf 48933166964805) (lf 945863682075279428) (lf 48933166964805) (lf 48933166964805)) (lf 17114775790) (lf 882780301540491272)) (node (node (lf 59926403964965) (lf 7748380193164053757978) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679505) (lf 1108016358136643694) (lf 1679505) (lf 1679505)) (lf 3539285) (lf 9076491715581447454732))))))
set_option maxRecDepth 524288 in
private def p25303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15943674d55875e130a6a9c1c11a9d354626383c50751353e01081a699ab0e0466a4d4d99060daa66accd506d5352e24684829a9300842ed4d47898e0ea20a8c15102aa0c1c0754d45860205526a1c01906bd350618582289a7f00bc0d54d3d84be09840178271035134ee195816e9a730a741454d37885e34d6209840c9a67124c2414d31860a09bc1a04d2f893a0dda696c557095d34ae20a89429a4b1264692470f91520e0c3874d2987061ce2693c3f706ed34960e181a69a470b740f04d21885e0de252bc233046a348445d802714ad348601780291169347e24b83769a3b00bc01488d29a370f8c6844d1985b6158268bc0850616089268ac48707160d7a689c01306bd34462dc8d049a1f02f404142b58932072c15a81a89a1b144c2564d0b838e069a684c38906ed341e24b838b06ed34160d9817a9a070fcc1af4d01897a12e467fc2e50ac133f61a18487090533ee13b81da99f30e141b64cf7870e1cda315c48f0c5533d624f824519e706f40d34cf1864e05c2677c3b1069d33b60ff8c8899630e0c1b64ca38762105c1a94c89837605ea626c22f0a221422341c2bf051918d62f4861d09c518ce1a180048c5b00b41a28ca48c5700640c8462982920502313c34519111846147817e8c0f0f541b74223860a088a048c6830121180e16e8c4c8ab3162c2ac40b582ee02d205bc177016d177630886028b6717742d945a98bba16a22cdc5dd0b3516c630385b08b4f181c2d345998c0e1662300c62d0c01188e31186288b4b188c2d2461d8c56187230bc6350c2d165e31a85968c2b18cc31346138c66185223ac61308e9182e3058474828b0d0c0a2416182e6058205cc1770171324e0098ca286c300641b04c71868632c262ec02d18e1060616e8180986b004461a4c578686315a1afc34306bd0ea61a383a886bb0d0c1ae436386860d8a206c34908190d6e1a1835a86f30d141bc4375868a0dd21bbc34506ed103e1a4840e88230d2420843ad868e0eb21d3c347074d0eae1a383aa8bc30d0c6494333866611d462e85e08bc70ccc2f185e099d7058c0544ce980520dea673c0bb010d33960b1814284cb08e411a8ac684bf097c19c82648d5f056c3574639869200122eac6390ba9338e2f985ba99c3092c01380ae99bf0bd40fc4ca78056329a66ec4c9042e07da66dcc8306d9336612580270355335e642836a99ab320c1a74cd381be0a8a668c2a50511327e1a38c9e999f0e146574ccd8012306a665c43b06dd308e0108c22999306e40cb4cc7800a036c0894cc5804200122fac6210be9330e6128198997f32fc1b746218c561882660c5c70bcd32f60128cbc997f17d42bc862b0c4213ea345c11d0d1532f60b181189977003460d461f8c6a187a65ccc2b033132de008818c996b11fc23b801306bd32ce1c0834e80b707040c6405980b6000402c430f861e15da111c341052a088a649c00d090e324a658c48b06bd32be2e78196995b092c0fc4cab857e0a22654c017000932761c58c9c89d713ac1a84ca7857e0462652c0110009328e1e180849943102c09f4c9f899e120a605c3451815141624e85048bbf12242dac49509050d862478360823f0ccc08f85df0c5a16d264ec487097117f624484828bb7001c00245918b2217f22c9c5930bb5041608280048c1b11d405b858f0c19167e00780048b1f163c2cf4047808e03fc0964c9b804232660048004992f17b41a84c95991e0d3a649c39906bd32461a98c8f8bda05f22d0c5930b413236013800489db0d3c275c5ed02f5130e276847909d5130626184770981322e0058c0e991300b40024c8786da32161a88c838bca17c2640c35318ff17bc2e1817e98fb30b40cb45ed8b82143630385ec8a17143423e850a98f70bd41464c7985ea0a1263bc49b0a0931d60b1813e98e70104614c5c50b2b18cc2ca45cf8b9e30a41b64c7188820dea637c29102fd060613b818103b50dee1a2837a8c6f0b7c144460982920a8a2bdc4750af618dc3044c6d86020c741a04c6b85be0b641444c69891e063a348c489031d1a0e04a80930d051a16137822881231a14048869098cf0c9414646d38a2613e2355c21d03211a8e355809501261a8a355c6ab01221b4a632c1db03c612640d54c6386860d82630c32706420a3262fc18103c531762c9861298b70b7416b828898b3132c241460f8b22183c23a46378c7218da2d6c6350b59315e243836098ab09240fc4c53894a120a628c2b90519313e14c8190896f12dc2b14c4d860a09dc1a04c4b85b2039a624ca9b188f147c54c4c45863e0bda619cc330511310e2668c418936120a61fc347099e0eb261ec345087e104261dc2f7051530de1a48c3686e70d141b94c39843e064261bc425081d30d610880829867204c14e87da8b97172c2d7c6230b5d3096612836a8bf3181c2fc4c31832a30be0be8c2d8b7217122c6c58d0b9d30ae2e7836f185316342fd4c2780160632612c5f90c0e1732611c00d0009308600a8004983f003460745c38b1a170a60ec34700260f0c1b140e581ca001260dc01f0009306611c8198828b004c00240d5828a03522dcc6330b71305e05d801d0155305601480048bcb18cc2f24c13804a0012608c0070902303e00e8004981b0ec41a945f38c6a17ca2e8c62b0ba1302e22084108b8f18d42e34c0987a60dba603c4a30a99) (q (ReplayFast.packedGroup 6 0x3b4e2ba84c29da30b640954ecf810a0c2c0434ecd885a1032765c32b02e13b261fb84c09d8f07ec0434ec5865a161228bc51707f61302761c24d1bb90886110821b06813b0623b8ebf8892154275ec24d034d39ae1f48e6b07510b961728562896312c42a84ebb85820a2206cc0d900b10ca619485509d730e041b64eb78b36186a75ac3df077e0ea2704c1fb1c113ace1a98c8306dd0e4e011839306f13ac617a828a9d5f111401683789d5b0e0c0d98c8e9d5704b40734ea9841609040fa4d9f8992367a6cbc5891b2d047e0ba811e9c770c7471d4e9f894237aa18dc1730635356e0008d5a9cef123474f4d75838235d26d6c49d1b5937466e88d3e9b1f0fcc6c7422985ae08a260dc0071835374e6e98d3e83bf009c73b41dd83be0cfc0ee4d87801e361a6f8c4891be137062448dc09d1b00ac746421f891a087a753c3230b09043e193810e9ce30c2c7384e37892e38da61cc48d18713a9619781709d470b9c2b14d138916344a750c4cf03f1350e2478d42856b00ac15a4e9f8992084c0c58191001607d471782889d3b0e1c1a84e9b85c604aa629c34518a53a6671f82889d2f0a3474ac2fd0545363e1fa8d8e99730f6c11c8cb89d270bac72c4e9188760db260cc239183213ec747c6210b913a3625182cb03553a2e161828888af09bc12d421f8022087c0c642d388fa11dc1dd835f07ea0ea208fc45705a6047a262c4c51881124e2498cfc9c6713147194e8987da394a305c4c7078a0eaa300c60b0c0210f2743c2c105193a1616a82cc9d0709bc1164e8185da0a2a73fc40107f6130a73ec2eb051539ee0fe817a9cf30b7c06e812e9cef092c0d34e75899a1422087c10f02d939ce26783a89ce302040ab4e6f85c2158a736c4cd04a607e2735c3fb1a5d32161bc83f506f50da664283689cd30eac1f983ac9ccf0a641454e65801a0d72731c387037632242568e618c2e16ea72fc2f51a71397617a8dc69cb711842084e59849e08fc1a04e5785160b541464e5587860e9a729c4cb07590d861a183609ca30af414645a58b4a16fa727c007181d393624a8cfc9c97125c1c5848709793926103817a9c8f30b40bd44ed870606cc2764e4580063102721c3a1011139062f285b906a203340be4e3f85ba0b540d44e3d8842389e1c3855706a2389c2574c39802230e271dc2ed068138e60ab813c9c6f0e4c011837680af014420180569c6b0a24115c2fd0519089e113833d045538ce2428d3284530cfc19d82d5031e062424682289c630d241a284469c5f0b5c138819b03c138b600f81189c5738ac146832102dd38ae193816e996b0f0c65a4e29843208741a04e278a1a1862712c3eb075136b61bd8dad0a15388e2008d269c43128c2414e1f89960fb41d442c580560b140d54e1d8b5217ba70dc011078a087c0434e198382002c0108489093234940c7805b1bdb06a419282d51a6135d6010800b1aea0b7c16c8ded031d385e10881f69aeb01442018d7486530ca42c241838002060c0d34e03842207d40fb8da31c053856267832d064607e2709c4cf064a0c740fc4e11899e0ea424783f51a85383e26783a907f60dda706c51309c1382e1d9834e9c0700441088cb71bfa380c0c84e09845e07d2701c2fd1c05381e26681f49c0b133c6e381f5063e380e13883409c03002c0e9818e9bff0e1c1a74dfd8422004465b82dd032137ee22684109b7300bc6dc4df9816601026fac00b038237d26fbc027093e095c0d5414f8542053a6fac18d060a063a6f9c445022d37c60e18499031a00040d44def85fa06426f6c477035137ae2b1854c9bd30c040414de78b3617ba6f2c383069d378e01081c9034534fe2528d3e9bc304740214ddf9b7612ba6eec1f905fe07d26edc23d04f607d26ecc5b301f5375e0e68d4e9bab0b6c2b14217842e33740448087060204e400781529ba7133c6e8c4a5005e07e40d38dcf83ea0c746e6c2d71b89372e0fc8dc503e93726193810f02e1371e26781f69b8b09dc17f83409b8710841a84dc18386126425f4dbf804e092c0534d118366065468885c489cf139c184c3090ae936f61c084ad06d636ee2fc86189b7312941bb4db781fa0dbc2d9c5b30bf536d6190813b02d914fe2e385f306da14fc0cb4ce78176001c67380851b670c2c0a94db18a8e3462225c40b089536be221840c896f0b9425b4dad865215242c14dab899e07e40fa82ff04f208b26a3c3c11a8d36a6173812e9b4f06e42578d6f032d053e0a78da5801e039a689c3cb1a25368e0fa831f03ed368610681f49b3f07d40d381ab041a367616b83409b370ebc1e783a8991f323c1a84d99878617822bdc3eb07590c6e239831b0af5365e239831b0665365600c818c9b2706b40ca4d918a1a0d426c7c42906b93636166828899cf001c6734d8b882a0d426c4c02f0351361e0a4808a9b0b003c0a480ec9b0700ac0d34d81803a18e26bfc1b3195d35f623083aa9af70f0c1d44cb7842232da6bac0211ae935e600b835e9aef00740a24d758016070402b405b8016016a2dbc58f0b6d35ce0da81949ae30a440be4d6f8b1a186a6b6c2a5051e0a226b5c4c5090535a626484829acf13246a54c7f98fe0d3a6b2c3eb1aa1358e0da81969ac308e40ca4c99804632626afc3451abb008c2ed4d5b827a01e40534d5986d6355e2cd85fa8d9f009c0a246cd8d9a) (ReplayFast.packedGroup 6 0x12f2618c1b318613fd612281c70349094606e812a848309441204ff385720afc0b64c55899e0bc462a4fa180560442634c42d081d27f600c8c6888bb117458589ff08be2bd222ecfa108ba11644fe4fa19f42281a7f8c4cf03e939e614a82b3051104566d7844305863a2c7168e7902293a16157802b1fda0a22695c3bb0859060e11e818292830b042518552927b0a34742828a86170c2c09e441992822b6c5718419127925067f88d2b12813fc62108417160d3fbe1e78d469fdb0ac416f81109fd704f4193828c830706f40c14fe982da029a7f3c22d099207e27efc1a508fa07d20c1c2091fbe11f423c81829fcb00ac15f81a29fc70bd40f84fe185e2160a7efc209047a07d2720c595036639040214fdd864a09d41a044e987f20212069c11d01a50c3627484e5061a15d27edc47d1cd10d8e1b18c629fb30524042436387f60d8a693c38f1a4e12e27ebc3c306bd3f56594823915893f4e118823516093f4629489269f9f14a44434e098366341470481949aff0e0c6bf431b8b120c6a02dc02100b53c4e2518f129e03127c780429f802a0a7a761c4cd1d853bf60348efc9d6b132c75a4393892e0e4a757c4a11d5d3f3600380bb003a01527e5c34718293f2619582629f8f052409e4fc5868e00127c0c3451829090612083409c4700bc2528e231f0101260248ede9f8706d47cf4fc188ee094c1f68e7507fa39ca7dfc06b00ca23320c1c18b03060632692c4891a493b5e24c81cd1dad32661a28c989f7b00246074fbb899232b27c6c3eb00523e327dcc347191933a61f58ce89ebf00a47af46d394d615b453745f58da617d41b54f3b87023ce42fc850d1e753b861478ee09f6f0e040da8cae9f6b2b242668af8952b3ed453584cf15293ed626484c714c9349624c8d249e7317042e68f389f67125464f4fb18b1a3ce27d7c45d17393eb6291852714993eae2dc8f34921f08c44874fa980c21f2a7d3c11d01f51efe03087be9f4b01b403288fe9f4728bc03488ae9f43116c57f4f9f98fa05ea7bccf791f3b14a42938b6e9f3729442938f7c9f333dfc29389e289c313840bd4f978a462d1a7cac20710dd3ce60da8f389f1b3e341bb4f938652152a7c8c06f1f1f01a44664dd1849a13346e84f8d87f638926f3c38703723a746f38de09f1714a4291897e9f1308440c845dd8bba175a6fac529157937b65dc8525176d354e177821503e1016e6fa8d530382016c0d4818f04de0c9471f83409a4b34940e1818f1bda06327c3ce3f1a613e160378f8380d2238a7c0c3ef04ae36b46fb4e6b899639aa78ccf1912dd3dfe4e7852513a13c5e78b8be497cf14945f34f7d946e3dee2928a389ef32d442928b52969f2d4c2908b4e9e2b3c547bbc51f0a4a2fa24e6c9d10a4227326c9cd9303192ed65dc852117693dd61e78ba7875e39ca2c5ca8d09122e9a08fc58b023d3dce23b84450aa10ece28f879a81ab0a4421083b301a93dc61c38de09edf2d7c2428b589edb01b40358b469ed7247424289169ed339846864f6787ae2e7a7b2c37d09d53d8e02f87be9ec302ec0424f5f87d6383a7aec3ad07520e847adc3fb1b713d661c2811d0372010a7abc1b903293d567958a929ea7154c6ea854a9d1f0c840b64bed8a263a3a5c0cb81090e122c5f64f4f9776121c5b949d99e9e12342428aac8bab27c42448a3c8477175411d49d393b212144e94b0f962612145874f5187023c1a7a7cab309122fb24bac975090a25c270ecbbb090a2f0206ace1d01a924b6496805f0f9d3d3603287f69e972a942448bd49e9312144394f47947a12145214f4597aa12145ed4f4380ba228a723c1b51c8e35ca637c20718dd0c2e18581f68fd3105c20a87da8fcb1f9424587e89e830ee465941e183c2062279fc52112dd35361c18d4c9e7b0e042fd85ef1e770dac6cd8cb2970b15542574b81970a12145c04f3982f638246b94f378176020a14fc1d3053e062279ac28f02f9373e23c8477049633640ef8dcf195935366a68de49e670e043a44edf834e06ac16b81e29b770dac6dd8d0c89c33b7c2704f219e4216ea2d2c11d052210640dd80d30b4a35c25d5cba7090a2eaa798c3831b853cbe1c184171e113cb629189f09e57148c54c4f2987060daa6acc3851ab23c3a793c52314dd3a6e74d80549c3b38741a94f2582560142791c52517452e865d2852117413c862cb8f0e9dcf06ec7878ee71ae13c7e119838319853c761c18cd696fb14945be4e8f89f23a3c6b94f1b8a422dea78acf1517d53c66290896c9e2f14845f04f158a422f9a789c2c119b13c460dd811d070e3a746f380429e1f0e140dd8de09e1b0cac0b64f0b87023c261a88c831e0d13661c085b90bca184c0bd8cb309b212b2783c43506d93c1615781aa9e07231c29188be9e0309340d54eff82a6020a77ec06f00da229a38cc1b503661c6277dc14901d13be61df8ef787ba0ea277ac47905e20a3419281f89de70bac18281f69de3020c1ff808a9ddf05242344eed85be04b2647c3870376323a775c24503493ba615781a49dcf16642e04ee583960692771c2c103493b860d6817c9b2f0c1417e8dc682e705cc6cb44e382fe138c76fc61d0b793b7606380869db304e476c4edb863a0c7c69f4ed98602054a091c3030ae904260158121024604240d481ab04e2078a76bc02103513b5601081c90351))) (q (ReplayFast.packedGroup 6 0x122400a8dcc9b4b05246d250bf8772081c31a8352a17b11040168118a16b42d43bb50bb802e123c85cc29d216f37341444db3810a36cc04350b58a421dca859c38120eb41d475c50b187c20ea2857c0a51d9542b61448e6f0aa142ae83a836c88b7048422d50a9983a0f0c853c479075142960068638a10f31d48438ce4a13f41941d4509b804a05125c2cb850aa134a60118d2906ed16ae2ca85aaa12f0a7474546858afa0b1c6f54219a136407c14e909f05160a24755831d1b9a0c046368477091a425c0c18189034e08643424fdf838e3f7a851c753214314843a74ec19d463b0284fc29d1955427618e832702791e26290870c8f0f1e242908786a1370a7475d509987b617d20e8c3411c5207440c65097859a06f41a04be7980a2f9c5f44581865a16041608582980b14a42938c04a12b42545c7852916f54256290852316fd160680f85811d8a091482d82888b030cb484a858105194256196901f048a424e73383408b030b042c0501f855e407a848c2951a61412e15882970509406e80080211d76128c160901b051a416c0d54e37800213fe250843f19090dee250837b0aa60c8c27f85848b6f10fc7664161816e16dc0b04da1899236821bcc487001a412c71b412f8716125c243843f06f20dcc000812e9b9b0c740c88dcd031d423e247805aa11b0e146f0508b86fa3782611c34318453b4612181a28c6f04ac7688636a1130cd419e825a9b130a2c6c4828c9a0f341c1c58d28a10f0c040ab508587723792841cd510026363a709c27103b60cdc12d4d8985aa3a846e38e131a61025604a81949aaf12946c44d29802e340a67bcd570085289e51383811a51289e67b8a2698fb31f40be50818772081c271507f827e1a040a0507d801e05243148f810d0204fa83dc509062a141283cc87b090a21d283bc387037605f4730ce61095d41d62178d3506a132561c181b3192941ce1dc820718fd41c61c381bb192941be0da817c9b3717e4286836b1b360d3a6c8ccc91b4e173429b8d90a0cb000483241a9888606a2836c0bf0109418e2209062a0d741ac4e28441173541ae21f8443136d05460a880e8a0d33bb4074506788f23d062308e6899b70e0466d8f40812b02540205065829213a2831c02d0595413600083f31fa70fd41ae4115827638ac08a4da98516395c6984d9d865e05b213fc27f1b39042e0858cf0809f013c09646bb9b521a2417346a1865a1404826825c8d3b0004045468d866a0cf41304315865a160a0b0c31502c11a26012859e85cf0b9c0964681864205c2079c68101e61a3407b868881e703c407986ba8d031a8434080f50d392a265448fd3166e081c4164a89951220241008a62a0c32cd459b851316713f4e0ff81fd10a1234e4698fd31595417e11c823311d941760d590171c7e0a3482dc2fd063e0d021dac207076a404628984e093fb006401784a5034e36244fe9011064a3e1a084c0ed01d20a740848eec81d700040be8351051e03aa82ccd4707ea31c2680c47908fa34026aec4811ab93da60dd8f6919d93d0e155843b01f53cce02f8f4293330cf419a81f703e2133413149958e8a3ccc3a14991932226642198994992f325c0bf505787e6021a08bc11702dd12ae2918a6685a30b442558558a0ab005c2128362a0a71294642412f87ea340a08cc113025e04622d1c02502c6044a07cc0d3023a03e42d1413b822a110c81d813b0821414624b904f805a110464245cb80de018440f40fd8332172c07e504d865e0c2e266858485df0bbc18541c9838a07241a0504b87e641261ca835ea08f11a42085045890e3e6e1e3835e9efb3e6c2948f7ca087149c475504187063c2276dc28d05123b6c17e8340a07f29bc2908a7285cb01a453242cb88ee32120d4c47700560b2c0d4855109660b9281ec3bb075140ee161828c825f0b6409750398942152a6cac48f1b290d5e1ab840c9ad7122c6b55037801a408a81ac49719f940ce24d8c58a063121426383470b6940be2e18f348d931b24365c5650d9540b61268e0698e712146b446878ada138a33ccc73032d19de26684928b9f173c0cc40378d6a19dc01b8686816702cc0fe867898e30f046384c57893233f236fc1b303291ab61c58c568d531ab436f80f30d511ab607a80f10d5940ae0e18499034900ee01d80390cd940a61188e46a04f0f6c1b74671807619c2812c4a10905408e1a38c0e8ce719ec04e86729be700b46f9502186460bda7d0c12f1f41407e14a8288833f067c144501d8702321a115c2c104563aea771c4a31dc5406e25182c1202d40662268ecc833b00040ce818889f70f6c27d5017835209c40d54dad805e09140d3827f1b593ebe2c18506944739bc6034117864e045c0b5445f804a045a22dc01f0221116622c8a231f5e2e4a22cc459174a117c512445988b61164516501584e20142272c47708fa1392809c31d05994046247818ca01f400c145500d85360a2a805c2f519be0a2c69881f6a01308440f850078412073c0c64d4184ee35022d6c42f081903e62d680f8a00b0a0c20780e30281400e18381568aaf155c1c38da69de708cc0ca4d938002364a679c24319e539f623c8ef31cf94006159829705113dc62cc850d00860d4408d80eb882603aa614ccc9037230a47b84fff82aa039a7fecbb91ff7148c5e74ff98842379a7fbc487072a) (q (ReplayFast.packedGroup 6 0x14fe29f915da2ba3dd28afccb1036645668ac85fa9eeb3dd40f3515d83ce12145874dcf9b9e219229fc53f10fb209429088288a7f21f41528289036a0a3c0be85bb0a7e456e4298eb98a42215a29fc5c7032a08bc30b85f308f211dc1c08eb906d612bc256842f079e155429f851109e61544284888090fb3c04290887d091621328aac70909161c025c2c42f1709454e03287c6975700245d5481d890a209c3f18df31039453e23d800b198945361528f9ea2933dd443c5005981e1f127bac52110f93dce29188789d47147c43d4df39be63a8c7b9483580ce20d27b7c1b522b2439c7b5c5fb21653d260da82ab18f93c0643c848b109118d660683b10c693b461608f471886000c78041c5838a3b4213fcdcb05e232b2122c47908ee0d0412281a704fe3eba7a3c24d08f20b047718289051a0b741788dca9703019c0328b8110653d1614d8e809c3b0a341458141200a400a704d0672065373e29181e6975711ec6074b81a28e1fe2165c43f05952c3e290887693b301bc41949758a42079a432c865090a219a20dc41b06fe0d42308c5b90c21079e4ba8f6f03ce3874036915292eb079c0378e1c8f4b17042e68e0883cf25d47b781e70bde17ec5c0847b08f211dc5878f4700ca017c7b58f491f1a393c5d589d90f492c3e4ba914893b30e0c1a78f751e5125d60f385ef170211ec23c847700c201ac0338f491e8e3dac8338f8d1c9e3d145d587a507060d3c1a883af082e0ea489e897493a7001c7e241e793b211e42e1858d13a62c3c6e787a51a0a06cc704819503ce3dba6e7d1551ed611ec7278f4900c2017c8a98f6e93a745547b5847b1b9e3dbc4e987a51c9e01847a449d388f211dc8aa8f6b1f1a2eac013914f13a6373c7b78fb9170245347a4800f12ea3cbc0358f4520ce3d1a8acc58d0b8643928abcd6d032d1e963d084850f4945560338f6f00ca454e8a38f469e933d2443c51518056453e15f9144a29b16342e189d908f2018402e8f6f1ed6373c7048b0ea29714a45fd51499ede451e23c8ef5220d06ae01381aa86bb004c1e3835ca28b11dc8655143842a26628a0c2df1a61066e16b819aa27f180c1444d91851e33446c84ebf88fa0ad42ad8ebea2530ce48944d4f9d12387c1f68e6d04a636d41ff80ac839307246a7513da0ca167a6fcc3871bf144ee335828883e707cc301828a81370bc48008340813302ac056802500023a3c09a8084812f025c07e809b1b6d025e04b85fb01320dba04bc58d012e066276dc47722453a6601790171d323b6a89cc3db199544de1578340a26b149c52e41d983b20d02899c4c7090544c62928a80a25f06e4779512d8a4e2eb239ec51f0e7944ae2dd85971bc144a613e8fe8a0d3229403688d09fab2f6c2908bde9f632444290891499c30cdc0f14ae18a52149c5c848f18b863ec2190c321014d1a3e70a85848cf70ff425c403b899e30fc6708db5195900de0dc8d60806b00dc01d867b006a1a3a467cae111e2233a570cfd5046208d457040eda0d203b2893c555098144962509123805e448675d82c120b9447e0d98c7c833709c40cd81daa23b09bc1398efea16f42dc145511b9b1e342288cc1bb02f9288e1608a229a530e346945053805e414a7f5c2f31fd543ae80f85629b5b127c6d6466b85ba19aa786c00f1e1930162918c049da3009c768508f801a423a683c4871a0d40ce1a390329a37127468d4cf3804e33ca7ebc0131fad3fd624c8ff4a00f002c8034e6785d6399a02dc00b00b515de1f790ea86070c0c2bb4dd78932375a754c4cd1d51345e11382771a2d33de1c281b919ee33e2654c3431951154e2248552a22f133c6bd51159442148450e5113840e3412888c25f04e6368c13150ff83c6077416b8d3e8f3f07fc3cf4c5fa1fe07f40ff87c491cf07f410388e691e323c411988dc87cf0f9c054499190f6147c43c477d8a4621b2337c33d04b910de4c8843715e210d45844437886e10ec575466d863e34c2335c27718bd0246048866f0cd6027433647578ce21df40da8756a21f128421f83729c230eec708510d858640ec2218ea72211442e75d82c109464172884c289219a154c24a8e6ea20f0bd466f8da903ed0dee0168345058640ec250837b0905441615f802b02c63a140a5828d05e60d04768824304fa029a0a5c14b05da04f2163c2c7056e0d02881c0091b0144060038f80a1ff1edc10088c2a1fb122c1e090f91a8d43ee0148e6aa1f30fd46bc425185be094287bc9970a42266a87ac3411c5243ce0e78188a1e30bd46c450ef84a643b61ff80aaa1d700a469750e9803a02ec7f450e78bde170c2f385c721cb065c871cd6d02f943861c08d0ca1bf3cc42f68d709d2309c4192819b04b9376621d811d070a376474850dd805e12940d34f0d8292020a310c46107ba0e9a2e4c3db1ac208e42e4862109f103ae2ca85b90bca010c08d80ea8d2b02a478680aa8cff0d2426245898a522a0a238c58908e211d2338c74314f206e452a4039807219c433f4039807200d434a50db836606d43b650d98376398467650d780560afc86550d59966320c75c50d38bce17cc60450d187ea0d7a822c013208942e685c8d38a19f06d463e50cd851a15442a7849b1d4d432e82e8288a193419c82a50c787ba40f26eac4851ba94316753854c8357405c0d58e3f20b5430e2439054a183) (ReplayFast.packedGroup 6 0x13826d3c3bd098e3bda61fc4c7218d2b761cb835e93b33a942a94505887e414a1f4c4611fb50c5628283e9062a30fa282c5051b4e1d5e291852916d919c63ab867113b206ec56e4ddf8a5222826eac4070a523e626e7c5291441369e87d85051b23019c671c5231fa127fe2918a4e9063148c493450587d2141472945fd80ca28322a2c20703fe20c2282c3e909960ea44ff83150bfa14141fe8d908a0b0fa426583a91cd6008c7ae849d21f60fec1b983fd0a12141470985450a2d17f64ff84cb093a0d1c2fe431587d2132c1d48ce3062a119a6d0c065146d347603289ea93ff338c87d89ff1216019c5a690f108cd27fe6718e6b004627fc650c79d0a421e624ffcca1099612741f48ce31eba39ac1d483af070e37fc2f385c70c2e313468e806513fe338c26583e91eba39ac68e83a9062a019c5654c4d9eae31342564d9187d21274265907a96fb2df45bf4d4b877a0ea2650cca119c70fa426583a907d212746718d2187f60dca671c3e9093a132c21f83fd20f5328626590c71e362dfa18ac3e909960d1c4368c4319be0c541fe8504930f01944c34c998a3e2442647c52311d12e06033806b115527660d98670895b06e425648e7836605f243ecc5f0f76239c45b41bf864a0c7419c83351fce07c20dec1bd037e0d0243dcde1023a0df469080fa90f30f1c009808690e310a4631486da28e119a42ec23f049e34c482d81f690a301b403487b4909711e423b8fae8597008c16548458016082487941018202029a0eccc5b03b12086290886a83e711e417581f2903b1494442481b80d620023f3c23d0fc70bac1a047d780ca1eea3e9c83b0fa3149441e477d902a149440b47058dfa147c3be46fd9096221210cc0c100b1042600a821881d7452423d847708f2352c07581090a42205a29fc5cd0bf21434859410981d611ec23c847710f2352c40940eb81d60424384853f1e023b6c412881d1f9e21ac165843f0046103438584131d391bde03588388a7f14fc8b0853f2292122c075810909521c2429b8edb103611dc61e82cb1c6e10fc01191550dee1f4488f46f7851e0a44144828b0fa60acc75581391a8914fe07581090952452438485371db60d94291853f0fc61f9c165843f0046103437b8413108914fe075810922921c24291848b0dfa06d4382853f00460b2c4108d7119321f5a410c6fd01de05e42dd85c71ac60a94146828905fa326415182dd10a11c1640e885d0a5a3a7229fc48b0a461bf440e81b5095211dc382843f0a7e16ec2e38d630fa30a94856453f82f605f40fd828f05120a2c6ea853e8dfb03bc76d8821187a0b2c71b843f004600a420686fd0f72104c64787d1051e4004032828b1d5604e43f8481d8bce17bc2e385c3036a438c6b147e38a761f8c161881c90cb369c25782a50c3640bc144485d870e364483b485188ee008c1c8837707f2016402a8c6b10a1216e28f885e90a300240954709909e1c24442484f8a3e212e2928886908f06ec7134845870e364464747d18fa2206c78886fc8fcb0a2c381c28d127a0b54354c335054514de1618df282133dd40f381090a462192084c48503ce03ac29b87c300520b2c0844537890a2e02084c51f20f103ae0848dcf021214dc354870301d63edc8a887e5086a2114160887b0916212a422d145051200841479155106b44643f4cce319f103ae38186a9021214dc1c0883510d622148a882c10fd645147858f5100421fa42f8870b037603aa41ac6a9021214dc291886d058245141448021051e1c14647852d20ed1c0e35481090a6e214442a884f09160b04429883f228a0a2420a8021051e323c38146a98212147c293886a821314dc08486a9106a079c4298885070245443f5843b190e104c226840c906b04243ecc51f0e13148444447018bf2143485546a982123c04751848b22c906a60dd83851bbe33e2084c10903522144245883e835314dc084910b004e008475d828f03521f940bc86a9108e1c242438871223216ec2f985971e1e3992354c28f05821214245839d144621143808ea5037644641c285bb0be6165c1b68043085e1aa2084c53702121f16010910a844714bc25741098a6e3aec885822b004e042429b82c1051a1f148108223090a288a3e2c2c1051a11dc77a8ed10b0a431451182e109660d0411e8ee2821314dc75d822b0212145416084772216009c0d49147044612145118e6f1d4a32842a8451581c6055a111c8350f89042629b910b004e088c2068109085e214438487c5070601941b487fb07aa419c42e4223869614dc0d481790826103c084887909221084160910b04563b5c3ec828d000203b409c815482131034217840f0a6e05e423b848505823aec885822b051a0a3c5118001004215d419185851e8e4084833813902121454151833f0446130c1d7885b20e24354381485b93b2216a29bc87d0a6e456a6aac2eb1b420d0229fc477081a152c20981231d4e0d4c28a8d548a6f457429f8d630b9a17e42868537216614dc8ae853f1ac617142dc85cd0bf206d40bc8f011ae2458c73251658a3e212a8b1c48b200b14844264e65895211ec24887d9002e1094206842f19f20dbc1b6870906fa39941dd885d07aa401229bd15d0a7e14dc78091618a463ede421848b10cd14de6b185c50c2616e42e6850d036a0e047db817d06a212bc29b840910d5)))) (q (q (ReplayFast.packedGroup 6 0x3afc1448e35051a0a8c17881ed0fce3f7c04d484b873245cc38781c68fd3376c42547338a422942319c5611a320b8414441c792ea18cc0e38399146a0b044ff87328d871fa46444633945e01bc1b444b1805e18ca1b4d161142d071e1b48dcf141a0da41cc86c306ca3cb46df82c122423b44144828d1c6a00846f2828f05e2155417087e706823b8c0d681c702fa289c73084b09b7f28341cc8dbf145d3cb679683688d870e641b48a0d22461b0a7d6c3af192136fe6df91209a17009c1218d0a9db7081c6404a0d9f5a0da68b98369141a0e645178f1300d222aa506ca0d145d3af676d8c528e670b04885822b051a008439982f686d344548b9836907320b0475d910b04560a34010873305ee3b444f4ce6f1bc91cce19b8339063e078c7714369a2e60da41cc870f858208ac768828d1bca0bc42ad860786821f9c0e38ee286d30e648b9850506d21ccc51782c11d76442c1159047051a3b5c1478027085e0bdc18f8ee3035a05f42dd85f30c0e1c3c1b6436986d227a2399d179145d0da61cc8a2f0582442c8238ed7004e10bc39988a307060f541b4841321e536fe0138efc809336fc12581df04fa01240024d9f8056132412582c51bba367a122c42f19f107ce15c82af005e093475e81f304893e8e03187fe844706ec2e0861904464462432c0bf0d291cde1c790d487330e64363ca070a42280a1ccc97507311b167f682a28d8714a451644b18a5229021ccd091233228d42588343145e0e64019800d181e466c290856d80d222ca295c521115d0e6651784b122e645dc1cc81dd233e460c8ba85730ada46048c88343188606d48bf8985070a2194361852b0a5a1afc1aa86c48d87133451780631f463ce43fe8e6d0b323aa473e809b1eb224c22b6d18b036a144c8d0873f0e6e1cec1e9856d0d860fdc36351a1836a45fc6ddc3851b75467e5208521147946761528ec49b770f4c6dd5199a2e6461c51a514580263e021ccc97522e612c48488a35145e121c82a917713fe0a94159812b228a460c8cb89852332466c29082910e7e31f41cc81ad00b2101425e519b8686464a8ccc1b3023a447c0cb8f9f051e0a442e685c503f60a2c52185990b720bac724803d0ffa02c40098efea32b22cc8ca873ea327464c5174985931214844c25197926a14844985145a2ea460a6f2d0c5051927fe243905505120a3471a9144896312c44bac52913fd12c688a8975146911167548e7d1dea0d021bdc2c3088a3abc258837a92eb25d48b99091230e0d24517918b076245fc6f291970a42464e39d80632325465e1a4873f00d2465a6f2c1b321ce37928cbc063116646567278800a3271ff47278fa2a3231cfc8c7c5210e7546360d983831bc1462e5228521148546161c18e4092eb46148c58975146945660da915892eb45cc1a48d69230e42442698974a31731cc51a5189a0760b0c8624975a2fe3dbc4ba8a40895f06d42575187887e411a8c2ca2f230701bc8be518194961484523517f945a14845144a359472148451a517d9432148450a517b801e3e028bcc06f141545de2219046a2b30e041e9915906d5392e1e98cd4941b01bc506470187061c044734cff88d230da64ece4b19fe32728bac343091635a26b5c3431ad50e360068023071a340c1bb5173a2d245c2639c34918e545c6528916f8a4229328b6c40500b145ae0fd817ea2d3147c2928a4ea2cf0a3c8675165a2c6287a86ac02921a91c0638085c0a2c7147c50e51618a3e285228ec51d09713b16147911e9a7734ec0884e8d894615342a88ec51d1a112285dd0bb1a71446e00684a10046446a8aec38b1d5d45167268495228a3a7229bc4450a6e0dea8aac85d03f1355674982f11aa945162ad82a2a173005485c45b38b663e9a815c38306a137c6815866d1be143ee2098c86a1e711a420750e3823a33da74ec54d06460c2c8104cc19d3a33047ab50d587ca0dda518c3e506e928be51785211461431e0d98196a1670e1c713509984724262856c02307c60e4469750ab879e3132853c52113e142464f8852113e941ee4f9851f13e141e617a903a90f7065c2e685990b6221ea74dce9b00a529be1558096895712ac5374c2b82c6029a283cc2b032d045e1fb85068227045c0894c25870a30947ab44b3896639ba82ec2c1094600ac82e8caaa0e30c7c12e505998ce42427ccc38907ba431c7128f98a05f1d6c3c981b50e8d3f9e1fb84c28cdf0c7c33782f69a8f0fdc6a34fb7802e3eda7edc01301153ede2128fd29f5f122c1864f759eea10946d9840307f2429c1af4f9988f20d7a7bac46120ce434472a422d860a0a8c19f822c861b131c1864eb79a1a3adc6f048d191a208e411a8ac891a3234411988e09c4b00041d4847d06ed317671283eb08fa31747324f5d802641627a8c4cb07be0ea2674cce91c493d1e28f89048233009408c4ceb804a33aa78dc0ab015a0094630816c9e1736740564e278a26389a674c47d19d118ce00686329e0309340d245459b9607d46ee833904590806100886703fa2a82100c2010a8a203277bc3f51fad3a8e0098fc49cd700447e24dc59b8a3622732c0290d2a100c1bb4dc598b60bac1788dc51c09394e006801d072e030402945ab9f4e16ac6f04e279eae384e6b784ac98c710a46314df38682090428c850898c70e24631835b00020fcc68444e1836a) (q (ReplayFast.packedGroup 6 0x23ac47487130842211a67ac2af057233d471d909297f314845fc4dad805e129486582af05723d141a083e31b59447628f875e865340042b183291ea5416624e83e320b20dca883c4cd1231421e2348c0aa0d30e7c8349187163941a62ae8b1d087e40e47c8505987123b3252eca5d14bd1aa617a8eb118f6349c49e8e57064a4024354503992323ac463d8e6f057a0c2c81c4d2785ea3ac43dc893d0532055c7f54b1d993a2c842908b1c993b149464e4d2585ea349449e8c611f8d349672f87b985ea31ec0df893c8c5b004431c455da0b218b4244802f1a4a38dc2ae8d268c5b41646a190590c5a2b9424484970f71350e09788cc8f730e2c6a1867b8c6619ea316d0590c5a01bc82c834b0f7223362448897a17216da3dcd05901de0e7c0318069119a41a43dc82f518f624f419290088c5b018c03487b90c5a225a82cc4a90d192b760068adc9be713346f9502f8026421a7d7c179205d1c3e24c870e9eeb004c7ba4c5d8c423172100c1e504013afe1e08fae81370bac04d42b7856e3afa720c2712251346619e911c8d0b128c342455d9a32157251ac4c91c8125d64ba8a349eff41641454d27892e349a3f3c2490fcd3a662528e9889d300042744dd59baa3dfa1ccc06d073131ce24a8c7286f7125c1bd5051827645da428c06310a13e662678e689f1f0eec7cc4515860e1452342c3370d093cb647488d58a4223b2381d13115051a3603787030d1a01a446a499985460c144cc491998f6441c1928cde8d53413c354893c83e7129426681f309051a36252802f21960abc8298dc90a0a0e7c67e8cd31e5a1a3403285251231334e1a482f51d62001409e830719a533f65ae852516b51c0e03791f323ce1c0c33b8f8e8e07479c03791f3073e1c0c8f84c9d8a3e2c7a381d0c3025e414464e82f50e063ac264ec49719fa04bc1cf8c9ca3cf01bc8f9839f23ce10fc2db91f1081a41447c780e385ea3ac463d80e319e204f28f3c06f23e601a48f351f9854a31ea8fbced300ca149446451f594e6149453851f3873e47c424b802f21960ae42828069071e47cc88388ed0a4a23aa8f9cdb907ee340252ec52514b947c60368f2c993b327428d84d095cb2b9c2928ae4a1ff125c1c78372a1bb01944604ed380ca232a73fc06911851a36032891a84c339fc346826104de3b4a73fd0dd21fe0cf413b8ed28aeb47a473f90dd21fe09dc19e85749cff1a34130826f0aeb15d473f51ef8a4a47b628f8ac0a3d701a445c44c387e60fdc15c802f094a47a48f5828b0612130c7c3860321b9342601784a51a1119ae15c802f094a47a41fd840123d60a2c1848e7f1f0e19ac86e51eb855e0bb471d8575098609dc13781a6a3d312442688c529a33158468c81cb1aad479e46d852511b147961c085f4a34f018c4024ccf8372333a1f7c49d07de15dc12984011ce935be1f28d089a1b3bcc6b78d0c807b047401e50878796469a070c0e1210d41d62869074a3c7100c34a51e18a3e26a28ebccaf167921d68eb8874a3bf147c4e151dd87220dd28edc5cd189b186462651d99066393c3b651d78a3e21ca420c061108131d65cd878f22022182070cc1301c231d239bc4970e6d027e7e3809f1e194756209828f1d59474e6878340a3a300240a48f609db70ee476d51cf80c221624abc06b12ad471e2fc850d238e32c28abc1b322ad35de206842f19610ece1d98798983f147c5cc495780be20ba3eac343183d1c864ab87d51aee1c828e6c3951a25472e38f80231291472621a8096968b019c5a251c7885e34d481551c5871e443a8e1c3e3221d32ee1a18cba90b7216c43051c184160d028dfc0c51dfd46f664c8912a05f064c0d9902ea377149c88dc523124934a688d84a11a513d8e03680651ec546e603288b68fef01843fb407f982601fc63a4c2d836634146168ef2a1df10d43614d4f9a9e009487747b580c21ed2877c3ed21de387a462c8bb062a23126fcc1b91bf146de02f80650f6d46d61c18d9aa367017c40251b180ce299a8d7c8c90a3e231a8d6c06114cd46ae45d806714c546a603e9110a34f088404351a583660e0c6cd91578b8217348ab88e6a2cf0a948b351a3836a39228d0c28f1861466e1c18d9b0f49320e6588c83205502560d98f29070602528ccc86b040e2f6a8c9c42f08264072440cb6700c22202888d11103e940460da9010a323147c47447d780be01ac3eb502983fe40a28c5c00f1f89460e00983c31af6121c868517980be214a896c523225932d665a83f51af5458602f87c0a023081c808515980ce2cca85fc02313a514ce85f85331901455608a8b3ca24f007c4e9512383fa3e7a7efc067167932be28f8b3a947306d41c288351ada32ba51bc9750ada28d24fdc1c7147212842928a368d8f27ec51584a5140915b60e3917309461b1c848917322ee071c24d84a11e5a11fc23b8a2f22fe3f7c82a9181130a0f4c8cb8d590ada14848c9456d8e7e0034607856c9fbf4454796909122e6071c24d8a2f1fbe45648c04fdf894245fa698cd3114813cb6730919e9a63149451f49fb894612844fd41f99a6207e2730c1c7092a45ca288c511224d39066aa91550515376e1c18f291c8217c26e7c0630fe936fe2928a2c941b22c428f88ae90971ff428f87fe8733018c03787f2838f45cc0e383991da20e648b9884b13d30b044f48eba93ff) (ReplayFast.packedGroup 6 0x24408e80650e6923460328a168d730b6c49f80350d72118461e806715a91ae6033806513ed1ade16d80350d6e1ae42308621187a0ef45fa8b6f20522ff235cc0670a791ade49f858780ce2b5a16dc93f006a0b6c06d85251b120bc42678919062a161c03289888b0f133c48c85870a7601941558a41219e3f0c14781fb05123fc4166833f04c5161e0328a0685b7019c01a893f05b614944d6904f07d214f60328a1885b7019c18a85250a7603bc12f8b5d16d22b5c0da8f4920be0a3c144828b063a161c1668c5b05b61ae429e86b68ef300d43bc8a09099e246469088d09413019c5968c3d08c2019450440db806a133c48c802d01b63f123bcc035143e133c48c8778943f019c130493f806a00bc885893f00ca0e8c8b84993805e129486582af1b121f9c6e9493f80ca14941d1851f149d23460328a1e8ef301948b1403583e63d6c0f9803520d2441c033844b88962d2a2d8cbd1072714845e640e3a3be271201ac035022a07cc9088035209e11f40f9811520d224649098525241900d60f9803501672a742908a98806b07cc7ad8393229e07cc01a8bc9087e103405980e30b6d02ce0f98b45006b0e4c907914f03e600d44e2899309fe08e4011872b1862019c1478eb1134100d68a7920f072616c40f98035016610fc20685b701c6019c22547598a421e32225c521168d02ce0338b4918f63ac448c87b9054a0a3c6ae911f0f1d00d60f9914f241e0e4c2258afd094210fc27f840d00461d643bc90ff071e16dc7c983f307f24004071906505ce097c4688ac9103e00d467d80b28ef31034209832915ee3c4449f45b183e62f4457f8e3709fe30f411c80230f2230c41478289051616dc159920288972dd456c84ff0472008c3bc806718622c941478eb08727483c0f9914f1e8e07cc90581f323be07cc292853b15fe08e415581990b9a16c490a8bbf0896019c1c98b4b0f223b14758444b885e01744318d5f08961e447d38966a42b3d241478eb12427019c5a5520f83e600bc885920f24233d1c483520f805e12948658cf1229e4824017910b03e6129486582af19a648360338b48a41714945e5520983e64776292851f179d453e0f990691eb7242429089049df314945bb40dba09e11f406d4c53a0ce0fa464f40db80021104089840d01b63be400d83dd23b90e8e833862118a60e8c7ad4d21894210fc1ee8d211ce526962b084ba919b269446650f380d6019447050178a3e2bea670d0171aae338469e49fd894a00bc86589fd057206f283ec0671301042685c91fb005e453c0845013885a43ca7a9cc3b063a0b3419d82f698770a2471a8c1985460cdc17b4b8f854630ea1f1c28920260a2a1c4d07d131904be250843f025e3d4c1c4910f07c616147c983370ac5269621f84a106e523360a48345227a0214201910e911715e460c41f380de01b40f98069134a1a346a18115112a441c44c4355891e41520f9c9a503e6350c34641f381de01a44d281f3073e01bc346843f1c6e39e427f8c3d081a008c2098355119a461c883920511162e3a82cc06506d1350e6a19058a40f110476651fba1720a7469c801508f2418c144831d059a0cec62d8c6b031247ec00a829d123247ca902c29d1a72480e09c8eaaa403103485c842c908f211c68451ff93022dba8fec5250a3e2db28fdc2f71b4a08a28f9c2111ffd379e28f91289a83063c6a081909717019c538488b91ca222c6f38712934b0e7c3468b8b00d210fc8c39039134947c629088c6a39723d429088f297171a34097843f0b6e2e2c1a287bb1dfa43fc1f9913c97171a34097839f087e10342db811501c62e2a4d2c06f1e591ca64d289a723e21ca24a7c94f129a472c8f8c2391981416621f84a11f263d4c2b183370b090d5621f835520aa41628f3ca7f0a422a0a5c5c06d1cc12e265c4852117154676758919d18f51a36034868d00d2346a8e1c8c70a42232a8bbc06713551aa648c847d209e3494354507d8a4a263a834c0650ad937268f78db9957e14845614d6780ce2daa684cb91171b14845c64c39965614845974bf993022db428f8b6e930314942908b6a8f6f2fec28f8bfc8aeb14945fc444b801e18e483e81490046112c076455d80c61eda1aac43f081a0d548e1437387f60fcc1b944c38a4a2772130c525165d087e29287a883e741a401784a521960ae41a291e703e6359c3dd821f18720a640de41a784ee069a0f9d069073e07cc8bb856c83e7479c0f99069005e12942ae839f068a09846b3862d0f7512c6290898084c3414c01784a5219637241578cd304c212c41c884c31b71098601784a520a6432c6e482af19a60ae41308db91a1215d2130c3f307ee09828f3d069094a00bc86591f105720abc8f38efd0307060c7338340a3e341a4252802f20a6432c8f3862d1b921eec8f4c2f51cbe399c71c51e7873e479c0f9906920a600bc25290cb1b920abc2ae839f19a647a40a287bb80c601a403787baa3cf15b483491778a0a42b60328dac93c744c44efc9e30a42277a6d6cd1b0d1b24a4290892483e70d14834802f094a432c28281f30d1a3bf268dc51f0a4a249a346c34520d200bc25290cb0a0a07cc3468d1b171f01a403788dc908f147c2928b8e8d1b41a40178505094a432c67a868d068a07cc6d690ad108d44c628f852513c144a6292897e908f01a4037888b116e))) (q (q (ReplayFast.packedGroup 6 0x246037809081ab098446891dd073200d41308345005203546108ca50326349c03680630a4a2002130c3dd006a00a41a280d50e3e30844d791dd2262035401a8029068a32944678c21073209840bc82ab00de018c2ab8375185220ca38fc0d502123b341b8881e8aaf1c7c4a885571299207e8ee803500520d146528063109d0e6606a8399163a0f9601a802904963a6446283e51fe602ba1ccc0d5006a0e644628b1c873300d4014834501aa3294084839910563b3440f8371806a00a41f58fcb06e21a541ff8e24905700d4014834501aa32941d18957145d207e40f80611591098641580d5006a00a41a28ca5021223241308841135f118463448c991a23be2130c26100d64592420c841164920ae01a8029068a035465281091192064c4d78d2700de018c41549af81aa00d40148345194a01b46e748cf81aa00d4014800b0c7123264648ae507463be2464c0d511922b9474c901f0572060a464c03501aa0e6457288c58052129480f90cb19e638ec15c90928733035401a8029068a32941cc40d5806a233c468810f0e6e03522d5c06d0ad9043e01a80291191035646788d1021e00d4014842f01aa064c46c856d118a27046238035085e00a41a289af0b3e1494558898f12761d4c0dc83870b552706468803500520d140368525177e1e444e387b9036a0e1c2cf85ab12cd231646788d1006a00a406a819311b223142b649af8a4a261e0318816918b00d488088d100da14943dcc05f10c50dc61b888c481ab233c468810f01aa012464e40d591a200d488087350f7215b452e88d1202e149401a83451f7a44044a2882901aa2c7a468c03500520fac2678e7312320ffc34a410f821e00d401488cf03262364468856c91b30bd449e8e5718c2334a468c06d1df1043e467810f13262c72087c035119e00a408788c98822321423487c988fa2462087c8c9119e1f24024c03500520d14252824b1d32077c0248edf021e09dc7f148c98e6a2b921eec3dd119116ae15585aa8c4300d47e5801b0fca0efc31048cf806a00a41f288c9119b31741fd83ff21aa0fa434a48c9a3fa01bc8ee47e59ea61f92335c66b21a9219601a802907ca2192462c0350052478a1d1c03507d612941d18e64916b2d1c458c063107122960308886912f14945a5487d80de218a3f9c52516c51f262928ae68e6b1294118472b81821a52316c06d1f4510fe0088f8885b700d424b82da87bb00d401483eb071e347a1c8c06f00d628ba0e7c1cf184d0dd637f862d0e810ca6037806110c10b6e0148d6e846300d41c890d4825f2d24048c063107500d601a80911f1e10fc19482db04620dd4506803501220c540978231099e3e6416d91fb1b123b641ee832906ea16dc292916e8b6f0174400423186520b6c1188a0d04620b6c194872b00ce16da395c067143104be19482db012200d40178993025e39ac0f98a0c8b6f149450b443f8882418c9004329a15a0b6e0488f8f062a128421f82db065216da38cc05f0f95127602f87ec87bb08448888c34872747844d5437598a602421b9c3fb06e908c6048906707d2188423080351b4e0efc83f83dd07f60ddc20780010a2a35020f9c05d00ce1fca097c3a3012307cc7ad80350462123c00c81f3216e0a644fe9209025e48343548090846300d4118848903e6225c165c2cb0a4a0e4a165d1dd17a108c60f9836524120b2c8358231093a40e48c34231a4120d940f982cb20d60dcc24e84a1209e26bc4e089a1046213fc206802308263304395449d859648241b98193006a07cc4e291fb240d0b2e0779209006a127471b8e79112e30f48c382cb240a16da359cb770a0b14845b9449d83e616c21b9c1f324121414277849d0d662bf421f918706e607cc27f8c3d1c6e00d4033805d15923ed440f88cd0422385c76c869c8d671acc282d209006a07cc2828d4315f914160f985050b611ace24e803503e600bc8658cf5012301945174035806a3e3c01a81f3025e48242d8403586ca00d404887350d66231446488b9087e141469084ff05b6103445a88b70046295c460841319821c42359c03501221acc6908dac8d671cd404880350d6611843108c3d11d60efc03087c88d6722940c98035062a097c04887351162128421f8e3709fe0b6c20680230826077438c83dd0652443c1be840307f6369c6d9887d044e13ac46786b2916323ac03588b0914b1cd4048803511a22294690899311b1234623083a3187a2362452c09111a214147df88a491a302446d647359a36024601a809111a21cd42308f99187a2e2a39ac035012223444c38d210e69261e033894f80ca279249fc06b13e923462928035012223442308f9900ce29ca468c0910ef301944fa473580ca27ca33dced313e9024601a809105b619ec394c0db0d7301948b846b7a262261a33dc2db092e188483383fb0cf50b6e1ee91c481b701948b44091806a0c5449f82db0122133c6c489191a42036c17886b700ca133c48c8a49147e08e46b98e470b8a07ec2dc8ff120de098c147833f1b191ade0328a0481230b6c3bc893f006a1adc35c80910e52118461e8c0b22ed1ca60338035127e1de416d86b70d72024418a88d1087e045427f840d0046104c39440918122118461e907c81230c5412f8e2b00ce03bc18a836511a2128421f84ff081a008c20983dd0652443c31b894f0806) (ReplayFast.packedGroup 6 0x2ca07bce13199100de07b80d505b611841a4840f1f32104c01b8a871516298c11984ff09e229d466087451c9e018440444ff88c23e648d54091879e0e9a01bc4611cd23e64048803709fe470c2bc806714d915e603388b714c22a541c09098806f1184208842f1f32419c8648441077638741d382ed079e055c1b78add20fe17ec08a858d006e13fe460806714d100de6d691ef110200dc3a8409188c21044217840f082613c40488a7909fe320c3a444ff88c23e6453483491c9e0184407409189e21184208842f081e104c048901d14f9024627884611cd2131c208842f081e104c7cc84ff0af208cc0488cc1214502463a18385012115e680e8a6089ff13c42308411085e103c2098f990692393c80e8a6109eb018440344f188c20eec13042db950a2a4c55182db117e43c48d842db953e13c453b838109ea1d1c0dc90f114ce44bc68685cd05b62a8227ac347003a176c40690f1235913c681b874709e243c453344f183720e141198d0d184a3fbc55040f7816603dc1ab44418786004c7ba8fd321510d5e5488521151903de07b813395521484552412f899e32d464f40f781aa0d5c27f80f7025e3a8c85281dd025e03dc1a38005195204ca1abc0f7025e05141ab89ed00be203a1abc34701ee0014097903703ba32a40a28133826608c631689f4826704cc2bc41558a4a2052099d09102660e1402f86fa826701ac077805f125a1bec118880521c605542178356825f03dc097813309fd0f962538482826704cc4e98373a36e3ccc3f7413383ba0e7484884f107020d1c715806500d61c441f281b91b1246dc34f82eb0b3e04cc0a9869a825f03dc1a3812f13de2af41b989d300be20421b9caab14fa0e040ee839d0e9a06e4220898b221a0dca220c74d01de017c408859f126e04a4345412f865203dc09789f50cd604bc220898f221a15fc541838103ba0e743108753156e06e4713851309e919ae4e9862d80be205a097c12f0c43131c1f08d4a825f03dc220812f13a615e62bc90a6888303dc077844107c21caa2bcc579221a168e29285568af3017c3f0412f83ba0e74097910d0afe15e41c289948af3168c3a58ab5037215e436045a38a4a144c3a88a810372389c27ac6c109ea36f2097c12f0e4d155e02f8814888307741ce80ef025e428a07bc44101ee00740ee84f306520074851909103720e14012800100d6168c0aa855714e5168e1fa83bb08063c6c858822f1c4e2a522abcc710ae61afc36981559b120bac747869f02661a6c0aa815307863edc88b40f781ee110227fd0dd13d913ce55e852115710dd6000837489e3279c03288b886eb362404d80c504160dd2220c3a30cf50f968dc89e48747429c1ccc06523e10dd61df808686e7149455d40f7803a077407b83299562148455640f7803a0e7401283290e9a29f44c589ef070a06e40358a6d099e36246cd8e8f0b9a1a7c66480f101ee33da194c01d073a0ca4851437184163fc2194c025025d0c0e2908a7e85b7131c6cd412f83720e14848806b025e15fc360870303720e1418182db09ea2a540ca8d9b0b990c0e0dc8c2509e236f2097d09100d606e41c2812f14c236241758e8f1d4e1a7c36081330d36054c8008a351506159418186be825f06e41c2812f05b62a546cd85cd0c323d5c27984ac85b70f3c0dc90b30a2608bc27a86bd0d821014785412f9b7a04bc2898a9484c30f841d3412f99aa0ebc85840d594be148452d404b80c601bc37f404993f600d601a80290092110409780490882103401a8029068a012c06a90870091012e02484410822012c234412f87d60dcc674404b8092110401a8029068a304c2d1804b146103560b18cc7217902463388a7914f629f46868a60809300d401484ff01aa3e3c16580d51f1e00d401480910c72006416d812f00921aa42d540498092414a087c70d0a421c2a048c035005203540a28f8f04c2043c1308035005203540a2809084c303547c791dd006a00a406a814500c601bc3e84231901e06e437d412f825e00d406a86371ca504be01a80291952035601a873701a9043e1948b48821314843d940d582122344118810f03260354693901281ab00d4084810f0326098411880290c72234406a801111b215b4684806d025d043e130810911a2035401a8029068a043c65283e506e9043e08780491639098601a8029021218e446880d52202002c39a88d90ada098402f886084c300d4880862c8463042446880d50b62035401a810911a200a41a2859f1842043c7de804911b218b2097c78f177a27145e68ff912c904261188109025e26bc1b88ecc825f08c406a803500520d14652812e846303541cc823104c2064c1d187e50aae01bc310878f177a27145e6871f12c912c6258897c8aaf2abc4c689390ea23fe455f43a3806a00a41d183eb11990f762908abe874700d48bd80d5025d098611880d5006a09841d1862122f60f72130c231073203542ab82610fca0ca401a8029094a432c71182310cd621923f2cb5b12a61dd44d58b6b14e21c7e2108f108aaf035401a917b07ba155c2b6809112ad155e01a8029094a432c711866b046300d41a287350aae3ef43f283e90461155e06a803500660d942ab8b4900c231d22abc0d5006a440404843dd95aa0184413439981aa3422097c329025d0dd657e8063104d098656a806f15f9)) (q (ReplayFast.packedGroup 6 0xec07c86c10692133c7cc8d8908c2372488680d10e8614842fb40d1811a2a0c4fa898f14be2b0402f88171c9e034449d900101363a4c1b840d18ea60e0c37886ef1e62047421085e70bde155c2cb85a9086210e46f0803f01a206dc0a3860c86e714842ea403b80f200ec1b98a9d117a01942928a3715360b0463d43738d8201e47cc846102aa06868fb907a807701e4789803b189104ce125891918f63ac47f1847d0572180c0ef40f98d8201e407c813300d201b42ae88a3028a451c17a8c7b1d62415472b8389054606846a941338d8201e41b28133006e430c1b988bd00ca0e2451b43738d820d94220868106e504ce3608079046201e40aa813318910e2617a8eb11cae2662118d055228e0ca467f41558e1e17d2099c6c1088219ac099823081f31b0403c87d502aa16bc1cf83d300c601b41c48a37228e0bd448c8c7b1d62415426482a50d1616cc07c87ce8b671c9c2908aad14b62acc2d9874e81f30a3c3f086fb200604f40ac80f91a6e36da345c753102e2adc52f8727156216ce0dc8dba8b5f05541b280370b5e02cc24380791f6636e22d7cc470d8213c4220868a87131b0403c83890d3e28da1c4c4f12121055603c86c10faa0d24789803b191a1b3c00b85af0e920a9462483d3071216cc03181548e93009c1258c7b0346316c7208c648e23230c35f87108e8f2adc35f87528e870efc85847418692304a393c013078e4122381c39520891576034855c8b672b0c3a9893b199610ec2d94329884a32a482683288bef204c02f89f0807717dc1f0803a858b0ad424c84cf058a372c6c146bf876235322fbcc5504960afc7f8913f1fc916be2fb85ae8d3f0bd41a18c132136058c00b900f027917de7dd824b1b3e35547f282dd033d16be15f824b19b23f9423e819f05ba15122c4ccdf1d0639721d1c495097905462678335067a098c6ee407980f240fa07dc49921ad01fe03f80fa80f301bc05980790e0504ce29283a280f3054403c81330d360d24230840f0b123ef4216458988c21044217840f0826155c2908c8707061d3a048c35306de0ebc048455799061d4a27ac4611bf512ae1c182db88220b6c20740df8516037c09e42db885e43ea130c2bf0ce1043623083490b3e052409f810d1cb501fe1a4846100fd04ce0a891e681f70d2423080e1081d01fe03f826080f304cc03c8f2700de0184795852901f6001c40b40fb8a52408c35f407980f237d45514079895601bc34f8f5502a201e4393813306ca16243a0803705b61d043a184350a460d1c1c190411e0e104c2fb80610b5e155c27a800f029203a408d86bb14b63d0c07d8abf054a12546f247438a52263a3a0cfb9004e442c16d80610efa003c27ac529131e3cbc49d407982a201e427a87410e860b6c3a3474387063ca42f880670bca22fc6c588c68e830f6c78144f580ce22e203cc34702a20d9438f803709ea1a2403c86d3079e1d043a482a50e861d1c78f8a588e871d2c1b78f290e851d2e2fd858d0d7a44d23a4c44719791d0652a8a8304661d0227ac34718261c7c0a8801b019613d43a483cf00c2200c11986fb101a0e0c79485f10bca330c6c582a518651d260128163015e33ac139825d0e8b0bcc6334079804a0d1c6098163015e33ac03c80bd20e204f23a0c741197e2a023a1c4330ea11d0653b8433150105460a8903e8e6f110c208415180de05441b28737006e311c54d8e4d09a201848e6880a8e6f054439b910b004e019c45e473782a2312239ac06d146d1c9e0338f028e3f441415f81631d0a3e8237fd0fd210505460a880170dfe3ee481f870380ce470a37fc15106ca0e7c01b90c30d8313fc09946bd846606620a8c6ff0d7a0d0c1b28151090e1b041608ebb1c420adc74b469f927e14a434f46ff86ca0e7c01b86bd09561c0c37f8061102d1c0e24383951fad1bfe294806110191b4e24a91891d1640ec2ad8e948d830f7435ec3650d02110481f806b00c21fba340c441073e3d0423084f10cd6387401b83bb05da055c1d3813f07ea1a041fb910d1a011a2e29282308beb128c4f4415182a21a2c00b8fb9068e43f464d86bd0bea29cc35fc06711951af65568523153d17d629485f48d530d1c1e18149227a324c6bd840308f235e22facaa314ce2a8445f874707b608d41c285f48d3f01ac4f5468b82a21a2c1eec3dd0a4a149c55443dd87ba2b0a345c4a305823aec6f28e3505c20a8a1eec529154d054622083dd20aa4324212801722a210340a88c6b025a406c22643dd8cd60f7434591ed15850f76345852507b91a2e160867198760a32335c3e908c213c422090d71c3a0bb40ab907e8c5b0bd466e45a3881e464c20840e59a8e3afa01bc03706ad03561a381151b5e3a2c01280e4806f00dc06a80b28af30e1433540d589fe03522abc529102d0e8e2ab89f286530eec73940d5865203542bc83a3212219c42d1806b0d15168e3389091068e168c4658e4f0c59168e8488521068e231c7278fc11886168a345c347116e393c8d943a3874615e4338869b0d16353c8e1469b80d64242345c4cb116e29cc530874107da14941c08a711b36126c8ed467180ca4242335d0ab06d50e8e2bc83a3207e19c4033866b119519c681f852100ce231c335c3bb1c3d0e8e6a7867b1a9e0e8a2bcc4cb1e8204ca01bc03709ff148c2948ac085b714a43a94037806e) (ReplayFast.packedGroup 6 0xb8425bc7e71b963b8a194c82110dd092e294824a856f01bc47f41ef856e3ec415b81ef00ce2d3a162cbdd0a4a2f7a0f7c2b703de0d9419484b7058a46f225bc365058a01a46f642c585820b144ff84b688d70afc015846a86530adc26790f1096e0ca48de44b79c9a0b12194c3290ee111ae3f382df1a7511661968dea856f308c0f7836508d6140428185d120ba1a7c15b8607191e01bc48187151202226c0ff90ee856f0b042438e4d056e3fd422c800105120a3471a905b06823b8c1918c07096e12d4681850a8c0f019c0348f968ba307bc23585010a06174482185270cd5174623586068a07132c281905d05823934342828d051238d4174828f05ee1abc3c786f500c2174421a8dde8deb1a7c75a8c5e8ba30a3c0bf85bd0ba207a41178ee305ba0a8c06586a90f861b0c37a478f8e26239444c84351069181e0338f9c8a0311ac0f786070a021abc647878f1c9a13448e687be8f1f0b0482e8ddf06ca10d4746855500de06a648081a90e291d4e0328a368a031abc647850109520184294806b0fa222ca280c4a30a021d4c29489228ea714a448d871d0aba247a357c0670ead19ae03789068c0f11ac281c5270a06446a301c061111117d6033882a8a07148c6b345018686122c899446b83de0d9423582c1058a393415b828d1c6a0bc4303446b88d6149c427911a88d7149c294880d00ba24a2162c4a31da227a20f7c1ef058a23e429488fc858b07bc89291bd224a46ea124c5230a4e1eba0f7c1ef04920b142fb8ed122b10b1612481ef058a301222cc49f22410b16768806700ba20b40348eb5166109260f7802f04923af41608d3f1aae14042818c07096e34ba124c1ef049230143358b53062a01bc5dc42878a462db2124cdd103df07bc1438249058a2e4c0378b32849307bc14383f1049212641628ba517261d4c2928ba320ba0b044dc89d918f6398423584590d5d0b1614381ef0a5201a45ce4287849207bc162915903de092414382c5899e43c462b806514350ad615f82b5058909262fa8248850f14a40338b3e8493180c0f7c02f221621040f7878f16fa149c0348b7483df129443082c11a7e07bc3d98d3d1daa0cb474f41ef858234fc0178ebd094a09240f782871c7e161474f488180c621ba432cae116f9218678a88410a4e213e294806917a10ad615a87e705192106033912513263de2417c2af0fcd20ae02e883a903f019450a48178bde3daa40ac425209a40f23fac06500ba1fd2163c2c71dca0d023e1c7c30d52223a409d067100d203e02e882e901b2e441948888901720d4472480987b60f545e347d192361f443e54807868e127c62c480588f241523ccc79907062dea401c79107062dda3f7c7a307062e0a3f2d16111551f8623090671dee39523e8c6a90026121c3e7c39510e10ca626780130786445c3e78d7d06520fe46d947cf868e0f0c88b87cf227a051a3e7c4cf0786119c1d547bf80de1efa3c7c02f094a00d43c747b3805e12946708d3e8f1f341c2438c628efb00ec49b477180ba3d323a9cf6711f11d46604836d0ee20e0c594474f87061d3623082da8e9701bc8d3474980762a2a03fc07f09e91d1e05e8efe8e23005c64646fb80762a5a378c06f239d1bbe5a188350ed11b966558ee11fc91b8601d8aa28d3f127c6b5468b80762af213fc523175d092e29187b0848701b44ab41df8ece37fc59a41a7804e167c007814908fe3fac8658f45055e0d0412181a71a1d067e12580270266067c0ef847d093232b40fa8ddd05e23fa413c8341055e378c89d81a283bf067c099824b004e33640ef8f05057239041a082eb05160c140f8419f84960afc7f28cd9033e11f416e827e8d0714a45e846818176001c79240518176001c028467b980a3c52335c52117cd180e89685f79e462e922d7c06110d515ae2b585ae8b672f8c2928be48b5f009c8858f148aff1264685457b8a4a1e722b5c0272216301229bc5270a52300a12bc3ed04ae14dc70f41c5838a0d022aec3851ed1155e1c083830f1514de01390ec8287050c636813e89e700d4547851f151900ee360803509de00ec1ab439980de294a1bdc373005e12946e984cf18aa3974707823d1f0e42bc63c82ef226d0dce17a868286e30dec29b43038042274a0d0c4cf08ce15ea0a3c0131b1e445a085c3490b3e0bd463d810b1f8d03e6279803b8d8200ec1cf85ab00f200ec0a383d301f2451c17a891918f6395c23e84c923d6068416082bd00d2157438888c32286001c1d8834119aa031410588c11fc6021c0ec8fdd07f612f20d0c6c101f200ec0a3830300f2068463d8919099247ac17a8365073e0fc41e9857f06e2349449e83251fd63f8c7388e7f07621b942b586e086e3246426491eb07a60d24034855d1a921c42181c03b073e051c07c86c100f244342d583d30692246463d84c9054a0afc0d0830300d2157460d8710860722e4540888b14a9068603488ca828f00ec1cf80f90d8201e40a385ab00f21b041a489190992068403183031c9e1484409430387a642846a6852107622aca0d0c0f90605051e1e9839f150616ac1a4891909921d1c727898681bf16ac068c34918260bd475881631cae04f406f9003060e39646ad403b816603441b2803b006e12a436080791f32118433d81471f660e641b9414781a21b0403c8f9908c20682068c0b300f2))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c12144b3805e00ac01a82b591fa148447d423d9da23cb20f1c02f08160b0414681a905e6036c76881a31d760a3c3e2802b006a0ad4163842f03c608f4121c06f0e2a20d4480423d9da2068c01a823c83c7237c40587128353102c06d8ed1005e068c160828d2216000475d87c5094608ac81082f70ada153419b833904aa3b8c25981e30cfe12d4112850b07e60fe4043824281b700bc20582c1051a442c0008ebb0f8a128c11581150b6206a406d90c4835300ac0d4824d893a01ac29541a98816128c160802f051a431475d85b104560b841268ee3096606b43e2802b0d3e1554217828f006a05f42dd85f3096e15b403687c5006a238447b870f035112de64f88df0e2632c446e449d80d622ca235c7d7114d102e0158dac87d31d643c8402b80ce00aa1c9d0cd05c2174473740e38a2a103a015c02f01c600ac76881a300d2112a163ce6f21990ad6160822b1d76127c72690c3090e3fd415182c718b6156c27e84ba81c701a401580e30cd600bc40982b486e7127c173d0d702ab11a4074c0351bf5038e3a9802b03924162015c0670055036e77682e10d3e1f0c205813901d100ae017802b01b605540718115058231ec03489a081c700bc01580db02aa038c1b98069056b225c5a440e381b600bc015815500d2038a0aacf4107d2133c86b82e7072500ae033802b01b605543a9424d863e1f9c17b41558a76140c032846a8057019c3a98e2b01b6130c2178ca702aa00ac4d3415581b605540178e2b098610bc653840d08260f6c24e8cd707020e0c1c98d89056a14944ea824d0e5d0ad64eb824d0569127606d802f1c56130c2178ca70726127429284b6893b26244da84410939130e0aa80db09ea00ac5b3852516d100ae01584c313b513d681385f10b7213d41c982bf0dca0a3471a8c4489eb00ac35b44b78056277a06dc06701de00bc06d8ebb0456442c25182c10f8a000414684b70b623bb427a834b00ca15b43e18de50272102c17080e981d20a8a27ac0db0b6210bc25b850109e916c6160828d1d4e2502280c02f1d76128c1608de505c231ec3e2822b02aa01a41478b250dde430c15144f58ea612de01780db05820a3475d828f045603bc0aa850305ce408417b8941063e10bc77181ad02fa16ec2f990270de90b9e75d84610f8641fc61b84412005036e06d82e700d216c2173c0ef005e00d427a86b901b701a406d424d9bae20bc76b41ef8f9245d20e5c0651441036e8ee80ef005e036c01a84f483470b04146822b1d76204c40382f72042095460384b31dc505560d18155005e019c01a81ef03963b442fe41cb806a127c1a48b3d049a13340e58483088a017442a41ef967e3b445d841a3805e14940d141cb98b63ba20d1c0350345072624f8dc505ce3c020d1c51f175d0556034802f006a07240aa8c1f034505560e5815500ce00d48aa899e82ab00d401581551379072e03387b303dd07260178035039612dc5ce8521039112de0e580ef0a020d2c0178035096e1b1c2308fdf0f87103c75d8515a0fe10b40a485148d8f12dc033803500ca282a25bc03503263e646c4846100ca1b1c5158ebb058212dc6f247b3806a00ac29289be8a0300bc01a81cb0a022dc45cd8ebb0456128c1608de50d3f0b8415190c31cdd1406017850100ce00d4342cb3f0bfb148459d450180ca36247cc8ea708c2133c01a8a1b1456315c5118eba839700bc01a8c1f0396019c0f7c035195d072e267891900ca00d46df402f83de072c01788ff122a149448982c11f4a22ac63d8f8486f701a45da41ef805e072c1bd8069176e0b0403381ef168112960628f0c86f7072c017852500d22ee20e5c37b039600bc03791bb05820a340368c8f05ea28da1bdc1cb005e0bbe2948908847b01bc47b41cb80d2019c01781cb058214a45a581ef98f61d4a0e5c527005e1a0a0e4cbcd224a2e620d1c9b720ba2e6a017c1a31f62019c0f781a3005e08f45a78ed10996127c62a824d205a3b0c0e481fb05ce06940d68dcb02f6072c2e085c3236a3cf43c942e7849a3b0c62a84cb055e0d043f48806847b0c54599866b00ca2892017c23d034600bc47c837b1226417425182c103de0bbc471834b22161f141448e3500021c5c1478383170237942aa82e705c241dc4859031121a1a7c83987c0805f08f40d1802f06f6442c489437b834608f464c42ef8a0646f211ec06705de08f40d1837b20ba00ac5a8437b939e140c4d142ef847a14ec1778f790057133c878802a85df14ec6ea423d83460dec033823d05de12942818b4e894b43c45a842ef9b42140c2fe423d80ce129429d85b301de44e42f885b90a4a2d4c62a84cf19be397411e8ecb03f60bbc342817e894b01947bd437b83463ddc03384a506f62e8c59982c10a0112de17084b686f700bc8858b5106f63682342c7b30681129625284a31745068e6718067034511ae4c1905d142d068e29181a30a5201945b6866b149d068e6c887c32376140c647402b80560afc6c48cab08d61a1416e81a28f871f0c28187568f8701947bc84cf12323df23d9c2af051e31e23c7c06b11291bd60328a128d5f01944c1469f8546109c77d44b798aa133c25b468586e60afc0158c5508d6372c0d142b58e620ad43d1466b849a133466f460780be22a22e8cff5068107be0f790948a070b04251850198aa133c6f28289051a) (q (ReplayFast.packedGroup 6 0x1c4e1df8edc8e1f0d2462046f5870646d41f68c4c8ddf132c72241c980de0722372c4c71e811afe2908b4a8d6f1adc0c98e5f053a1b94422829f21720a2c14482f101361afc16646e5802a1adc14e86c31cbe0a2c14482eb1ffe0b6409682c30cf51b1e5cf88690f2e42145ec41f18412063413881f08d8710fc1088e7d08f212240c48da303ea0a2416b90f51c5d04b60968ffe853f005419d812723e60a7a35fc47b19991ae67b18851145d1ade00a804b053a0a2414582a51b9a430433d90950b06019c23d848d212e1ae429485230d6e3e0449346b9802a0a74144828b1b9a0a942c18067009642548608fb10ad616245d58ca08d6f005429485230a02078c5d7892713c2162421a87b119b6393c44346af8d520bda2c5c1790b1642e2355c015067a0cec150821d03c11aa614e828905160c7423d801502923d146d2810518d643d4755469f802a0a84355468d80c21f1a2c4ccc90b12173229fc53f1ead185e1e986be8c0f14fc66445fd8fea181c3de45b18b62019c3c745b18d5e22622c4c1b9070e3dc22a7ce29031913d66a883f91c350e4e12c8169014d0d76119890e86ab01b48484231878e41b20e4c06110bd012e0e483550392109400b8343081e0e4c1ae804b0d12393c77780ec80970d740e4905504620e4c2438425081e005c1a184f519fe304c0768139051a0a2c152828f006a064c025874b006d012e88f804b219e1e2a2a2c06122b513d60e4910306bb0e4c0e48425081e005c27a835d07f6100c7ec846886bb10941ae450b80ce01bc7ad44ff8d1a0b2a27ac3930462102e20584fe875701a447243938392201440a8ca8846308c40e4430d977614845df41c9a1760c340e490fd099e1b0433d89191b124004726897509ea3a4c6a783ab0a163fc41d781fb0a8a15ac1c98f170b7a187402f8e0d10cd151629485230a02078c4439011180113d60e4830d099e19ec72690fd0d820d0c1d5867b1b12026c26790010d7215ac7d88393036a16ec2f985c70c2e06540cb8d61045e0a9478b8dab1fe2151418a9033093609ec73a83cf174215ac33d836b09ea0df46508ccd1d8201622a6c7710fc9142e26790b08757133c1e183ab10da0f0c87c91168a0f133c2c4430d861a0d5e2aa8bb4861b0c3428586c10392005c1a183570a9e32840d985070a42124c0e482f503de16c48cc854c8a0f32840d9849303920bd40f785b10a9a3e545ef43578cf60d0c294852313c2300428387b1181e249c11c83d706ae2ebc21a806d0bfa32e21abc37906ae078c2458bed0a01141e2918529036601a44938f81175e0f4c21a806d0a0e17f68fc89748aab14a47fd430d861a0d0c00b8c130a161b0433d8f171f6232ec7458239234232820f1c52903c50c361a180171826142c360830d0a5219ec2918e8b1802249c3d8828f047230c2285c50b176a14a42858ffa8a9f303c0348fb08a1707242668919092701b44ba4393872615ac29081b517b63924435439397ae2f7c8d1886e861b0d0c66641c98b060e4c245801703920f046388401061907262fe8393002e07241c84393a176160c360850b0d3e124c1c98fd50d82142c34f84930a020e4e1c990370a2a40dc6c8439383fe0e4c7d78ba10cf615ac65086c3070a33b486c842f1f8615342dd8555054a17cc30b854f09ea3a9a1c9c1ff002e14a42918baf17e61ec43618067086a249c1c989e089271a7c36086b71faa124c81b8514892707fc65084931a220184035823312ea1aa443446b78a021adc81b8d990d7314a4291888700ba249a35bc1ff0a52148c24987b1185a300213fc52904fd1a7e30685828d0301b45e745fd8a2e17f21bdc37b1f6119ae5e78069124d18362e885fd80de2ed22e8c5290a4601bc5e745b188c618a22c1c757169d15ae5ea852117ad15368a6828c8a2f148c29488a48a17142c5a787570a17142c00b8f810a2b019c7d8450b802e140e7c08d908a03148c8a544ff8f76203c47044fd854a13d624d81b9070a2e1467c44f38482142a249c4cb0925130e00e8680834300d40d044b788fa3a7225ac03518c511ae0f9846a858f0b1c14444b19bce12c20c1d01f030512ce1e18f748817019c3df43dd81f21d22028c01d00a10e4e1a38c1281ab035482841f380ca07ca1b9c06d21e50d5e01a8d2885cb003c77d42439aea00ba11ec22b14b100ae0bc802a845715ac017417782ee18320f1c52317e5068e0d191c28393344c1e58149080602120d1c1a30d8106a61dd8f50834700d41ab8dc901f2068c1cf8035005e00dc25483490936132c2419067035214843bc41a980ca17520d1c0690165038e70a858281b7132c7a0402f8056038c8d780db01c600ba06dc0db01c600ac27940db805603e407180db00ce068c1b981c9129d068e07c866b23e9036e01580f901b6019c533866b1a39038e06d802b01c622fc01a88bb01f23b440d188b700de22f2071c0e301b600ac0d481e3006a1d220f1d125150906a607180db00563b440338a67006a298a071c02b01f23b4406d806714ce068c17240db805613fa017c3dd0057102c75d822b05820a3406d81a905e60e4c017802b0816036c160828d03520bcc0f1823d1d76045476881a3221600041158349048638cc7fa8341044a316c800855b01c6145c76c808b0f7d090e205802f1d7610bc259802b01b608f43e28ed10346) (ReplayFast.packedGroup 6 0x416a1cbc08100be12ca0c3c5b101020d240c3800b181e017c8a941878d6e16c40e883970dde017c040870b10e614fc40b8607045e166c03282a500da3d643e3828910be1fac3a081871fe10e5e02f83968ddf017c04080150fb51ade04084890b62074435b8fb300be1bf235bc5b100da017c040885e8b6316c41a4800b181e020402f80650b9f14843e545b1802a02042e7805f0b62005404087891e621a762f385f3196210bc76645cf80be162a2d8c08100be40122c5c5210fb9158e2908b768aaf148450c450580be077a274c521107912de0318096896700d475c43a980c628ba1cbc08110910dce040803510a50da6290873e86c7017c3e342ab902e166c6fc4241a2d229320f8d1690e6507863a0811483a302040e881df00be45f20efc83d0a4220e20e8c081031301ac03087fd012f1484400408b899634ca040c015032600440458137012e123c04083971f350206008848f216e0a5414c808103121ada09bc011228e0bd47338dfd18f640240f883250681025e00a808b0752025c3ac8bf8812f0ea4045809702762fe204bc3a917f20ea40088193011618e401a8031002a39e43a58e2918d2173c2308557075e0a9405f8ecd010610bc0a6813703a20d041178247096e06642e685f90a1a0dcc0ef408b80220054045848f216e0a640a9809704223bc204bc08b012e123c2c5409781160d8c1d48097213641441b44097811600540c98011006a1414040c7030101022e00880150326022c04b86c31b1208447f88d97052a0bc472c82411a32098a04bc08b006a0ea41a4801503c2393c89384b30d0a0ea42d891ff055610ec04b919083c30ea4008808b002a064c0f084e90e82158a2d6c1b91a59158e82c8dac89d3064c00a808b03c21de2045c011002a022c27486c304220a640638efe86e70d4c1a784130b5a0e0c3a8876886d30dcc1b4408b8022005404586c304220a6431c8eff02a60ffc34e408b8022022c0aa834918263bf416544b79646251c593876521c62672045d0511cf200d400880150326022c146828b057a0a643a38504811739e43778011002a158c0c984e90d860bc4175821105060d043a381531dfe022c25b8ea9235113a61d484e88ddf0ea40088489216e0a640e882bd051a0bc42744505806218e2274c44b00da45f21d4c0150a0a0d8c4d78505075200540f284b309d11abe18f858889d30d2472787291b5912ce0088e7909660a3414582bd053238a43a444b39cf2004406384b31c5237a417b44b3866a054c1df808486c7004424783628753064c00a81e50a0a0784035917286c712cc1b141e180223f1401a8e790d5e0ea40f0828b20760a643a3803083c30bdc14c81e087530cd415e815305120a3473783bf096e13a41d446af80223f1401a8489216e1bbc14c910d02a600c41df906c8a0b14141c880150d5e0d24727872f0eb300441a48c1b18d239e4095874b1c521d6414582990b120d040c280c5010e0fec02c475985da3b641a080c501051d2e15e812c8e9346fc1a041d18022122485b829503a114160088505091242dc14c82950eb207422a4c067056914161a480350d5e004400a8749194a1dc423c848d20261d2c63485a31cf238a42ab85cf07fa0ffc1f980831d9a04dc2a4822f0a0a31dc0378b95061a2dc43c290b3172d173e34e8087029a02f41a04557851a38d476c91d28a0b1d2c2d18e791c52005435787490ee211dc80980111bd60a94216840d085e02fc0418137045e173c03788030aae14123bcc03520311d2e00a86af0e96404a3b8c7490d5e004400a90b705320a541c887591c520d040c680bd1a1e09c409bc087085a103c1f9813701591d661c8874b85e60a3415e85a28e8f0044714874706811d260088035032618e401890510b451abe247858b0022123c85b829505321abc35bc3411c52365413e88788d5f064c00a8703010200441c88189806a18e4179818900610206008848f216e0a5414c8081068238a405e88788103004424790b705320ce46918d950102054c118408198c2123c0088feb05e601ec0408f7f21a202b2355c7b10a4a1eba084c51f0211168e03782ca8b170f1c56e4589868238a40e7440b806a0c0614f8baf0a4a2eb214fc51f0a422ec2114c9610a42257a10ec9bf0a4226ea0c4c2bb0519053e0378139973a14845cc412d85e60a32082c00b2045039e03587b4808b27446098914802b34e414e8289063a041400a8e5f108a0a7c3f14015820a1adc69c829d05120c7485c801501ce1aa417b814f043a0112073c1050d6e34e414e8289063a005409682f706020bfc07380458312011431c412d8d6e041485c910320ce102a082c6b71a720a741448349002a04e472f86c305d63ffc16c8105025904e669c829d05120c7485c8489032604e435586ae82731adc01a804b0b1204e45918061107d04e62c486b7217234e414e8289063a064c00a84890452078417b82a50096162c7558139082210bc61c85a30a421e0c6678b828b470184424458b8b121adc14e8289002a0d2402582c3182636b450f8d088b131adc85c8d39053a0a2418e8193002a122411481e105ee0a9401a804b0e923aac09c85a30b1616243c3458b8b1614845d445a3881e104c208842f0b46321c1c187ef0a421e823a4d0670692304c205472f80ce36b20f0c33d05fe078238ac4cb0e1d))) (q (q (ReplayFast.packedGroup 6 0x38241de83ff008a089c34a8f1b03b6000412c81d083ab07c40c4806103a906262788441031107c6108821303e1083e2c587da83e307c410781c903ca064c1c88d1307961d2c1fa80bf10f240bc10d8e5704ba0262123c8830a4221fa107c04b03ca13447268d81023201bc00a83dd061a091c10781ff0a422f12123c01507ba0c341078e470a4208cc5e542138026072208cc4430e6e04640b1846883e3126c0f88d6b042107c60f8821180de1aca0f8c1c921360d2472781f1009601bc381830d041e14844b389c70f223b9c5ce420f9782258c5cc878d13863c8467641f1839200540c9806f0e0600da0ead005109107460e8834105363d141458d451d550746123851901860a020e7ce29039e0972073c06701cd06e650b805f107506de02f8a4c831700442a7415793723e0444e403f80ce1c5a01cc2f51cce31ec72b81b70599005601f80150426132424681d11fe2371c7338157031600e47024157891a0a5413a84e68073075473b4015807e00e400a815703e2451c09b8211037200fc00a8137228e00e44ba820f0a9906e6244847b08f211dc7e08c8b1ebe06e2108c03f03e2451c1cb41f1807e084425b9007001600fc01c81f0842300fc0e884cf068e005409b8157007219ec15589190bbe40cc0dcc9750372083e02f80968373328478b8ba10ad646d40dc805f0c32438443341d183a2005401f8137007219ec35c82f523d231ec81d8cf083a30e5c01f803905ea399c33d89191cae06de0e88e591fc5055e01c81b702ae00e401f84b7200e002c0f8d0b705320d0417884a6836f123c84a415782ae00e484a8e11007d04de00882111cce04dc23c91471dea07d43618d1903e104de7338211002237f465b81371dfe09f41a082f118ce40220abc3a9007e00e400a8193091e00640ab843f0f9e06da0abc0150072083c315803f08c60a640ab820903d9083e01f820f00720054231815704120e5e01c81ec8557409433d420985ea05020f6c49306ad074610481ed1ca20d020dbc2990032123c65b82111a4609f409b8efe807f00e42c1803f03a2140c0db41d1807e06dc155834703a2393c6c841d1855600fc0db853f0baa004401c8347212a148c29484170f622ebc1c18c87086a019c4f08c13124d06de28b803e82ef019c7d4412d80d601843e640458996387c1f6824707fa142201fc2ab0c0e15e4022803f007200447c085b0808b181c01c82ab0af200fc5f48011068e2e9402281d10f39011600a803912de10841c18f310bce17bc2cb85a900ce01147ac80d31bc22f5c14781ad0d2100fe0088347007200fc60a8514807f00e4008869d007214842d6803917420d2c3cc8ca109ea2f6c37980151e3200440bc8071068e3f1435b8f17046642cc2b58f4b072e42dc033828f1f62304c4e6803f0b9a1af46c982a5025a38a201fc11d0bf216642d38f291962378401f80d307b210c40db841f02ed1ade33d84cb2066126c8da8f4b0b9a019c37a8fb08d3b408c28a46078af20aac01c90950bab00e400a848f085310a460e45b180ce24520e8d02303a115e601c857900c221ba2d7c06b0fed16b603589748af300e429085ae8a070044281453f802a3e2a27fc063110d12de14a8e0089670bcc253ce510cf50ea601c9094872f122414a81d5031d0aae15580390c190da67cb8b40855700e42c141d18072145204bc5231f9d0206040896d0a5225fa040c5231e7d00e60408039012e074448c82f523d2133c72b8c61068208247f18e5902e204ec27f41d180720aac247801903a211841dd835f07ea0e9a0e8c1d106d10dce458806309d1074604081c983a20722155c039002a26bc0408373055622d21b9c2ab01020722155c039002a26bc155436981020da2155c08105560da60ef82d380c6112a155c08103a31484030887c812f0a647404039855600e4247801903a20b4c5178081072e0ea404b42ab8072123c00c82ab06d20b4e1698c9e86d30da4040805f0ded0da6290808100be01ac41e42ab81020da403682aa86d30204290806d0f710aae02f885e830f017c4434039807200d40c3917e8073061c04083490072002c607827384e622bc02e87fc84e7025c290805d116507c614a83408073061c0e8803502f20dcc0f88a270966133c01c82ab04e612342ea8d9b0e76291c52181b90c324382139c2ab03a236241788e67099e37140408187006a064c64f84a71cf20d041048ff10316217413942ab83a202040c38d4f04e71cec3fe8a3d055622ba01cc1d10966133c01a8373030e07c45138d9b0c3212dc01c848d06d214845258a45148206e4870403983a212cc25b84cf002a0dcc01a818703e2289c6cd85cd1b120bc4733839d0326327c2538e79221a0d0409482091fe208bc139819506d210b429f8039084224ba25bc1d10966133c0408373006a061c0f88a271b3618642e68d4f096e11dc2468369012e16b484285210bce29042f985788b5b22b41558a3a896f074425984cf002a0dcc01a818703e2289c6cd861920661cf425b892f0b5a24ca25bc0150d3a370a259c03506e6061c0f88a27010200542598397145d12ce5179047085e0db42f885e51b86382c3e641f1830e074424481f1096628bc7d98240896707c40408187072f018c3fe41f183a212240408187096e28bc7d981f086e744540c3c187072e017c1b9427584ea) (ReplayFast.packedGroup 6 0x8cc2c183491c9e089c03488de844f089c1d5423381d606540f481f10686084e72780691e5907c60f885830d0a084c113824b164d089e7b78c3884271db47b7876483e31a14009804b068607c45a6876b12963e1460989a31e1e16642ca85cd0c3217c427e8d6283e3004c86d839f0326414431c8031216a07c42178a3903fb2d742908b5883e3004c16382a51f3e02fc1e38ec683d303ac1b9419581d600540d1819503d240fc6a78f2a83d30654075801503d2005479341e9a20e0d520cac0eb032a00540d1903f1a9e02ca0cac015032a00541cf81e9002a40fa0f4d1070b550656533910700da27aa075c17701d606520f2c03503a903ae0f4815702ee07940f883450052167c29485230ba20c541f58d6501d606cc0fe8ef30b8a16e468281ff17f507f6294853712f62fdc250841703fe3d941bb40eb9aca0fac18a83451c9e00a42948035049203ac3d484a1046607fc1bb8e47071e1e8a0f8c17703ca07a40f883451c9e35941f5831500520d142cf803503fa06cc10982331de630c42e2828f0b720a240bd82a503fe0b1411384a106e221ec4e44213836600d42d9896b17b212841b881ff06ee272c682837d225507f66b283eb062a00a401a83b30f2a1e5c25081ff04660ddc723838f0f2507c60bb80350c1907960bb851703e1055e0bb815704fe45140cac0350425055e28b803f82ee00fc6af8035212a00d41268035206e1bc201fc17703d207f401a82b703e20a0401a835d03ca004c0ab803f036606542e285b902f607fc13e83c30dfe34545e9427d806a09f41c58d1309a240d213ec90b00d22eca0abc0350096004c1b281b51ae6391c2e681ff0b32019c38b888d04fa189c689908b02ad0ade0bb81e903fa00d41a28029056e2de43bd8233036630c44328061051e12841b888431362167c4ac8cd110f50ade0bb8029028a07c601a81f08503019c47741fd83fa0c5401a8067056d00fe01a803e84ff00d484a41fd806a07f48a29094849b018403387c0840300d410841fd806a0c5437841e982ee005401a86c0839300543454177808a022c0a7c27f1741022e022808b0a8a15241a5814f060201ac8bf8099135d043e0d983831a0a13ac2dd84130be635da03fc149001e3d147f5807f052e312c144407f801e3aac1a0828f22d6343a022c1c902ee022c087807f008a16b2075c7970a521eb203fcf45008a0d1c33d900100fe05247f583410426003c7de8d0f017a08440fd8085075e13b203fc04500ce075400a83471f7a08440d980eb050217e428691b5196240ac2638409040230b43634045808a07a403f824c83d301fc0c4c149021a118483f407f80e20d1c0468fbd00fe07a48ab808d031107a68e3818980d60f9a03fc3471f7a026423084ab021101160c4834703ca3ef403f81e900c21c24022806b050206cc37c41e9868e02348e381fc80ff3d0403f8461012238242638e1d0ba6018412381e922910ba6033849c821f022c0bb81c9021e0f2c1098081068e393c10881b3230a437c2e281971de60a94144828f192a3ab41d784171c3e2f820f4c2e9046607fc0f443cb8696019c03583cb135e107a1e5c06b07da019c2e68071002a0d1c0f28e4f079619c41f382a5218d0fb61a3809107da0936033824c883f14ac45943ed802a079433882a50a1a1664038808d1c9e01ac8cb83e703660e0c8158043019a447a1f3d18f2329043e04581c9021e05da048c50d0bf21184208840f085e104c0484397910614a4434410f821e0626033806106a1043e0c4810f006602341a5839687970d2c4d74397868e26bc0fec06100d6465429087fc821f043c0d980eb050217e42868cb1205610240d980eb050217e4658842f0a1a40ac209840d03fa16ba075c1b3068e13bc2658e1f236a0ebc2e084ed1cf607fc075914883fb06cc0fe82810bf232c42178e5b03e10a062e085cd1cf63bcc12341fd8996387c7a083af065207f4276410f80c2043a0e4c177002a03e46e486c11c121a6a0bbc08b02ee01bc1cb81c9001e0e44033814906ae0b2c7ad91032002414414083e88753218c290885e872f01bc0bb808b0392019c7ad83a906ae0d241cb8e4f054a0fa40d991850b8a065a1d4c9670a42258a1cbc35706920a2414781c91c9e1c041f4421b84360a5c0938da486a3173c3e340eb89a61c2407584c5048d0a0607691d51d5509f64868529123d09d67b98866849706cc1c190e706a2104c206842f1afe32c415285f11f560a22109c0671b223ec2108c24b194105de00a806f0165022e04582130422022c0338176844f25dc294896882ef05dc0eac1d50a523ec20bbc227088205da113c52108821a3210dcf4502923fac1a082210949084e03391ca8423022c28541d590622452045c08b212a012c04581d5031210a423c87428313145c0f840259d1640ec012818883e3018419441d5811618320c4c2fd18310096745903b004a06220e8c0150d8106260b182fd0d89035600e80c107cd022e06a8847031203541a4808b002a40dc0f2804b09e219c4152844102121c240d9912281170e7c00a8193006e0f74243808a831303542d1410982121aaa06ac1f1031207540e880d5013340041a4859f08c21d2c7a281490c520d0409f80bd0142028c1df809883a307c40c4806b135e445206ac06b2229011680080d5002a064c24d83ed1c3e)) (q (ReplayFast.packedGroup 6 0x449447d415d83aa23cc0ae8dad005e235c1b2808b11d2057c38d8177120a43c4457836302ff43c41a485db000e031c1df83751b6505de017806300da1f1c18888ae82bb249c2928925002a235c0ae8eba82e7249c0e1852508d624920b5c1151b59057e00a824b03450576743802f0532407c1418df101e736b451180e38b020c8c0de8ee281730a3c01a847702ee00540d183490a4223f447a86e911da1bac7b780b90be217ec2fc85b90bca18542c6851f22ae05fc0be841b1b5a1c740fd8207040a080c0d881150f962284003815f0bc618c42ac82370842224c085919500da1c4c48440b988ee00540d1803511fa3dbc0bb88ed051e02e4217840d082636b408a88a104a210c421c80e306d60df4079815d035e080c7cf8c91054a0ec488482730d1e2422079c8a1051e147c37586e9006a23f4102857102fe320431a85c10b7a16fc1db89090c3a188c3078d891b8a024426f85390c5e05ac14182d101e5057600a81a3051e00d408a88a1054e147c47e8ead0e3a1bac0bb88ed0dd205cc199860f055218bc63e8559035a016418c8c8107f2057218cc1fb02be17342e2850d0c2a08de1a984db0a7105ce00a81a30dd61ba42b783b709c60d4c64881fb0bce17a42f585c70c3a188c0af84dd0a72178c31882d081c700d447e8015034636b408a88a1087210c4153851f0dd605dc47686e9079e0d9c0718c970bce17ac0fd82050406171c311815f0bc618c42ac83330ade14e20afc2a9033208bc11b8e07124502e623b8015034600d447e8f6f123605dc476828f069232c41b6836f0e3a0dfc1e7815d017215bc2b8815f03f6081c26b82030f96306c45082a70a62038c6d685e70c3e05cc459831182160e220b9c6eb02ee23b43748015034601b40b982731212248c7f8822f09ed057e2988c80817300d40bb88ed079e05741be871d002a068c147834921021f2c60d88a1054e02e40718c910bd217ac0d6861d0c461374288853882bb0ebc1d88e731211038e6068353174e242205cc03502ee23b438e8349051e00540d190810f96306c45088fd06fe1bac37484d3083a10841a6889309c615cc085829705360814101816b232a05cc05c847502be0f641e886b11246242413980e2817316842f180b9062205741a080c50ce905ce0b98470854f06c41538c7c82e7178c0b982a9063203f223bc8db0a42235a235d01f05823aec771828d0b0237c4511445984ae00ba222c24b1ff909f613e8a1881cf039c235444380ce3e44564443f85be0b8c0c743fd9a9e3ad40b7c0650e3104962fa88ea82230bac806401f866e007c158812502de04421efc3491c650dde2b68377038d049e6c482eb1b8a0f7c7a883fb07fe0ff402c84430c6e0adc093843e88870bac08a8125087f3f84279443b877617821f6c9151e8222ca1d5c43b14dd0e2e7a0806514590a1e152842f1971068687881a083933fc47498dc6833f0eac3ad412b869216d202bc12b00ad01de03b80b682af067c017402d805a00fc0e4815700d201940338bbf17962d2c51781b51ac217142dc8f351d61055e016803f03920054484891b00da01bc51b844511d900b61a58035005a055c2c1402d806a00b4267828706f33e343e481a0850f0a1c1c587ca850f01740ea402d850e072401f80351d46004c7c090bf005a0e2c1bc891a8717019c032897521e2160a1bcc915124e1c742d288a0850f012c01a8080840306d40d987a2807f0e2c100803f187e344c14384ff179d0a1e1c5803507da3abc33d420186f2080201fc43f22ba0e2c143848703660fb45fd84432226221c01f8fd7179d110e01a838b090e125c02585bb0b8e110c60088711ac23bcc009892716da221c7af806306ad110e2bb83150cd50fb6291803506f20d2c1c5828707da2fa43ce89d1052206cc08e8d710b7617042cb85a7007a034c067841300e61ab4009886e887f00d433d4287802a07242bb81a2807f10fc250834b006a00fc22180eb050d110e00a844303920fbc0d14443894200541cf844317e601b40e384459d62459c63d4443806a0d2c2508523007f00541cf8aa917ae0fb45f481b5052200fc63e8b53054a01b463d81c6887f012c2508487096910a6449804b11e90fb64b7804b16fd0fae3c1804b0e490f9e2918afa879714a456b43ab8a4e1d82022c0451ef10ea62938ad4871f149c57e4377893619ea1aecd17010d0d5623f8337064a11621a8c33f04e2130a10bc3c50c1635441fc82168603149c590427f80be25d2139c27304fd0b168ad805f22fd09ce75a90331f82441c139805f00ca0d4215bd0331b120bac77a849b20020f7c6f9427f827209fc1ab86b3099a1c3c1a4849b220e00540e3805f075211141598289051e1c041f48e4f00ca3d6a13fc1a904fd0a064ba806503a909fe09c849b220e00540e38343188609fc22282b305120b842a8842f0936441c00a81c70cee0c3451c83e900ca1f547ad427f80be0ea2119c19501d608cc75a844a84fb01944764233832a03ac22585050b0638248be422781d6112a0cac1f10329084e031915a83e3005424d839f220e07a603681c6832b089c0f8819501d607a411985830692084a126cb630a422d7a119c2330d0a30e413e85210eee09345b1427d8ee62d7c126d157070614346774233890a19fc2c1422783d21c0c0f8c0eb0eae03ac0ca81e903e2) (ReplayFast.packedGroup 6 0x70657b806f1599058632c863b0cb6194c321826d08e605820d7c47b0902007c701834900b6073a0b9c0bb08f6120400f8e030006305c05481730656050634f858880a711ec240801f1c0600541a4805b068a0d1c23b805307e2097c08081950c9214a456b82351635014e1a48347028206bc06a846300a506be240847f0afa045c28740d5803e11ec0038e291bde1622029c141003e00541a4805b08f60d1c00380531c5216240c882a1060e0352029c48108fe0b242be83310a1e05940294141a076048623d8481003e380c1a4805b21121aba06ac0d502821172089c003000e044c1fc83f30241014e001800707ea0fe41f9805302430214767812102a502d61a48345089e10dc31e865104d202d418b823b0b39029619583f9014a115c82b4177868a0d1c1f880bb0006001c1f983f519ce30ac74d41738692016c00180070176305c054832b04ba3464675835082bb0d2402d8345068e305c22483f323a20154232843708ba19a2080c10115d20f5c576410187b60f5457c40d586920d0c20c842b0cc903161a48345088e38b202ac34900060d1423f80bb21d2029c0d88d9d0aa5007e1a4805b00060d1402a8101003e057406280d5017606c47f482cd02e608cc05d81b10692016c748825d0cde014419e826f04860a2a0b9c48110ba3a4c14540d5868e0d2423f81c700ca01b41778fa4818b057400f810100aa031406a828d1c6a0a2400182371c820ce402890e92282090a062c28d1c6a0a240018481000e0bc41a080c504163bfc04181f501ae40520aec10100aa05dc0e082e105aa0a5c338828d03460d1423f817302ba43120bbc289056605ce1a4867a803f01540b9801f056207041444173890205dc146828b057605cc0fc81f682e705dc81d8173020105de08080eb068e01541a48177035e2d040b982c31d1638d417b8339040a3e0a0d7c05502ee0404075875682ef000c240800705e20bac1a080c504163bfc0fa8121202904061a3847f00aa071c080834900b6019423b4101868e11fc02a81c70692016c080806d07cd04060d78237067e0cf419c80550692016c1a1834715b62bd411e817700a23f34080837d05120a3c12181fb044231fc1d88b02848702ec0038f3701ae3bfa0bbc34900b60d1c57a833f067212041388dcb02ed04061a4805b068e2bd419f833d067201440808e5902ed040605d8003020243a211bc205051208dc16c82d700a108de18e800718da0d0417f8f36840b02ec00182fd0382416c190834083830b7c16e8050835f0d1c23f8055038e06bc0e04203860e3cda0e0c34900b60d1c0368af48363000c0d841af868e11fc02a81c700da0d1c23f8055038e0a2c146834900b606bc81d838e835f0d2402d82d50006019423b80bb035e06c61928327014d06be1a3834900b61204874885d07222b2209ac347035901561a3834900b6120448c8055026a06b62218476832b0d241a2834707e2234c324417f87962b2a0a6c2b3068104d6075848112320d242c140d581d603540348349191e238a06ac349068e0da202ac0550006001c05d8c17014e04d40a6833f067a015460b828b0c1203520bbc06f1595035600380d4829b000c02a80bb014e059c00381770516395c1a0814d060a3cda0bbc00300aa02ec0538c17000e04d609a80d587e63d8202ac48112320d2402d80070e8a015419f833b04b605dc11280d507923d8206ac7450692016c2408919067e096c12e80d51cad05de3a2834900b6120448c833f04b6097405d8e57000e020c06ac13501a901563a2848112320d2402d800700aa096c1a082ed029a36a479b40558006001c13880c504de01541fd808682e70d240b7c0eb1ef1016e23d847f00b608aa071c29902de288c071828c81e715846e040b9884e3612045c057011636b40b9847701d623540458dad017231cc290891e8173022c6d6817308ee03ac46a80f3011636b40b98477002a05dc05c8eb10a4222ca0bbc1732186121c1c48fb30ad903ce0458dad01e6121c0bb8fb30a4201b44844177811636b40b9847701d62352079c08b1b5a03cc0b9c02f02df070c23540f388ee148400a81a31b5a00d407588fd11da23d40368909099e469438e817f01e505ae2428349098e120c6c481230a360ef427240f3880e1c641f6408b81e611dc00a81a3011606d40b5891a811705bc15280f308ee00540d1808b0696065c2e285b900ae35c4290842882df022c0b98c7b00ae148420f816f00da1104484417381e611dc0758f2c82d7148402b415d832a09ca079c08b005e43ac00c848f216e0a646d684a308d6288c1608de50afa06f2045c08b08ee00bc0ae8289051a38d4079415d811611dc1608dac8117472c02b8015034600d429082b51ede246a02bc02100ae018c3e340578042057402b90bb026e01bc47440578042057401788d7009603ac474806d071222ba010c15d120a3f44488802107823d742638d7d0f8e017c457402182ba2414010802f11ae3f444888035011623a487888af08820d8a010cfd1122205ac00a88d702ba123c48e8fd11222249c44f8173122e0084292892520aa128c38a8891211e248438d8057035a3ada02bc01508d6235a010c01511ae057400c803511f60df41c283610e3610940e080210486015a0b9c01502e6235a0aec15d03ca23ea0afc15d11f600d448891bb02ba)))) (q (q (ReplayFast.packedGroup 6 0xe445a4806d142d042e0d18e8907b9041e267919a81ff068c1f786fa81db133c2fb919b076503768b683a2817f133c05f40c98d4619cc33e40bf88ce39a205ec047071102e6579852115dd028e013802e8133005402582a28127013c0758b3081070ffc054407d899e13241e6405582fa436c0da81b30f3d011e086807d008e024c02a8227009d015604c8047808e0bd405f8fc71cba3a848c5820b042a0284765832b20960d02023c07d021a01540a480470106028c1478297053602e402780eb1fd6086c5328b2516822d1c1a08769082a043c0d98fac8173028c14b8047078a361c25982208147011c05184c7078a427c8c540a3821a01f4085804e8107012c87e804e808f011c7a28082808f01f40868047009e03ac1b44047808e03ac2c14047821a011c06480b91f8e0bcc0a4814b001e0a5c1a0810f1a1e02f41f9866d0159011e05c8047084e0b92023c10d00f6015414d829723160d1c03e8149001e03fc02380ed044a028c19c810f04ee09ec6da83a5003e45ec81186bb0982124401b828d09060b3424d80dc81db05240078ef08147462c31482ed00aa089419f82f3029204fc086800f01da45ec811816301463a2475583ad0b0a0a0c23e8553163903b608680c988ee019c0bf408380fa043402a81490096013c1e1811680fb020c6c2807f021a0324049806f00f903261cf80c881bb148c5658b030eb62bac582855d1601020e1cf8083019302fc03f810d00de05fa041c08301ba01fc1cf810d0292003c31c8093081a041c07680510359020e14d829702923fac1a0810f07920a6c14b814902263fac1a0810f075e003c17284250126104c086807f00f60a3c02a80c9010607ec1cc8c8115be1a1c573411385ca044c2138149001e08c208bcfdb021e0892089c10d00fe11dc1cf80bf088501fe03f80eb073e02fc2c1410f8292003c04282791b0d042e02580b8817f0524231820880ff012c07580931872003c31c807f05ca361420681071dda0144080407f80aa024c075807f0202024c01a834901d601540a4800f1f7a02fc041808503f60f24535876f021e2cda049c1491fd60d242cf80930215043602a81a7005d026601a8461031204342088099089901fe209903f069230342f785c300fe0406034808a80ff003c7de8c1300fd01f62128ac500fa11dc0c480ba81df148403d40a79b5e44340f0905106b240ca04fc1ab005d0276291807a81273d1475882f5052e470404f407d801e0d243449103029203b42098055006a2b1c3aa8a53205617b403f407b80fa2b4c035807d15a6029403d8ae3140602740498b07006a118457784ab0ebe01440c489ae80f701f456980a500fa01ec053409d80fa027456940b5809e1f5407840a580de013a04ec061104901f658f80b501de280c58f82f5228e027403e804f014a2b8c053828b20aa24640f791071cae250c1c482a30ae62c5c06887d5067a0c1418383d3132e04a43af8fe3027a047435090af0d2e1a642b38692814b2c7c05280ef14061f248a3807d009e0d246b48919220e2c4c58b83b107a635343af806300d22094608847681e301a423b40ef80fa0316036804e813b027406240d580c6013a062c07d009e018c41240bb80d2013a04ec011013a04da05acaef006a029203ec0a7099e3d04501806500fa1d0c23b40a781262c1a052c529160d027614e86c2812714a458f407d904a133c7a0805f140501ee5698061104a1f840358a028007000c60d405b80ce014a02ac01102920a74354818f1b4a06441718e2905e64274142405388ee01460018e4e809f2bfc2908afa809b001c0018004803f05c409e4003800e0d1c240847b0692016c00f80151c06000c0e9843f00a206b2001c01f002a0d2402d834509020d1c23f8053014a01542278437014e11dc0018ea5065603141a28481068e11fc32f850f0201000e00f80150692016c0538477068a014c02a8437089e029487b834308f6001c322815b0006197c04e80930c9a18f409083250ca203c4320804f009a195c0c7818d04a201ec03e8663027a19741a689f880070d2402d801f002a014c87b80a708ee0d1402a844f086e19140ad8003068e001c1fa80c707e63a6c042814900d228ba053c0bb014a06c4053831f0519029e05d80a5036202341a280530692016c00f801500aa10dc22780710066305c32680b509de05740bb4055814a014c00180d5017603bc053816700a903be06a80a5003e09641aa817303ae0fd47e640d58692016c00f801508f612047018134814b11ec00f80071c52313c2c4405388f6120400f8e03002a0d2402d8343000e00cc0778053014a062c714858901aa04c40eb819105f20a8484483070abe10ac20c80830c9619543238667009a0c4c133811f0c7d0296029847b0902007c70180150692016c1a2834708fe029423b811702ca0cac193832f1c62044c2878101032a1924330864f0cbe0ea42a182351631045e0298e31057638b2062c11707e1029605d816903620312029c00300a602ec05283930263007c23d80071c5216241018190814b014c05d801f000611ec0b980a5014e05dc0b48140814b0d1c1a2805302e602ec046847b0902007c70180150692016c1a1800700e202940d781b1065a0c7c22d83f507e60fdc7e68ce703ae04c40b081c1039e0e0456c806f1589073e574806f158d) (q (ReplayFast.packedGroup 6 0x30c01a8003173a040c267838a800702f406181190006271a08cc0c3224e00d406580eb135a045c4f140bd81de030c028817901d604645a5819300ca02f451b411981de030c07583ab02322dbc267891900ca294208cc0eb006a0d2c065811700ca26bc50c411784e602fa061c05100d2030a081c0eb167d03be02880c381162452060c11311e2205a05fc113002a133c01881a306f20f72046c08d22d214940c3408d836e221200ec0e5003900c600e8621003a02fc10b808d01ca00c40b582c5022603047b785fc8183467c02f8b0f10e500c605f801d01ca133c089814f0cf642548188f3b0291006e00d80311f8902fe01a8281011b044c0c98151003a085c2678e5d05ea337c1068fc91c710076046801d006a133c48c8974811b007403281a103c9007600e808d017e133c060852100be1d0c42b40c1899e1d0c8bc40bf817e007429090f1145102fe00e90f11459023600e84cf12320ad4044c06522fd00768788365003a044c0448117099e0d1c6e2808d077e18cc73983f51d91023600a819309220f92044c01d022e02fc6c482eb02a6044c00a80f9011a0222054c065143902266c482eb077e3b347398089085e0f3c0fd820b06de03bc30885f0811b0ffc1fc8e7280b3030c093401d803a016405f84cf0226005466f8507049e047a02cc113002a064c0a88507017d00762678f4100b2017c00e808b011a460200ec1131b12016402f82eb022e133c7a0801501f200748b4917121620f841ff8f1b024e08bc72c80ef01020a3c61881190e7101660898117002a03e4123808d01160074089801500361d046c482eb099e3d0485883e10ef20ffc78d8127045e39640778081051e30c408c8706803b133c7a08dc5003a42c406083e11d9a0fec054869502060162046cd8905d60bc408b8113011a048414482871d990486089801503260a8c116833f04c63fc208bc021022e04c40908129025e0ca40a39037029b019404541478226005407c84cf028e221c38687d903661e94726910d0b3221dc84687ec828f044c00a80f9099e1484292870b110a06cc3d28e4d221a1664439908d0fd504be22081468243451c0978120825304c408b80210226005407c84cf029a40dc0ab81331e7216644ba9169025211044c280a70ffd055e26784871c9a04bc425414d8262045c267814d026639348c1884a829b044c00a80f9036a25d420f91810882172428987fa82671fe42208a32826301c4090827f026240dc02ec05d011504c6089801501f201c4090802104fe017c267916922e2393488689850252166479c87a50e7104a6094852114820804846873e825328f439d81b5211904862678113002a141c19a811f8676402a08bc117080e051c04b4117899e14a4291805f1232293a040c4950566156c6f240218102008409089630242045c031872300d2022c02887da804304848948121023e044c00a8f9908c20e7c08b8723126225f43698dc500ca18dc1cd82190041049e11f83e11e35047e090811f12e1048608b8113023e005429084b112e61c94369812112ce314c49a806501160f8400e872a8243018c03487dd00a2022a08bc117022600d400a877d024214844b0824b12b9048601a895f022e256c08980150efa092c08941178962048408f8127099e393408b4127841e049c290806312cd049e03189628243047c3818116823f020408980150efa06d408f8c7d032e16342e286131f8607ec01a8229102e0a3c7588289022612c41598121126a25fc2978065095e022c1c281c900da017c39041218a4224c4036806512c60724010411f823e25ec2908978823f020408980150efa35b408c8239036a05f42e182a50b7617cc01a808b023e14844af8113002a1df415281b51ada05f42e185bb0be6046411c808b023e148440b84a90962256c16387d5085e20d4391411f806a12a44b0881712ba1f5425883eb048a0b1a08cc1b5185e35ca08bc9730a4225c2089c113018a060c15c82f10519044e0ab80c481e712240e18499134a1004079410f85ea118c67240f180a2209a043cd4f024d003e00783bf1ce60fe404340ef9b120bc40a6828881ab148405a40c581de02d201cc121006a2bcc06a804f002e00e457340b5802e2b9c090803515e603540278117105200e609980f0802f005c06a80b4802f0354027811f002e266c09080d5009e00d4579876302522b9c03d806908ee2c743a5810f128a044c56b80c5123200e45888ee714bd044e06a80a4821f048406a804f006a2bcc3b1812915ce201448c8130802f048406a804f006a2bcc3b1812915ce01a423b83491826005c08c8b1c81ab02ec089882881770354090815d15ce043c3b1874f140e058405d847682c301ac56b84cf0e85057604e815c821f0144087847682bb1104585413380a204a43b14045880e011201cc1330071056e01a82aa82970ba413e414983c615aa0a0c0070e2504fe00a9090826f06740514135805e0e22094c129026301bc56b4129870604a458d83d300c601b47948829140e17c42f28cef0c5a2c52094d107023d035606a8af2817702ec087c58700ca043a06ac0350241031606a8a07018a121c2678129161604ac58e4129890e3ecc1804121813a2c2a06acb1f01aa148c58540d58e0620a462980d4823f01b4503411781aa044e030805f15ae043e8788a06821b) (ReplayFast.packedGroup 6 0x760d18e8900f1006e0138ca4801f000c0258950801305b40564005806a02e2001c059011600140898003003a003c1cf801500121f5400d872d00da467451b401b80b2022c089800f073e005406f400980b2022c00480050226000c007839f002a037c4d940098226003c1cf80150e6a0024065801d000a044c001800f002a04d47588c7b01a20a3c152911f00c61cb402887ea8013016404580050006003c1cf8009125641442584009800a0024001801d02260d241258fbd003e1cb2002c113002a003c1cf873502260014004801b003a092c0238003001e148400f80630fd9007e007839f069241446668108803700141a581130012000c00780151d6231ec8838135054a0b5406882a3060a3f8c117842d033210342e68521085e17e460489dc800b00740018113002a0d2402e801b1d6231ec17a813b026a0a3c15282b3223e0a8c18283071fc604f405080050a42007c00687308037006c423405d8226012c42381130096007e0018521027626d200dcc7b1d620b5417a8113002a064c0258099026a0cd4068893c8013102c001800f073e00d4828821c8007002400d801d001e0e7c089801500d201b4031808b146e3ac463d828f054a447c0018521109201443bf4003801e0e7c00140098226003c004801b073e00540368a3705ea3ac463d8e57054a0a8c18283071fc604f4117842d02b2103421780fc8013044c007839f002a00d4004801f146e01fc109401f80da003a004c00f022600741a48f6f0496007c00487a10a421e8a00fc113003a092c00f90010222003c1cf8015069201640458e591f7a1cd424a9001022200740898193228e3ac463d874b1fc60a3c1a081fb030209ec25e84bb06fa36c469a8c9680b301a4007401f801e0d2408480098012303c0804003909a000c3c1401b803a003c1cf8113002a006c290806900da018c0458a370faa0bd47588c7b1cae0a3c04c82a5060a0c1c88f8fe3027a1c2c05081448037007c00e801b00b20a44089801d001e0e7c00a806900da018c0458a370faa31ec152911f219e1e8c381870c80b30074007803518022ebc1e9806900c6022c44387d50e061ec46ac8bf2803f044c02584b10226012c01081f1001d00760898015006a0f7400dc00f022600541cf91070e69003e08980150112007c00781a31a9e03e2007c01f003a003c6a782b70352045475a801a801f007c00e80bf00b2022c032807d0a4201cc089801f017e012c00e8d890136003c02c808b099e39a4347812318a602248c08a1d0ffa0f6c060805d0256079c10383b90d920e84366407d803e02fc00e8d890136003c6298059011601942db40738226007c05f804b003a362404d8c5300b2022c347910d024607ec0f58279041a01cc03e80870a4202a403291808153007c0448113020e362404d800f00b2022c6298e8f099e39a429d823907b6019439f8801148a0e6c1dc80b307421b4436a86a501521b5a059c0c90db21b6c35380a986fe15bc18d4087803e02fc00e80590116314c043808d80ca293a043c1fb0226007c05f804b003a362404d800f00e612a4267812b03ce314c02c808b00fa07ac734868f0246022404691810ffa08e41ed83b9010e0e8436a85650dad023600f80bf01860072043c6d90aca1b6a03ec1cb0a4202a2039c01d003e02fc02c808b0226012c629808900ba3dbc723823917110176032919e801f082c007401d803e0224089801d020e133c1a481091232017405f8fbd0e52022a02ec01f0226022400e8107010e042200ec113003e211c02584cf003a246475a808d0a42147c1fe8a508037044c00a80bf1a9e064c01a8087003500f60da838109b243842f890750c31007e0898015016600f41f48113002a0d2400f804b001a303c04581350ea5007e00f856300fa01cc1a5803d003e0d2429083e9000600244318c0f00b901f608980891ede0d2c01e801f0522108429083e905960c340018c7310c63b6c5e24073803e14844b3403d803e044c0448521007a11145bb403d803e044c29082cb20a2271c04481b301de169c2cc804b12ce3b9c148811d007a378418680d3019e0df4243841300e60d6c1e38862803f044c044801f177606d47b78b730096258c077859900fa1e3478782cb20a2270a03ec113009600541a4800d017a303c09a8a36803f044c5e780150206246417a8eb118f6132472b828f054a2f0488f878d003e04d415187d500a20cd41828b7310be01f4185820707721b2c840401f923213245e08eb1051e31ec17a9147022600540c98349009604440238fbd199a2dcc42f81bf1a4a007c83981d901ae0df406e41038226022400a8349146e040c4b1804b16e6092c3c68009181e0532081c113002a28dc2548089017a1e340d982cb00be414442f89c301de16648c68b731e9e1c9a077c5c10b9a439205ec06500be022c028885e8113022401a8138811302f405f8d4f0116133c48c8035011102f62678919006a02f45148baf0a4a2eb4061c059029902f605e808b099e00d4290838a817b00d414f8059899e24646c480590135000e0288003017a030c44940bd822600540238a3700a20532001c051022600540d18407000602f447a40c3817a01a44b340bd80a2044c00a81a3080e000c0348b768007032c06180ef00062ee485f9127174a27441d580eb17d6045c5a9400381de))) (q (q (ReplayFast.packedGroup 6 0x2cd43b38387015a005425680f714c6186c1528e630b860a2414780548033003c001803516462cd40568b3720c201c41dc8011158e00545318a8909c100460018035001e02248eb400f802200f40074011805600440448019206e00cc165401980560044044800f003213c42d140198056004401c80030032009433882a5003e0e44007403986921c42012c027057e0284338401f802213c401580890d9e003c001840700d6018400f812d02661be46ec87de80330d2400c8c8c802300ac0088089004a2e342928025804a003c008805701f2019c028803880cf02b45c18b870aba1e0a02bc02b001e00441a4801b00730184426403380de003a015c03300560352019c07b005703ac0074025804a003c01580eb011201ea015c025001e14840758089163500960128bff0a42300a012c51f0a4a3002007c003001e01e400a80c2801f004405e800f011202e2007c003005601ec59581b502f202b4001804b001e2d945af8b6d0a26172402b80ef0b32260401289a91e1e1f543b9402b8006035c01580d50a42000c476905f01960f6c5f6402b800630e4001802b09d2035400181b50a42032c1da8b4b00be13c450c402b8006426c0288521016a012c4aa89ad1dce1dda008c0ad000600d406980b1002200ac01c8b5700ce2b3400a80f916ba021c5a180a504be239411c83db00661db48938065141e033c048840f082241fc3128413085e0c3c27c84fb1d6613542b486dc806700541a5803303660e0c1ce81dd0d69029601c80110006034c0338acd002a03e41a4824b23b1021e001834907620f4c0348d4d23b22392033c011000600e40448cfc807300ac0758039014a02ec03d40398022019c051802f0112021c01c806b1a61021e0378bbd0a4a2efa033c02b0692006c01ec067011500ae00880d310ea034c0088003106603ac04488228023034c0588011005600f403780eb0b96022442d403d81a602c4008802b01d60e0416d8461007a022403587f0807b1f6440e881a8057000c41b802b103202243e94039811200d423080a11bf500ae00a803d01f1004605880110056005403d800301122fe41a5802b002a01ec1c083490036057c16d8089007211840358240807301a440480df178d00ae07c802b005e0144015808900062fe408481ff010d00ae7b7807a802302c400880f9005600e47b780bb009d00e60018349014600bc044859f00a2147c08481bb010e437c0ff895280570e041d880691966392c28f850d04463dbc01580510eba02243d5402b805611da008c0c10072004400180d101ba12ac29084610295037601a83f101b9037e11a91e481bb0d2c01a8033073a0e0404590eb07b61b8c2968f1c81a3147c29080891805004601c80110112042205dc521017503061a4801b0073005429080388163034c0588015018a02b41a480890182022c00d899081830224056800300ce0372058c0ad01a6000c06080b116aa03ac5868bf1011214945f740b181f202c41c08f6f0e9a02b400180d100d62b3a058c3810e9a028c01780e123160c0c06f81bb010e205c25581fb0b36170c020911901620a3c1458cab1db2390c34a40e1811202b44c840df811202b410f87a6818303e4056800301822d547b78acf011203763f98b608183030407580a4818302b4044806f01822f12069c0d3011200740568575011202b43db40d3803a02b4069800300c22b3a069c01d015a000c00a80eb01f23dbc5aa40d1815a000c50880eb14010076030801d01a2118400182d281a3034402f80030aad0076068805f0006155c207806301a603441dc841300061afc83390b9003a081c29940d78a422da2069c0d10a3e01c4001834901a6038439b812481a70ee420983530bde170c06880e901121484001803515ae2d2c4aa801518de042a068c3b900be000c1a4806101a6104c1a985e70be628540688063168e419c5b6852516d61c542088b65085e409c045836f09560f3c3b983a71f7a34aa068c00301a1034e030805f081e000c50a80d188c2018c5a340cf80062d0c2308a0e819702b40018b6281930a4c21185910bad03062928bc2816703c43b040ad816603ac06080ad0192149428f888700c202ca056c0b301d62c7405685a2819302cc30180b30a42018444240ad8dca13d405640b38166030e0018bf90183022406240b3818202cc0028015000640fc7b78c3901ca0b4a060c0b3002a001400180c118723dbc81f40c18182000c0ef8bf90166001400a848b1a2619fc1be8079036a03bc2fc836b07a602ba060c00303be02cc25480150326001401a803708963dbc7ae8c388173000c5fc40b3816602e438180bd800607f205cc0b3000602f461c83df002a001400180790172092c034808b00a242d205ec0b300e2001400a8003069229a4593824b23b2022c0328069141e1b945a140b3800607f405980030173112c8188bf88167000c1b940af96d214845b24005800a00d400180eb0d0902b605183490b3e02b4044800302aa19c41e28d51055e0ae41108fe70612048c14540ad80060982002c0050112102a054cdb501d1028604d8cab057e1c7c0b18fed1c6a071204dc2f318a1022688582c11d76038c05140879912170c40b4001800202ba03fc2a307c501f60308ad480e7016458e405d800601660758bf8803f06e403580610ffd004600883491989) (ReplayFast.packedGroup 6 0x140200bc001002e007400d89190a52149c7be806d17a1005e089801d002e002425080151232071c036801f803a155400d401d8002006c00b8009099e06842918529123202340ea401b802e002400d84cf0342246400082808037000400c8113002e002400a835700da467402440178002044c00a86c10036005c1c18113036600746ed8f291a9a17c42fd846d0b2a16e42c6804311ce05ec0cb8455059e14d417d80c8803b044c00d8017003e16ec473828f003a33446bf401d870600741a7846d0b76239c29a828f036605ec2288cd1032e19e42e2826b230a108c2ff85a1011e01da00fc3830226005c00d801d069e11b40d985f30b2e171c1b680950086065c217845108de046c0ba80f5054a007c2a08600803f0004373845f0dd900760d983830bce17bc2f985970b8e170c1b68043032e239c0bd853508a211bc06680f5059e150417d843d0bba0a4a00dc0170706044c00c8c83036640ac66b85e708de165c2e380430dbe065c22980f5059e0c5c2a0843d055a164c30240198002074408940178226005400c801707063c2464181b3205610cc27585e70be6165c2e380950086010436f8197059e09a403a8317055a02dc2c785d88033044c00c840922bd00660898015002f03e426681a304a6353c2948cdf027e01b454e40118a5200fa005c0010b050026000814e800b002c00280110002005c0288008802f00041d94011800237b2005c5270015003e17a8e6d00423ef424089188017001412480510d060004004c0630e090016002800b001e03ac0088249000203ac1a38fbd00110046000834716a2001c3cd400f8002003c58480110f35003e00781050491003e000822b0139002e0078527000215ec0009023001608ac64e40119c3208aa007c00101d63de40008527068e000c7de857a8013000c7bc40079f7a000a002c0070022001400487810ec2012c07580030ee9002688e80eb0002149c3b5877b0096000a002c0010022001c00b80090002004400b80eb000a00040038011073e003c01b80170a4e03b200bc00104921e6a008c001000e0d1c7de80030022005c58480eb16a1005e00383471f7a000c0088017008a01f4059401795e203ac59e4011800205bc64e400f820a000400a819e8013149c3ad4007800208ac7dc800b07660004115800b04910016293876a8007353c05f40018002001400340018002000c01a8233018a001600280010112036c00182cb00de2fe2002c001000a116451b808900063db428f810c800b000424f90d701120014045825702a90016000849f21ae001415c82af00120a2c044801102aa0d0417f81371cd6003a008c0090516001415c8003067a0bda004c001093e435c044829d0012201c2478778801f000c0f940098002127c04482e6800b000424f90d7011237dc1448e35005e0a54002809b04aa06940c2880702a900166fb802f093e06f477583408003003c000828d0512001424c8010800f000c0394005818a03ac0018bf901d6001c0658005002a03e40008e350512003c001808101320a8c597824b003a1ddc41e8051008e14f40454007800a03ac00a80f9000238d4144800f015a000c2908b5f00ba020404c82a31656092c00e877310720144023881f01150006000801901d6000c00381df000a02b4001801d0499000600c80eb00020092003c01901d600040018c39000a006c07c801904960064003805101d6000c85a4007800a006c004801900720af42c2800f092a02b4000800301d60a9404590b5000e02bc11c8cb907b6330c217837d081a152c00b80c7077e0d7406c808480130004004801f004e013c0378005015a000c5678ad1158a185c3aa4027803e0004002801b01f203ac01280eb000a000c12590b4803f000c00f80eb0896007c075800300d2018c045805103bd007e00080050012013c00f8009009e000402d8026803f007c0348052804b000c61c4001800600640758001014e2fe2000c0ad0036000c004800f090e41540198039092a0acc09584d1088200940b6802b067a09741dd843b03b60e547fb835f07ee000407340398006016400c4033866a0cdc15d82bd00fd00ae0018b8e804b003c243812b056612540128e5b08c205c42a38143072a1472013c00500de007e0568003159e2b1400e88188037005400cc0090189005e6d88ecc8013003c07d808900320a2c05482b9055e005c017857f06823a0400f800908f2003c01780a3011203ec074801b08d1006600c801f81120abc319800f002e00bc0518499090e308c00f401981120abc15c800f002e00bc2bf83410536003c07d80890ef1002604482af0c66003c00b802f0afe028c15c80fb093200640e68008803f00640cd801e804b02b400184f109a1007e0078487072a12e41fb84050155006e1f08083216100263198341001e00640cd801b09721de41fb84051e8a002200dc3f5080602aa00cc9a5080212fa00bc0f3001d004604f82951be1003e008800f01d6006403d8521002d003e01a800f00061a12008c01100330224007840a8023004407580c48023003c05680350006418459b8b39166a2c8c00c808b00222b1c1328015003e068c5f68e4707ae07ec544814101250066007803500062cd459180ad20c20d2400c882d00a21d9c00f8ac7004e022400d859f167a298c4a481bb1c7a2cea00fc003006a)) (q (ReplayFast.packedGroup 4 0x1b847588c7b051e0a9488f8210800b000c0028f81002601b4000802e800b00047d240038002001484a800b00060024000806903a9002600080090226005400e81a28013000408980150346012c018835680070004004800b0226003c00d804b00060d5c08980150046012c23e800303d2044c00a8023099a467407c402392320004089804b000607b200dc001002f001484a400f8002001400d87d52129001600580170009001e07f803b00c62042002c00700360014004800f00461552012c5290a4e2f42011c0630046013404b400f801200ac0008023009a018c1944005800e0d940128005004e003a017c05f10b1009e83c802e801f006c0038027005e00040128051001e441c48c84c906ae00042948063072e1fb413a843521a6328a017c113002a1cd401540278002001c0138356805700041ab40278036001c012802700a21484031800110d5009e000805111022ee2012c00106f6000408980150a52149c0128a3718f60a940ea8113239201a45e89079138d009629485230d01007e03680651211001e00d8001099e24640038280803b09cc33d4007868e001a00dc0010421006618a80be802f002c00f8017099a006c00c84170042105423e801d02260054294806300da071c02388868033005c2648113003600648ab850d181a) (ReplayFast.packedGroup 3 0x3018a0004044867a800703ac00080170016000c002811300220004001800b000a00240078113009600640038371021e0094089804b0032005439a40078006002c7c08013000a00240898015009600640038f81002600340898015009600a401080190a52080400d873500c61f2463d870d0fda0a9443d401b8002044c025801906ad003e0078112801b044c1a2800d181e003e294802c8013002c0018005068a13340078113002a0fbc025801906ee14a400f40058016000c089804b003200540028a37001213341a2800fa28e056a004c0010f92451c1c68113002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25303 : (runProg 6 (evenMask 217) (s25303,get4 s25303 0) p25303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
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
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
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
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h89 h104 h122 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s25303 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6945 u125 125),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,Z7418,Z1105,Z1105⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z7850 u122 122) u125 125),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3719⟩,⟨⟨Z293,Z7032,Z293,Z293⟩,⟨Z1250,Z7529,Z1250,Z1250⟩,(R u113 Z2516 113),Z4921⟩,⟨⟨Z544,Z7146,Z544,Z544⟩,⟨(R u96 Z1548 96),Z7612,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2828,Z6721⟩,⟨⟨Z920,(R Z7292 u125 125),Z920,Z920⟩,⟨Z1821,(R Z7756 u122 122),Z1821,Z1821⟩,(R (R Z3259 u125 125) u128 128),Z6846⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6964,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R Z7452 u125 125),Z1141,Z1141⟩,Z2156,Z3821⟩,⟨⟨Z343,(R Z7067 u125 125),Z343,Z343⟩,⟨Z1350,Z7547,Z1350,Z1350⟩,(R u113 Z2615 113),Z5202⟩,⟨⟨Z593,(R Z7167 u122 122),Z593,Z593⟩,⟨(R u96 Z1601 96),(R Z7632 u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u57 (R u49 Z2898 49) 57),Z6756⟩,⟨⟨Z979,Z7335,Z979,Z979⟩,⟨Z1899,(R Z7779 u122 122),Z1899,Z1899⟩,Z3399,(R Z6871 u122 122)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6993,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1178,(R Z7478 u125 125),Z1178,Z1178⟩,Z2230,Z4100⟩,⟨⟨(R u104 Z386 104),Z7089,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u89 Z1401 89),(R (R Z7565 u122 122) u125 125),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2679,Z5381⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7220,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7660,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u57 Z3015 57),Z6794⟩,⟨⟨Z1018,Z7371,Z1018,Z1018⟩,⟨Z1956,(R Z7809 u122 122),Z1956,Z1956⟩,Z3495,Z6894⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z7014,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1198,Z7502,Z1198,Z1198⟩,Z2339,Z4648⟩,⟨⟨Z503,Z7110,Z503,Z503⟩,⟨(R u96 Z1452 96),Z7593,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2757 u50 50) u53 53),Z5717⟩,⟨⟨Z748,(R Z7264 u125 125),Z748,Z748⟩,⟨Z1762,Z7680,Z1762,Z1762⟩,(R (R (R Z3101 u108 108) u122 122) u128 128),Z6816⟩,⟨⟨Z1040,(R (R Z7396 u122 122) u125 125),Z1040,Z1040⟩,⟨(R u104 Z2007 104),(R Z7827 u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3619,Z6918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z6950,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1122,Z7424,Z1122,Z1122⟩,(R u57 Z2086 57),Z3758⟩,⟨⟨(R Z297 u69 69),(R Z7036 u125 125),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7534,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u113 Z2552 113),Z4940⟩,⟨⟨Z548,(R Z7151 u125 125),Z548,Z548⟩,⟨(R u96 Z1558 96),Z7616,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2836,Z6726⟩,⟨⟨(R Z930 u81 81),(R Z7306 u125 125),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u104 Z1845 104),(R Z7763 u122 122),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u48 (R u32 Z3274 32) 48),(R Z6855 u125 125)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6970 u125 125),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,(R Z7458 u122 122),Z1145,Z1145⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3847⟩,⟨⟨(R Z348 u69 69),Z7072,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1377,(R Z7551 u125 125),Z1377,Z1377⟩,Z2628,Z5248⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z7172 u125 125),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u96 Z1605 96),Z7648,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u57 (R u49 Z2910 49) 57),Z6767⟩,⟨⟨(R Z986 u81 81),(R Z7340 u122 122),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1920 u69 69),(R Z7786 u125 125),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z3420,(R Z6877 u125 125)⟩⟩,⟨⟨⟨Z179,(R Z6998 u122 122),Z179,Z179⟩,⟨Z1185,Z7484,Z1185,Z1185⟩,(R (R Z2237 u108 108) u111 111),Z4392⟩,⟨⟨(R u104 Z395 104),Z7093,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1405,Z7570,Z1405,Z1405⟩,(R u113 Z2714 113),Z5479⟩,⟨⟨Z702,Z7229,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7665,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3044,Z6800⟩,⟨⟨Z1023,Z7378,Z1023,Z1023⟩,⟨(R u104 Z1966 104),Z7813,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3501,Z6899⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z7018,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1209 32),Z7506,(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z4676⟩,⟨⟨(R Z507 u73 73),(R Z7115 u122 122),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1466,Z7597,Z1466,Z1466⟩,Z2783,(R Z6165 u125 125)⟩,⟨⟨Z767,Z7273,Z767,Z767⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7684 u125 125),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u57 Z3117 57),Z6821⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z7402,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2015,(R (R Z7831 u122 122) u125 125),Z2015,Z2015⟩,Z3635,Z6927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6955,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z7429,Z1127,Z1127⟩,(R (R Z2135 u73 73) u121 121),Z3763⟩,⟨⟨Z308,(R Z7050 u122 122),Z308,Z308⟩,⟨Z1327,(R Z7538 u125 125),Z1327,Z1327⟩,(R Z2574 u122 122),Z4971⟩,⟨⟨(R Z559 u73 73),(R Z7155 u122 122),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1572,(R Z7622 u125 125),Z1572,Z1572⟩,Z2840,Z6734⟩,⟨⟨(R Z934 u81 81),Z7323,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u104 Z1851 104),(R Z7768 u125 125),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3337,(R Z6862 u125 125)⟩⟩,⟨⟨⟨Z139,Z6975,Z139,Z139⟩,⟨Z1160,(R Z7467 u125 125),Z1160,Z1160⟩,Z2198,Z3864⟩,⟨⟨Z353,Z7080,Z353,Z353⟩,⟨(R u89 Z1389 89),(R Z7556 u125 125),(R u89 Z1389 89),(R u89 Z1389 89)⟩,Z2668,Z5312⟩,⟨⟨Z618,(R Z7199 u122 122),Z618,Z618⟩,⟨Z1624,Z7652,Z1624,Z1624⟩,(R u57 Z2952 57),(R Z6778 u125 125)⟩,⟨⟨Z991,Z7355,Z991,Z991⟩,⟨Z1930,(R Z7796 u125 125),Z1930,Z1930⟩,Z3428,(R (R Z6882 u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z7004,Z188,Z188⟩,⟨Z1189,(R Z7488 u125 125),Z1189,Z1189⟩,(R u48 Z2243 48),Z4492⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z7099,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z7574,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2731 u125 125),Z5542⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z7235 u122 122),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7671,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z3049 u121 121),Z6804⟩,⟨⟨Z1028,(R Z7382 u125 125),Z1028,Z1028⟩,⟨Z1988,(R Z7817 u125 125),Z1988,Z1988⟩,Z3521,Z6904⟩⟩,⟨⟨⟨Z247,Z7022,Z247,Z247⟩,⟨(R u96 Z1232 96),Z7510,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2409 48),Z4744⟩,⟨⟨Z518,Z7133,Z518,Z518⟩,⟨(R u89 Z1503 89),Z7603,(R u89 Z1503 89),(R u89 Z1503 89)⟩,Z2796,(R Z6399 u125 125)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z7280 u122 122),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1796,Z7733,Z1796,Z1796⟩,Z3176,Z6825⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7408 u122 122),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z2029 u111 111),(R Z7836 u125 125),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3642,Z6933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6959,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1133,(R Z7433 u125 125),Z1133,Z1133⟩,Z2146,Z3799⟩,⟨⟨(R u5 Z315 5),Z7056,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u89 Z1338 89),(R Z7543 u122 122),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u113 Z2605 113),Z5035⟩,⟨⟨(R Z564 u73 73),Z7161,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1581 32),Z7628,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u104 Z2876 104),Z6742⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7330,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1860,(R Z7773 u122 122),Z1860,Z1860⟩,Z3357,(R Z6866 u122 122)⟩⟩,⟨⟨⟨Z160,(R Z6979 u122 122),Z160,Z160⟩,⟨Z1167,(R Z7473 u125 125),Z1167,Z1167⟩,Z2207,Z3881⟩,⟨⟨(R Z378 u40 40),Z7085,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u89 Z1397 89),(R Z7561 u122 122),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2675,Z5339⟩,⟨⟨Z654,Z7213,Z654,Z654⟩,⟨(R u96 Z1645 96),Z7656,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2972 u50 50),Z6787⟩,⟨⟨Z999,Z7363,Z999,Z999⟩,⟨Z1943,(R Z7802 u125 125),Z1943,Z1943⟩,Z3488,Z6888⟩⟩,⟨⟨⟨Z192,Z7009,Z192,Z192⟩,⟨Z1194,Z7494,Z1194,Z1194⟩,Z2312,Z4576⟩,⟨⟨Z498,Z7105,Z498,Z498⟩,⟨(R u96 Z1445 96),Z7589,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2750,Z5564⟩,⟨⟨Z724,Z7250,Z724,Z724⟩,⟨Z1758,(R Z7675 u122 122),Z1758,Z1758⟩,Z3077,Z6810⟩,⟨⟨Z1034,(R Z7389 u122 122),Z1034,Z1034⟩,⟨Z1994,Z7823,Z1994,Z1994⟩,Z3577,Z6912⟩⟩,⟨⟨⟨Z284,(R Z7028 u122 122),Z284,Z284⟩,⟨(R u96 Z1241 96),Z7525,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2507 113),Z4799⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7138,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1519,Z7608,Z1519,Z1519⟩,(R (R Z2810 u51 51) u53 53),Z6716⟩,⟨⟨Z883,(R Z7287 u122 122),Z883,Z883⟩,⟨Z1815,Z7750,Z1815,Z1815⟩,Z3222,Z6840⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z7413,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z7846 u122 122),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3649,Z6940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z6946,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z7420 u122 122),Z1108,Z1108⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z7851 u125 125),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3722⟩,⟨⟨(R Z294 u69 69),(R Z7033 u125 125),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1281 89),(R Z7530 u125 125),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z4923⟩,⟨⟨Z545,Z7147,Z545,Z545⟩,⟨(R u96 Z1549 96),Z7613,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2829,Z6722⟩,⟨⟨Z923,Z7295,Z923,Z923⟩,⟨Z1822,(R Z7758 u125 125),Z1822,Z1822⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z6847 u125 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6965,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z7453,Z1142,Z1142⟩,Z2159,Z3823⟩,⟨⟨Z344,Z7068,Z344,Z344⟩,⟨(R Z1359 u122 122),Z7548,(R Z1359 u122 122),(R Z1359 u122 122)⟩,(R u113 Z2616 113),Z5225⟩,⟨⟨Z594,(R Z7169 u125 125),Z594,Z594⟩,⟨(R u96 Z1602 96),Z7643,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u57 (R u49 Z2901 49) 57),(R Z6761 u122 122)⟩,⟨⟨(R Z983 u81 81),Z7336,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1900,Z7780,Z1900,Z1900⟩,Z3413,(R Z6873 u125 125)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6994,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1180,(R Z7480 u122 122),Z1180,Z1180⟩,Z2231,Z4216⟩,⟨⟨(R u104 Z389 104),Z7090,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u89 Z1402 89),(R Z7566 u125 125),(R u89 Z1402 89),(R u89 Z1402 89)⟩,Z2680,Z5395⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7224 u122 122),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7661,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3018,Z6796⟩,⟨⟨Z1019,(R Z7374 u122 122),Z1019,Z1019⟩,⟨Z1957,Z7810,Z1957,Z1957⟩,Z3496,Z6895⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z7015 u125 125),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1199,Z7503,Z1199,Z1199⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z4652⟩,⟨⟨Z504,Z7111,Z504,Z504⟩,⟨(R u96 Z1456 96),(R Z7594 u122 122),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2759 u50 50) u53 53),Z5765⟩,⟨⟨Z761,(R Z7269 u122 122),Z761,Z761⟩,⟨Z1763,(R Z7681 u125 125),Z1763,Z1763⟩,(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z6817 u125 125)⟩,⟨⟨Z1041,(R Z7397 u125 125),Z1041,Z1041⟩,⟨(R u104 Z2009 104),Z7828,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3620,Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6951,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1124,Z7425,Z1124,Z1124⟩,Z2110,Z3760⟩,⟨⟨(R Z298 u69 69),Z7041,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z7535,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u113 Z2554 113),Z4942⟩,⟨⟨Z555,Z7152,Z555,Z555⟩,⟨(R u96 Z1559 96),(R Z7617 u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2837,(R Z6728 u122 122)⟩,⟨⟨(R Z931 u81 81),Z7316,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1847,(R Z7765 u125 125),Z1847,Z1847⟩,(R u48 (R u32 Z3283 32) 48),Z6857⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6972,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z7459,Z1146,Z1146⟩,(R (R Z2187 u110 110) u122 122),Z3854⟩,⟨⟨(R Z349 u69 69),Z7075,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1380,Z7553,Z1380,Z1380⟩,Z2646,Z5269⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z7185 u122 122),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u96 Z1606 96),(R Z7649 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u57 Z2947 57),Z6771⟩,⟨⟨(R Z988 u81 81),Z7341,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1922 u69 69),(R Z7788 u122 122),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z3422,Z6879⟩⟩,⟨⟨⟨Z182,Z6999,Z182,Z182⟩,⟨Z1186,(R Z7485 u125 125),Z1186,Z1186⟩,(R (R Z2238 u108 108) u111 111),Z4396⟩,⟨⟨Z459,(R Z7094 u125 125),Z459,Z459⟩,⟨Z1406,Z7571,Z1406,Z1406⟩,(R u113 Z2719 113),Z5480⟩,⟨⟨Z703,Z7231,Z703,Z703⟩,⟨Z1712,(R Z7666 u125 125),Z1712,Z1712⟩,(R Z3046 u121 121),Z6801⟩,⟨⟨Z1024,Z7379,Z1024,Z1024⟩,⟨Z1969,(R Z7814 u125 125),Z1969,Z1969⟩,Z3503,(R Z6900 u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z7019 u122 122),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1215 32),Z7507,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2347 u111 111) u125 125),Z4734⟩,⟨⟨(R Z509 u73 73),Z7116,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1497 89),Z7598,(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2784,(R Z6167 u125 125)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7274,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7685 u122 122),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u57 Z3118 57),Z6822⟩,⟨⟨Z1070,Z7404,Z1070,Z1070⟩,⟨Z2016,(R Z7832 u125 125),Z2016,Z2016⟩,Z3637,(R Z6929 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z6956 u122 122),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z7430,Z1128,Z1128⟩,Z2136,Z3764⟩,⟨⟨Z309,(R Z7052 u125 125),Z309,Z309⟩,⟨(R Z1330 u25 25),Z7539,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u113 Z2602 113),Z5004⟩,⟨⟨(R Z560 u73 73),Z7156,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1574 32),(R Z7624 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2841,Z6736⟩,⟨⟨Z936,Z7324,Z936,Z936⟩,⟨Z1854,Z7769,Z1854,Z1854⟩,Z3339,Z6863⟩⟩,⟨⟨⟨Z141,Z6976,Z141,Z141⟩,⟨Z1161,Z7468,Z1161,Z1161⟩,Z2203,Z3866⟩,⟨⟨Z354,(R Z7081 u125 125),Z354,Z354⟩,⟨(R u89 Z1390 89),(R Z7558 u122 122),(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2669,Z5313⟩,⟨⟨(R u5 Z620 5),Z7200,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u32 Z1642 32),Z7653,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u57 Z2953 57),Z6779⟩,⟨⟨Z992,(R Z7359 u122 122),Z992,Z992⟩,⟨Z1931,Z7797,Z1931,Z1931⟩,Z3430,(R Z6883 u125 125)⟩⟩,⟨⟨⟨Z189,(R Z7006 u122 122),Z189,Z189⟩,⟨Z1190,Z7489,Z1190,Z1190⟩,(R u48 Z2249 48),Z4516⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7100,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),(R Z7575 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2734,Z5543⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z7236,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7672 u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R Z3051 u121 121),(R Z6805 u125 125)⟩,⟨⟨Z1029,(R Z7385 u122 122),Z1029,Z1029⟩,⟨Z1989,Z7818,Z1989,Z1989⟩,Z3524,Z6907⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z7024 u122 122),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1235 96),(R Z7511 u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2411 48),Z4774⟩,⟨⟨Z519,(R Z7134 u122 122),Z519,Z519⟩,⟨(R u89 Z1504 89),(R Z7604 u125 125),(R u89 Z1504 89),(R u89 Z1504 89)⟩,Z2797,(R Z6643 u122 122)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7282 u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1812,(R Z7745 u122 122),Z1812,Z1812⟩,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R Z6826 u122 122)⟩,⟨⟨(R Z1090 u81 81),Z7409,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R (R Z7841 u122 122) u125 125),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3644,Z6934⟩⟩⟩,⟨⟨⟨⟨Z87,Z6961,Z87,Z87⟩,⟨Z1137,Z7444,Z1137,Z1137⟩,Z2150,Z3800⟩,⟨⟨(R u5 Z316 5),Z7060,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u89 Z1339 89),Z7544,(R u89 Z1339 89),(R u89 Z1339 89)⟩,(R u113 Z2612 113),Z5078⟩,⟨⟨Z565,(R Z7162 u125 125),Z565,Z565⟩,⟨(R u32 Z1582 32),(R Z7629 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u104 Z2878 104),(R Z6745 u122 122)⟩,⟨⟨Z967,(R Z7331 u125 125),Z967,Z967⟩,⟨(R u104 Z1863 104),Z7774,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3359,Z6867⟩⟩,⟨⟨⟨Z161,Z6980,Z161,Z161⟩,⟨Z1173,Z7474,Z1173,Z1173⟩,Z2209,Z4012⟩,⟨⟨Z380,Z7086,Z380,Z380⟩,⟨(R u89 Z1398 89),Z7562,(R u89 Z1398 89),(R u89 Z1398 89)⟩,Z2676,Z5357⟩,⟨⟨Z660,(R Z7214 u125 125),Z660,Z660⟩,⟨(R u96 Z1648 96),(R Z7657 u122 122),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2999,(R Z6790 u122 122)⟩,⟨⟨Z1005,(R Z7367 u122 122),Z1005,Z1005⟩,⟨(R u104 Z1951 104),(R Z7805 u122 122),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3489,Z6889⟩⟩,⟨⟨⟨Z193,Z7010,Z193,Z193⟩,⟨Z1195,(R Z7498 u122 122),Z1195,Z1195⟩,Z2313,Z4588⟩,⟨⟨Z500,(R Z7106 u125 125),Z500,Z500⟩,⟨(R u96 Z1446 96),Z7590,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2754,Z5565⟩,⟨⟨Z735,(R Z7254 u122 122),Z735,Z735⟩,⟨Z1759,Z7676,Z1759,Z1759⟩,Z3087,Z6811⟩,⟨⟨Z1036,Z7393,Z1036,Z1036⟩,⟨Z1996,(R Z7824 u122 122),Z1996,Z1996⟩,Z3579,(R Z6914 u122 122)⟩⟩,⟨⟨⟨Z287,Z7029,Z287,Z287⟩,⟨(R u96 Z1242 96),Z7526,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2509 113),Z4816⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7142 u122 122),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),(R Z7609 u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R Z2813 u51 51) u53 53),Z6717⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7289 u125 125),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1817,(R Z7751 u122 122),Z1817,Z1817⟩,Z3234,Z6841⟩,⟨⟨Z1095,Z7414,Z1095,Z1095⟩,⟨(R u112 (R u104 Z2067 104) 112),(R (R Z7847 u122 122) u125 125),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3651,Z6941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z6947,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1113,Z7421,Z1113,Z1113⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7852 u122 122) u125 125),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3724⟩,⟨⟨(R Z295 u69 69),(R Z7034 u122 122),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7532,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u113 Z2549 113),Z4929⟩,⟨⟨Z546,(R Z7149 u122 122),Z546,Z546⟩,⟨(R u96 Z1556 96),Z7614,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2834,Z6724⟩,⟨⟨Z924,(R Z7304 u122 122),Z924,Z924⟩,⟨Z1828,(R Z7760 u122 122),Z1828,Z1828⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),Z6848⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6968 u122 122),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z7454,Z1143,Z1143⟩,Z2171,Z3824⟩,⟨⟨Z346,Z7069,Z346,Z346⟩,⟨Z1360,(R Z7549 u122 122),Z1360,Z1360⟩,(R u113 Z2617 113),Z5226⟩,⟨⟨Z599,(R Z7170 u122 122),Z599,Z599⟩,⟨(R u96 Z1603 96),Z7644,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u57 (R u49 Z2904 49) 57),(R Z6763 u125 125)⟩,⟨⟨(R Z984 u81 81),Z7337,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1905,(R Z7781 u125 125),Z1905,Z1905⟩,Z3417,(R Z6875 u122 122)⟩⟩,⟨⟨⟨Z175,Z6995,Z175,Z175⟩,⟨Z1181,(R Z7482 u125 125),Z1181,Z1181⟩,Z2235,Z4232⟩,⟨⟨Z391,Z7091,Z391,Z391⟩,⟨Z1403,Z7568,Z1403,Z1403⟩,(R u113 Z2708 113),Z5401⟩,⟨⟨Z676,(R Z7226 u125 125),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7663,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3031,Z6797⟩,⟨⟨Z1021,Z7375,Z1021,Z1021⟩,⟨Z1960,(R Z7811 u125 125),Z1960,Z1960⟩,Z3498,Z6896⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z7016,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1200,Z7504,Z1200,Z1200⟩,(R (R Z2343 u110 110) u111 111),Z4656⟩,⟨⟨Z505,Z7112,Z505,Z505⟩,⟨(R u96 Z1457 96),Z7595,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2781,Z5795⟩,⟨⟨Z762,Z7270,Z762,Z762⟩,⟨Z1765,(R Z7682 u122 122),Z1765,Z1765⟩,(R u57 Z3106 57),Z6819⟩,⟨⟨Z1042,Z7399,Z1042,Z1042⟩,⟨(R u104 Z2010 104),(R Z7829 u125 125),(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3632,Z6922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6952,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1125,Z7427,Z1125,Z1125⟩,(R (R Z2133 u73 73) u121 121),Z3761⟩,⟨⟨Z300,Z7046,Z300,Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z7536 u122 122),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u113 Z2555 113),Z4946⟩,⟨⟨Z556,Z7153,Z556,Z556⟩,⟨(R u96 Z1560 96),Z7618,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2838,(R Z6730 u125 125)⟩,⟨⟨(R Z932 u81 81),Z7318,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1848,(R Z7766 u122 122),Z1848,Z1848⟩,Z3328,(R Z6860 u122 122)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6973,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,(R Z7460 u125 125),Z1147,Z1147⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3861⟩,⟨⟨(R Z350 u69 69),Z7077,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1383 u25 25),(R Z7554 u122 122),(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R (R Z2651 u50 50) u51 51),Z5271⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7188,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u96 Z1607 96),Z7650,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u57 Z2949 57),(R Z6776 u122 122)⟩,⟨⟨Z989,(R Z7342 u125 125),Z989,Z989⟩,⟨(R Z1923 u69 69),(R Z7794 u122 122),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z3424,(R Z6880 u125 125)⟩⟩,⟨⟨⟨Z184,(R Z7000 u125 125),Z184,Z184⟩,⟨Z1187,(R Z7486 u122 122),Z1187,Z1187⟩,(R (R Z2240 u108 108) u111 111),Z4400⟩,⟨⟨Z475,Z7095,Z475,Z475⟩,⟨Z1411,Z7572,Z1411,Z1411⟩,(R u113 Z2720 113),Z5486⟩,⟨⟨Z705,Z7232,Z705,Z705⟩,⟨Z1723,Z7667,Z1723,Z1723⟩,(R Z3047 u121 121),Z6802⟩,⟨⟨Z1025,(R Z7380 u122 122),Z1025,Z1025⟩,⟨(R Z1975 u110 110),(R Z7815 u122 122),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3505,Z6902⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z7020,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1221 32),Z7508,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2359 48),Z4737⟩,⟨⟨(R Z510 u73 73),(R Z7117 u125 125),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1498 89),Z7601,(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2786,Z6267⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7275 u122 122),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7686 u122 122) u125 125),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z3163,Z6823⟩,⟨⟨Z1077,Z7405,Z1077,Z1077⟩,⟨Z2019,(R Z7834 u122 122),Z2019,Z2019⟩,Z3639,(R Z6931 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z6957,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z7431 u122 122),Z1129,Z1129⟩,Z2144,Z3793⟩,⟨⟨Z310,Z7053,Z310,Z310⟩,⟨(R u89 Z1335 89),Z7541,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u113 Z2603 113),Z5014⟩,⟨⟨(R Z561 u73 73),(R Z7157 u125 125),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1575 32),(R Z7626 u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u104 Z2869 104),Z6740⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7325,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u104 Z1856 104),Z7771,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3351,Z6864⟩⟩,⟨⟨⟨Z158,Z6977,Z158,Z158⟩,⟨Z1164,(R Z7471 u122 122),Z1164,Z1164⟩,Z2204,Z3868⟩,⟨⟨Z374,Z7082,Z374,Z374⟩,⟨Z1394,Z7559,Z1394,Z1394⟩,Z2672,Z5330⟩,⟨⟨Z647,(R Z7201 u125 125),Z647,Z647⟩,⟨(R u96 Z1643 96),Z7654,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u57 Z2956 57),Z6781⟩,⟨⟨Z993,(R Z7361 u125 125),Z993,Z993⟩,⟨Z1934,(R Z7800 u122 122),Z1934,Z1934⟩,Z3434,Z6886⟩⟩,⟨⟨⟨Z190,Z7007,Z190,Z190⟩,⟨Z1192,Z7491,Z1192,Z1192⟩,(R u48 Z2255 48),Z4528⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7101,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z7576,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2748,Z5557⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7237 u125 125),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1752,Z7673,Z1752,Z1752⟩,Z3052,Z6806⟩,⟨⟨Z1030,Z7386,Z1030,Z1030⟩,⟨Z1990,(R Z7820 u122 122),Z1990,Z1990⟩,Z3536,Z6909⟩⟩,⟨⟨⟨(R u5 Z250 5),Z7025,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R u96 Z1236 96),Z7522,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 (R Z2471 u40 40) 48),Z4782⟩,⟨⟨Z522,(R Z7136 u125 125),Z522,Z522⟩,⟨(R u89 Z1509 89),Z7605,(R u89 Z1509 89),(R u89 Z1509 89)⟩,Z2807,Z6713⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7284 u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1813,Z7746,Z1813,Z1813⟩,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),Z6827⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7410 u125 125),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z7842 u125 125),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3645,Z6936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z6962,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1138,(R Z7450 u122 122),Z1138,Z1138⟩,Z2153,Z3813⟩,⟨⟨Z320,Z7061,Z320,Z320⟩,⟨(R u89 Z1341 89),(R Z7545 u125 125),(R u89 Z1341 89),(R u89 Z1341 89)⟩,(R u113 Z2613 113),Z5196⟩,⟨⟨Z567,(R Z7164 u122 122),Z567,Z567⟩,⟨(R u96 Z1599 96),(R Z7630 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u104 Z2885 104),(R Z6747 u125 125)⟩,⟨⟨Z970,Z7333,Z970,Z970⟩,⟨(R Z1868 u108 108),(R Z7775 u125 125),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3392,(R Z6868 u125 125)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6981 u125 125),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1175,(R Z7476 u122 122),Z1175,Z1175⟩,Z2212,Z4028⟩,⟨⟨Z382,Z7087,Z382,Z382⟩,⟨(R u89 Z1399 89),(R Z7563 u125 125),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2677,Z5378⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7217,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z7658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 Z3000 57),Z6791⟩,⟨⟨Z1016,Z7368,Z1016,Z1016⟩,⟨(R u104 Z1953 104),Z7806,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3491,Z6891⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z7011,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1196,Z7499,Z1196,Z1196⟩,Z2314,Z4600⟩,⟨⟨Z501,Z7108,Z501,Z501⟩,⟨(R u96 Z1450 96),Z7591,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2755 u50 50) u53 53),Z5579⟩,⟨⟨Z736,(R Z7256 u125 125),Z736,Z736⟩,⟨Z1760,(R Z7677 u125 125),Z1760,Z1760⟩,(R (R (R Z3099 u108 108) u122 122) u128 128),Z6814⟩,⟨⟨Z1038,(R Z7394 u125 125),Z1038,Z1038⟩,⟨(R u104 Z2004 104),Z7825,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3613,(R Z6916 u125 125)⟩⟩,⟨⟨⟨Z289,(R Z7030 u125 125),Z289,Z289⟩,⟨(R u96 Z1244 96),Z7527,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u113 Z2511 113),Z4860⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7144 u125 125),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z7610,(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2817,Z6718⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7290 u122 122),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z7752,Z1818,Z1818⟩,Z3255,Z6842⟩,⟨⟨Z1101,Z7415,Z1101,Z1101⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z7848 u125 125),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3713,(R Z6943 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z6949,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z7422 u125 125),Z1114,Z1114⟩,Z2083,Z3756⟩,⟨⟨(R Z296 u69 69),(R (R Z7035 u122 122) u125 125),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z7533,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u113 Z2551 113),Z4938⟩,⟨⟨Z547,Z7150,Z547,Z547⟩,⟨(R u96 Z1557 96),(R Z7615 u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2835,Z6725⟩,⟨⟨Z926,Z7305,Z926,Z926⟩,⟨Z1834,(R Z7762 u125 125),Z1834,Z1834⟩,(R (R Z3262 u111 111) u128 128),(R Z6853 u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6969,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,Z7455,Z1144,Z1144⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3842⟩,⟨⟨(R Z347 u69 69),Z7070,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1368,Z7550,Z1368,Z1368⟩,Z2626,Z5227⟩,⟨⟨Z605,(R (R Z7171 u122 122) u125 125),Z605,Z605⟩,⟨(R u96 Z1604 96),Z7646,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u57 (R u49 Z2907 49) 57),Z6765⟩,⟨⟨(R Z985 u81 81),Z7339,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1919 u69 69),(R Z7784 u122 122),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3418,Z6876⟩⟩,⟨⟨⟨Z176,Z6996,Z176,Z176⟩,⟨Z1184,(R Z7483 u122 122),Z1184,Z1184⟩,(R (R Z2236 u108 108) u111 111),Z4344⟩,⟨⟨(R u104 Z392 104),(R Z7092 u122 122),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1404,Z7569,Z1404,Z1404⟩,(R u113 Z2713 113),Z5413⟩,⟨⟨Z678,Z7228,Z678,Z678⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7664 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3035,Z6799⟩,⟨⟨Z1022,(R Z7376 u125 125),Z1022,Z1022⟩,⟨(R u104 Z1963 104),(R Z7812 u122 122),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3500,(R Z6898 u122 122)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z7017,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1203 32),Z7505,(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z4664⟩,⟨⟨(R Z506 u73 73),Z7113,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1458 96),(R Z7596 u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2782,Z6143⟩,⟨⟨Z764,(R Z7271 u125 125),Z764,Z764⟩,⟨Z1770,Z7683,Z1770,Z1770⟩,Z3109,Z6820⟩,⟨⟨(R u5 Z1045 5),Z7401,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u104 Z2013 104),(R Z7830 u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3633,Z6925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6953,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1126,Z7428,Z1126,Z1126⟩,(R (R Z2134 u73 73) u121 121),Z3762⟩,⟨⟨(R u5 Z304 5),Z7047,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1307,Z7537,Z1307,Z1307⟩,(R u113 Z2558 113),Z4969⟩,⟨⟨Z557,Z7154,Z557,Z557⟩,⟨(R u96 Z1561 96),(R Z7620 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2839,Z6733⟩,⟨⟨(R Z933 u81 81),(R Z7319 u125 125),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u104 Z1850 104),(R (R Z7767 u122 122) u125 125),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z3335,Z6861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6974,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z7465 u122 122),Z1148,Z1148⟩,Z2189,Z3863⟩,⟨⟨(R Z352 u69 69),(R Z7079 u122 122),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1388 89),Z7555,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R (R Z2652 u50 50) u51 51),Z5287⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7196,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u96 Z1608 96),(R Z7651 u125 125),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u57 Z2950 57),Z6777⟩,⟨⟨Z990,Z7354,Z990,Z990⟩,⟨Z1924,(R (R Z7795 u122 122) u125 125),Z1924,Z1924⟩,Z3427,(R Z6881 u122 122)⟩⟩,⟨⟨⟨Z185,Z7002,Z185,Z185⟩,⟨Z1188,(R (R Z7487 u122 122) u125 125),Z1188,Z1188⟩,(R Z2241 u111 111),Z4484⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z7097,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1419 32),Z7573,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2726 113),Z5487⟩,⟨⟨Z714,Z7234,Z714,Z714⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7670 u122 122),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z3048 u121 121),(R Z6803 u122 122)⟩,⟨⟨Z1027,Z7381,Z1027,Z1027⟩,⟨Z1977,(R (R Z7816 u122 122) u125 125),Z1977,Z1977⟩,Z3506,Z6903⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z7021 u125 125),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1229 96),(R Z7509 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2406 48),Z4743⟩,⟨⟨Z512,Z7130,Z512,Z512⟩,⟨Z1500,(R Z7602 u122 122),Z1500,Z1500⟩,Z2787,(R Z6397 u125 125)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7277 u125 125),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7687 u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z3175,Z6824⟩,⟨⟨Z1083,Z7407,Z1083,Z1083⟩,⟨Z2022,Z7835,Z2022,Z2022⟩,Z3641,Z6932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z6958 u125 125),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,Z7432,Z1131,Z1131⟩,Z2145,Z3794⟩,⟨⟨(R u5 Z314 5),Z7055,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u89 Z1336 89),Z7542,(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u113 Z2604 113),Z5034⟩,⟨⟨(R Z562 u73 73),(R Z7160 u122 122),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1577 32),(R Z7627 u122 122),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u104 Z2872 104),Z6741⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7329 u122 122),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u104 Z1857 104),Z7772,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3352,Z6865⟩⟩,⟨⟨⟨Z159,Z6978,Z159,Z159⟩,⟨Z1166,Z7472,Z1166,Z1166⟩,Z2205,Z3880⟩,⟨⟨(R Z377 u40 40),Z7083,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1395,(R Z7560 u125 125),Z1395,Z1395⟩,Z2674,Z5337⟩,⟨⟨Z648,Z7211,Z648,Z648⟩,⟨(R u96 Z1644 96),Z7655,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2962,Z6784⟩,⟨⟨Z995,Z7362,Z995,Z995⟩,⟨Z1941,Z7801,Z1941,Z1941⟩,Z3464,Z6887⟩⟩,⟨⟨⟨Z191,(R Z7008 u125 125),Z191,Z191⟩,⟨Z1193,Z7492,Z1193,Z1193⟩,(R u48 Z2261 48),Z4568⟩,⟨⟨Z497,(R Z7104 u122 122),Z497,Z497⟩,⟨(R u96 Z1444 96),(R Z7577 u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2749,Z5558⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z7249,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1753,Z7674,Z1753,Z1753⟩,Z3054,Z6808⟩,⟨⟨Z1031,(R Z7387 u125 125),Z1031,Z1031⟩,⟨Z1993,(R Z7822 u125 125),Z1993,Z1993⟩,Z3569,Z6910⟩⟩,⟨⟨⟨(R u5 Z251 5),(R Z7026 u125 125),(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u96 Z1238 96),Z7524,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u113 Z2506 113),Z4785⟩,⟨⟨Z531,Z7137,Z531,Z531⟩,⟨(R Z1516 u125 125),Z7606,(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R (R Z2809 u51 51) u53 53),Z6715⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7286 u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1814,(R Z7747 u125 125),Z1814,Z1814⟩,(R (R (R Z3208 u110 110) u125 125) u128 128),(R Z6828 u125 125)⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z7411,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7845 u125 125),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3647,Z6939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z6963,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z7451,Z1140,Z1140⟩,Z2154,Z3820⟩,⟨⟨Z331,(R Z7065 u122 122),Z331,Z331⟩,⟨Z1347,Z7546,Z1347,Z1347⟩,(R u113 Z2614 113),Z5198⟩,⟨⟨Z590,(R Z7166 u125 125),Z590,Z590⟩,⟨(R u96 Z1600 96),(R (R Z7631 u122 122) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u57 (R u49 Z2895 49) 57),Z6752⟩,⟨⟨Z971,Z7334,Z971,Z971⟩,⟨Z1871,Z7778,Z1871,Z1871⟩,Z3395,Z6869⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z6992,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1177,Z7477,Z1177,Z1177⟩,Z2229,Z4096⟩,⟨⟨(R u104 Z383 104),Z7088,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u89 Z1400 89),(R Z7564 u122 122),(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2678,Z5380⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7219,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),(R Z7659 u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3009,(R Z6792 u125 125)⟩,⟨⟨Z1017,(R Z7369 u125 125),Z1017,Z1017⟩,⟨(R u104 Z1954 104),(R Z7807 u125 125),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3493,Z6893⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z7013 u122 122),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1197,(R Z7500 u125 125),Z1197,Z1197⟩,Z2315,Z4628⟩,⟨⟨Z502,Z7109,Z502,Z502⟩,⟨(R u96 Z1451 96),Z7592,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2756 u50 50) u53 53),Z5666⟩,⟨⟨Z737,(R Z7262 u122 122),Z737,Z737⟩,⟨Z1761,(R Z7679 u122 122),Z1761,Z1761⟩,(R (R Z3100 u122 122) u128 128),(R Z6815 u122 122)⟩,⟨⟨Z1039,(R Z7395 u122 122),Z1039,Z1039⟩,⟨(R u104 Z2006 104),(R Z7826 u125 125),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3616,Z6917⟩⟩,⟨⟨⟨Z291,(R Z7031 u122 122),Z291,Z291⟩,⟨(R u96 Z1245 96),(R Z7528 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u113 Z2513 113),Z4861⟩,⟨⟨Z543,Z7145,Z543,Z543⟩,⟨(R u96 Z1547 96),(R Z7611 u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2827,Z6719⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7291 u122 122) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1820,(R Z7753 u125 125),Z1820,Z1820⟩,(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z6845 u122 122)⟩,⟨⟨Z1102,Z7416,Z1102,Z1102⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z7849 u122 122),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3715,Z6944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25303 ok25303)
