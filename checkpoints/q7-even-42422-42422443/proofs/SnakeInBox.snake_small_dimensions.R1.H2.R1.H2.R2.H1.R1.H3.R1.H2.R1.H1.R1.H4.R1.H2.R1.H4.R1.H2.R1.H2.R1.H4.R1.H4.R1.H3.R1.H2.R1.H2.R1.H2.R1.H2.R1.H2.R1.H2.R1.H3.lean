import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s29802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 127558314983528) (lf 57349)) (node (lf 319523) (lf 981890282822516800) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 8265096193911231774748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314358828) (lf 9298122900026426048596) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033385995) (lf 3244397) (lf 1044916484390027284) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 9150269686876188377104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 9150539916047970631720) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114389) (lf 81370236092436) (lf 16712114389) (lf 16712114389))) (node (node (lf 83418980732527781374738436) (lf 878294296514854936) (lf 1098987168514752548) (lf 83418980732527781374738436)) (node (lf 1548467) (lf 8265096187314162008080) (lf 1548467) (lf 1548467)) (node (lf 50033349713947) (lf 9298122878036193493036) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889492573) (lf 860285396503117862) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698111123) (lf 878304193461829676) (lf 103360267632700) (lf 14698111123)) (node (lf 68723570860077) (lf 9150539907251877609496) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 123157785346106) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 115461539381316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3162443) (lf 74771757039624) (lf 1597575)) (node (lf 56628540203047) (lf 14631329882) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 7822194198753371848744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 9298167939321234718810) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119761) (lf 3375481) (lf 8560136008302017871892) (lf 11611119761)) (node (lf 3154468903) (lf 8264898028930557345808) (lf 3154468903) (lf 3154468903)) (node (lf 134154714497172) (lf 95669054717996) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577650871) (lf 945860935041040404) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822122132367603810436) (lf 1080971123154092056) (lf 127550597431332) (lf 7822122132367603810436)) (node (lf 12282388647) (lf 9150287705672744402968) (lf 12282388647) (lf 12282388647)) (node (lf 68725987057749) (lf 105564793733166) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468896956) (lf 105014501277734) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10537361557) (lf 1116987276527599660) (lf 972892974139195460) (lf 10537361557)) (node (lf 139100906021037) (lf 6715371533333206204444) (lf 139100906021037) (lf 139100906021037)) (node (lf 7986798663) (lf 8265069192104676802624) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 134155384815684) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3424599) (lf 846751501300236296) (lf 1105927)) (node (lf 22542605918217) (lf 981901280086278228) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033618231379) (lf 100066832859176) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 1004384089891045384) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 3539327) (lf 972868784883023908) (lf 11745222795)) (node (lf 4362461229) (lf 9297933711458680799248) (lf 4362461229) (lf 4362461229)) (node (lf 9076798002144061571222) (lf 9297978762848117375020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249018101) (lf 105014769303588) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253401) (lf 963859940924637212) (lf 8560262118987189125158) (lf 1253401)) (node (lf 1581209) (lf 8043555118842196099096) (lf 1581209) (lf 1581209)) (node (lf 12987084341976450695256) (lf 8043744282121173909550) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023647) (lf 1098971775352168490) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 1008913530592428078) (lf 1098993765584617546) (lf 1269911)) (node (lf 516143) (lf 7895981168451274506268) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 9298239982621621616704) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 127558314950730) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 1044909887320571912) (lf 22541666230281)) (node (lf 32438613270539) (lf 1117015865977405536) (lf 32438613270539) (lf 32438613270539)) (node (lf 8929188018558074372242) (lf 8265006128515753967656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867109) (lf 1004411577682149384) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 837748699420712976) (lf 972880879511109668) (lf 5570207763)) (node (lf 7583834153) (lf 7600896307069098344464) (lf 7583834153) (lf 7583834153)) (node (lf 123709622509781) (lf 116559775957036) (lf 123709622509781) (lf 123709622509781)) (node (lf 8255135803) (lf 118753631862820) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307817394313) (lf 878307491728326696) (lf 1098971775352143914) (lf 119307817394313)) (node (lf 94905178124558541550665754) (lf 9297996766251510611992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 8043645207327418089526) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 891816086688284732) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 864793393975787578) (lf 6509830169) (lf 6509830169)) (node (lf 1459221260487139394) (lf 7084387479601361141788) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925227) (lf 123159932829786) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 122610042765400) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 134155384815724) (lf 90119)) (node (lf 1400995) (lf 1080971125838446656) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 9150566931048665137180) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 9150593983432754987092) (lf 7584210991) (lf 7584210991))) (node (node (lf 1400971) (lf 3285391) (lf 747678906970325012) (lf 1400971)) (node (lf 7315234859) (lf 6420169578360718196752) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045637) (lf 8265123222106065813544) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 1004393986301149204) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046451145187332) (lf 878301993096364056) (lf 134148203823140) (lf 10182981046451145187332)) (node (lf 16443220147) (lf 8855401004873196158992) (lf 16443220147) (lf 16443220147)) (node (lf 104576584825608357357895706) (lf 9150593961442522431532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 91265841004582) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 13087637548) (lf 972880880853516348) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 9150548914451132366872) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 9298113878533520130106) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 122610042732612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3342667) (lf 1044909887320260616) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 16644333688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1843407) (lf 9150359772062875484200) (lf 1843407) (lf 1843407)) (node (lf 70926084186217) (lf 9298276029010826690656) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1286277) (lf 3539321) (lf 81370035027988) (lf 1286277)) (node (lf 61026049810471) (lf 6420241635954756255760) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106488855) (lf 8855220876281263800364) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077785) (lf 105013293318164) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3691192343) (lf 878294296783290396) (lf 846767995585265702) (lf 3691192343)) (node (lf 16577388711) (lf 6862945483724127797272) (lf 16577388711) (lf 16577388711)) (node (lf 12839492374438441861204) (lf 8855301942174068244526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974959) (lf 1044957720237375526) (lf 974959) (lf 974959))) (node (node (lf 12684861589) (lf 878301994572759086) (lf 118753430536260) (lf 12684861589)) (node (lf 16980123837) (lf 7822176177757792567324) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 8855392024062220468288) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 972886377539240006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 846751503984590856) (lf 2617368583)) (node (lf 57727112241161) (lf 1135023667417153620) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 9150404808059149271080) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577896691) (lf 860278797419986952) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 117658683621443) (lf 1098969576328445988) (lf 13892968591)) (node (lf 3154452497) (lf 7822203192758487072784) (lf 3154452497) (lf 3154452497)) (node (lf 53332287348821) (lf 8855274919476792344620) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 122608163455012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573015638421454868) (lf 1080953531236483100) (lf 1044926380263669798) (lf 10330573015638421454868)) (node (lf 2039961) (lf 9297933715856727310360) (lf 2039961) (lf 2039961)) (node (lf 12987084341976450662432) (lf 9298140893534214635566) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1827007) (lf 122607492431922) (lf 1827007) (lf 1827007))) (node (node (lf 1237135) (lf 1135002774548742190) (lf 1098993765584699474) (lf 1237135)) (node (lf 1564847) (lf 9150359765465805717532) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 119860592590926) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 134155384815690) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061028098951421958) (lf 3514795) (lf 8560262102494514708488) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 1135039060579942512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133264076883) (lf 116559507521576) (lf 51133264076883) (lf 51133264076883)) (node (lf 13724918087124272316500) (lf 1004421473286946824) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 1098981670956531748) (lf 12013707411)) (node (lf 11216124835161132335144) (lf 8265006115321614434320) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 136904298930389) (lf 136350985551916) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980598971) (lf 14966030372) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 981891932425502760) (lf 97863783186482) (lf 1269787)) (node (lf 138001394393259) (lf 8855301930079440338968) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 123157516910646) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 103360469106748) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813401) (lf 963872585778118714) (lf 10805813401) (lf 10805813401)) (node (lf 11953940565910645915652) (lf 105563585773596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 131956428636256) (lf 7181262891) (lf 7181262891)) (node (lf 3408183) (lf 122610042896472) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 666607516205088776) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1135012670153392192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519691862294538) (lf 9298167905236374257692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 9150566962934502342742) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611021451) (lf 3539313) (lf 9002776801278559600660) (lf 11611021451)) (node (lf 4094009381) (lf 6346436645261274316816) (lf 4094009381) (lf 4094009381)) (node (lf 134704738771155) (lf 9150593959243499175976) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147447) (lf 846758098034458644) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 13087473688) (lf 1098993765584617508) (lf 14295408787)) (node (lf 2007189) (lf 9150666003643397701648) (lf 2007189) (lf 2007189)) (node (lf 1126021967331868826) (lf 9298276000423524368428) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792886373586534460) (lf 105014501130278) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477269) (lf 963877534184423468) (lf 1044938474891575356) (lf 33537319477269)) (node (lf 11658900734477227884572) (lf 8855446045267516456984) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852564517) (lf 113262583201856) (lf 7852564517) (lf 7852564517)) (node (lf 3457297) (lf 127556167467076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 747672309497905160) (lf 2483101701)) (node (lf 100617059360903) (lf 954876383787122766) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101190289) (lf 7084333443002902364200) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 122606687084582) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3391869) (lf 7969939277134040809492) (lf 1171471)) (node (lf 131403384971407) (lf 94567664025616) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 7084369473998944649260) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496543863466164312) (lf 1044957719029415956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893319) (lf 878301993364799516) (lf 891803990382641190) (lf 10268893319)) (node (lf 1499289) (lf 6420241640352802766872) (lf 1499289) (lf 1499289)) (node (lf 778331) (lf 123156980039726) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1098983323579875366) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 11678277678) (lf 7248511044) (lf 221199)) (node (lf 12684992669) (lf 9150341751067296202780) (lf 12684992669) (lf 12684992669)) (node (lf 16577781959) (lf 9150548936441364922432) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1044943972181205062) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 945830694041976840) (lf 11208302727)) (node (lf 7046766601) (lf 1117010368419266646) (lf 7046766601) (lf 7046766601)) (node (lf 133605092925651) (lf 7822257249148155150376) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 860285394489851912) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214731785) (lf 756694357259911184) (lf 93464662720548) (lf 2214731785)) (node (lf 7583686673) (lf 9150368766067990708240) (lf 7583686673) (lf 7583686673)) (node (lf 53332287348761) (lf 7600923344060025405484) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 108864469516324) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 878296496611885096) (lf 93465736675370) (lf 10268893321)) (node (lf 16711491737) (lf 7895990173451506008088) (lf 16711491737) (lf 16711491737)) (node (lf 843877) (lf 9150666020136072118318) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 1004421476105519154) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 13087719478) (lf 1098997064119713880) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 95667980976156) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 123159530176596) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 1044950575089516626) (lf 3162411) (lf 3162411)))) (node (node (node (lf 684626317392527492) (lf 3260771) (lf 747678904554389524) (lf 684626317392527492)) (node (lf 129204361732267) (lf 6346364587667236257808) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995625029) (lf 131952670539816) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 1044909887320743944) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 954870333050617872) (lf 118753161936932) (lf 14161240211)) (node (lf 11289668611578869858322) (lf 117657408552976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1008925627905638552) (lf 9298086849239174463532) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16846250171) (lf 7248273444) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 1116999921246863400) (lf 103359059623996) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 116558433779736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 9298167919530025418806) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 122608163848252) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805780625) (lf 1080971125435793466) (lf 10805780625) (lf 10805780625)) (node (lf 12027664488512300269574) (lf 116558702215196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930667) (lf 138554572243056) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 127558314950748) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 801715503818375176) (lf 1597573)) (node (lf 30239724216359) (lf 14228414548) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435743043599) (lf 6715389554328785485864) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 9298167937122211463254) (lf 16040943823) (lf 16040943823))) (node (node (lf 1417355) (lf 3277173) (lf 7305757411287486660628) (lf 1417355)) (node (lf 11068532865973856059428) (lf 7084306408210998558736) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134154915848402) (lf 9298275998224501112872) (lf 134154915848402) (lf 134154915848402)) (node (lf 16712130743) (lf 122605479165972) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 963877532842246168) (lf 1098997064119549988) (lf 14295441557)) (node (lf 30239992635415) (lf 85772107743256) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 8855256906177794457646) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 1004418176765280294) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10478164982626875818004) (lf 1008900880973979692) (lf 118753161986116) (lf 10478164982626875818004)) (node (lf 139101174472891) (lf 9298239960631389061144) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 123158187999296) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 7248535620) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3293523) (lf 747672312182259720) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1008919579315667022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974417) (lf 8264925063722461151272) (lf 1974417) (lf 1974417)) (node (lf 1990771) (lf 127558314950719) (lf 1990771) (lf 1990771))) (node (node (lf 5301723147) (lf 3383707) (lf 972858890620960788) (lf 5301723147)) (node (lf 1071961176664260750) (lf 8043555114444149587984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 7896026213243641315372) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130805) (lf 1099000914557960212) (lf 16712130805) (lf 16712130805))) (node (node (lf 12282159239) (lf 10940022812) (lf 91266713419814) (lf 12282159239)) (node (lf 16711688375) (lf 94568200896536) (lf 16711688375) (lf 16711688375)) (node (lf 1827035) (lf 8265069182209072152622) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 105014769516586) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 954870335063883822) (lf 1044943972181033030) (lf 1319063)) (node (lf 1564735) (lf 6862963500321660567580) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 8855446067257749012544) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1099000917913403462) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 74774039003144) (lf 11208417415)) (node (lf 15637749897) (lf 1080983770423492698) (lf 15637749897) (lf 15637749897)) (node (lf 133605361377491) (lf 9150422822457658785832) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 105012487815176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187977) (lf 774698305241579536) (lf 97863783039012) (lf 1187977)) (node (lf 4362444817) (lf 100065222246416) (lf 4362444817) (lf 4362444817)) (node (lf 66526426865689) (lf 8265006130714777223212) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 14965882916) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876937) (lf 878301994170105896) (lf 9002956957358282653738) (lf 10268876937)) (node (lf 67624059232307) (lf 7084387477402337886232) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 7822257256844736544822) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 1099000916571226162) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 1008913531129298998) (lf 4362346525) (lf 4362346525)) (node (lf 614467) (lf 9297942725255005323292) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 119861129461846) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178801) (lf 122609640243282) (lf 3178801) (lf 3178801)))) (node (node (node (lf 756688309946753156) (lf 3211625) (lf 81368424153108) (lf 756688309946753156)) (node (lf 6862972516324592599178) (lf 83572547584016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 9150512894450206359592) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 1098983321566609416) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944596496403) (lf 1080953530431176720) (lf 134148203773988) (lf 15944596496403)) (node (lf 16308953267) (lf 136349106503696) (lf 16308953267) (lf 16308953267)) (node (lf 1117015867454554264) (lf 9150539918246993887276) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 68727732084829) (lf 134153237332004) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361547) (lf 878297596391964716) (lf 1044938474622844988) (lf 10537361547)) (node (lf 35738222026797) (lf 131951596797976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990819) (lf 7822284280641524072506) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 122608834625604) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 954868685058244672) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 131951865233436) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 8265123242996786741326) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522875) (lf 134153237332060) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 1099005865245966440) (lf 90117)) (node (lf 352291) (lf 981891934036115520) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 9298113862040845713436) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 8265123246295321624660) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3260781) (lf 81371108507668) (lf 5033517067)) (node (lf 1417261) (lf 9297843639466133225488) (lf 1417261) (lf 1417261)) (node (lf 64327403610181) (lf 9298113868637915480104) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 122605478903828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10182981046451145187346) (lf 774708756306296856) (lf 118753161986084) (lf 10182981046451145187346)) (node (lf 1466517) (lf 8855391997673941401616) (lf 1466517) (lf 1466517)) (node (lf 67626072629275) (lf 8265123224305089069100) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366109) (lf 1004400584578973734) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 864785697394393132) (lf 945859282015502396) (lf 12550627467)) (node (lf 68723570860061) (lf 9298113859841822457880) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 131953878499386) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 115455096930372) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3195211) (lf 945830694041714696) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 15033720928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 8043555127638289121320) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 9298276025712291807322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286289) (lf 3424633) (lf 846758101054357524) (lf 1286289)) (node (lf 3154436111) (lf 8855193839290336739344) (lf 3154436111) (lf 3154436111)) (node (lf 134154915848340) (lf 7600842279266732589100) (lf 134154915848340) (lf 134154915848340)) (node (lf 9150697582724241866934) (lf 945837291984273428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 1099005860212703268) (lf 1237015)) (node (lf 12282388631) (lf 9297861658262689251352) (lf 12282388631) (lf 12282388631)) (node (lf 53332555767837) (lf 7822284274044454305838) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 122606687322150) (lf 1056887) (lf 1056887))) (node (node (lf 12684861595) (lf 1116999921515298860) (lf 115454895603780) (lf 12684861595)) (node (lf 139100906021021) (lf 6862945485923151052828) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 9298086860234290741312) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 108858027098182) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 7969840191345168711688) (lf 1006706695)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026216531) (lf 7896026211044618059816) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332435) (lf 105012487553032) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 107214061027363) (lf 91265639432228) (lf 13892706443)) (node (lf 3154485265) (lf 6715398548333900709904) (lf 3154485265) (lf 3154485265)) (node (lf 9076798002144061472918) (lf 7084387488397454164012) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641238745) (lf 105015306240036) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 1044926379995136038) (lf 13745439023113)) (node (lf 2040001) (lf 8264916047727113371672) (lf 2040001) (lf 2040001)) (node (lf 12986944728738600517664) (lf 8265105211006091182126) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2023615) (lf 1004406082942500914) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 1080971124630487086) (lf 134148203970634) (lf 1269903)) (node (lf 1581247) (lf 8043555121041219354652) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 9298276011418640646208) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326245) (lf 7248535626) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 74774039052296) (lf 79790579942186610048679940)) (node (lf 58827831877675) (lf 1135030264486920288) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206032956583854226) (lf 8855301938875533361192) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 74773166637064) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 837759150552727568) (lf 103360267517988) (lf 5570453523)) (node (lf 7583637521) (lf 105562780467216) (lf 7583637521) (lf 7583637521)) (node (lf 119311441764505) (lf 117659287601196) (lf 119311441764505) (lf 119311441764505)) (node (lf 16980599027) (lf 122610042732580) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563942553) (lf 11275624488) (lf 1044928579286925354) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 105563317338136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 8265006136212335362102) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 122608163569724) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 12483584058) (lf 4362346513) (lf 4362346513)) (node (lf 1459212463387459588) (lf 102265050841116) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315742795) (lf 131956025983066) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 1044953867785855064) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 666607514057605128) (lf 155655)) (node (lf 1466531) (lf 1116998271643877440) (lf 1466531) (lf 1466531)) (node (lf 58829174300683) (lf 9298140883638609985564) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960527) (lf 9298167936022699835476) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 3441009) (lf 747678909252026388) (lf 11476787339)) (node (lf 33538124898341) (lf 85771570872336) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995510293) (lf 8855419032465845207080) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 860280997248581652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 86321931657363) (lf 878304192119652376) (lf 972892974139195428) (lf 86321931657363)) (node (lf 16443138197) (lf 8855446040869469945872) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855771) (lf 9298167914032467279916) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419804) (lf 122606687125542) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 954857689941966892) (lf 9002983988851651575868) (lf 1286173)) (node (lf 68723570745373) (lf 8265123213309972791320) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 8265123232001670463546) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 12818546756) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3359055) (lf 74774038741000) (lf 1597587)) (node (lf 100617059377319) (lf 16644595832) (lf 100617059377319) (lf 100617059377319)) (node (lf 1974479) (lf 9297933724652820332584) (lf 1974479) (lf 1974479)) (node (lf 7584194665) (lf 9298276037806919712880) (lf 7584194665) (lf 7584194665))) (node (node (lf 1417349) (lf 3187075) (lf 81371108769812) (lf 1417349)) (node (lf 91277957943849737030778894) (lf 6715389541134645952528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 9150368781461153497132) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950943320) (lf 81370236551188) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838675991) (lf 774708756574732316) (lf 8560136018197622521894) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 92369177608216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839366271999406669852) (lf 9150449847353957941294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138689183988937637950) (lf 105014501408806) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846764701413228692) (lf 878304193596047406) (lf 1044953867785797700) (lf 846764701413228692)) (node (lf 106115557073053) (lf 7895963154052764991516) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638257831) (lf 9298113881832055013440) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1004421477447696454) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 9002857859474782650376) (lf 4765048839)) (node (lf 2751766537) (lf 981902379597906006) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020455122562727954) (lf 9297978760649094119464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846332147) (lf 747672311309844488) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 878285499884830736) (lf 846770192460890148) (lf 7600842263877932630150)) (node (lf 7583686697) (lf 7895990169053459496976) (lf 7583686697) (lf 7583686697)) (node (lf 66526426882133) (lf 9150422824656682041388) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018089) (lf 12818350116) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330573015638421454856) (lf 1116999920441557020) (lf 6936777505910978658346) (lf 10330573015638421454856)) (node (lf 12953395353) (lf 7084333434206809341976) (lf 12953395353) (lf 12953395353)) (node (lf 17248821465) (lf 8855446057362144362542) (lf 17248821465) (lf 17248821465)) (node (lf 9445859000902036996286) (lf 891810589130145842) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564823) (lf 1135014320159031342) (lf 1044953867785830488) (lf 1564823)) (node (lf 1581121) (lf 9297933718055750565916) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 123159127523406) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 972892981051457618) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740061028098951421956) (lf 3539297) (lf 1044909887320719368) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 1135043458626453624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972369477) (lf 117659019165736) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936101522781798484) (lf 74773166784520) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 10939924496) (lf 108856349327396) (lf 14161191059)) (node (lf 1466419) (lf 8855301925681393827856) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 138550008840236) (lf 123709622493337) (lf 123709622493337)) (node (lf 16846315739) (lf 127556167467044) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378259) (lf 1008913530189774888) (lf 1098976173398458418) (lf 1946378259)) (node (lf 102816351084699) (lf 9150449835259330035736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 131953610063926) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1044957721713770556) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813393) (lf 963877535123947578) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 7822284264148849655836) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 136354475212896) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1098997069152944216) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 8559955857719852957704) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1135012667535679552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 9150666010240467468316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 9298140915524447191126) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187979) (lf 3178869) (lf 7748434233061047418900) (lf 1187979)) (node (lf 7315234853) (lf 6420223621556246741008) (lf 7315234853) (lf 7315234853)) (node (lf 119311307530389) (lf 9298167911833444024360) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 860290892853379092) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537345173) (lf 927848735823216664) (lf 118753430536228) (lf 10537345173)) (node (lf 16443220117) (lf 6198808653873847435288) (lf 16443220117) (lf 16443220117)) (node (lf 137453853434010) (lf 7084369475098456277038) (lf 137453853434010) (lf 137453853434010)) (node (lf 139105067245757) (lf 91265841053734) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129505521685) (lf 981891932693938220) (lf 1098981670956924988) (lf 51129505521685)) (node (lf 12953559227) (lf 9150593950447406153752) (lf 12953559227) (lf 12953559227)) (node (lf 6778560549) (lf 116561118134336) (lf 6778560549) (lf 6778560549)) (node (lf 3178773) (lf 127550328922180) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 7969741112153366380552) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 963883580894396494) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16174932113) (lf 95668786282536) (lf 16174932113) (lf 16174932113)) (node (lf 16175194345) (lf 12818571332) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973575) (lf 3416479) (lf 945837291782946836) (lf 1140973575)) (node (lf 131403384938639) (lf 7600833256674315042832) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 100067101294636) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259417176) (lf 81371108990996) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14429659287) (lf 837759151358033948) (lf 91264431718438) (lf 14429659287)) (node (lf 2039991) (lf 6715389545532692463640) (lf 2039991) (lf 2039991)) (node (lf 778327) (lf 131953073193006) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1098969576328912934) (lf 2105567) (lf 2105567))) (node (node (lf 188431) (lf 13087653934) (lf 134148203970628) (lf 188431)) (node (lf 16980091053) (lf 9297915703657241051164) (lf 16980091053) (lf 16980091053)) (node (lf 16577781927) (lf 9298122889031309770816) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 108858899685446) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 972852292208853000) (lf 13355786375)) (node (lf 11342766217) (lf 1135024764781297750) (lf 11342766217) (lf 11342766217)) (node (lf 118211795902611) (lf 8043618178033072422952) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880243) (lf 1004400582565707784) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 756683906732064784) (lf 93465736462372) (lf 1224996691971784712)) (node (lf 4362444841) (lf 9297942718657935556624) (lf 4362444841) (lf 4362444841)) (node (lf 66526426882073) (lf 7822284272944942678060) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615731) (lf 108858027065380) (lf 8389615731) (lf 8389615731))) (node (node (lf 119307280507017) (lf 783718705078321192) (lf 1098971775351947306) (lf 119307280507017)) (node (lf 1116998272919339160) (lf 8264925054926368129048) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 876645) (lf 9298239972726016966702) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 97862910967858) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 927848737836482614) (lf 127550597431388) (lf 1318945)) (node (lf 1597507) (lf 7822203199355556839452) (lf 1597507) (lf 1597507)) (node (lf 136905372803241) (lf 131955623329876) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326251) (lf 1044950569250971730) (lf 3326251) (lf 3326251)))) (node (node (node (lf 756683911430455428) (lf 3309923) (lf 765693303332306964) (lf 756683911430455428)) (node (lf 129205167038635) (lf 6420151563962208682000) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 136350717116456) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549875) (lf 105012488142856) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 963877532305375248) (lf 6174572580) (lf 14161436819)) (node (lf 11289920813158002606098) (lf 119856431841296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9150593986187843240088) (lf 8043735273822407524396) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16846119099) (lf 12818677796) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 1134999476013858856) (lf 945859281344299068) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 117657945423896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 9298239977124063477814) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 1098981670956818492) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329817) (lf 1116999922454822970) (lf 12953329817) (lf 12953329817)) (node (lf 12027736546106338197510) (lf 117658213859356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 138555109113976) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 7248535644) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 846751500763168776) (lf 1138823)) (node (lf 30239321546759) (lf 14228676692) (lf 30239321546759) (lf 30239321546759)) (node (lf 61028197523471) (lf 6862963506918730334248) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943791) (lf 9150666042126304673878) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537279621) (lf 3309941) (lf 846758098772656148) (lf 10537279621)) (node (lf 12684992683) (lf 92368640737296) (lf 12684992683) (lf 12684992683)) (node (lf 118761551708308) (lf 6715398563727063498796) (lf 118761551708308) (lf 118761551708308)) (node (lf 16577880279) (lf 891794096455729172) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 981891931351760920) (lf 127550328897572) (lf 10537312389)) (node (lf 65424633258023) (lf 8043483061248158040088) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 9297978763947629002798) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975676) (lf 972882534013272102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280084) (lf 1008913530458210348) (lf 6174621764) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 9298275989428408090648) (lf 12685107373) (lf 12685107373)) (node (lf 7986815079) (lf 131954281152576) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 14966161476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122437) (lf 3342675) (lf 9002758780282980319240) (lf 1122437)) (node (lf 8486322024707295297670) (lf 1080977173353726030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079569) (lf 8855220874082240544808) (lf 16175079569) (lf 16175079569)) (node (lf 8255348851) (lf 127556167467103) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723143) (lf 3408255) (lf 1098959680724238356) (lf 5301723143)) (node (lf 1071961176664227982) (lf 8264916043329066860560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 8264961094718503436332) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 105014500835364) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642887) (lf 13087506460) (lf 1098969576328691750) (lf 14429642887)) (node (lf 12282306713) (lf 7600833261072361553944) (lf 12282306713) (lf 12282306713)) (node (lf 1827031) (lf 8265096203806836424750) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 1044940128319766570) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 963877534318641198) (lf 108858899513414) (lf 1319055)) (node (lf 532543) (lf 7084324429206577840156) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 9150593972437638709312) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 118753631862858) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 1098953083654275080) (lf 13356032135)) (node (lf 127554691580040) (lf 1117012567442522202) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 105564391079976) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 74773166587912) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 878296495001272336) (lf 103358656905252) (lf 1319057)) (node (lf 7583834157) (lf 7896026197850478526480) (lf 7583834157) (lf 7583834157)) (node (lf 66526963769369) (lf 8855301941074556616748) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255332411) (lf 115461539381284) (lf 8255332411) (lf 8255332411))) (node (node (lf 119307280490633) (lf 837761900606865448) (lf 972870984175124522) (lf 119307280490633)) (node (lf 32439015923739) (lf 8264979098121896673304) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 9150422830154240180278) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 105015977476156) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 1080963977066709046) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 100066027552796) (lf 680003) (lf 680003)) (node (lf 1117020816129425576) (lf 123159664394326) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 1098993770618060882) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2885804043) (lf 3309929) (lf 945837291111481364) (lf 2885804043)) (node (lf 8633913991695816810658) (lf 7895891089861657165840) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 9298086847040151207976) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980582645) (lf 1098953083654496264) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944596496389) (lf 1080971122617221136) (lf 108856617779236) (lf 15944596496389)) (node (lf 12550824083) (lf 138548129792016) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 9298113870836938735660) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 134148203995172) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 819749701120606252) (lf 103361341325372) (lf 12550643867)) (node (lf 35738222026781) (lf 136349643374616) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 8265006138411358617658) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 12818399300) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 954870336271843392) (lf 15101075617) (lf 15101075617)) (node (lf 127007486173319) (lf 136349911810076) (lf 127007486173319) (lf 127007486173319)) (node (lf 13429734148749317144620) (lf 8043744303011894837332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277117) (lf 134148203995228) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 1099005867393450088) (lf 155653)) (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 8265105201110486532124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 9150566961834990714964) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171595) (lf 3309933) (lf 1098959680723779604) (lf 1171595)) (node (lf 3020251173) (lf 6198808649475800924176) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 8265105207707556298792) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 860278798225293332) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 878296495538143256) (lf 6174621732) (lf 10182981044251920580612)) (node (lf 2007219) (lf 9150539902853831098384) (lf 2007219) (lf 2007219)) (node (lf 104575551798932480008470554) (lf 9298140892434703007788) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 860290894061338662) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 878307491996762156) (lf 945859283089244220) (lf 14698111115)) (node (lf 35738221912093) (lf 8265105198911463276568) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 138550948364346) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 122609640030276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3244363) (lf 972852292208590856) (lf 1335435)) (node (lf 88859811120685952419553314) (lf 15033983072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893165199) (lf 8264916056523206393896) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 9150666047623862812768) (lf 1974385) (lf 1974385))) (node (node (lf 1417361) (lf 3449251) (lf 945837291111743508) (lf 1417361)) (node (lf 7449468967) (lf 9150341744470226436112) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 7822203208151649861676) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 972858889748545556) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 1135014318682636312) (lf 134148204101668) (lf 1677910035)) (node (lf 16577388723) (lf 6346436649659320827928) (lf 16577388723) (lf 16577388723)) (node (lf 68725987057693) (lf 7896071250339426730030) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056831) (lf 1044940128051331110) (lf 1056831) (lf 1056831))) (node (node (lf 10805813397) (lf 1135001675037114412) (lf 115455969345604) (lf 10805813397)) (node (lf 12953559213) (lf 7084306414808068325404) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 8043735284817523802176) (lf 16040927463) (lf 16040927463)) (node (lf 3195163) (lf 945864779774967878) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 846751502910849032) (lf 2617319431)) (node (lf 2751782921) (lf 1080980471888609364) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222141603906) (lf 8264961092519480180776) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 74773166325768) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222791) (lf 1597475) (lf 1044926379994693668) (lf 11745222791)) (node (lf 7583686701) (lf 7084333429808762830864) (lf 7583686701) (lf 7583686701)) (node (lf 9076798001593970114710) (lf 7822257251347178405932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 122607492284452) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143619751945) (lf 981891931620196380) (lf 91266713616422) (lf 18143619751945)) (node (lf 1384601) (lf 8855211858086892765208) (lf 1384601) (lf 1384601)) (node (lf 106390194929471084095537184) (lf 8855401021365870575662) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 105015306387506) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 1116988376039227438) (lf 972892974407680082) (lf 1564827)) (node (lf 1564859) (lf 8264916049926136627228) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040680) (lf 116562057658446) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162407) (lf 14966161482) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 945830694713180168) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 1117024659922944112) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 9150449844055423057960) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 1004418174752014344) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10134659219) (lf 837748700024881168) (lf 1044938474622779428) (lf 10134659219)) (node (lf 7583834129) (lf 7822284257551779889168) (lf 7583834129) (lf 7583834129)) (node (lf 136904298930391) (lf 123156845821996) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 12818546724) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563877001) (lf 13087604776) (lf 846774593728774194) (lf 14563877001)) (node (lf 103916399648939) (lf 7896071238244798824472) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 8855301946572114755638) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 1004418178241675324) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 13087752250) (lf 6509830161) (lf 6509830161)) (node (lf 1459221259480481796) (lf 7822257242551085383708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 136354072559706) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 1044957723592818776) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 6124985639985762959368) (lf 155659)) (node (lf 10773096719422698307588) (lf 1116999922857476160) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328519692063694914) (lf 8855446047466539712540) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927759) (lf 9298276022413756923988) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 3457393) (lf 765693306687799316) (lf 11476885643)) (node (lf 59926403964965) (lf 7600761199080276983824) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 9298140890235679752232) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 801722103908155412) (lf 2023543) (lf 2023543))) (node (node (lf 10268876947) (lf 10200834072) (lf 115454895603748) (lf 10268876947)) (node (lf 1548437) (lf 9150593946049359642640) (lf 1548437) (lf 1548437)) (node (lf 137453853434066) (lf 9150666019036560490540) (lf 137453853434066) (lf 137453853434066)) (node (lf 114852675792889672658288700) (lf 891803992060379174) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 954870334929666092) (lf 1044938474623041596) (lf 33537051025429)) (node (lf 11658630518499585654812) (lf 9150566928849641881624) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7315693605) (lf 8855446063959214129210) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 6376095812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 1098953083654012936) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 16912769148) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695889) (lf 6715398561528040243240) (lf 1695889) (lf 1695889)) (node (lf 8657969261) (lf 122604673818632) (lf 8657969261) (lf 8657969261))) (node (node (lf 1417373) (lf 3219847) (lf 1098959680724041748) (lf 1417373)) (node (lf 96218744414351) (lf 6862963493724590800912) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 9297942734051098345516) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259515496) (lf 1044940126843371540) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838921751) (lf 878296495806578716) (lf 846767996659007526) (lf 5838921751)) (node (lf 1581239) (lf 8855193843688383250456) (lf 1581239) (lf 1581239)) (node (lf 1826911) (lf 9298023799943902789678) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 91266713640998) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 864786790463569966) (lf 118754504278084) (lf 270359)) (node (lf 139101174472877) (lf 8264898035527627112476) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040911047) (lf 8265105220901695832128) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 108858027245638) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 891787497708224520) (lf 9597689991)) (node (lf 7046766629) (lf 1008923977362178134) (lf 7046766629) (lf 7046766629)) (node (lf 102158438020456222074355730) (lf 7084387486198430908456) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662547) (lf 1004393985495842824) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 878287698908119056) (lf 93463052107812) (lf 1187857)) (node (lf 4362461201) (lf 8264925050528321617936) (lf 4362461201) (lf 4362461201)) (node (lf 48934106603545) (lf 9297996777246626889772) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712016089) (lf 6375899172) (lf 16712016089) (lf 16712016089))) (node (node (lf 10330573015638421438472) (lf 1135014318951071772) (lf 846770195682263082) (lf 10330573015638421438472)) (node (lf 16711688361) (lf 95667712540696) (lf 16711688361) (lf 16711688361)) (node (lf 15101272225) (lf 9150593962542034059310) (lf 15101272225) (lf 15101272225)) (node (lf 2105473) (lf 1004411580500721714) (lf 2105473) (lf 2105473))) (node (node (lf 1826967) (lf 878304194132918326) (lf 118754504310872) (lf 1826967)) (node (lf 11806492703664705601568) (lf 6715398554930970476572) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803301) (lf 136353267253326) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 1004421478253002834) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3162467) (lf 1098953083654471688) (lf 92919001391241)) (node (lf 102816082665643) (lf 5756068777307456864272) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327403610195) (lf 119858042454056) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028083) (lf 122604674056200) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 13087408144) (lf 4966613028) (lf 12013723795)) (node (lf 32439284424723) (lf 9150449830861283524624) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762026649) (lf 8265069181109560524844) (lf 136903762026649) (lf 136903762026649)) (node (lf 16846315707) (lf 127550328922148) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 1080956280485314600) (lf 9002956961756329164850) (lf 1946378251)) (node (lf 7010609527555859234970) (lf 9298023787849274884120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 138550679928886) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 105015977803836) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329821) (lf 981891933633462330) (lf 12953329821) (lf 12953329821)) (node (lf 47834057990151) (lf 8265006121918684200988) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 138553498501216) (lf 16846250155) (lf 16846250155)) (node (lf 3506487) (lf 1099000919121363032) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 747672307484622856) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1135014321366990912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 9298275991627431346204) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 8855446079352376918102) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611119755) (lf 3195253) (lf 9002812830075578630164) (lf 11611119755)) (node (lf 7315365933) (lf 6715371526736136437776) (lf 7315365933) (lf 7315365933)) (node (lf 134704470319253) (lf 9150666016837537234984) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 105013293121556) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 1044953867785797668) (lf 117108525703317)) (node (lf 134153036513428) (lf 6346382606463792283672) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555817045) (lf 7822239238048180518958) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 122606687174694) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569877) (lf 1008900880973791267) (lf 972886377069330500) (lf 51131384569877)) (node (lf 106115557187757) (lf 9298167903037351002136) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443580645) (lf 117660629778496) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 127558314950724) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 747672311108517896) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 963883583041880142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1974497) (lf 7600842277067709333544) (lf 1974497) (lf 1974497)) (node (lf 17248952553) (lf 122609640030271) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154255887) (lf 3539325) (lf 9002956945263654748180) (lf 3154255887)) (node (lf 855780147877691534) (lf 7822194185559232315408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415315) (lf 7600878308063751618604) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710125199448) (lf 122605479493652) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 972868784883269670) (lf 12282159251)) (node (lf 12953510057) (lf 6862963498122637312024) (lf 12953510057) (lf 12953510057)) (node (lf 778319) (lf 136351119769646) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1099000915765919782) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 927848737299611694) (lf 127550597431364) (lf 86441664369572614215221262)) (node (lf 16980091037) (lf 6420241642551826022428) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 8265123235300205346880) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 122608834936902) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 74772965261320) (lf 11208351879)) (node (lf 15637749927) (lf 1135024766928781398) (lf 15637749927) (lf 15637749927)) (node (lf 133605361361107) (lf 8264979106917989695528) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315731) (lf 846751503112175624) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187983) (lf 878294295977984016) (lf 97861098684452) (lf 1187983)) (node (lf 3020234769) (lf 6863008529720864587792) (lf 3020234769) (lf 3020234769)) (node (lf 66526963769429) (lf 7896071249239915102252) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389615723) (lf 122608834625572) (lf 8389615723) (lf 8389615723))) (node (node (lf 14563877015) (lf 878297596123529256) (lf 8560181056392919564330) (lf 14563877015)) (node (lf 1531963) (lf 8855220865286147522584) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 7084387493895012302902) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 1044940128856637490) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 954870335600754742) (lf 2214830105) (lf 2214830105)) (node (lf 565315) (lf 8264925057125391384604) (lf 565315) (lf 565315)) (node (lf 1117024664621465828) (lf 136353669906516) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391789) (lf 1044957723190165586) (lf 3391789) (lf 3391789)))) (node (node (node (lf 756688309476966532) (lf 3342691) (lf 801722100888141844) (lf 756688309476966532)) (node (lf 102816082649227) (lf 6715299469142098378768) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995624981) (lf 138549740404776) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662549) (lf 74774039224328) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 981891930814890000) (lf 127550328700964) (lf 7748434236364146507923)) (node (lf 11289920815357025861650) (lf 123154966773776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1117012018962530456) (lf 8265096202707324796972) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 9298289549712696230074) (lf 7248535588) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85232590957988797898440714) (lf 1135014319756378152) (lf 972880879511175228) (lf 85232590957988797898440714)) (node (lf 9224227823600260169882) (lf 119856968712216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 9298276005921082507318) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 1099000917242314812) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813465) (lf 12886237248) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504384708614) (lf 119857237147676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 7896161339924160348238) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440955) (lf 14966161500) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 74771354386440) (lf 1204359)) (node (lf 56628540153895) (lf 14362894422) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920488879339946054) (lf 7084324435803647606824) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040911055) (lf 8855446081551400173658) (lf 16040911055) (lf 16040911055))) (node (node (lf 11611021445) (lf 3342709) (lf 7748479269057321205780) (lf 11611021445)) (node (lf 12617883818) (lf 7600815242275805528080) (lf 12617883818) (lf 12617883818)) (node (lf 1098997070630109332) (lf 6862972516317008347180) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781975) (lf 1004411578487455764) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 1008913529116033048) (lf 7248511012) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 8264843990133075312664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398294557) (lf 7822257252446690033710) (lf 51133398294557) (lf 51133398294557)) (node (lf 140754468946108) (lf 972868785353195558) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10478164998020239958042) (lf 1080958479508570156) (lf 7248363588) (lf 10478164998020239958042)) (node (lf 12685107357) (lf 6346436651858344083484) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 136352327729216) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 134153237332036) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 8560054936911655288840) (lf 10000343173)) (node (lf 1384489) (lf 963886879429279828) (lf 1384489) (lf 1384489)) (node (lf 131956429406352) (lf 9150368779262130241576) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679251) (lf 860268901815189512) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3441023) (lf 846767993437601828) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 8855211853688846254096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 8855256905078282829868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130793) (lf 91265840758820) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 927848736091652124) (lf 91265639727142) (lf 14429905047)) (node (lf 16711606441) (lf 7822194189957278826520) (lf 16711606441) (lf 16711606441)) (node (lf 1827023) (lf 8855392014166615818286) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 122606955888682) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 981891932828155950) (lf 9002956972751445442630) (lf 1564833)) (node (lf 516155) (lf 94568469331996) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 9298167925027583557696) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227941) (lf 6376095818) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 891787497976676360) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 7822284270745919422504) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867123) (lf 122604673859592) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 878297594512916496) (lf 891816085010481188) (lf 1204243)) (node (lf 7583670289) (lf 8855256889685120040976) (lf 7583670289) (lf 7583670289)) (node (lf 12691900407449987498068) (lf 9150449846254446313516) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8255266907) (lf 115455096930340) (lf 8255266907) (lf 8255266907))) (node (node (lf 14563877013) (lf 878304193193394216) (lf 972870985248866346) (lf 14563877013)) (node (lf 67623924949035) (lf 8855274908481676066840) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 105565330604086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 103360468910140) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 1116999922186387510) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 8855256896282189807644) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465768) (lf 131955757547606) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162419) (lf 1099000918718709842) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033287691) (lf 3342697) (lf 972858889278357524) (lf 5033287691)) (node (lf 8633859947400709554314) (lf 8264825971336519286800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076869) (lf 7896161319033439420456) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905641205973) (lf 1099000913752653832) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 1116999919636250640) (lf 108857825738788) (lf 46731190542357)) (node (lf 16308986035) (lf 9298086833846011674640) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 8265105209906579554348) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 134155384815652) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 878301994438541356) (lf 1098981670956597308) (lf 14698127515)) (node (lf 68723839311931) (lf 138548666662936) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 9298023806540972556346) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 6375948356) (lf 3219847) (lf 3219847))) (node (node (lf 8265006124671490523280) (lf 963875884313002048) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023044231) (lf 138548935098396) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314407980) (lf 8265105231896812109908) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3350935) (lf 127556167499880) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 134148204101727) (lf 286725)) (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 8265123215508996046876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211023) (lf 9298140914424935563348) (lf 7584211023) (lf 7584211023))) (node (node (lf 1269899) (lf 3342701) (lf 6936723450620822208532) (lf 1269899)) (node (lf 4094009387) (lf 6346382602065745772560) (lf 4094009387) (lf 4094009387)) (node (lf 64327403610133) (lf 9150548923247225389096) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549845) (lf 747678908379611156) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981046450943836164) (lf 878297595049787416) (lf 7248363556) (lf 10182981046450943836164)) (node (lf 12685041813) (lf 9298113855443775946768) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357961242) (lf 8855446056262632734764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 105014501081126) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 11544059948) (lf 972880879779774524) (lf 14698373275)) (node (lf 68723839311917) (lf 8855401009271242670104) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 8043735281518988918842) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 118753631862852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3260747) (lf 74772964999176) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 16107724912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 8855211866882985787432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211049) (lf 9298240000213807661152) (lf 7584211049) (lf 7584211049))) (node (node (lf 11611119749) (lf 3506553) (lf 972858889278619668) (lf 11611119749)) (node (lf 25841409253391) (lf 9297915697060171284496) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 8264925065921484406828) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 1004421474092253204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910023) (lf 756694358065217564) (lf 6936741474914936373286) (lf 1677910023)) (node (lf 12282290327) (lf 6420223625954293252120) (lf 12282290327) (lf 12282290327)) (node (lf 68725718556701) (lf 8265006131814288850990) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 1044926379995160614) (lf 1007735) (lf 1007735))) (node (node (lf 12684894365) (lf 819750800632234030) (lf 1098993765584617540) (lf 12684894365)) (node (lf 12953559197) (lf 92369446043676) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 8265096213702441074752) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1004418178912763974) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 8560136001704948105224) (lf 4764803079)) (node (lf 7046766631) (lf 1117009268907638868) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 8855256902879259574312) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 122604673597448) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 116561319460899) (lf 91266713174052) (lf 13892706439)) (node (lf 4362461225) (lf 95667175669776) (lf 4362461225) (lf 4362461225)) (node (lf 1777753) (lf 8264979109117012951084) (lf 1777753) (lf 1777753)) (node (lf 16712114393) (lf 105015977410596) (lf 16712114393) (lf 16712114393))) (node (node (lf 48929945329673) (lf 1008913529384468508) (lf 1098969576328888358) (lf 48929945329673)) (node (lf 2039977) (lf 9150359763266782461976) (lf 2039977) (lf 2039977)) (node (lf 12987084341976450695200) (lf 9150548926545760272430) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 97862910771250) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 1116999921649516590) (lf 9002984000946279481426) (lf 1826971)) (node (lf 1564855) (lf 8855211860285916020764) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004648) (lf 117661569302606) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211559) (lf 134148203995210) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 972852292477452296) (lf 9740061028098481635332)) (node (lf 90068884532267570048622626) (lf 1117024662070427760) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1744981) (lf 9298023796645367906344) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 972852292678778888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 864780748316999696) (lf 103361341259812) (lf 10403094675)) (node (lf 11215908652483279650832) (lf 7896071233846752313360) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 123709622509721) (lf 131952938975276) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980599003) (lf 6376095780) (lf 16980599003) (lf 16980599003))) (node (node (lf 7969714099905612644488) (lf 963877533915988008) (lf 97862709444658) (lf 7969714099905612644488)) (node (lf 103916399583387) (lf 8265006119719660945432) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 9298023804341949300790) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 105015977672764) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092321) (lf 927848738104918074) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 9297996768450533867548) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 138553095848026) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 118754504335448) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 6936642379230459625480) (lf 77978150488493595035746308)) (node (lf 10773348923201055662114) (lf 1135012667535654947) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12175256455500754599946) (lf 9150593952646429409308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 8265123247394833252438) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279627) (lf 3482023) (lf 765693307761541140) (lf 10537279627)) (node (lf 59927477723179) (lf 8264843985735028801552) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135043605) (lf 8855446054063609479208) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 1004400583371014164) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 10939990040) (lf 115455969345572) (lf 10537312403)) (node (lf 2007229) (lf 9298167898639304491024) (lf 2007229) (lf 2007229)) (node (lf 122060489244826) (lf 9298239971626505338924) (lf 122060489244826) (lf 122060489244826)) (node (lf 114852675792889672121417788) (lf 1004411579695415334) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 963864889196724268) (lf 1098981670956793916) (lf 51129237069845)) (node (lf 11658900736126696767532) (lf 9298140881439586730008) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7852564549) (lf 9150666026733141884986) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 14966030404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 6936723444023752441864) (lf 1409359877)) (node (lf 127005338443943) (lf 16913031292) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079631) (lf 6862972514117985091624) (lf 16175079631) (lf 16175079631)) (node (lf 8657969257) (lf 12818571300) (lf 8657969257) (lf 8657969257))) (node (node (lf 774704907479498884) (lf 3375485) (lf 972858889278668820) (lf 774704907479498884)) (node (lf 131403384971431) (lf 7084324422609508073488) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 6863008545114027376684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515480) (lf 1044916484390510612) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10268893331) (lf 878297595318222876) (lf 9002857875967457067046) (lf 10268893331)) (node (lf 1499305) (lf 9297915701458217795608) (lf 1499305) (lf 1499305)) (node (lf 794719) (lf 116559910174766) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 122606687453222) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 878307492130979886) (lf 1098997064119550020) (lf 221207)) (node (lf 139101174472861) (lf 8855193845887406506012) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 8855401031261475225664) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 122608834805830) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 74771757301768) (lf 10134560903)) (node (lf 57727112224777) (lf 1080981569252753494) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953392339) (lf 102265856147496) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662515) (lf 860280996443275272) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973577) (lf 756683904920084496) (lf 972870983906312228) (lf 1140973577)) (node (lf 7583834159) (lf 8855220860888101011472) (lf 7583834159) (lf 7583834159)) (node (lf 66526963769431) (lf 105564659515436) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360920) (lf 14965833764) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84122774184073) (lf 774711505823563816) (lf 93463454973994) (lf 84122774184073)) (node (lf 16711688345) (lf 7600842268271616311320) (lf 16711688345) (lf 16711688345)) (node (lf 1153045214564909216) (lf 9298167915131978907694) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067577) (lf 1004418177570586674) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 12215148598) (lf 1098997064119582808) (lf 1826959)) (node (lf 12953559201) (lf 6862972507520915324956) (lf 12953559201) (lf 12953559201)) (node (lf 132506789388457) (lf 117661971955796) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326247) (lf 115455097012306) (lf 3326247) (lf 3326247)))) (node (node (node (lf 6198790635083801870468) (lf 3228003) (lf 1044909887589253128) (lf 6198790635083801870468)) (node (lf 96218878664843) (lf 6198790635077291409424) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933972369429) (lf 123156577386536) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114419) (lf 1044940126038065160) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 927848735286345744) (lf 115454224400420) (lf 14161207443)) (node (lf 63225878470707) (lf 116557896908816) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117015867454570708) (lf 9150512896649229615148) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16846250203) (lf 127558314950692) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 1080971124227833896) (lf 1098976173398655026) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 113259898847256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 8855446061760190873654) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 103361341546556) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813469) (lf 1008913531397734458) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 8855301932278463594524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 137454927306922) (lf 136355548954736) (lf 137454927306922) (lf 137454927306922)) (node (lf 3522871) (lf 127550328922204) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 765686706262540296) (lf 1335429)) (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 61028197556295) (lf 6420241649148895789096) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 9150593984532266614870) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286283) (lf 3228021) (lf 846758098370002964) (lf 1286283)) (node (lf 59927477723173) (lf 6862945479326081286160) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704738771093) (lf 9298239969427482083368) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130775) (lf 81370236354580) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876933) (lf 963859940656201752) (lf 118754504278052) (lf 10268876933)) (node (lf 1499191) (lf 7084252369413516525592) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 8264961095818015064110) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946164) (lf 945860936248999974) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10478020867438799962132) (lf 1008900885470511148) (lf 108858899480644) (lf 10478020867438799962132)) (node (lf 106115557187741) (lf 9150666008041444212760) (lf 106115557187741) (lf 106115557187741)) (node (lf 16376463589) (lf 119859653066816) (lf 16376463589) (lf 16376463589)) (node (lf 3277077) (lf 12818677828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3277139) (lf 8560036922513145774088) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 981897981551394894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1843345) (lf 7822203205952626606120) (lf 1843345) (lf 1843345)) (node (lf 140753663541480) (lf 118760074371160) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301739535) (lf 3359103) (lf 972858889547218964) (lf 5301739535)) (node (lf 1071961176664260774) (lf 7895981161854204739600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748119) (lf 7822239236948668891180) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554793) (lf 1098983322371915796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 864780749122306076) (lf 91265639677990) (lf 14429642899)) (node (lf 12953510041) (lf 7084324427007554584600) (lf 12953510041) (lf 12953510041)) (node (lf 1843423) (lf 138550143057966) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 860285396771553322) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 954858784151855150) (lf 134148204101700) (lf 1319067)) (node (lf 9298023808194401632412) (lf 6715389547731715719196) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 9298140903429819285568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 1098987168514957382) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 1044909887320522760) (lf 13355835527)) (node (lf 128104447402121) (lf 1008926176385433690) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 8855274917277769089064) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 1004406080123928584) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 774708755769425936) (lf 972875381952888868) (lf 10805715081)) (node (lf 7583670313) (lf 7084369458605781860368) (lf 7583670313) (lf 7583670313)) (node (lf 53332287332377) (lf 8043645201829859950636) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389615707) (lf 6375948324) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520954912905) (lf 819747502097350696) (lf 891806191956049962) (lf 88520954912905)) (node (lf 33539064487979) (lf 9150368770466037219352) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 102266795671606) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 1044957721042681906) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 981891933365026870) (lf 2214830097) (lf 2214830097)) (node (lf 581699) (lf 8855220867485170778140) (lf 581699) (lf 581699)) (node (lf 9150666052579048063144) (lf 138552693194836) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3506479) (lf 115455969452114) (lf 3506479) (lf 3506479)))) (node (node (node (lf 756688309946753158) (lf 3178857) (lf 846758097832935444) (lf 756688309946753158)) (node (lf 129205167055019) (lf 7084234350616960499728) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 8265069178910537269288) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 122604674187272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 7248314404) (lf 1220629)) (node (lf 12550856883) (lf 131951059927056) (lf 12550856883) (lf 12550856883)) (node (lf 1117015867454570648) (lf 8855392013067104190508) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072701) (lf 14966161444) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 783720904101576748) (lf 103360267583548) (lf 10537361555)) (node (lf 1548349) (lf 123155503644696) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 105565599039546) (lf 1990851) (lf 1990851)) (node (lf 9482761497348356702400) (lf 108858027065412) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 12953329809) (lf 13087801408) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 123155772080156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788193594314408036) (lf 9298113889528636407886) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 134148203970623) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 891787497707962376) (lf 1335431)) (node (lf 30239724199943) (lf 14631067738) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339945998) (lf 94569274638376) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 9150593986731289870426) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187973) (lf 3252619) (lf 846758099980615700) (lf 1187973)) (node (lf 1433647) (lf 7822176171160722800656) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109332) (lf 7084333445201925619756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 81370236403732) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1080953530968047640) (lf 134148203970596) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 8855139800492854706200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718605853) (lf 8264979110216524578862) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105000128700) (lf 1004421475300212774) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10478164998020239958036) (lf 1080971124496269356) (lf 134148203823172) (lf 10478164998020239958036)) (node (lf 16980091067) (lf 6420223628153316507676) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 138551351017536) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 134148203995204) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3408215) (lf 765686710691774472) (lf 1220741)) (node (lf 2751782949) (lf 963886881576763476) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 9297942731852075089960) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 666607518017028104) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 3506559) (lf 91264028819492) (lf 11745239183)) (node (lf 3154485289) (lf 9150359758868735950864) (lf 3154485289) (lf 3154485289)) (node (lf 8191327264458147414166) (lf 9150404810258172526636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283625) (lf 122606686879780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7896026202252887867526) (lf 954870333855924252) (lf 972868785151868966) (lf 7896026202252887867526)) (node (lf 1581225) (lf 7895981166252251250712) (lf 1581225) (lf 1581225)) (node (lf 1843297) (lf 9298113871936450363438) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1098983323848310826) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 1008901984982138926) (lf 1098987168514932806) (lf 1826977)) (node (lf 516151) (lf 7822194192156302082076) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 9150666030031676768320) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 127550328922186) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122313) (lf 3375457) (lf 891787500258377736) (lf 1122313)) (node (lf 32438747504683) (lf 1080987068958376032) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 8043645199630836695080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415253) (lf 891787499385962504) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 103359059558436) (lf 3422724115)) (node (lf 4362412049) (lf 102264245534736) (lf 4362412049) (lf 4362412049)) (node (lf 12691792317210438565912) (lf 9298023798844391161900) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8255266875) (lf 122609640030244) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805780617) (lf 864783498371137576) (lf 93465736871978) (lf 10805780617)) (node (lf 67623924949019) (lf 9150422813661565763608) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892581) (lf 7822284278442500816950) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 122608163520572) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 1135014320695902262) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 9150404801462079504412) (lf 1728707) (lf 1728707)) (node (lf 1117024664621449384) (lf 136353804124246) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195187) (lf 118753631895640) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2885902347) (lf 3178861) (lf 81370034765844) (lf 2885902347)) (node (lf 8633913990596238000266) (lf 8855121781696298680336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672078421) (lf 8265096200508301541416) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114405) (lf 105013292859412) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182728842672787832836) (lf 878287699444989976) (lf 108858899480612) (lf 10182728842672787832836)) (node (lf 8929061901273685835922) (lf 7896161305839299887120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 9150548925446248644652) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558077) (lf 860280998456541222) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627475) (lf 837764099630121004) (lf 891816087560699964) (lf 12550627475)) (node (lf 33539064438813) (lf 8855392002071987912728) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 119859250413626) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 14965882948) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 8043735265026314502172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590572) (lf 9150548947436481200212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3375425) (lf 127550597431391) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p29802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150a8ebc48523ad4b2e0f392caa5770f1495d5299840e4a6293fc53b24fd4a461e29290a54b0f7c952526f83ca49ba041c5e90105498632b9260a4130f5490452a783de153a90ec053243948fe1eb923ea49714e492551f7879247da15bc3c9056d0af61e482bc884f14f42134279841209e213ec20904f909ee104827a8a1b14e4286432b878e0caa22ec3df08b90dd61e2837486df0f141b7436d878a0db211cc207047108d610382348477081c11d427f841209fa232c3df08c9117e1ef845e8467081c119440587ba1012262c53b0989130e29d84c2898314ec2604b89878a2e2217fc20b05fd0a06104828088070f7420143ff87ba0ffa200c3dd0801118e1ef8462897b14ec25e44bf8a7612fa288c5390a21143e29c850e8a2714e4289440787ba101a94bc3df252d15ee2bd92a6875f07b41d752038a76480a300c2070c014b9e02a82368f5314bc2a2886111661ea4972c16f03394b8e0a492e190c61e8645287a0857308cc11c85af05714b7e01b83e6a5bb041c93d83e6908721a442147eb914a1faa96dc6170c6d4b6633492d787ce204c44d52d583da0f42969c1f307a14b463cc889a85671d2c15981d0880f016c2da8406a59f0314060802c87cf0f541f352cd8ada008411b52cb8a5e1d842a252c985aa0b5c57552c58ec2135c29180fd2566495496252c7879202fc8fb52c583b20dec0b7819aa58711ec8d152c18eb214cc95e8441109a213c45c88b310be20fc93c81ad095d1eb640487aca57f4afc54882db15454afe16c82e5184d4af60b986e10882141a95dc6e906dd41ee83d90ef20f211d487945498a5e1522642c4d50996321295cc5ab0bb52e1626c84d509962e1295bc6130c2215f295ac8631147229445152b38a5e076c2918544a56316ac2eb52afa17646cc23c91c8a55b0f5401b810524f60f9a955c7650e314aa675c8fdd08f23e82953c56d004208e21b8c3c506e11f4e3fe87d2a54b03ac23152a38032008403752a18b664a6294fd29f08e211a4878529fa21611f4877529d8a7614dc279529b85fe00b413a818306e54a660288238a52f14e429d845c8b6716cc2d7874aa52b09b41b742f3840a0bca949c2d11a554a463748370a0f74a4483d847120fd4a462458479221911861ef846090f721ec3c6c85d0f194a3e1ee85a908054a3610385ab04690dce1e2837285770f2415d528b8b0a171a944c2b7250f187c30d857c87c70f541f1528589a613446f552838b0a0f9a940cd351b3a0b3457c527f82661302041c203010609aa1f4c58b07d1204e42e8812a4fb47f4082479990ba1e6293dc8150f371ff43cd5065a0ca41b423b9054a3c316d48f0527989aa151293bc7690e3949d63ba81fb07a10ebe1d792738ed20f42938c755079949be297875d0a8d49b60fb83d0a46b16240189234a3e316248f8526b8fa21ee2934c3dd0a7a14ec20346cb8d7a1b2c3a54269810609a23eec8ab0fb9499e16582e11589499693285910b1a46da932d0f70b1243e2931c24b048a42fa930c0f308c90c761df831ca4bf1e24406525d80660f9292dc4c909a22e0a92cc02d02ee074292bc52f0a8e066492ac86124a722cc3d446e589b647ca371c6e50dc615f211bc207046d478610391e0a4a3165436285d6a49f1b9c38e524d82e21422925c6eb08aa1442924c80510cf21a44335247807e0394016454f8a6e153a922c48f2487037c08352418b0e084a91fc5a300960fd291ec17f005948ee12082112473019491bc7bb0f1322b43c4523583fe0a5c10a52338c5617e2918c047245f0504033522d83fe1ee4109522b85a21712914c7650e2d489e44087bca44b07fc1278212a44720f445c879ca443093c108521f8ef6202a90ec5650abe100a90dc703091a19aa90cc5e30bf5485e38285fca42b02bc0d081a503a1484e8f4887ea423203c440c89f1101483e382866aa41b18ac2e2477f8efe22643354821904222ac405520b8c5617ea0abc82111561ee20a7c01b0026021406c807102ae053c0e852098b1e00dc24783e8a40f11ec0708106a40b164410a52038d4204f4260520183b606d42a287af1172217a8ffc10723fb1efc3cbc8890f2d1ec60da884f11661ec235bc6b70d7e1d2a8fdc12b0d1e052c35991f98f4621a445351f78c2e0aea8f9c3bf02521a4418f86b30fce22e44504079811202ba03bc079002201da364c5d50d771aec364874a8c0316ac12a832700b208e22fec6010aa617f2073c5e30bfd039607380e503a11f168f987c4a3eb0f2415c47cf8a7a18842134721851e434238fc71f0e5a1c823c2c7850f9d207e42e881e902f22ac410477b8ef6205a8f9c8ab10ed1f4645587d0a3e31c142ff514f8bca178c8a748378efe20da43cc59d07e51df63be88789033171c2ac86648fc31dfc3f047df8efa20623e3c7c7115a1f7a8f7c821115621fa8f6c59521f10ad61e482b4a3d741e418690daa3d322ac3e251e78ea61d742fb51e590ca1e464478790a3c704dc09d802c826304e409a802c825f04c4097802c87a30f0c1e851e180b608e25c4c39703da0f42582c4d709aa13245c44aff960a2c042678afe842307fc10851df8e6a1cb40bd837091d3477c50488e905a226ba8efd1df13860b3447d51df859e0b9446e51dd8e6a1ccc8edc05500b207428ecc2cf05ca2b428ebc46b08fa42ca8eac1e70799) (ReplayFast.packedGroup 6 0x4cf29ebc1290d220c7a9b6c20904ea4db41b84dfd89a613646fe53d596ee4f4e9428ddaa7774eec5bd53818dae4e020d6c68f278a229c43388430a9206b425753d184121444046818104fe15cc01653cf827a131299ac1e126694f3628b8b22a79707840a553c9a78e377c26d8b72a78f133c2688b7aa78b1a3c35753c3825204ac65c53c182524eda9dfc56904fd03be07880ef03a14ef626b8dd4a77713545b853b98026006c03a53b78eb2078426d9334a76b47d415a861f067e0cb494c53b1817e1dcc99d91f7072609fc2b4856127614ece1d49272a7634b6c9d7c2550bb54eb60bd8372a75704540b3538b825a4e2a9d4c7f310014df69be83e4a70f022413e45dfa70e06722eec5dd0abe177a118c0c504620aea9d3c03b015d4e9622784c0a53714bc268812b2536152222bc45709354e36310938ca7470ad49d0c1c906554e7e2f6827ea73b1e8c3f6539ba70e066a9ccc03d00e120b620f882d10c94e5629081e127294e5e09984c2a72b135c960c54525821c329c9c7ef0e554e4696782baa71f0f7c28753018c064c029c6c0c905754e2e34a831ca7134c440ce53878f561fda989c16f0db24c4c0ce53858f421e929c1c03f015d09be13791f4a70305c4283537f8b6a016c2025341872a4d02975c0c925d54df62e3937b8efa20329bcc73d0e39194e1e28652a6ef4a540165375a52a01ba9b9d2c10a8944a682291290482438a9b8c6e70a254dbe824912d0482439a0a6c1db09ae03f40a692b2a6db03b4016536b81621e0a9b4c84110c54d9e07e8198a6cb213c43053638f5620129a1d32507cd4d069a1826d07a206dc0dd9340a6c31ce498b535f907a217c2a4535d8a7604cc0f881d0a6771dcc936417982de4cea0bbc17702f200b299dc38326754d6e094814aa4e707dc939414da5c205329acc72f0e6e1c729abc69b0e95194e37683710ca61d2a9aac1ed26a71dcc1e853518b8e1df43dd534f900a219c2a4534d8bda0a029a5c6f106e54d260b7837b03394d1e1c18692a68b14943a98546a5a71da4969534384da1cb4398837303864c5a9a0d317267f1ce41b9533d82de4cee36c8362a6732264400533784be0d8a980c0b103624c0299ac54925c2052a999c05f2663085c12d532f856a0aec30d827ea65b164c995c03926530f84993c213264b1f0c40a532383ea153a979c3cd25e6052a990c0bd08414c7e3798510a63b03f40a44091813a0244016531b825a12c2349c16f0a4a076c97d46058fba1edc17986930c0a21ba98cc0bf262f09b48fa5315830e144a989c70f26231eb445a530f837607240b3530d80a208da985c17d0a254c26303841ea60f489c2ff530582ca01da981c73f09854c061b1825d23e94bfe05f91f4a5fb1a0c38b52fba4aa067297cc0bf25d94bde9248546a5eb16542ed4891900e22423cfd2530f3d4bce3d18804a5e34a5403952ef817e09b4976c61723e94bae31091f4a5d320dc40852c98dae141a960c89910c14af63e987b4a54321bc42f529b8f06217a94ac04d009e07423c0c7810f654a260da8872a50722242ae488f8dae223a93cc75324e314942a252678c2e0ada92ec36324af1fe4435524d84ba0d8a922c7a10295490638685890e1d1ea60ed87a8a477082c94d42b387920aca90ac03f2429480629792009033160c40c42b9840e0ae290dc68f258148161e49288a3f7081c95051d583b6495a460c0312475053e043814e917f134c8fd48bd8eb249e245dc589243522e62c8920e916f0b4c96448b38a624af2458c033250522b61e4929491570b8c93348a5877649c21f4c3d507d1227e1ea925c84d317a4134488f8a62493243cc3d710f121a601a920490bb07fc9204853806e4912178c20505e108360ff820c84cf080c133426b840609aa209c3d90825151e297854687df0f5c1f743f587ae0fd218fc3bf063d08a61008228844b080411242278402089a111c20104450aae1e082aa842707fc109420f83fe083a10ac1ff04290bd610282f490130eec8ea43cd87760f321f2c3d507c90f861ea83e088930f6c22443f187ae0fc21f9c3d707e50fde1eb83f6888b0f6c222444d87b61132223c3db088d141629885048a1314c4284441f8a6a107a3d7c8090f5d201e40488068ff320243fc47ef90121fba0dac86903691eae43487aa905f21a441747fd90d2214a3d1c8690f45003e3fe800e8f871ff43e1478f8ffa1e3a3f2c7fd0fc91e0642e87809073217441c488d911e2232416c88f105921064528840913322cc458484f9166213a3f9c8b30fe51f5645987d490df22e4437478391721e0a426c8b9109920f645c883c905722e441547f191721fc23f3c8b90fcd2226444889890b7222442d484b9112212a3fdc8890ff5216644f8858904b227c41247db913e1f6a424c8ad10911ede45587b68ef322ac3bc4831915620c2395c8c10e5521d645d872a90e722fc3954871917a1caa437c8b70e551576438855c90db21bc2ae47b790da15723dac8750ab91ece439855c836b1ed40da47af8f6e06d23d2c7b303691e0e3d781b482eb1e940ba400f8f06003a3c0c781001d1de63bc800e86c30ef41b04363877a0d8a283c5310a0d12be29984ae896314cc258441d8a6a1072210c5350841103e1ec840e88230f64208440d87b21032225c3db0895151629785448a8314bc2a045438a5e)) (q (ReplayFast.packedGroup 6 0x2dfe033923704252d7e022803300ce497c1f14b2f830e4c7a594c75325812c7e3b692a696271d9c1d0871c8d3f1a7c19547f587560f423f9c695025a0c7a3d4c2bb265e1cc45c446ad8716097c99e45df87160e0c664429983ee0f0c05f93b306860a648fa82b50e621d1439c8617040e0f441bb83a707260e9419f8341065a0c3c15c857b0036007402c85dd03a205a40c485970a1a4a1c21f845908aa177c35687a90eb21fcc5cc93bb170e2dfc33181ac8fe71d6410b81e127ba136c8c6854924aa4f923d4cb97182638ac6c793bd0a4a1d4c3d446ad8bbe07dc05f829923ea1cc41a083d1074a0cfc15a83c3065a0ae400d83a706860e4c00e874500b207440c487390a1a15ec10393b30c2e17741878597250e116421f82170eba1ab43f98b3917362c842fa81db0a4a2d7a3f9d3b303ee0d0c05f829923ea185c15a82170e620f441d383a5067e0d0419683c30572006c2ee8739072600743a2805903a20624286843f0af6081c1878597250e116422a85df0d5a1d740b4837703c24ef49ee854910c2494c98987e98a4a0672356c75d0d5a078426d918d0a92218c42087d518860b5c65c47d582561a3c25746ad96720b5c59545df83ee02fc14c91f50e624ed41e883a5067e10dc1a193b30c2e17746f58de90faa2cbc6374299814a07dc05f93b3067e0d0c9d885df086e0a6404f80a30d5a1f5659485f519c91ab604493e3055e085c1a183c31a0e38947138c0d07160d045c881d50d5a0e4c1e8832d1ade4db49eb8169030e1fb470e87ab25611ab60ea8d070716097413f8d8d0bda4cf40b787f50fee1fac3d593d7033a35bc28f82311c3a14e49e8429986821ab42ef834327620cfc21b8c8f276607dc1a193b10bbe1ab405280bf01124f8c10b833f04ba0f0c7128e271722341c1968d6f27ae1fa43ea87f307260f442ee829907162c4c6064299853209348c847f39a0e022412e827f1b1a2c7c1c0824d05311ab605286ac8e53439c12590488d5b0d0421b85df068637ac0fb80bf01124f8c19f872923a60cb42ef821707861ab41e8923d184a31149eb87ed0fd21eac3f991dd1912027c9b64c8982d205ec0c38bad191207541c592b18a3e06728eecc2504ba09fc62a85690db20e0411c836302d2477291ec1f70d5a0f4419f80bf01124f8c196857b06864ec410483c30b822c7c13f92b10076014491e936ca5630d0c19f93b10bba2cba58fc5690ac22c7a356c1f7017e02249f1833f23a60cb48f085df06864ec4157825d06ee0e9c1c985dd04fe109c2b492991b022cbc36c83bd0ea22eb46228c77267a1a44356525d8fe621d28e9c5df27662ca2597c5c127d52ca621b8dec9627026c0bd936c8e53177c21b8b768d5b1fcc29a93de8bbf07dc1a193b1017e02249f182af067e4ecc3948341065a2c4c0ed85df165e2cb43a985250d5a355c594931707264fbc59246ad8bea029459245df962607dc05f808927c60cfc196834106861ca49d991d30bbe029492e839316fa1d740ed80890a4a17d45998b470d22170404f93ed0e0a1ab44538867268949760c5825d16fa17d459a838324b92d76175865b0629177e58981db06820d0c39493b104ba4ecc5cc852525624d042ef8b5ca5630d041a193b10e524ecc5cc8b1304ba2d141c5809f27b22c4c1a081f706864ec439493b317322d141c58525172e1d640ed832d017e02249f1833f07264fb28e9cb1303b60cb41a081f706861ca49d880bf01124f8c157833f2766474c5cb8b990eb214946ab8b5d262e0e4c9f78b44a3a702948e94b5f9736355c5af51d396260cfc1a083430e524ec49d985dd23a6170416b8b46a3a70b5c5a4852523a52c7e94c92b127d52c4e1a083430e524ec458980a3163e029416b8b14a7d741bc125912096270d041a18729067e028c58953d983b64d142fa885f27b22d729f4c59307cd4f7e3038874a6274fcc5e44729814a1ca22efc16f0706177a6abc38326251ca69d8872927be078419f825d01464fac9f893f30716355c16b93e8a7e34fac05193b10e524f7c0f081f7017e02249f1833f07860e4c1e8832d27e2149428b8c09013e061c9b653f1a7e24fce60982d717614fc63a9808927df0e2c04f93ed83ee0f4405f83c326da05a40ce925310c2151a9f5c72919d1177e2ef933ca7d3304c6c78525267a05bc2ef4d578ea630a462c8bb1192a14942fa93128e53028c26d93df0ea607840fb80bf01124f8c10b825d065a46349f480a50e520ddc2a4885f0fe22f6c99e8d56a7d307dc05f808927c60abc98b83930e514ec6044933b074a4ec28c6c4db03c24f9a394c09f03ee4d4c1e8833f017e02249f1832d0146136c35293df0ea6078410b83c326da05a42a485dd10c6218443287eb1146494c44693d727ca1ca42e08c408e531ad4359918d0e5218c29f2cbdd197a14949dfc38b03394636382870323194db62bd87330e5a47740e8823926da4efa9efd3e527bd4f9e2a493d70fdf1fbc43553e581124ecc0fb874d0eba1d641e883a506864ec471553df83ee02fc04493e3042e0cb49ef53e385761cc41e88393074a4cba9f0c49109894f7e9d9834327bb07846f984db0a92218c3f593d71ad9491e0448209248d4f4613f8573041200b407793d0a7b7147c28e8e0aa5f7076c0b8851925f6151292ecb35162a2d240b781db268a1b6492e53d98fe2) (ReplayFast.packedGroup 6 0x18f423d80e107b60e3410083b90f721f043df88310f322224224844b240e0414334866b09a61a3c09586d70a3e05c40ea874f0d6622fc45380450ffa06d43bc807d0a113e0601a838d047e3e0414182110f7a22047fe8f3905363cac7ad8f970bc2483e2ff87091f15482e23d863d241d3ff61c6823f006a3e0414182110f721f4410082a104d23dea7c0c38d07924f4479c82850542328279dc23f04253cae1e283c927f13b46029940a9ce700e41c682432686217245cc8b900720e341218e7291730e3412188b910ba083c01a82831d2a4f44183940c917322e47cb4e6f85423ce245cc7bf111222e472cc3051f3922e69ef8f810c7a0c041818f5b1d2a11ec45c4e4fa44e17ea1c6cffd1da239bc2c3838d1c9e3cac9058e591c5608f479d520b9cde3b442c3824f1e773cec1084f2b9c9e3ff47688e6f0b0e3cac7688e6f0b0e0852727cffd071a482c7278e2b047a3b4473785871ce74fd41f24e4f9ffa482c1c682831d763b44737858707ca5044727828d1ce5504640a87c31ffa3b4473793fb849e2172905c38d28363b427fecffd1da200e4a104ffd871a39bc7688587241638ac11e8ffd041d482e7688031007239627feced100723cee3de88811da239bc2c38f972416178c7bd4e6f871a4feca118ffd1da2508c1c68e6f05060a3479d4e6fa84639bca088f91286220543e18ed1006250baa08d42328213cee75d8f3aa8633b4401883e4a85f092c108542d85860b6469445c38c56170aa15c59d0b8950a602894089da33b2c1c693fb1da1509e16882e51a41509616882e516953c1e62d82cd18653bae35283529da3508c1c68f0728223bac7688e430b3a094444f880d0efa17143158ef2a8470e341e383c904aa4a32a10d41b0719507e3268460a83b4c9c1f2541b85060a1475d8f38a8331b0c2ea541780660f9c92f8064a82b3cac10854138efe207275dc3c5078e0f2413d8ebb04f15046a0885870b0a3b2aa08cf910b263baaa07cc17059a3072a06cf3905163d6a074c3c5078e03a417f540b81b2502601e815b00e1501e09593c5280b47e40a4540385ca0b4469153fd80724ff41095401808e019a9ffc64d01d6125423053fd8f761df495253fb84a638aa9fcc08905014fde409889ea7eb20543e1885ca7e700c442e53ed912622ea9f2c7b9041d4f8e3cc8106a45b1de491653dd89b6383a9ecc63d08913c962c18f24a6a3161c9a8885ca63f134470f52338a6a02f40da51dd81be4c7a792c63f24653c8641c87c09e0f0f1c1e48f058b6a016c11d4ebb8ad2006c11d438d871a3c1a742c58d042a489c073438d9e420e347428ebb09124f6275dcebb0072164c1c68e8507ce20543e1821523ba0c347824f118b2600e47984f01a6860852724c59d07dd199e259840580a610121c6c38d1e42122c783438d9d7600d41c68f070b26199c3e0821505a6084a333cebb0b2600d440983e6871b0e347828f011e423aec3338f250b0e39247888035042a1efc44493dd27c94ed602980d900e148ce35484870cd13cc610a8f2b8f823c5e40983e49e030c3c7984eff83161bdc1db438d9e2e3c0475d86671e4a161c7248f11006a08543de8881078a0f241c683571dfe02241408f2b0bc2482a1c6cf111d76199c79285871c9200d410a87bf0ff64fb41c64f179e2e0c147984f1786ee3aec3338f250b0e39247888035042a1efc44480f70cb64f7418a93df1e2e11ec45c8f2a9e371fb43d181489e233a141888f310cce3c9475d8e490b0e3c6c11e820f0f7a22041868f051e563c4438292329e373a14188830d276a199c792824d1d7539267248eba8ccf3aec3338e499c920a0c9e846679d76199c2c68f2a8ccf199c78d8ebb006a08543de888127c54fb60ca8f20a7c73cac78885fe9e374fb47988ebb0cce00d410a87c10f324f8c1e283c30dee3c6c083830f1e0a4fc61c18d769e37199c9f68f311e0e119c2ca848508f23c6c78b86c327df193434553ed9d76199c01a82150f7e22249ee8f2127cb22ec79553dd8c7e4f7478053e381c2037c78b8f0127bf0f141e380f30cae0bfa9eec3c5078e18e431e82ff01e63c5a333ce85061a199a724c2851dfd199e33383031e01199e75d8f2b0b1a3c148ee8e490e7a1cd41e383c907860c4412c81591e621c649da83530c7e1c143528d2d0cce0b2c44b8f11110217e29ecc3111e61477675d82971e55392678291dd053a3c1475d8e490062092c10687bd110216e41e283c90786022479582810b1a3c442b4856127b24ed49ee8c670bf219ec31285d6a7bb1c2479053b59e563c1439e873507864ed479853d99d763cac2c68e490062092c10687bd11021efc4448f050e7a1cd41e383c306220d141a38f310e3218fc45c870516da370c6b385f909b218b48f951dd878a0f0c66191dd27a30f141e4936ca76b1c643828c66a76316049054f118bc63c429b6c08904f14c7e08291fd10b94c5e2ce9313808e0fd2960c035256304148fe8212a54b1674945523d8c8e038c224523791121efa8eec3571dfd474e32692a49c570f1c1e4805104651f5626987d49c4f0ef436c886e9c3b1f9c3ff4d8f807236361f09325042132261048207056d310e3b585d30c6d1c3e36c870e84df00b4967826e982700d41064c0da3ea0aec138822f0af92e6e099816697331cbc39f8636905b079405b882d0a91))) (q (q (ReplayFast.packedGroup 6 0xe3e224800b07e90d76373850c82c70e7c13f415582c605540e8435b8b3e0c6e022822685df167402383f2854b0c8411c42678dd21c62132c79b020909863428718844b1a849e7421f847e0842074c03927d101fe074807f00f6164c01c84671c7908760de86ae84370a4c10a40e980fe119c03d80e9071a3d1474a821b06320c6c10e82251f2e087c01a80e91e8a037c1768f39051a08543e08799020e04140ea87bd0fb61efc44487b90fba17941bb8e33071a08041dc83c9078618fc17a866b11760d6c1ae86fd04ca067415289ad0f4e08fc30282e8844b164410f421d9d2a00d410e8e370b1a3e5a10ecf5b1e8a3a5406f80350439086e1c6823f006a086c7ad822504ce0832112c0df043b119c3e08799020e06547c5421b806a037c1c68261044901fe03f821d04363a52131c5910c7e084c17987dd0f71089613187b9042615542a882f30f8e0892131d1e90fba142210dc07b0436087c2468f8a84c30bb4737421b8c8203a47a2838d071e0bb479c80df06ee08041e283c907863474691830f05de3e7410d828307620ecc4348f9717a634fc3dc81d90e061f74132421b8b220f244db83c51a3a00d41c68ca50722098c130821a8c830bb42e1cbe71e710e4601a85910722084a1c7c2ed1e720e341e383c9071d087e1878f9c843b01fc03d80e9043d086e100821b043a1e021c7c2a11a29087e10f838f0916170a2fcd30704250e3e10f838f1d51170e244830f1d6d0e3e247830f1ff1087e176821f1d160bb479b80df0b2600e41c6838f061e3cfc31f8f3b07230f141e187c10f7e1e6444481071dfe19aa1c7c59300721f4a176c29b27a1087e2c98039071a087c1768f55071e39441209328871f0e341e4823f0542096461b42ed8b2639ca132c2f506b606749b188a4843f164c01c87d3050a0e3c1c683c50792331465282ed04ca164c01c83d50402086410f922c871f0f141e383c91ab2345412f8cb684d7038c13542f18b2600e410a42a98b2600e4780426b8c8e112a03fc07b00fe3d6c01c85931c6e1f044098f6d07d209ac74942a7a46621ca135c48b1ecd01fe03d80e91c8601fa133c28305164f4479c407f9d2a00d47a2838d062a01fc7cb858d052e38dc3dc87bb0fa21df41338f391e5615842b8868b047e1a943628f910b3e170a133c38d06ae1794150826680ff3a5437b8f97006a38cc2c682971c6e1ee43df87bd0fa21f743fd888100fe3ce445c8f2a8323051c033407f81be0e341dc83570bca099c13582f5071e0e4417885f905520a9c03f86410c8a1d7c0c883192511390e01c85931c6e1f04409889697c30b4411348a9868a13e244bc59300720f923e9c2831e0106f640388a880f703a476587d31d8e3b0c0de8e7f06223be42c7863f1d4201ec76093d11e560a0c77985e10e0a225a03dc3111df23a8431f858f1d8e390c0028be100f5390e1ab863f05ea1f744498e429d4312247724e438cd62f863838ee4837b3b0c0de81c501ee0c540d58be09c5f15541f347e580764ed23dac2f50fca1ed25f0cbe109163b92152c38d07720a8c15292889b1b09147214be785420e325f0cec7078a0f0c6c693d11d820d5c7178be10d0e2f941c28d7897c30f141e18ea117ce0e1c5f04ea1878a0f0c1c2838b1af938be1e283c3198a2ee46618687071233326c6c0df1d8e0e341e283c905063634760835705422f3c0ca8ee49b1b3cac77985e10b1636323e9c0e91d963b0c75083c507860c341878e7f1df2037c01b863f0fa638bc44d8799020e062c75683b69c5f163c01b83c5078619ac37b83b703164b723e9c63f0b1e00dc1bb83d51c5e0e34141829b1de63b042f282a11f0222ec3e9881507cd1f4e06f838d07721e6c3e987e50092041c082826705e605bc0ea81291db53e0601b92d69db71e0c3d3819c9d5b3be431f858f006e1bdc03dd2d70cd50126100807b0092003a750c30d061e39fc2478ef89c7715842b8868a917317842ff47858f0a2052333c5a90ccd1426112855905e503a628480e91171363601b83c507860f9c40a880f0f36220408385ff07124fc2074c5091d96363471d80e91cfe4f7c76d8ea11de6482c7564e3b9de615c47958ec10bca4f7c76d84770c7a38ec73f83071d8e1c1414788978cd6225c44091f09c774f7c76d84770c7a38ec44d866b0e0a3ab61808ec69d4338ec44d4e79a3d2089a72cc66925a2041a6c6c5091b1a163c7654d8d8a1222e61828ef88a1314242c985911cb114261818f810a12363445c4e3d87ce20543e180391c6f3ff41094d8da7be363423c848f060a3f6a6c6cffd26552dfe1f392110bf522e601c93df078a0f1c75083051d6e11dc31e88b905fe005400e8d8d16fe08f49944b7f80720e341e383c306a6050471b81651c7a01141208b7e9c6f072c0de807302cd363635292d891734f7c75083051d6e11dc2b88f2b1d1600e41c6823f050a3632284cf81060622e47fe80391d5a142471b82130f8238ee40992089c6f0c1406693df071a3f6c73c847926851426756803927be0c1471b8e3b1fa214248014e3780720964a06849f27ea3fac71b8fcb0a13142410953f5890a31a2756d3df1d5a3a841828eb708ee4fd471e8259281a127c634540d84b20f1c1e181650d9a0d4a9fad3df1d420c1475b8477019a0e349a1c045282d3ff611f838c9f030c0c7c08e948a13) (ReplayFast.packedGroup 6 0x93c7e04b21963616742cf8e891c221aa426387410b721ccc367859901ee3014541c539171a14dc5c98dff16422a0a602c1cd037e059c1a2833108024a647874b1b8b3a167c2cc8c05028e2c6c7e084011e1e094c02882a4980b167c2ce8741098e16e43998e890d9e3f146028e110d523d547548dfe963716742cf8e891c221aa47e285510ab219a444987dd0b32051c7e084011e1e3d347ce80df16353a267e2859d0b3e15442ac85990a7614e47e58fa707be49847ab864d1d123944232803701ba00741f392ad24d2202c0a38f0f1cc23d343ee8fd49fb700d40824fd596363e727e5cfcb087e131c7e8c31109353f2e7288fc50b7237fc7c085510ab214dc0708037255a0f9c602880b102a20c43cd84490896041c268867b27b53f162ce859f1f963f147084fcb88fe37fa7e2c4670b3a167c5f08fa708d237fa7d3c53b0a7a3c642038fa69f8314ec29e8e61080e3932611c5370a72308c612851917393ebe12793f29f3b094c94c4f95a3d21e1a7c8c243049e39327c5c3031ea93bae29d853d1dd53dae3638f6a9f030c447aa4f6b82ba125c94e4f67807250727abc49517a53d5675a8e8300923a6479fc58700720f9440a87c3049a0a4c1084f3b9f8a13f47ec4f3781c6191c3da4f2b8f5a1caa780d37b251519963818664918301144604eff8b3e011412482269df3161c9104eef9f6a101c7974eeb8b3e1674772cebf080e3b5276dc5370a763b0e0b284f69d1314ec29e859f0b3a3a242038e9c9d632fec28c8dea9d53119c08ac5370a7614e46f28deb1bbe37549e38519022a2fea739c79d02950e3e2ad8557071d394629d853d0b3e167478584071ef11796023859d0b0a14dc29e85e5019a505a71cc53b0a7a3c7c2038faa9a3b00f40ac82531a39384629d853d1e6a101c7dc4be78a7614e45f34e0f82ba13da6ffc53b0a7a167c2ce8f23080e3eba42ac5370a76056c27840ff89fa09aa05dc8371ca1012602480bb10aa3f9407f85370a76050434084f69bfb203c440881110b637f4295852903aa1c0420c4dfd83c2479c20c48559fe237f442a88150f36131c7ca80bb08ce14ec29c8eb1093600dc1ef92611eae037c6ff8f6b032a041a6ffc30f009137f6188804890ab3e5405d846710aa0f8a602cc050a6e14ec6ff84d11c11301629b853b09b637f205dcf9500922f847ea8e7301750fce02585a307e502ee07f81410a6e14ec2788dcf1ba213447f240499f2a4014024846701750126024885580723bba428c7590a8a1fe695a86b2809301247078ff109fa3f02024ce0f200a163c1f388111112202c3ee881501fe38e429d852d0a723f541ef92611eae18fc0248eb117a63b047f286691fe2401431f80ff09a6136c29b853b0cd6147c08e8c04809318fc3cd858f07aa214c06f866b0cd207540b8878105ea0bcc28f8507070604a442888550fd61fe43d793d700924cf2707d0050b1e0f9c4088889102a1e6c40587dd07aa03fc71c853b0a723aa47ea83df24c23d5c102863f1fe238447608eb110a6037c33481d5031e0bcc70785250cd5383e29b853b0a5a14e429e8e0f1bf204b43ea80b910821e92760c49317a5384607f87330a6e14ec3a085391fca1b3c760931f1c213b0629b853b0a72134c9ee4eb78c7e19aa756c12b03c213443a992e30a893aa6802858f07ce202c418863d08960384758826b06063d5a132c6a509ed03fe7e090010bc63e547f880ff1faa13f4238883504ca401431e844b001a00142088e9390420fa2132c0ff1faa3fc47e084fd1f2a11c4800883504d63d5c132830b1d6120d62f18835106e2094408841100060fa2132cf951fe203fc7ea8471200200dc070826481ff3fc48008f950a7614e41ef92611eae03fc75880370916037c132c26507d103fe74980fe9d43037495640bb891e11dc05d8eb0880314ec29e84009d2b1dfc4084e9382322f4a745c0e1020139fe29b85391806381c28c8e0a9ce711c47f84e6f8f2e394640883e2895700dc1329208883312b42558419082e4a22721c5370a7613c205dcbd31fa902e605c80bb0ef12e2e45186b281ff03fc7f885370a722e2c30281bf038e390c18881aa9c870c3c07fc0ff1d6240147f885370a722e2c302811d061a2f4c7b58fd50e0e11cc5c140ffa00a3fc429b8539171618140c581bf038e03dc24681ab06020e9c7ab8eef01be18fc01a859101fe1e4c3cb87990fba1efc44d82f3042619a418b823d1dd538f629d853916fd384e1208b5e97171cec3998b818e3a0c3c38b4b21837e071c29c8b8d0a3214545908b81076a04740d54a838a6e14e430281bf038e145c28a8b83023a06ac05680a3074e2d2454182d916d918163028e13171614945c74e138a32147c5ca426584ca20526fdc53b0a72145c2908dfa9c0314ec29c8e010a2a384a71bd27b020138ce26f88491019356635285370a76136c9e94d1d80a201d25ffc2a1044d2f9e075846497a714ec29c8bd297c3193494b4bd381d6117a5bfc3df24c12c6e18b82f2936f17145f08064935b20343be88150f1e167402385c505ba0192200c05308011c463a98710917b1d9c95348b998061fee28b8bfe8fb7178c3e9c58b16fd1e0632286d905e91bf629785210cc622f495a86ae8c830e7c948460596364f3458e45e58b0a10f431283e10a134dec2e243b984a248321c8c04b044d)) (q (ReplayFast.packedGroup 6 0x76c0ce474183b24d22380c7592789179631f82f28a0b14dc29c8de117ea14946f342638eb207849af87d4820316e47c0830502021d041318585255a037413284a981c2037c7a743b998fa133c63f42658a7614e432684648203045408080510e82098c1328a830b0a00dc1f3880d0efa14ec29c83b90c9a119400a84a90282356403a823d254912a62c2803707ce20343be84a90c563fa21dcc74104c609942c2803707ce20543e183b90e023b8a254c4070b8a093477143b98e82098c5418585006e0f9c406877d0952134c25383b9254912a613185370a76376c254853b09b61a046ef44a98a6e14ec3d841018e82098c1328585006e0f9c40a87c30f3603dc29b853b020214142f284a909361ec66e784d11ba117962f28e69244a3b8a2f2c5390c9a14ec23280dd028e041c0ca830f1cad141608082651fc2051c73644a984c609945418e6904a21792080c0f704ca06fc0e6816715061d041318585006e0f9c40a878f0f36202c29b853b0a7214f45b98b7116ea2dbc5bb890d10d221f408080e11f9a1a049e3410187da0f5c08080b90ef2076c0b88409095239a41289400895314b425484a71c6a1ec4282487d8a7214ec3268ea108c921a607b853b0a72146424d81010c9a0374232474184ca073429b853b037e14e47c4874101ee098c4348e5d02ce051c5b98b7116ea2ddc9e3867916fa145c7c748698e8214ec29c887d1f0a19342328ecf01ba00541318587006a21a408a8b8d80a20504129807490fb1d040708ecf006a161c54182651f12129c131853b1b9e1a046ef8d5910d309349584855806a47fc109426584ca3e6c1328ecf0b0e21a454183d7080e21541318035171a3e1414982110f821e643dc81ff1efe178c3db86471e9200d45c68f8501c20c247af8107032a3e3a42ac4070b723d5424b885510fa397245cc8b9180121a6132824d1d9d18a641e88a08773093476f426584ca18a401b8263171a1b1c1dc8edb1cc90ee62c283e7101a1df420383b91fb118a62dc86288e8316e47c042658b7218a4132858504c600dc1f388150f863bdc380c24d042509962dc8f6b1eaa038418782648c871d6497d42658b723dac7aa80370b0a098c1f3880d0efa20543cd81070c8609341324643880e4832132cee9032a3b2208ac5b9022a3c7c1328f551d823c643218f6b1e6a11cc7914643822a3c7c2dc82651eaa3afc7608f190b0e3c2c71c83e7101620c47918f151f1603fc78146299ed63d52132cf2304c62a0c7858e390b0a0f9c4078881102a1e6c4058831102e099478c8e511c6214b478a84fd088e112c2ad8643082210340408f2f1bfa04040c984190c521c042fb440b8a6e14ec721838f869213ba132c263022a3c7c78585851c723c2c29d853907be49847818e510a6e0e3c2488f350c7e0994956438f9e1614ec29b84ef17c24a5c3528f350c724b6208acf0b1506131c20387330e8216e42c28e3910d23d5475f81ff071e3c645e9849508ce3c8c367840b02290e3e1eb84a708d60f9c405877b10620e3c3db863d0c8e3cd41858f0290d321a47914e518a7614e407080df1e322dfc78148699c722a0c2c2826307ce20543cd880b0ef6101c29b853b0a7221a46ec8ddb07ea14640058041008e2fcc0808e4d0152028c0a0807090d338e4541858504c60f9c408888901ee131c29b853b0a72129c78c83df24c221a478184a301be4ab434092849c7300e475f4e1180020f9a434c53b0a7216e41ef926117a62f847818f551e4a3cd23f1c1ff10d249ac134440b9e6a1aa478f426388ce098c5f08e11006a161c54185370a76102c71c8f851cba11bc12792250fc63e2271cc46717c200d42c385370a76121423c8fcd1cca093c91287e38d8e1f04279878d2461102e233826317c21f8c242847908163f323f1c46704c62f847c2846f1f12102e29b853b0d8e059427942639c2200d42338a83080e14ec29c87e31e163e8423d8f8507be498422f92971e9203742b586391efe102c72e8f9d062e093413147e39c2200d42c3846701ee2a0c29b853b0a72123c24292a91e6a3fb41ef926108be4a5c7ac80dd003a15ac31c87e305e60c5c11c823d27fa1a94277440b8b0e07fc1eb8047244a1ee43bd87790f6e102c17747e39e2e1f8a708ce111d9e123c77e4e119c22119c5f08ede9c2311e47674dff903e1f02602c48d09023fb2541ca83180909960a0826525b1301629d853d1dc92a0e5418fc1080e301443ec0310b0e0ee4149887d0f863be2602c53b0a7a3bba5c6c49117c12c868fe8fda9507036429b853d087a1d1439987ed8b7218da2dec1a92705166e1988074880f39442ce859f1642101c233848f08f238445f08fa6880f2c842ce859f150638e42cd85510ab214ec29e85bd1c221b1c5c6840708023f043f683051e052e3659080370aa216742cf8a831c7216f470886c707ce202c3ee859b0ab216647878b8d1f3a3f043f683051e991fb601b83e7101620c43ee8e390a6e14ec06f92ad05e605040a1831f09e61fb424888431f4e12c42244b8d862e0c847a680df05e516f659080371dd615442ac85bc964316742cf8a831c7215442ac85b91eaa3bac7608f6b00723e9c70884770b7b4b641f385bd264d2c6e91b821295072c6c2ce859f1d12384435484c70e8216e439986cf1f8a2c847aa8eeb15060d1408c81591902) (ReplayFast.packedGroup 6 0x370414a8ce70e721cc438c8dc101360a5431680ed069a0d2c93a83d1066a074c90d8d111692342c66084db174a1522076c7390e621c646e080ed0e0a0c8a891c6910d65432614a8cea974b218c5c5c69117150c8e14a87390e6207ce38c8cea81db026c8918259205a0954864804523da08f414a857f199e0b947f5409b852a1cc45d28d0f184e177c382809b19b60f440f981f7168a2af403080772059026e61385650ac61d1c39c874507120b7c1638bc7157a32a49d6817b03d602fc7fc81d106e2432419180ed048a40b404d929524752e9614a8731174a486e3848705223d370639c87310e3215842bf90e521d2436c90e82892196022413e82af217a370411e8259067e406c022921b1b360b647f5c0331fd5486e16d85f51b3d370614490cb0ac2022413e82af217a1cc49108dc107a24b540fb93a72036091490d8c969b831cc4910921b192e0b4c6e0522d80a64a3a912c2d905aa318a910c2db05ba17d416b8aa724da319a90ed21b19d52e966158ba505c249b466f521b8e06438a8e9d1d3155e0b8454851dd999e0b8460f51d385c60b9460e4feb80ca3cde92f889e99174ad42a44ba598560b8c560436b81060dac2ca912086d7439c39c87310e320dac5d2833f19160b6c1c38df09917366c87382dd1b3e0e2c5718bef81462fa25d2c7390e621c648928ba519d5222e34886310d66228c4454ba5a1ce1c1c88e46ff817e0ad21b5c7390e621c6487385650ac21bfc14390d301122dd47fc827d218e2e945f7836b05f63fac64582d31e6d3fae14390d301124b5414c93a7205609148ee4f378e8e1d1463188b7048a40ac01d80d726ed2e9639882d71e6e2e9237fc7390e621c6404190e70aca1d1c3a291250dfe343c61385df1fd6336c16f82c707122af46548bc7017e4eb40f5817b1ff209d40e88371218e03b4122902b01364dda7f5cc2707a207cc0fb8b45157a018403b902a8dff439c39886ff07960b8479b91d28dff448487387310c063fac8638ccf24ea0f440f981f70dfe091472b902a8dff30ac6128a910dfe1c1c93791fd90ca22343184feb8e721cc47fc90d3199e0f440db83731fd647f2906c2cd1951482e00d8070a3ff00cc7cac0451dfe3e5403251fd854a306c1ab90d8a3f7014c20142f58fba0bd2868c6d927252fbe39c873106e206dc0bd83d119160b4c6e0838b17dd322e64b838718c5020e2dc85610e72322c04190d1052a0a24865808916ea165c13e82af04b603649d3817b060a0dc28f3d1e91dfd43462dc857f23ce439a041c0831915142628483e4a00710b43114083a00608f42b087390e621c748fd862b0bbe343c1aa870921e644142f193b110fe22143e891e91026020c78a90d1204e0224129827d21860a7c3108e39243a012c87e51fba00616e42bf91e78b2e447487b8311210600dc24583e724f60c44182908321b2122c0ca9242a007439c3158ce69917322c8014ff98ac2157c7fc4c8b8ac21ce4398871d19160a5414390d3011209f415790c7048e3cdc5d291dd992e0e2c5d74ba585b60b745d283d103ee2a9c1c58a8499171ce4398871d21c6439c3158289219602245ba827d055e42f41238f37192e2ebc28f931519152e96633838b1749401606f85e4a0071ce4398871d200640148ee862b184e343c123870921854776863911d048e3cdc6158b9d23a6149493a8c24a3a730ac5ce83891839401687390bd0c56091c61350038e721cc438e85b90ac2400c8028ff1060a165a802c5df200a3fac1708ccea00b3cdc6158c1b07062e72801c7390e621d14873862b184e094480d803b00a238ac06c806f157a0cdc800c2df19b5177e6878cc90bbe0df496a8cda936f01144058815101a47a43c7877d136d3fe61578237003609f27f8c73906de0dc4157808d04f93fae1e892d50bbe0b8c0fb8a87155a0e0c56042618e721cc41304fe58596339a2efcbc70bbe343a152c5630abe0c84152801d05fd3cde05192bf25aa318c54c82dd18390f6e1ed8f369fc316149be4fd989a6501a137cc8904dd30369438c0c835b133c0d64fd583c24a6a2a1c5150a8519962c486648dfb1d3c37e4d8f8b26363a7e6c03523b91fa60ed87e89f971d4c9ca4fc5899e486a715ce2b23f53c5e7928f16970b120c777491983b62462582cb851609243628c890c84c7133c1314fc1806a084a700c58525bd37ee6fd8e0081cf162c0734fa7878248ca7c5c51927b53dae26d93bc8dcb1d643724eeb84ae3baa70bc6a11c2d2c4e3748b129e53076c9a248b187aa22c2134c20304d120263b08808892b12548e94115822a3ca27acc33f076d3c9616482c3129d3c8e79182c1058e253a791c95f057e260a78bc8d1057e235a78ac585113d3be624283e69ddf163c1f34eeb8b2a1b0c95c4ee58b4a169c3a547f583da1fd237ec4d50df93b06348831c9d53022404291f49d43113c0be85109d1307a49d54e6d8e7e1ce432c92b69caf096403b45ad8b5a100a728c2dd05ca333a721c333068e08d271cc59f044d38d61818301035538c60ef81489c2f4f3c09e84910985246628c8544922f245c48c857c9bfb1a949ea4701899e1c025c9c4d70a4642da582cb0517262c142668e1698fb0eb493946198c3215f25f0c0b70c0e10825bac08904fd2dbe39887390e2d24360b888688a87132445993650a8521f60ed819a90d3)))) (q (q (q (ReplayFast.packedGroup 6 0x49c04f823f0496036481f8ff92071027e047931f18e1023e0938437011e020c0f5823f049a027c683834106860cb45a28d0d0dca32f204fc1eb059632840938299011f049c21b808e81271b342ee408f810607ac125812702da024c66d8d07058e079c3b08ca9042a0ddc04783cd178e20143d5809f0e820e7c664409f8e721cc429187170d0633da049c2e12462336410a8377011e2eec0ed92310eba02fc2b287470e721d143988093013e4bf46698523029a151c922886103e204bc92981d102d221a210ac7390e621c720b6c08303d6049c0b68ce6811f157c047416d849608fc126857f0c060b849188cd919be18843ae8cd101462eec79481db10be2184432882b24a6223431885f119860ddc44587e9121a00d40d8816d042a107c0ab84109987180c3ae8f2910ca2234318852523a60e0c3828cc30ac241b42ca83051fe2450a836c0d920d9474e794886124a61ce43f4890d02d2144c66b41eb824e4c5405181eb17393cae01a821083d71cc40fb83d106ee309c2b0855f0c064ecc1a1832d05320e4c6158c291832188c60d87510d220efc0b786d903d610c461241eb8a5e3cac3f4408f817e07ac04781a3073a474c99753278dae21c298ad1dd184d4bce27092a6a5bf06bc0cd52d5874e4b5292ec6d924b94afe0b786d920e9474e39c87450e621cfc44882b291171494794819fa4aa067a15cd2bf183d049e1cb90010abe1ce4398832d057200440098239024e0c3c18283d1036e06ec1b8932e824f049c80046f9891e0aa21cbd2251116309c55e82c919510ae62b0855f05720e9c1cb80af0036030437c42b98e8e1cc41e892d5037601e405782b500360ae2800c8b723a6309c8008abc9c37134470d52b19b3a0b6c6f74e2b8b46012c7158226a53b0b6c16e8aec9c7347a471c528b8eb64a2a930d26105b60b741628ac4a517077c979526f809638e2935d29d24dd30760438c1c872f2dd41cb8078a44b4a2c16e82c505ae2a4a45bd225116e0b6c16e8a98810715842af92b10106400a092c33f011b4c5416d82c51a41020e041812525624b7c99382550ba20cfc04680bf06ee1d1c9a18d9b24d64d1621b8de8a4d737bc3e3926b099e2de49ae8ddca68702342ca85b905b6367421b82db017e1d1c6cc934309b6133c5b1935d1b294d0e3ab82db0e721cc430180a31b322fa40ed854910ca223431885f50e2e367a92fd25f05b60b1416b8c30a64f4c9c99ed32918e20afc6995329858a0b5c619532785324bee97d931f85b60b5c62d53159a660b046cd5307830e0dd292fd25f18c60b0461d502980b608da80ad015048e40a297dcc7105a6366a448c05911214b7e7788082a5b3409412290c0a5af37bc26d8de8a5634ac409250cfa22e0a2486752b1a5624b4457b82d9067e366a968d27b25630b6c16e82d725614afe16e8a9aa5632b8c19f8a9aa487030492147c58b3e3bfc3e285c4a02f0a2480b41458eb6077c0a241bd879a06f435952a9808a3faa94ec2dd05b62b8a94dc6910df902360e1808d05694a2e9458aa3057e2b3a945c2c305aa30ea93dcc7105aa2bda937caf705b2366a935c4db1bdd49a67b593baa4c350b457582c1159d497e16982bf1a51489691288b71545492622784989f2b00bc7ca520b9bfa38228f5c4db1a0d41d63488129251140663ac81e109b61522092c12519cd394626d84d319f938765a38d0909a233fa60ec1a3015d222e44582cb05c62aa260bcb3105962c92448c3270471222e54882d1182d1f1e0f391ec8f2b108c02d84028f13200c3f587f28d4f13841ff462f9ca22ac2316c0132415088e60f82e3156105169eb8e1d07990496041830f024a0cfc093c3430bba165a092c0831de2492411e825904aa0cbc1a28b390c0615fc1bb830f061a0c0431786a70f1218b40a291eb210a41d480590710c7e011466782cf05ca077c1e688030f4233a40928e3109b2505a092c125024d05163018377061e0c34180862f0d4e1e243168145205a407480c9015091e037c31f8ccf059e077c1e688030f42049c0a584c709463382093c129024e0bcc3e38222828b18b41bb830f0d4e18bc0a38145199e0b941e691ed1006228c60e86b30d222aac21b8cba8f1343dc892908321b240ac8638037091e037c022888b2466041406687950f12018a445c147028a222c3af8890911733746588757111549260418ef10d4e177291dc02f20393bc618785969c571f3440f923e983b2e9466e91ed086e3422046c367011a4cba37cc23905691a9e1a391dc8c5f180c315862f1de23bd48928c1d19d217043538c1f199e0d1459c81df079a1ffc437911d16de1be46754c1d8c5618bc2dc87390e8a1cc439f86cf068e0ccc1a49245249240ac91d8e2b183a091c863524984a2307a910c1df2441491659282e1166d48ee26381df079a47b4401923b2489490e04482b4a47704ac0948cb909ca32ea91bd2e30a9148ce59b82e514e148c691882cf05c2305a918cc1d0596327a910c4db23d9224631888910799487655a82e519a5486e9659249101147b63b0934f101121ee43d8064a19313a421e4dc1999e0b3c6504ba599ba1fe61728abe86d71b849504323804602ba04dc09b05a20b3c557409b993e0b9455440838106026c1b540ed8ff2152204dc09b01da165487287390e621c7486440ed8b2a4394384911a8137) (ReplayFast.packedGroup 6 0x15f24c5c98b131a15f2a06c03b00e94f9634a812d0e721cfc42087eb27c94b8e0f084db27564d7c43143eda756218c451885f09b614bc34783ed278a1acc437878b0b061bec3bf51dd89ae078407e92e325651c8e30b8ce70e464772a03c4d70256098c9e2847b246d501622884f8a7fb092c88a472385321c8a9fac209040e1bfa1f6c1e12756218c42087a109b61a3c09584b1276e05241f6802f00c94fce8f184c2a7cb12bc9c5843f05d619629ddc4d909aa2d0a391c61727751ad6228927e8d631ad439186b0a777088c673537391b6235c2be5283a5060b045685365a7ca3092988cabf059a32aa95fd3bb157530f661e8ca0a5072b441618ae2987b0b345584ad19a420b645634aa5954a0b5415f8ad0954b30f41618aa4973b4dcc6124a87950e2e72610cab505923082696d3651855337e26192830979022e045827c98cf337c69682c1057e319a696cd2d05a630fa66fccad18560b1c66f515da70e433e8ae90ce98ef1b5c0b8870d2622066a630c12b0d1e0a9a62acc55057e318262acd2705a630e2622c38711492eb61e08c77192214d43a7937b065a0e4c5d68c45257e3152695c6d910e131861608c6098cb319416982bf1a55319661e82c118c94fc69f882d3057e34829f8cc330582316a8aec285052645729f3c129065a32fa9f2cca7058e336281bc24d047e40da9efc6d504421ed23cac79523f6096a9eec38917894d2660f8ccf058e3282668c2190db24d2260cc32d183101b6668843900d94f6e36c935f10e14afe05e81d5257d4f4e0b79074a79f30949e68c20a70b05bc0949200a18b0944122824b218940fe142903e99a301b430b938519a22b8c55882c1158d4f360f086fd0cc61c9c7e553c794e60b0453b4cd1a70a01b430b8cd105b20b0c6904cd180da185c9c28ca1059a333a651ccd1059a328a9decb31059a2cda9ddccd9059a329a9dad4050d5d4ec63488e26a70b0cfc9c253ab89b61d642a44ac5a7564ec49da82d3057e2b129dacaaf058e2aa29d8d3ab15222a4c1608a98a7574eac16a82df0592327a9d5d40f05b20b0c618538580da185c9c293ab275b2b1c15f8a9aa75701b49c2861705864e5616a8c32827b04f41955385983e2ac4036861705923282840c24b21014df69af816f0f494dee1d39354a6e72aec1648ca68e2307543a7852509b64dcc388537794e20b245984bb598522afc1648caa950f2a1c1648bb4a6cb2b041648caca6c72d5415f8b2c982f305c16b82c5164d4cbe09684aea487490c997535f82521e84451814b04a2448a7cacf95246d4d7699993c0a4ab49542a2422384460ae616b82b8a69f4ca460f82cb19414d261df869527261fca9a2caf905ba33a29a1c79101a54c560db8510a5fb37bc26c8dd2a447488c0a552f79a1e2f1c972c5250712486a941c13708c5498617b8640a0af43d41259056a48b0704195523182523b02906c1db06fe4b928fec76125ee20228f2c7592319458e34784b0a2af1ffc4044ef18eba1522486d2830cd5223666c8b3703c22cdc66c8cb119ba1d749f3409ba4c2026c55e85d1a41a336a04fc09f24be48c466d82c7195115fe6e08ce6811f2de4041c2db16c501b62b3808f067e159c047806d010615fc1a28b788aff0b6c1a28b628107159c047833f0105049601c83e68107159c48681251de2020c036828505260a4404780d90c42033411e857f0ba2096c10b822d055e22342d691630062455c8ddc047237321eca1545d18ba2366c6f79221268904962b3806d024a023a778c567011e0cfc77840e581ca04fa778cef100da0b6c2b3890d207b10dc6cc4ef18ace023c1a38567010601b4047903d067e07843ae82db22aa152404688630f423bc412d805f279604a41978d5c9de30a141498291055e3bc48a6503d8ace020c0368293011e16e419f81e105b6180c81e915589b6367281ec75d23fa152273ccb3d25362d223e8c4d709b633e2367c54910c6217c3f5882b084239e4677467da70a052219ec6890b2d01b667387d10ace2434047903d0ebe10dc672806d1672096402f87310e7e4554674833d196604a499a84c709ae1b3c33e8ce0a2ab01b459c805f27820cbc659503d8ace40f404747d199ce159c3e8513189f2113c27b5063894a13da830c5a307ed400e0c3817f08c51f46041808f121a1f4412a859520063284167903ca0072434066808f047a020c2bf86212006418439c873110d2415438b905b0e0633aa830c031118208443e0878d1026019402080470b5a227c8985003a00621a482c5003918221a489c47d18ac2157c3e8829f200540f619f8cce8fa3096c066823d0ac2157c801855f0f2a085c2bf82af20c618ac8aa903d20c209a43e887b9042200e482b5155806208443dc87c10fa21e34032804722aa09a48dc50638afe46ec446906304d21f449f251bb806208443dc87c10fa21e34032804722ae09a48dd51d38f1a0192836c4db0eb23fe60a591f90d5d3fc68f483909cf34f5c65a4e519cf21ee270ec01d00e1330e66882e515652436047833f0d05223681f82af2071222e1d1871c90d300e4a0a4683a4d61a0a400d1e501a50e462d183908d0718bc673463199620b9455545f19ca238722a3c1d903d70e24452416da3ba339a093c84f1001027e92f9231184d023e04781270ac2157c14c9002811f023c04182850526)) (q (ReplayFast.packedGroup 6 0x266c4cb92b7194e1cc40fb83d10c06342c3a78723067e2e24180833b175a331c6688cfc8e471d3c65d86910c061f4467a85bb1142389c1c98cc68ba31cc404081f707a20ddc2f8804300da180c29781e10eb2136c19685d10c2a4dec9d9833f17120c04416872319822f2c6568cf1185633341df8129017a4df2391c4db0eb20784297804300da180c54387230a8a14945de47238d22218c42f935f0e452a1e30a8bb7193632d465786930a4a0f0405e816f06764f0c900482d8eb21e1c41688d991b22f2a416c691077e136c3ac81e10a5e4f3c9e6935f1a563312349c97d12f64ada2e8c4db0eb2078465e93b3067e0e9c6878c27178e140e292935f0843218c2a241afa80a130a040c043035e108404093bd14e110869888cdc81030204558435f89b61d640f0852f27561f1c91b885f031a1e0a0bac6730e31020602181af257e136c3ac81e10a5e2b1411e85f100da180c2e88615194602dc41693ab10c6217c3d087eb114620ac2108693150e0f041668983130a32c44a892b702521a449e083591d82448c43a81490f0621bc98b80df01020d7c28187df02e92a1e0f093ab10c6136c3ac897912ee326c95b918d06b238aa4a8c7eb1306261465892b702520d647608cd505d60cea43accd310ea32c2349c043065e2b120d7c043035e0cfc5da41af808606bc19f8b9c86a3114426041af8e624b540d7804306a20cfc54384db03c21d64297804300da0e5c30a832d17121a4c5548aab155a2acc5a083c1025205bc05e87a48d2701b4021839717121ce43988b3b12a21a4c95b8d2d0cea2e961d4871897131cc41c987e1036e0f425a0ca9126be2aaa349c4db0eb20784292854510c62d0460d83830d252d06164935f19351a4e3498c1a92a325e4164895096773c944bb47e18c221ce41b8837304160bf413e8027256d0d463ac852f0be2010c03687390e622d145388b311206241458a87e10c2a079405a92b7066a2ceca0e845106a2217c7948b4116910d461e086030e7e20ac990835107d61e0c09184c4968319c438b41af8e624b5419f81ae8fa32d045a387d11a112d069dd941519e9264667b8875197923666608cfb10eb04a48ee41af80862ed45438b9d0eb250540ed87e110ea066629192b301fa477443081af24a60662446c32d155521d66108ca48fc34ddc59246238ae6188a3e5c1e10df91e1e65d8cb7279a33022f8c5f100861e0619f934e8e47389c60d46fb82f60e7417b83708d6b17ac9c3463ba56a1ac2318c7390e621c6a317d2df029118762d985eb0af9186e42788748c3316942ea45f1808637022f3c61d0c3116fe27c92028b771d3c33186ae8087010c30b8ce687db04bc92c4043808610dc1f644bd99d22ce426c8ce0896305ec320441d8e62180c5c483af166a389c5a443ed8e460cfc317435991464f9432d93c486a31ce40b4817116821164288433b8e721cfc22886750cb10bd61ef83dd132208944be4043808633920f9c03f0241010e391804303e60d4459c41f38086506c0f982f519d2133c67142f580da187c30d82f506b21d7466781e71de2218c42f833b19d2228c1dd852f0e721cc4301869110de1f1c35783770cb61bec9f287191a010cee3918b39067632ca1acd3f5131215f217ac7230c36187c310806d174a330c9198359067618c417a84cf19aa0b9455b42f58d221d7417a82e503ce2adc778886311464f9432d86ae85eb0efc3ae852f0e72180c5578cd503ca02dc416812d1de2218c42f884110de1e0c25781690a0610fc2888cd683e7010ca0d861b0c3e1884036873f03e610749fa83ed098e33a426a82f4883b131c30d861f00da1cfc5d2923306b2135435a921c83e7506c021875d0a5e1c8c39c87310c06333c59c8ce90776079c19d8ef11966218c42f8691114621bc35787c70cb61bec1bb81f287db50442be813307be0f742624359a6e60b944c189850af90bd6670845105cf130425e813b0805010e39183470085098e1ef83dd0979010e0a085bb0be250849e1941b03c21d742978723047a186c30f862100da180c778923710c6217c3f5826319ba33fc65f940f07760b943e38695271618e4021886f01be0d6417a878684c705042dd85f103c23bc443188a328424f0c3ae941b266a1c8c11e861b0c3e188414f806d0c06098c06693f500860b9c3c383bb0f8e47a41f6918d1dfe448a1f6c1e112fa32d465c83ed0af9098e0f08ef110c6228c3f5884110be1d7491b852f0c6210741df918d0d22448c7608263278a501c258886f0b7e49bc06f863d0f9622243f087810cd516ee252942103c21d74a0d8723047a188414f8603083a03346598ce9025246349e0869109b64eac91b804510c600bc45180650d6638e43c3435b82524f048c68f9522450b9e0a0875d05ce32c444687d92782448c8f4835a883b07843ae852f174a330c31886912782136c1df81291de2463491b886310be08047158045005e228c415886f17c2107403291230d5e18ec2f388d90f0e16fc2dd87b6a8430cbc39143ed8c72501c1f646cf84160f7c32b857c808717c40f093c3266a48dc01780650086011c02286cea83b14bc39c860316762ccc5388b3f077e04b434881e5016e133c2a4882d10c6217c420886f0f0612bc2818169087e14445a0541b867e1c8aa0ad3bb0fa22cf2a08c903120a15f2a07c9a11346) (ReplayFast.packedGroup 6 0x19863ac852f0782325c6238c570d2249743564645872e01b45c4861500860b0c15f8603065a191419f8aa68c8b136c3ac81e10a5e0f04292854510c6217c3f588a30fe21ab447088e515aa2b843489231017a21bc35786450cc205aa43ac18724951e0628c817124011c8e02f814a8a07020c0218503075e4ecc19f87230f02066417b8ac905aa30da416d0730512420a281c2b9010601b43018503105a21d49bd8b89065a0cfc5e68bd917aa2e7c5e783bf0d221d3c29781e109b64f6a43ac73103ee0f441d38bd6905b1cc428181f707a20ae4041806d0c0620b430a832d17120cfc187830110ea26fc4e08d4f1a72345c68f92b71cda1d3c29a83bf0d220d6c36c843f1a7621c419d88410faa350a43ac1d50eb2136c0cc88751a36272c4e48d3f187e4adc736935f08aa218c48c8d4890eb136c3ac81d50c0614942a2886310be2104426887511b222944a9935f134d23663ac852f13564ec44d448a5a56e39b419d843f08aa1f549c08d4090eb30dc9af8d14905b07546a58d530eb2136c2928545065a0cfc4318d1926be30ea281c2b90106010c3988503105a4dec19f8722905b4b545eb4503865a010c036860303aa0e5c30a8b890a062b346a78d391a2e347c3a786d90a6a02dc1df93d28a070cfc28147e98a4a49543f4450389b61d640ea882d15262b4c2818ac2905b0b5461f8c35185a30bc29280b7077e4e121cbc33f072d1e0656682d518711c8e54482d5173d06663ac81988573189404180430f0202320ccc4db03c20662041c083086e0ae2041c7230106185c6f4472380860b6c4168083207a0ae21adc74f03aa136407e8663073d020e1ad861716f21c8c1ad808300851c8e14c861706b62de41ad804305ba29e21adc61706b637bc1ad804305b61c8c6ce41af835e1312391c299268a0d6e43a823d0e460ae40668617053e22941ad8d6a914b0cbc43ac82d0c2e4bec0214723808620b416d82d70572033414f88750e46357243ac043105a0cbc98f482d85320ae630b804324d60cfc30b82b924f6010a15cc33f0572010a1adc1e12756218c45184db0eb20d6a3f0c6730c611ed614490ca8f0f0a4c142908e8e4707849d588631146136c3ae835a8df71ce439f8d5f1ac2355422a82fd0cb10206104820704164e8a021c081068e010a349c989130e15f2021c04326920d0c04045df8b4a1762040c0810bbe0d1434946d5987a333a349c043269119c61bd921a8c5f16e489145f183ca15222efc34101010be612590328103020417c8437199e010c61e45d18c221ce417e8670884303f40ef83890a4e229440188050f421eac317416b8d2204a41e0874f03aa1f9c3c1886f27ae3b040b593de883b16b426242f9810210d417c439f82521a449da42f98102010c19f8437072d020659c8ce90be201b417c80811a0e265c4cd86d482eb1a1c38d40818102028c17c841d0be201b40ba85d1073e0bdc3ac87390e621a4c2bc86730842177a349c6130c22262c349812923ba24b449592b6873f0eec3ac81e10a5e17c40218ca9178e32f44c881290d0e18c41bb839f1012051466487ff054605bc3c145d18eb2336c4c1898517764adc2e8887482eb17c4021806d0e461bec3c3817505ef1a1c5b741758e721cc42ef837705ee05d4309861113164adc49692c51301177e26d87591012201443385df0c2618444c592b7256624b23c3c043065e027a37dccdb130a1b5695b85df8ce62dba210c3770e310be620e85f1008601b430182f91a0e33644cb899b26ca342c30a875b03be4adc676853508421f84663837d079a1ffc7138691065e32ea210c5350c7233640ef875b0776342c653899513321ce43018bc507120f3440188050ffe1fac451832f197604a434881451d823e9c713886f044205a40b8816b0daa340c3da86610a221abc22a87d085f3020405182f90bbe136c20e85f100da1bec67584db0eb214bc301842107764b945db892d125604a434892b70f0e0bac17e8ec121a22ee23c3c92b125a4adc33a8603067639b45e0845527ca4c9c5e1442189b61d640f08bbb12a2149421042f98102028c17c472392ee0cbc79142f98bbe136c20e85f100861bec17c832f18cd0be626d806d05f24b945de42f989b61d640f087390e7e260c4c28bbb256e149417c86750a8a0cec32c886319aa10fc42087d48df74bdc66d45df883a17c4021806d0c06177c39186fb0fc233ac0f08787105a1bf43488cb106fa32ba3c3c7590a5e1e1c9e6869119a6331471391568fc305ec1ce87e08df7136c3ac81e111b21bec37e869119624b945db482d99a60df46624723883a010c19793488df7334c9728bbe85ef184439c82f70ce31f841b7818304f9177e26d81e10e721cc466d8d0f19ee4b949e686fd178e0ddc2ef86910df632f220ec081276610722e8c67116dd10762e88b4716861d64297806d120a17c45a28903256e010c5988731010207dc1e8860316920cb45998691083a0cfc5c4830106762c9459a8cd1167d10765a38b430eb214bc3e88b3d0dfa16ec0ed88a1083a2c522e8c0810ba21c8c9d98d108e4717441968cbf02523424297806d134617c468689a1256e010c6558731010207dc1e886030ea61c8c67c833f17120c0419d8c291996334467f47238ea647749bd8bc88ba302042f8804300da1744683832d276632ec30a8ced0a6a))) (q (q (ReplayFast.packedGroup 6 0xec03849fb95ae27ec56e4a0f85a2344a506c63312a1282e50682cd138d281e546838915f9280e544838915a5271650582cd138927fe1668d1893f70b3c56149a387f201724a8c33f12a1266e1668b628fc70a843f1495192a222944cd4999934627ec5654991933226424d1c9ff05a20b346d7499993460b944cc49ff9a4a0b946a2499193222c2a4fdcae7059e2c224e5c2cd1a6127261668d34937f2dac1668b56934f266c4a8d42712a1268e6dc82cd1a95266e57b8ae3059e2b1a4c5c98b133636fc1668d5093374764949498b93162c424cac995284a29dc1678a7293330b44693499596d229fc1668b5493232b341678ae8931747645764199828249a40cc84d91ba1261614e83d1011206dc36f497781d612624a9c8eb12a525ce69882cd15e9256e2818759231a24324a9c73915c62a2c57a88ed25ca4adc3218afa92a334cc1668d9a924f0d6c6cf490d97b635749728d6c920b1d3c6de48e58ebe0f32470c4db144523660f0906c91a7299450582cf13891b6e3ad83cc8cc303ac09045039be62fec9728d9c86770df45f142fd8a060cec17e8661099e2e1a19dc5030676386c36d45038a060bf433084cf16ca0b3c5a842fd89b6134c17e450386761b6c26885028c3b1d1c39c87450e62096c14e82070c39233e6b28d7317ba4b946b741bd8eb606f236fc73905360dc436f48a5814a020a43ac1e703b6078458b449d96fe12723ebc4d909a6373a37dcb7116e6132c5bd46df8bd60a0236dc6db172d067e12d832f033d1b6e5b582cf16ad06be39f81ae8cc32e443308b66835f13140d783df0bcd19861678b528c8b4f249ea4643876619cc955462384c64fca2e8cb6703aa2fb22dfcb0524d2482a110c4f909ee1cfc0d782210b2e4ada281cd47059e36c217ec2fd1a8511665158a25099e28721cbc75b0ebe37ba1b5c4cf1b290d662b68622833f1d1c39c87450e62067a19dce251b760b3c6a642fd9c2a0b3c6d642f7810e02140e842b9844649ea02bc057080507de1b582c3275905ae81f902a810705ac0fb808300860d0497d41f782d6020c1a0861727e2010a0cfc5b3047505ae1a280838086020c0b58503033e305c9b1419f80860cfc0b58083169a0b045b1416b872e020c02182b90cc20afc0b5819f013e07dc64a419f82d6010c19f8083011905ae0cf816b00861984160937b1b3908869f084f6833f05ac30a80430cc20e5c041819f057e31945d88c7926764ecc1c981d5065a326462c8c490d5a05bc0948fa70fed067e0b580430cc20b0419f8d9c83333dac6f5416b82d60bdc0cc80430cc20b04110819f0c22010c04184f922b9088621b8396833310d40cc416b80860e5c33082c102d608845f742e789b60b9a110c39703ef10dc0cc419f89b613646d3416b872e10ec03680430106198416081f708b218540cf816b1b4228145038c55256e02f429a8dbd03aa0f041108d7b0d5a05bc3fb832f036a04a46b142218a6a1d3c0ea83c10c0621d417e8db5067605c436b8c611b5905ae03680430106198416084590c2a05ac50a8a1118ce368c95b80bd141e284c26d87590a5e119c0ea83c10c060d646be825f02de0cbc1108d6686b321d417e8db706761e040958db282d7136c3ac852f03aa010c16082bf00da1ce432285250a8a218c42f86430b7e0d640b592b686b308241058a01260e27820b5c4670cea05ac37d832f189a21d462f416b8c72228c3f586030d22448c91893d706b21abc2c1820505d60a8c0b5833b13fd16fe1ef850d14051166308861306ee0dfc1c58a15142235f42e8857c833f07dc0ea80430cc20b04041806d033e36f45028a071b4e1d3c2938663256e03f463b8db506b63f646b18dad08b216fa0cfc61100860b04036873909b6067c4fc89fb1b564adc3228d790c860bf46d28187270e0dd20cfc4db0eb2075407e92b30a46067a330c50301060ae4699450388720e5a22ac6d907023f2a1cbc08300860e5c22a850305860afc19f8a6e8c8b149435687f70f564832281c083072e010c53982d5164e0cfc22ad3c705860b645a543978106140c1cb84550085140e021850305860b04571450395a2010a210c4d90841115619f8aa4872f020c0cc8435072d0dae9ca8ac6833307dc9d9819885cf184c30a873f098e13646fe82e7144a37445118451256d0666021850305860afc322836b03ee140c04183af00860b0c15f8199067e2a120ccc32d09b61d640f0852f0c2a1bdc02182c3057e01b4301819917120cfc54e88cf11a62a5454b825f02de0886094822086d707dc04193b3072d0aae297836b1231088634883c1017a3e9c3eb88a710e60aac89186af0db61b7c1108583121907de0218503057e180c0fb84550c2a198499d833f175a324a330c04305860afc322c33f154111560fb80430a060afc15c833f191d07de021850305860afc1e082b9010601b439886030a5e07843ac84db03ee4b5422a8b890c8a4cec196833f06022e845d9892712522e8c348929b256e1b644388ba906760d645d546458e624b545454455a5aa0cfc5d741f789b61d640f080430a060afc1e082b9010601b439886030c8a07dc1e8832d067e0c3c1808377072606643308615114a25d44b98c7b1896320c95b8e6d017a04a422a8781191922963ac82bf0a4a151442f87f10d5a190c628895b12ba314c95b84551cd9) (ReplayFast.packedGroup 6 0x1cfc18f821705752ede21980bf23ee16d602d85b4976b0ed438f4bb38b9a17242be4bb1a3b608ea2dac5b508052ebe34e84c2975b0da49cf4b918c2e47dc5c882b6975715a42b085da974708e4194874a97432e9c0308b18973f05bc9cd81788cab006c060823923ed194632a86510e952e7634d874b0caa13125cbc47321dd2e4e23b910c9723030413f4b8982ca395a5c3d28f0b52015c02d91f6970b16ac11c4b818c9619243a54b6f82ca094c03b4b6b84aa4ae25b4c1d7277d046e36b851b0e15043e087811b259d11761b880f50de61bb422e487d871221f25b2c68f09a61aca551c349068a1772549c12b09a6458a3b1c75d0be101ae3b1871680d301ac0008068833f2a4c61d8aa3059a318a096c19f02592a6677285d48feb1dd43fa4a9395320b941678a92953330c41688a9896af0c3c2514b55991200b4967805105752d4e10382bc96a3193422e4b4f8ad617525a5c5a90ba90ae621a80a3015a0ae41a5868296232c4416c8d0c968f337494e8dbe930f261c4c4802c9683128c24d867508c90ae605680a3086a0ae259fcaef1ba60b946c94b3b866208e215cc2230572339a598c05300e52c9e39c872d0c6d2c96343871e961f0ecc38f4b0d8b9a17243714b0b8b96173c371410982020122081c109000a040a049c25501252c26023862b0b0209448dc4b058b4a5062581c3a524e92c066278ba706f6316a57ec02f1df12bb628a8fc4951b164c54644218eb210821a8c69b06a12b9e0198b8495c31b9c9854add8b6a40a2569c6ef2615106629a841894eb2b4c53a8deb0992377a56dc0370fb52b5e08c84a295ab1d642a24075802a007403a4a7595a6135453a4ad39ba237542678dce95a30aa48d54acd80a616b2539ca73159a34cc1638d9a959b0b2c1708d20959707042884aa587ce14a442cc859101d2a862c98f668bd30ea499d45af954a2a841278241228508d62d7823484d317a495e82689417011c5054ac3860a0caa559d0692066090c8124a8f951e4524890824120dd2a3e547902b048640e2547c24f151d2aa6343867b09f12a9e24483e6954b40d4813824320d52a8688d824921852a76104829c952b431481b9014951f431c1249120951b162c2c291209513161c2c6859323692a1e1219350950b124c3304a81849247fa53dc889141318f433549af935e411c80d8243205d26be4d790e5049242f24d7c241049e44aa1b5c36b1b3925864b08a7b14120b2c4d74a7b85c20b1c4e1496192de2554167896094eb132c6ed4a739866316c1678c70945313e4277813309891c666ed84cd16ed098639c87310e32098433992b691c331cc63784cf18d50b9e47082e6944731cc63784db1655283e36384f8941b31cc63484d518dd282e01892390425281e182871891530d1c45446578cae2a12501c035202127fe2c6821293f7162c93249cba0924644873917b11d300cc78a932527f5174647485d093931ce43988b808faf05c40b78d7e8ba321d42e846fb8df61f5c6ea84cd1bbd243e8598477215121f60b8851910f9238651488e1121d0666934819916ed27162618644937f03f45c9495b89b636624a9c1d526cd25465fb84db1631243667284db1671241659c80fd19c123a643a81df03b22c72452c4f908a613da432c26d07360a723f9c3b30e721cc438c8a230ce64a1a3f0cf2924ae05e23cac80710110b9e26382e68f23198c26a852116511c8e038825a8453012c11446438e9e136c938461d81ee05220dec691037a16e4094928b26660512309c7e113f5034e1a28083015a034a210c75b12090b9e311864481a70cfc4a880d3086a366406982e712a210d44e542e781060b9c39c873107661c72173c951086a020c4a880d3141a22945748b0d14fa2a3c587842116020cf417389528a0704a48f99123042e229c391825a833f500c0cf8da884431ce43988174833f0b3469e412d95ca2c0c1678ac881a70cfc1a28083015a1874281853f141a034c26d84c70c2a184c041873f013202ac322890f0f2a188a069c5030c3a185409681e50eb21524432879101a6017c197819e81a7079406988e9016e02d45a7419f825a079428187590a92218c3f5861d0a7e2834041873f033e096c010801f00b6016410b86430442130c486895b0fe62dca3a3c1e70a9104b61a28083015a140c4528a87065e271404188750a061d642a4885f0a7e22940fe861d0c2a184c2978a0d0e8e1d1439f8a1323f6008400f804f252a0884321816909862b8c1dd91ed1406281c05e8783137e04ac0968a74937f29ec4df8ada938b020c30e8a0d114a067c12d8021003e085c321895b14f118761a2861c91d3136c3ac8549276e21940d99342919f0eb493b461d867e020c056861c8c632264385461d865e18c404188a5141a140c46788e9132a18743f0ca0f05ca27fa318c32f010622945068503119e265447489fb0c3b1a4409483b303c21f843188a230cb6187402f906c919f26544e2832f09b614fc4df8a0f05ca233a4e2c32f132a27ec4dfc75926ba4632281c345114a0cfc28189bf1501140e0418a73015a020c19f88a51316282c4e286430a0627248aa46438e72190c51192b6950f136c53c40ed8eb21a3c26780ec950b03cc2314a0f941e3592539c8a515f1299634881bc8e471e8c3914a2387660982434c59310d1285602590609427)) (q (ReplayFast.packedGroup 6 0x25be4ec8225149923ce1d6927491bf237c11288f285670acc476434f919a346447a42b393ee0d3c159475d92de29843ae8a6692df1d5c3ac8a5e8f532a3c2d78709135d19e61ef811d093515ee4b78a5914be145c2d743c783ba41d21a7c33f004215b463c80ad004e1ea40e181ed0ae64b541d38e350e62477c13f82b6856727dc2bb80270ae60064057934112760cfc1598c3b0cf2297437a834f1056313469386170ee6319c5d183c7053615ec933434f94ba34a435d8a4912ea0d3c6338a6892eb25d41ef92a3124a01848324d298aee15941a1868a94bb00842b68769119e0eb41e88739037631e415d46bb94ba298a33cc9f7004e0064057893b067e0acc61d86bb1a4a19e421e4a6992ea0b8c5344c7787be1a0424c467998ce28bc1d686790e3d1aee9a083c90aee15cc1ef86f70dea20ac6268d270c2e1dcc96d8c670d6e1aec24c4c3b98760a6c63b4c678aca15b43b98c669a4f075c6938c8d12ba0b8c4f84d27a4a62184794896b05c6297a159c027003202bc19f93410aee00ac2b99275086a0a6c1d68c7703121bd41598964912324c41128942856700842b2856d003214dc0fd877500e6176454a823911220aca63bc3df271e14340e1873923e930ee1ef938f0a1a06dc39683d094bb146452e42b386520aca5d1c7730c2e4d041e48577004215cc2b69353036e06ec0df938f23ee1bd45d14be1a68e3ca24f7ca5713de0e0c63b482b9056147c2928a569057251c28b89448f4f1e9c293852514851e9e49f8521128d1a5e09984be8cbf1a5c13145f3823a12822d0c6870931080e1c1816f0db20ef43a88607016e14d42938c8d1aae30ec3d385f30fe220ac437865f02f24c245f085a104051c3e1c1870e86bb0f7c1ae4d258c420f7406484269a4707040dc81aa9a3f0f7c628461587ba18542134c51a38a46a423b91ce8e431d9438e87390e3e4d64628863685170a2c390911c98a30f741ef8c509a370f7c8e291a908f242da145c28b052e457a68cc17d271d34561ee86030c0e109c5184a4789b6134468a8a470d2e28fa68bc3dd07be04a409589d49a2b131c2688263147d1f3e06487ce9a2707a408981aa93ab27541128a3e8b87157c2b585c90b85340633184d9073d18a634787d50c521aba3f7c1ed074e06aa321c1e10c861fbc9184cff95360b6462d4cf1a2aa2d8a670cab105be333a66ec37d0f211f865f48d9f0fc235da66bc2df1b3133569d48546996b31c462d82e515352b4656891148b5b16b465a4cd3885a16d2539ccd315ee0b7c6cd45ad8b5a0cc48f045ad94e60f242008053271a16b415d81c3037602fc01d92f099a70b841718ae299a30b2c5634ccd885648b2662c65108c529ce0298a73007601ca661d2e5174d32d6029940c94e7014ca068439068229ca1b4c5ed06d20a0204fccb5013d32e626d81292795329665283d0996b400404184ae995b0ec418a4a8da1e2442c23c907c95131934231467795122a3487b858121e919b633686770af932a675493a6968f47ac5a24b119316265426c812c8ff32d1c588929d0ff1321e26a84c9190d099e3b48266979f42b423f90a8978f082402983dd00762f3a575c3ad25a52b9614a921695932b2416482c715c92b2669182df15912b3e2b88bc6915722ac5758ace994b06ec15d4aeb85920b1c5754acf959e0b7c6944ca38c2e034a64fc0890539327601b848b25b913fe269812b24462a4a257c0bf05750fae34a931b095e0fac27f84270c0621ba64cc76525b51a860218636827b1a8409e4c959e023c525e3c271240920765e3881c992708e4946805523e9323e11582ba991b05bc1c1819c98f714ec9ab4c79865a08e2633c5db25b531962b585630bb50eae0f683aa98c70efc09487ae8e4f36341c643618e4e0d82630c2490d650bce07182f281cb03940e84b538ade159c2ea45d78ad215842eb4a078ade159c2eb473d84122d4a2e1d2b70c6d0bb62e182ed18c20a72176c38d0b863b2c11f82ed1eb60a0c7cb858d041e1ef44408f7b0bc6483a2e1d3d11f2e3ce42e1828918c60f241e28c9d0786327c39e873506ee0df41ab8cad140e3d12631cf5b18c30c3403f4c5f8d864bd262cc0d9142531560ef81e314f931367748c4d1f1d314e29d853d030931362c98039189a3cc2628c6c314512c6e2c88b1b141131361498ff488f7038423d8c4b8c7a112a624cc49212a11dc8494c49891e11e48b64c479ca2084261fc7730c6d30f629281db1651213e28d88b2907f213c41f41858b520ffa0c0c18503010eae1d5935298774e243864c398b2a175261ac70d26721b6a618c44f1ba130b6609803501be49f20c3c1870de60dc2202c5a908091bbe2ca868a8303060401646eb8dd61bbc2be4c2b8b2211cc3838a088d37169c34d857c984f03749604c219f5e3b3260dc30d1eb92f6e29a853117b5209e413885b0a552fbe1818f4697832f2c5e08bcc97c71f0c7d74bdd90220f825edc81b0ef62094405840f00060f925ecc48309123f7a5e6c5310a5e2f325ebc23d15412f5629885330c7a11125e7c08900592f363818528979714d429885e308192f2629a85331c912f1e42584de978b4ba45e1c5310a6603842234bc1902e215a5dfc1b9097d2eee02383f085e7191c17942698bc6104210fc593043d080e10182688d33079c8fe43c7878e1a643a54bb98d1a) (q (ReplayFast.packedGroup 6 0xf741ef81690382070c262842704fa149447f894b125e250c49e81e1078204ac34782a684fb0f7439b83df038213140db872d0da2196c07e845904fa27dc965838910c6252c4a188a30e0109f61bb80210ada0cb419f823b24da4d4c95192510b5e2354494895504fa0e0c4ae427d8a7e0f7c59782d10af5087632d827d0ea614fc29780fd07ba0f7c292882b11fe252c597938f0a1a078449a81690382070c39b86d10e720ef421384c5127a250c095868f054e24bc159821d18890a9e30782a684fb0a0c013857308320acc4fb827d0516112e1ef84590da21b6436b86d30a1a27b452d894512360e4c38880f922ee46048c188350895106607e81e7259621ac4038c44873b03f4867859a869f098c32d8d19073a145c26a8a5b12360d3c1c39220869f135468c8517056626f405182c3069d0e7607b875301fa02b44c4839d0a8a07940f080a311950e7668c875310c221ac44c8807073a078462289f7074e1fbc0bd8d550bea354c386838126aa27c21cecd1912361b5c3868381070e242c4fb828f82f61fba131c46704c6346408e828f073a135484f83b10831135668c8517015a264a1cecd190ea6196c1ce851714b6246c0f080fd07ba0f7c7ec839f09a3292c11289d6873b0a0c0138573213e0e7413f907f050a4232147cd190ea6196c07e80270ae613441418381070e0acc4fb827d0fde05ec4f6890b0dae145c0f0908d0a8a0a3c318886089a3346405684199326145c26a426388ce098c24b830f0831116607e8c3d1652078447f44198ea614fc1ee83df08b2426c84c8e91213a427c292882b11fe4e3c28681e102d207040e187370da21ce426284271286106449e44598ea6196c29f80fd08b21aec854865f11fe25140f086d70a8a218444c870b052a134232fd0a90716134226ad0a909a30aa483f44598ea603f41ee83df165e4e3c28681c10e6e1314268838311fe252c22c894289a31d4c07e89f3121627ac22cc68f025607849da4263949203f61ef84c701fa1a5c13184591a9a291a22cc263098e03f434b865f09a9098e26383dd07be03f425f81b904c61cbc2a786970cbe247453084d91a96126422c868714c5132e1d789f688b30f7c26380fd0d2e0f7425f81b904c61cbc2a7891d0cbe298426c8d4b0932126c18580f70cb61cdc28681c10dee1d3c33c86bb128e0c4c0ea837113dd03f622c84c701fa132c3b68a24899703f426884cb1439116629f8459143a132407e84c714f513461ef84c714c903f626385770aca15cc2b684d118ee245c52680fd163e19e452884d9147d03f626383df01fa35367e8849881fb31dc4a185730ada15942bb8917005600641ef8a3f024203f48eb90a908d2429263bc4c71aae31dc6a64d579222134c51544d189a2287253dca7b1435132e51584cb14351346268891089ab135c26a4a47948e24526aac70b1aa71b6436b89ec93830eec1e082b31381354630386091a9f28e469289c09a9b24442668a1a9a97291c5214d49816e23c226ac4d51245350e17282d11a85351e1a0837d13ed29ee1ef868114f535161a089f69a870acc4dd4d41960627da69fc34313ed34f669289b888df11bc24291729a73285c69289b29477182451d4d2b8dae1d54386469787ba0f7c34b4d1b838e1d2a524ca4907be0c4424d8a1a94930c441ef8a491a3611d424591a0989709349964a4987be429c24d90af216242dc27e8471149129ee08c849e910729ec4414a8d82f60db2226c5330a621132524c3df14820d749c78d190a1a29240db872d0a9e1e9a532c1190935166e53291030b360f7c5468005006e41f48898d2b253e312c41a9116951b29942cd83df151a444c94f8d2b22060f8c40588171062312c0068269222d312e1ef910b220634ac07f8c4b21ae0c2c88c4a8d85c2299406c83df2216166c010907d151a03841f188150f3604140a08a1294cb3c442cdd0f114ca0b84010856d0032259411f91350b363e72532d0f107ba4654170823d04a6096419f9135235627dc2d18587041e1ee43dd91e90efa0e4416785c486bf00c42c68e4f04210b8669c8d3d0b720d7c51582e1068a0cfc1978a2f122227dc4e881df1a7e299269ecd3906be28ac1a2833f065e24444fb89d105c228bc69e8d3f870e0e244c480ad127534f6998814485c30b841ef91a123320d7451084fd235134e61a3835f85c2414c4b2824b21e10b8617082b3136627dc0158021004e006469c8987057e0d7a69ccd3b05c227dc63c835f867e2592170c3bb05c208f469c898910d2409469e82e5019e289c1978347068a10d405689d114562444512893b02520d7a69ecd39131234ee05288ec9a730b6416d88ed1a5b10e45134d2b87be440c27e910a9a531d4c3f442e192ca0be416f82e105a64b344768a2713124be497780a113ca24ec1bd829b21c2092c8214d2785860b646334c7985be0b24633c2b313651db63b69322913f162c44f42f9a5b208fc17c4c3b8b2608425d1d21f07cd2a3e79b80668453168c114478587221e1444b4a55844a29424efc9df044a29521a7c5250a2e0d3a4ecc3bf078226a24a6c13313b11aee41586bb129927264e4931885670acc14c89f694d30cb44fb4a5d8682244a484c32d121129661ee83df0a5e14cc29a8a39122628d4273869693b30f741ef84e7097d26be1ef89e5165e28824bac39324e9) (ReplayFast.packedGroup 6 0x1f41dd875b2516052c27f83770f3a1e843f380fb0ece088438d86d10dd221c40b487830162106c21389e706f624f20b4c17102d101f60cd812b01fa39cc4fb83a90ed20f0c159819b0d0e04ac29984a506ba00ac010802707be1f9c03e80fb928e270447b817101f61e0a072c007001e107c095868f0a661bdc23380fd0eb6077c0a58ff909fe22fc3ce87a10f46160c2ce883d0faa110c5048893112a22243be80e50b3a0eec1e583d3285608f40d988c50f6e1b74438860b142d03963ad83bb0d1e14cc1e9862710e61b74462855c800f0fac131868f0a66003c37b846701fa0f4c225879d0f4620f445387d51526110c02380e5019a107c1dd875b0d5e1acc12885830b3a09f43358893113622543c6877d00ca50ac00386070f6e1b7443940e5907a1f542218a9301fa1a3c37b846701ca1d6c35786b304a2160c33588950efa03e4a1540e583361f9c343812b0a6612941ae802b0042009c1ef82b313ee0f0c3b483a909aa01f629b81fb09421c6c19686e913b2062403e80e502e64daa225c00f0d0e04ac13180fd07be112c0cd861d0941135647b8061067e25aa225c0fd001e1a1c09583df083e38c407b84a0883f003c9d989f687d7003c34384a50a7e13dc1ef849885eb4b8456a42e180e20b820b4c16902e624d4320926105d648c4498428f867e27da13ec583282621e2131c00f07be1a1c2f9419b83aa07744664143817e323a007c3df001e04640a184eb0935050e5178a25033628ac007814303ce35120a1c00f0286287468c800f0ea6046407e83df1442145c2a2886311461c040f5c65b0941066e49d800f033628920d9cd25086625820cdc0fd25ca35120a1c4e30d2d02ce1ee83df0d1e1a444b7400f801e289421b80b3127603f4010801900e20b842708a2f086a06cc1ef8d19023a050c250819b1222077421488ee83671d443a78a66833734640a183dd0336070c0d98603084e285a0d9cd19028606cc47680b51a7106ce68c81eb04c608740d98a2b0d1e28720cdc1ef0335098e1dd83bd07820acc4fb828f135508762998531149507ae36b8a20836734640a181ef033605a49448429122604ac51a419b861e06aa0a1c535122228ac5138a1d11da2884095874f0d1e181c05b81dd0dae050c4399289108620bc3ea8501083d050e1dd83c118cd02ce00780b3144903ee05b80b51a9d02ce05980a5086a350451380f985ca23b2059c18b004e006421b80ae80fb0f2c15989ab065a0cfc4e6895d04324f5a007c911145e08740a1800f04fa27dc03e8a5b01fa14943a981db0a8a218c45187eb0f420cb44eb93d71972448c124833f12d101f607e85250ea6076c2a2886124a60f741ef8b2f09424e3c28680f702d2070439b819b098a0e0c75689ea801f03f400792e513ed003e00783770ea603f40ed81710fd1003e0b880fd0ea6076c007838b0fd1003e1e582b303d603ec07c85250dae03f43a981db0a8a217c42681710a0e223c43188410a5e119c1e982f504c60cb44ec844b016206cc03e80b5016e02cc46189a9136a003c32183eb107648f2225c1db01fa14943a9854510d614bc63189d084c703f4292875303b61514433852f1a76098a20cc3dd07be274c1128a34869f0f741ef88de84c70f2c15988db04c64cec4cf42f587960acc2bb85650ae615b44e3940f07820bd405a857a85eb03f40ed854510d614bc1ee83df2402318c0958a5513b907ae07e85250ea6076c2a288630f4207ac3a9852501fa076c2a2886124a621f4534426392f20f0430488730d1e1a4417a421d82860f7c10e85f311fd08760a183df043a17cc4a5421d843a1e844319018843b050c1ee83df043a08942f9853f01fa250c09593cb00be13dc170421d83c20f7c25080fd01ee04740a48129126107ae0a4812913a1050e0a18a6b124a196c10e88a703d50876433901883d71d6407e83dd07be1abc380869113bd050e32d846701fa1d4c131834f043a050c15981eb04fa24b420c86af114e219c2f880a5119909f607e92e483d70f7c4a583890a4a116436886d70a1a296a0a1c263069e1d4c32d853f01fa0f7c13e850d0d76050c4fb88752596218c430886b1146226440381eb1296296c1c48d2a83d703f40f584d482870f7c2868467043a1d4c32d852f01fa050c3b9844b1246246c47f890712421b5c48c83c10c12217c43786911211112e3b987530aee15942b9856d0896503c4e38a6705a215ee05288fc889703f40f0854510c6228c3578691065a27420c6c3dd07be26a411289ba8287196c225875301fa16bc0f0854510c6228c2bd821d0cb6112c2d783770ea60634936833f01fa4a8c0a1861511aa255405a83c124011856951814301fa07842a288630f42185446e8061029518561e080fd03c2151443188a30cb64a8c0a19201016202d405e88fd11de1ac430a85c111f5050e0a185f5a0aa0aa481345af86ee17d4483427d8cb614fc368872d04fa4e3c35d845906ee16bc47f8907071227dc2fac33f24da240416488ca8b5f196c368845906ee1cb43a980fd03c2151443188a30b5e0e244fb85f5138e0cfc9368971059223f22fac7530cb603f40f0854510c6228c357865b01fa1a3c34886b10b720cfc93692cd25461ea41ee83df12ce08944ac45af81fa15ee4a584d58d5e10661ee83df0d1e1a44448427d8e721b4439b87530a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c386819d033602f20cec0fd0b360a5c88c419b9456001c07e83dd07be28a434685ba831b1a442dd41698d221f2a0a5c663145d048650e8441135d03963ac8540816b1a4435740b382f60e8c689407d800e286c03e80b3016a10dc1ee83df033a089421a82b90aee15cc1aa8d190dea14dc515819b0e9e1b641de866301ca0acc4fb83c30eea10a40b483590e961a340a588a110de14c451040e58db20df407281e303be232a072c6630e9e03f41e68c351006146c45180e50b7502d605a893a816702cc05a8a2b0336251c003893f02460acc01383550ae60a044fb86630aee159403e868b005600641ef818d22b2454c23c9091068204820c6c0b51456066c4a38007127e048c159892f13ee198c3d386d90aee159403e868b06aa03f4015801907ba0f7c12f859b068204842798459044a0d5c17f8c4922d502ce512800714363464515819b0aee1594003807d0d160d5401580270ae60f7c331852102464abc05982b305fe0a048b7916106ae06a48c7416982d228ec4da41238db2079c66e40b39456066c3a786d9077a001c07e83dd07be089410e80b30246290c0c68a3103f62014439860f13720acc1be880883f7219c2a0418d81fa3494216842b137223c452287630c124a82059c3dd07be089410e8a2b03361d3c36c85770aca001c03e868b077a198c0c68a4d0166295c42784410ffa47048de8873082e354451c842b14bd06360cd8a2b0cc60f741ef8225062e1d3c36c81fb149605cc11083810f221c340f388af05661fc499b818c8443001c07e84ef0b3507ee10e819b14562bb40fd8d4715da1a3c331874f0db21e4438681e503ce22bc47a82b31c4e10b44de860f146d07ee0cd8a2b0cc6001c07e84f3123611542cd419d857210dc131419b80fa28ba05ac07d145e001c05a8527143502d60cd8007016a24540ce81d91a89067605a81fb14b2066c0038a31024628ac3a7822113720acc13e86070c1618340ce80070336291415988c7070628ac3a786d901fa0f4c43588b50a8a1c34920870f14861974436843b110223c416c85fa833b0e0c0b7819c84fb1d3c36c83bd0e56201c2a3422187061b640b783bd0c1e1cac0cec7ad033907ee0cd80071a4a10b421589b911e20b4452240b58336048c515874f0db205bc1de800703aa345c0fd8221137209f451882a7085a02d447842a781fa48042148a4284fb14d41534221800e345c0ea8d25056628c42a38535100a06d40528d4883f7066c0918a2b0e9e1b641aa83bd000e009c2b9827f131a07ec4dc8d25056628c42a382d90a6a1ffc478886f017e345497c8a4483f7345c0ea816f0d5a1fdc3d58fa716d228c421688f0833728ac2bb8565000e01f43458663031603f4015801907be347c957815d024101f61ae8007143601f4510819b14560ef43708437044210d40b9851d03f61b8429883bd144e28743ab86070d1e186c459422180fa088413182b91275098e00380fd0042006427a82e0844301f41de8a210dc2066c21a817303f714c451583dd07be08944a68911144e23b44e887570c0e02dc1e341b38852285a0cdca17085201f2091ca2b000e0f741ef81fa80fb28ac07e81b30eca01f452b87590246166c4c980a511ea07942a48863114628ac52b8759000e03f41ee83df145213bc39f82250c6e18bc4eb4123824610e447a412385b20acc16189bc80fb06cc03e8a24817b001c50d407d800e286c1aa8007004e15cc28a807d015a09fc05e83b50e4102f607e859b22b6444c14691cc80fb24ec28a80fd00fa19c4159407d8a2a03f45158aed08560d54013857305020e7403e867113ed01f60ed8a2b0eb205cc3708531077a01f42f480bc80fb03f4515807d10d6076c0b98531024626d40c680b718c6066a091ca2b0eb20ef400380fd07ba0f7c05a87810246088420c860f05561a34262834109e5088607e807d10d6076c3ac81730a620ef43488c630556183c52e40bd91de23741a78341017a183c83a88ca8367289c3ae80070366290452b8221146e349421689bd05a223d2110c52f077a03f41ee83df044225140ed816f25662184435925304c60acc4fb89bd068202f448d8fd518c61342131c5230e81088626582e505b623d40528992836706cc51241eb88824cba0d9c75d1456001c07e81b311da10b40f586070c1228c44da8aed0a2a0acc20c92cb10c6189c5c541eb800e07ac50d41fb8d1e1a444ea41eb8eba1b8429883bd145603f41ee83df15da14542a0885f10de1a444e88225143906ce0b986e10a620ef4515800701fa07943b1885f03661a3c2a181ea836706cc51541eb90de181c3048d3d146106ce2988d4301fa1d8c435885f03ca0f741ef81b303f621bc34684c502461ebc05a80b703d507ee303860903d71064692818c836703f43b1885f0d2221bc30489b305ca0aca0cdc341120d05a6303860f138503961ee83df0d1e1a44268400f8d1a28a2003ca2b01ca001c512800f1222406443188a307ba0f7c112875901fa2744094811901ee1a440f586ae829703f4357869113a104660f09236801f001c00783df09ee1682003c007001e1d9c50e83dd07be13845df854e800f001c072c0e5001d03ee651863681cb0f7c34381190941001e003891080fb1d6448c4007801e001c1ae8a20800f003c343812b04c61a3c29980fd07ba0fac00380e50336) (ReplayFast.packedGroup 6 0x4f400c82ab05660d1400f8207002e1c8a159c95f003e081c00b8a9502ca01ba155c029059e0aac0144019827a00940648029053e081c45e89910032096c1a28347065e017c4ca88d32782184a155c2cd11f10a8e26d9019033e218a09ec029053e2d4c1a38018804b2a740128017015e10dc09e428f859a00a2110c20b0412032495d89e283d71d9c927413d953a04f40f58287050a0a3a0f5c0290416082406492bb132e088446b927313063c8c0f583450af2159c2ba856f120648841a3940e844300a406682cd1e2e086619f8982827b0324014813d24e62a7419f8f16827b086409e820904420a744cb4221827a0acc052813d055614bc105820901924aec01483c1040e260c49581eb03ce1d840b7912722960a8c11081b5100a0f32159c029153a260c16688d6855704f4105820901924aec54e897e827b082c10480c925760aac159813d13c10ace105820901924aec01482b30586238a155c20905560dfc15042b3a4e60322155c2ab00520acc1628948856700a499d82c1126d0aae1418025002e02ba09ec2c10051032610480c9054e081c15980c9054e082409e82a1a1960a4c8a6413d854200a2064ca2d054e0a0c09e820b04120e1c1c580c9151a24da153ca9d054d0a3e01482070412432c15090bc8433082414e8f23005104f6105820904064cec052833f057e04f415589a50ea20a3c1b786d104310a3e15f8203014a0aac4d28751027a0cfc99d897f0db20866014894f043218241e0820706860d0450389a11206170434893d71e4e4e4a09ec029057e0cfc09e82e10596255a09ec203267602941478029057e182419f8203014a0f041058207027a0cdc155894f134a240c4bf898f0ea21b64299833913421a3c43888a30b822d92155c2ab057f0cfc101933b014a00a44b682bf13390b86105820704120dbc1b6873724890ace89390bd051a44b2155c2c500510a3e01489db058a25ea101c33f153a020678b80299362081c10486ff136202040148203087909f6292869884c714544fc422186320cbc4bd4203840e082493341eb83d624ac1bd897e83d70de41c289328193260c508838113c1020606486210e7900a64d8820704124fd4644938d24ce0ad4040801f0e724c2c0e487310af200a41038017254e098c23182b9051e01c427a86cd044102064d893f511d626c464487310412081c15a81bb27ea499c39c81c30a9e131c289873f010209f41058375040624e44e78695143e28644f181eb0a3a20fc45942a78af2159c2ba856f0d25080e4d893f51912081c9c6820924ce0ad40dd827d0e72070c00f81c90af200a42898463051e28f44a081d71362081c1049267149e232410582b50386322439c837513d24e3451993f5004a005c05782830406294c17288cf13f90a3e39f841c84fb1cc42a78263803e159c103801709d213ac30c807104432a5412d8962843b1ed487341fb86c20c720d9d12f21d20904825419f8d2204a43d087eb1146052491886af01ee2d720cec5ab04ae4a620cdc4b326fd0636124824f2181052ea0580d9029e013c0269214824332141dc411b9bda2fdc28f8de081fb167c2c382430b8d039601b80e481f3090c7e640e59c6e0f9a05ec0070dda1bc45d940b3890611b48d1407d88fe11f423491a68043147429385231c410066455819e800f00644c480071a7e029407c802080330064010c021068e001a013c76b25b50086013807d12ca289c47680210ada08e496380bd016627da05ec343000d02ce16389b280fb0ccc003402b85362eb2013cc7912c9003e0198a8e800f001c0728d2d001e00644c48c7d139227dc16789b280330b5c16d828f12c9001e05e80070032003c03e80ad0166260200ccd2711d9001e015800701fa009c00c811b09de166c14180ae82370f741ef80bd0266131439b872f001e009c00c871d076602ba072c07d13c902f6015800701fa008400c84f905c100ae21b800f00fa00ac0108027003223b44f284351626289c16e8986801f28bc0728a2b033614d43a786d70aee1594003868b017a198c28d8ff7001e046c45781212386105c437869102962742007c00f017a146c072412187ba46fa007c00f144a02f45158663029600842b68121056608ec2bb8565000e1a2c8e185e3017a15dc2b280070d1601f41ee83df236646fc8e492af228e162c18182010b460f6c8b74121829602f451586630aee1594003868b079604844a68353047a46cc550911e824302f451586630241052e05e8a2b0cc60f741ef8225024302f42bb8565000e1a2c03e83df02424722007ca2f001e1b5c072c07d135d003e51580fd145e02f429080e50eb2052c1ee83df001e089443088990a7e15dc2b280070d161c3438584ef0339003e07e8a2b017a28bc29080e510c6228c03e800f031a2732007c0fd145602f4517852101ca218c451818d07be2cbc07e8a2b017a28bc29080e510c222640a5875913ae1b5c386800f05660e241c38931015a25f2007c5770aca001c345814b14561d6451780bd01fa148407288611132046c36b870d033a219c29f819b0a6a0f741ef89d91352183c0078872829728ac0a580bc833702f4515814b0366289405e807d145603f43ac8a2f0a42066c07288611132046c4d7419b80fa26bc07e8a2b017a148407288611132218c4518759036615dc2b280070d16)) (q (ReplayFast.packedGroup 6 0x3b6477e811504023bdc2218440822b18f431f81151dbd110e29d853d0b32168c1ff8ed488830f6410d8efd0b121edc9f6421b8bc63b62109c2130b1a1644804421384264024149812b08ce0aa47d0421381ee04ac109843f0941084e01a82131e323cbc71e8f030c7e22ec44e87c30435084e01a80f7009604ac23385370a7614e425184a104261b3427b823d048231940a0816508ca397406e84aa882f06ac5fe42138256119c2508e3d2656084c7d08f9b1e921efc381863f0efd086614b820f0f7e1ef444488810cd6156c8f841cf8c7218f45f38ede822b38f4762404b80961d1439986368097045402482470886105c09584670e761ccc29e871700963b3c77b862b0e06325c10c825b1dc603648648eda809704540e787450576012422582470256119c29b853b0a7a10f406680a5014603649c3825b0ad2308c1ff82931f6a39dc02584408897045402482470a6e14f421e80a50146036412d8c2305260a1479e44438092105c77e8fa1049a04ac2338125102a1f0c1108293201111068048f9b0b06505a19dc33b17f910767c48ee310d20a4c7f443b18d8a1772095c3b102561cec399830f0e39092610b8f910492391a1d8c7330e761c5c095c12b083a0ec473f441d8a6e14e4010841d0a2a146c608441d8a7214dc0108c0b0a42301a1d8c12b0a6e14e41d887fb18010ec629b85390a4a147c701412b82560c3c1d8440b806a2a1a1d8c40b07610e3e1c784f0876310741d88c051d7211fc75343b1814604ac180844308960d141da83b10a6e14e422a84591fda110429d853715fe0b540904459831605040818797102248247c485370a7629d222ac41d1d063ae422c8e9900720a8475a4443883a1a9422a8e8308863ae42c8847f08b219a444d8813024a3a6222ac6a503161154240845f08da3bf401a81070f2e20449f48fa088db117c240818b08b211b40838037006a3b3a236c799113619a433285911ded117e29d853901ba117c25444598c7218f431f92971e9d11567f68ee31ea212342c8803501be18fc72c444b82560c041d3841d031614dc29d85bf1fda3a9c7718f51091a164401a80df020e21543c9823d0fba0d4c18b85e48883382470285171c191076186812a876304ac29b841d0882112c28d83b1076a342a225c441025614dc29c83b11a05110620e812b0a720ec41da826a883b04ac29c841d076233ca20ec12b083a11041d88cfa88830ed4095441d825614dc28b83b119e904ae29c80ad08aa1104095826b19f6145c679426b8a421454682412b838e06fc0d58455088237ec07b85390256148428a84c91a262e3c20e87590ec2388c1a18db68257071c0df81ab08aa11046fd826b0146112c28b8b070a7a37dc05b81e5038e344c5c1812b24b606fc0d580f70e7614b471a841d06e21c946c481730cf9112e39d81c70a72381c1c084d11b0d09ae5e985391eca3d7c7b18f7108e213f441a8e0704d61c0c7a1830b1ee9110605685370a72132c22084591ebe112c7b144418a6e14ec29c8cfd1a06110467a445988aa132c22c81bf038e06ac1c084d509fa11b226ac73b0a6e071c29c8d8b09a30c0c1b844cb88aa06fc0e381ab17a602b429b8f6509963cec3848d0b052e3b7a265c5370a72388438383111fb911b60e381bf03563d8c38383111f91116629b853b0a72386471084411c15115639d87330e39112e27e84711c0505d639d873302e9110e7aa86cd1d4d10ee08e87ee883f006c039441d8256046220dc4a317ce126220cc78d0321105e2c185871df906f60ef81bc86770cec5f443ed80764dd21f5c03707c50a862c784890e063a541f442198d520f84408880d11121df440c4081843200a41648219047a020210cc963005223ac16182cd043200a447582cd002e0e944fa41278a3e049a040c8d10052020416382a087bf04bc0b343dd8ed21a1c5d243db8cf613d21e9c2170b6616ac08443c7818e00b21e0c37503a20ab497343b987964fc416c80bf153505c68019290824f05c496481270a8d01762b785ab0b52017401643a9a1e2409401991170fb6440a1d1c4e10a9e06e49d242078b56081c2ca86bf0d6e2e042f682be832300bc0c84007800e19b21cec0070b850dfe003939086df001c3f94361800e2b3a1aec0070dd50d66003869a8303001c0c04357800e2d520bbc00702ed0d3e0038b0a866f001c586410f800e043a130c00704c10c7600385e684df001c1374319800e303217fc007248d0b8600392868123001c04842cf800e4ada162c0070dc504c60038130825f001c09742c1800e478a016c00700590afe003857c83f7200c3ff87eb0fe207ea159c00707923aa41f693a685571c0c2fe42a7a43217f48cf870323350a8600b83a511cd07160e28d1a851f076c694428b8eb24b8a059c47f0165098e3738716843f00e410f425f8b2a2c1200fc089003d088601c8c3a84131d843a342039ffa1c9a0d6c617191d04f60f38c548057022401540c9800e0a7c01492ce804b0efc83a401f8dbe1ad200cc7590359005e104801700520884153825f0541005e01280a3003e0a3c00c80c9002e1d9409e924f140104f600c8017153a260c21a8a050192082438f828b0d0e098a00fc019003e08244738379053a235a00fc20b0412032495d88e304060a3c4f04017804a03241d78016803303241d78024802f) (ReplayFast.packedGroup 6 0xbfa077c01901dd06fe00c86528327006494a418f803248520bac0190b65059e00c86ca829f006435b412b8032053a092c0190d91045600c874a821300640e840f981f2320200cc0191899041611e932c82031c6426484d716e5019e01880450482019a07ccc871921037e73781048173028c4d3404b8526092c1af401981721bdc07c812b0096040400c80de8203085c3a4873b0e660f4c0848689275d03e600c812b0d0202e437b80df822a128a05cc0b9061a00645ab812a817304ac0df81c702ea040405c80f7032a105a05cc1010256037c23380f91d3202e41544115823a110207cc12b023a03e2080c12b01be119c080831106063dd47a185910402226c40981251ebd040602582170256040408486890d022daa080c019025614ec29c849d062903e60ba844081bf3b3c06f80190256119c251841b0c723bf42c783e1102222243358707061a3b2206fc04b042e1d2439d873307a604242ca86c5275d02e614b8eb48093092c5504019809604ac29b853b0a7202e400c825300a2059468e84f700ea1284232856b066608e200cc04b01f2012405c812b0202161400c8e7d01be03dc08a84a11c7a394a06fc04b01f2012410b8a830202006409584670b0a0f84406877d0a6e14ec7aa815d1c8e13dc352824d2549006607c8049080e012c05c85370a7600647aa815d09ee1a940b34019809204ac233858507c220543e180f7094238f400c8faf1d89006621f80490096085c541812b08ce16141f0880b0ef60bbc98b8033008e0f5c10280df0ef204547e484070a6e14e42048de10032059e1288c94822b04ac23383e11022222440a879b0c7e214c335818b0dee1102080c0f90092012c10b8a831cba011c7678049049e00c420385370a7621749a887c10d4a1e3491784f681f3012c05c812b0a7614e4366811504aa16ac10d8c650942119400e8b3a8173085c3a4873b0e660f4c084825518bd012e29b853b009603e405c86c71d8502e605c8ebf01f2100476a85a3009604ac2338ee31d9e0404024858507c2202c3bd84431dbe3d5c741803702ce1a941238fe082cf100476a812b08ce16141f0880b0ef6110c76f826501ba3d5c741923f0a6e4a149564101817203e4771804b0a6e14ec36281010c8903e605c8ecf017203e47718e471d7e012c0958467039a14dc29d81bf00660f8c405877b031e01243628c530c8a3b540b3844327fe3b7a0c7c12b08ce101c1248c951ab22d7a07cc0b9009614dc29d86c709ee05047678ebf1c8e04ac23382a116bd02e6025812b08ce03e40248c530172064c0c784970922045474c8f0b1ef239747c28141006a038412094010f161e5c7ed418f831e073a0c9c18f017203e402482131f11063e05c80f90092314c02586c50a6e14ec26386450202131c09581cd0a6e14ec0df853902ce3a249ff8f851ef2129c6ec8ddb0a322fca05cc04b01f2012436285950256119c0e685370a7606fc2c983e10072202c40a877b0f1e102c05c84c70c8a050408081671eae112c02394011c2608f478c85db094e16641fa4101825614ec29c825902b217745a08015003a10e403940b981f2012405c8213020102e607c80490172050408a81ce8173102c02580f900921b1405c810182023c7a05cc12b08ce164c1f088150f1e00e432d8497092202e4726824b280102e609584670b260f8440a879b10161dec01c83d503fe14dc2968539247e0fcc7098e2d1c82399412180e1095a062c0c7819301721e9445186b108b1102e07c804918a6012c362812b08ce3c3c2058fab0426045473081411c25102e09584670b260f8440a879b0a6e14ec26386450282102c0ac8e131cc1102e09584670a7614e45a08e9d01ba3f6a121ce411d1639920e7cf1f1f1204062c9812b08ce073a07cc41d01ee012c080812b08ce1154205849b1c7a090c7c48d5901f1090e121812b08ce4cb222ac04b0202090c0958467265a14dc29d804b0d8e13dc0a0812b083a0404233830501f11076025812b0b723d5424b81010486115435285370a76107432288e102b2096a22ac5b908aa040222cceb11bc9102e203840a88ab0124203840b1f0103e676780f91e91112e7348e4d1cca110e253923e888314dc29c811b0a0a146428b8bfc87b31b340ae835285430a84723823f1c990a86122824b1d7d084e0b28114839f08fc99541158a6e14ec36684f68097012c29d853d022a073c0c28fb8839f045402581cf0a7614f40c28f78839f0454025853b0a7a073c38181851f69073e0e785910256119c09288111112045402582010426128410d8498842714ec29e8e3d030a3d32100c5911d6d04560e78115009604ac233820104261644150821b1d3212840928e3d07b218fc74742a187ae04ac20d86390882168c7978f0b00720a82220c59103fe04ac23383d9024a3e6c33588930f6e178c7bf43d98b223a52109c04b022a073c1eb81ff0256119c79a8eb920123e842d189fb024a202c10d841b0c72084a10dc5370a76086a100c04b022a14dc29d83d904023ae21ecc04b022a14dc29d87031d6a0806100821b8d9a383a100c1cf07ae07fc0958467083618e410089fb0e063cd47d085a3024a202c109c7b70bc63f22100d0090e0e0c347b841cf822a3bf475f8ef71d0616240e7820104363b6422183d90f66204c767812b08ce0f8208ac2131d7e))) (q (q (ReplayFast.packedGroup 6 0x162c01b80690c4a041c2d580db26aa095405790e300220f9486f8239101e178c19c8881257217dc2ca870321d1036e06680db020f01a414181ed0792033407282ad00b201bc02d806721b600dc1578c3f21ca0a1c312842b095216d42ce90dc80d3016c03390e7019a0874872862b040d019e14181ed0792033407282ad00b201bc157805b002e0a540338069020e4d5412a911d032a2e9c16a8a8a820f0a5402d8283002e07b407282ad019a0abc1e4805900de019c03480db84aa035e1438cfe80d30a5414192db187e1d9414380fd00d200ec028833480d3062c33b912121ee40ac06b806909164472034c037116220544d6879b21fe041c0cd80e1221d019e14181ed0792033407282ad00b201bc02d90f7006e085c11d8683043a4b442148677047a08ac116834b07ca284c40a902b040e1e3c16e834d00d22bd40338ad8819b0a0c0f680bf019a0aec06d873107a2020c963834725f5033621c80db019a06741e882550ede1772066c0db01b207b405f80cd01ca016c1e482892036439c87282510c5631c411681c700de00bc5848cd321b90a2606c80cd00b60a54815912104a210b42da90ff008e19dc7f590f6848f00741ab421d84aa4b42103c21703da0a0c9688683045649d41a6834b1ad637a46f791e516f1067612a92fa8323070c0dd81aa81fb03f42568be881fb0e1c1c28bfc81cb016c265821c81af19dc87b902b2242445c1288485028e2bf4072881500161e3c0c8406f80b6420c14a907680b3022402c938280cf479457c405b83da0a4414980fd00ce016c896823f22f644b49c680cd053e164c12392a92091016e0f6806701fa0a4c1488285229a45ec066859300de4124394805b141645fa02dc5ab055e02fc1e48bb700b60acc1698207187101be2c982af017e02241e4803b00a2035c1ab81c701de428c8c284790339019e07e829305220a148a681ed053e0a0c037938d225a08fc8bd8039048e412411d861723ee2e1c31a917f194a0e4471582890f9a1294621878d1026019c9f4814108ce133427a9188848f48b43c2917e80df022400b82ad055e01bc3948aa122f501be01d825700a24e9c123806e81fb0a4c14881ed053e0a0c8c8824d07724e3489683d7017e0aec04186a507c647a443b80fc87c73bfc1c89049159a45fa161c2c305ba2a021ebc29305220a0c0f683b9271a44b48bd80392322167c12684a90c4a08ea1dcc3b905260a4406c89ca87730a4c1488283050a45340f682af055a022400b89cb007601449d383359426091e0f4824685a70f8c85140598112063c0d28059038d0a2614383b918b50a1e16982d515c509e66c982d915dd042e01d81bb018a03240d5810b142508ee21e92750d0507b614181ed047609e41e18773050e1ad49c380890ac217b40b3833f07e50a1e24d84cb0936087213cc23b08724a0a11dc1ed09360a0c13c8287052a434c779823a84f3126c0f682831d8e439c14490cb04771ad49c385690ac217b40b385d483db126c14181ed04f20a1c14a90d32056448435a938704a215a433b90f707ae033422c8c3f094e096c19a823b00823faa1ebc283093109e60f6849b0506439480d90e70b0218ac128828921961ad413c8c3f08da033486d80331e2a2c241eb8c7121ba127485e42798936439c872858103da406c94180cd21b600cc78a8b0907ae023486e90bd086616d20f6c49b050609e4143829521a63bcc0f6427989360a0c76390e70512432c0f6c6b5011209e42688c3f01b200ec1419225274e0d2c0f6817b032601c2268c0d92505132e143829521a51326129930c895b0e2c6cf44a98b0a142224ec3351e090b0e022859f04a200cc2c282c289370a0c14882850526126c24e914d1eda1ad49c385690ac217b40b384390ba9127624d8293050a0a44141914d1eda1ad49c385690ac217b40b385db067e4a0a24dc2930522126c06c8729093a4cec19f84a7a65231c224ec2910526464424d80d9209200c42c38729019a02349f886250866096c2da91bb22fd126e149828505220a0c8a684998d6a4a0c61f846d867e4892161c7c50b8a0b0c43d446589164caa22fc15302c2042222cc439011911561628716878b0f1417d82050059112e5908c1288870d7428644418d8a176c1a985a71585107627d8b7e84d316447e04003902e1f0c13480030421106e91382aa882f205c4188269001a111a205c2c1097d102642584dc858f2b1c57182c71535071628581c4880f1c242fe440186ba144a1fac5890e06220c15543f38bb62eac0e683c505010fb61e280bd02290d66292851717e9045e0868117019109d61ac8622830709d40c1933f23e90bce02c80550211093e127932c833b00dc1f3880b0fba067418b832105e645921f1d193091e4cb20cec19d23220f8c8c4917b21ce121462543e384a601440b2940c87af09442cf89b687ab068408443d387a60f5485a848921490f56238847321590f4e48790ba8783136498e42ff89b61d6489191f919710bde36c838318790ace06d81c685431a2c15086490c9618cc31a811485432d3c34542658b1a083a00cc0190781092600c83ec840f0064103414b8032052a123c0190565090e00c8cc482ab00640aa421b80322e72109c0191531081600c82f68403006432841ff80322e020e8c0191761073e00c92f0839b006477241c78032) (ReplayFast.packedGroup 6 0x68c637869918b50d6e5d38c750712316a17dc2fb06d90d666f68bf71b3233545fb81791b01020e2b885ed010604521a6c2c109810ce61bd8d84866f005c19b86c52555091e957824725860f4a19ac0ef048504fe09f811486534794660429185220512180c76b07390a5614a8b3685270a4c66c42dd8c2e08d216dc64d062901b60369035047e409a16cd0e1055245d216bc251049a4092112c4f709f2124c112427b84f62cda16ac1d507810a565a4837d16690a4e9ee8d0a85230df4663418d956606348a08241222909ee5a48389162909e66758389177908ee80d8f11208107de4868ce882eb0e340ba41c78a36340a08dc11b06b22ff428c8de6834731d46378525174d06760c0850e82d714945f8413783fe1a2a097c21b175e0afa046c1370119048628a8c0a821704c4097835281af157c2b5868a813f17b408a40838b4e1a8a02cc65504f500ae5b3895b1b7500a60e486010575006600c83410215006604f8019005201641418083033a0f24366830d0056433c0e3810b079e0ce40b580d7028e0a449769267018a2e12015c059003200a41e4802b02ce185c1a188b68107042c014809f033a0a0c04181a3056e01641e78019078604841968b848347016408582830052027c5d581a283e34e848fb41a387262dd2085c09f0215067604f801903ed027e04f833f003249aa0b1c48f0955027e21a833f068a027a072c4e30d4602fe0ff823a813f0a0c02c80190052174c041809f1d5216f41e4825524ce02fc02c8283010600a4015830f0c6a039205fc029013e0a0c02c80190ba6020c75485bd00b22d5c00c8059033209e40ce806f040e0a4c18791d0813f0cfc00c9282811b114c25f4019817e0d0400c406d849609148614019817e07c41418029011a016421c925f00da0f2404185d7013e4bfc5ba85ab0c0200ac1b38365003102fe14180590052023416a80bf0872058c036c06d07924bfc015816682c7020c2eb92ff1d52058a05fc2d5053210e416a808d00520a0c05f806d25fd02fe02c8283011a0b5421c80bf00520f24015806d02cd02fe05f83c90106027c1a992ff065200ac0d1829502290b560468439267908ae95c869e80db01b42ef42138b1e164c4fd912484031654389821281cb06b408a408d867e0232066c1ed217502361a2808c811f07fc100849e811b0d1c21b8283010610e402c837725620334047808d095e08ac10b80e483971d0c0e584c285a7044401642b3914a03d2158cb2b18de2e9c4df8c688493117c31641ad89ee06b427c41a78eca18da0b5c03b183a0922014c02902d607dc19f81a683a3080423041a780524a0c0b5c43902d504860088c1d05e503e609080f882d705ac014933c82d70cfc014808c81af05ac149901681173aec0dd808b0ad20742014c2b10c2e069c97c8029187e035a158c02905b108e602a823885230a4416a82d714fd064e00d8192834f0b4c15982db056230fc0d342db85b60a0c02c82b30726490a16dc2b300520abc61f82d9a5a20b4e14c82b28587238462d8c75198631ba159c02902150a5619983270eee07e4084429194de0b7459642898b2611920d3c02925a1042e08580d682d34da43ea410b88724bea014c33f0051036e06d90f3091a43e206dc48b091e447a014c34500b20a0c0d380db25b61d9414f802902164bb41db810f0ee2185c62192670456015406092f9061e05a405484a309422294016428789160f4a123c3d3091e4aba0d3c0db02164bb40e192db0e5a0dd418080588217036c64c80db0c2e30fc08541938022091a09fcc7b0d3a0afa085c34501b6042c09f80590506185c1e48c591952068c0d38192835b12d4250410b81b604fc05f81ad02164b1a09fc05901b6096c156830d067e0c3c09f83b5050e4b6c3b88345068e0f242518059050613dc0d181a7094212dc084428781b64b6c3b88059027e0ed41a28347067e096c11580a302d3066402c8377050e0b645b18d931aba36646ce81691b3d0a1e53c8ae315f206f456c426183c229da09fc059061e0d141a3833f0602096c156822d045608bc06d829f00520f24141826125b61cbc39687710eca07f47ac827706ce0424143813f0b2e0afa09fc65901de114409f4287a5b61d9414382d916c62fa46c98d5d124e3672143ca7915162be45778ad906b62bea130c43901b508ee10084a0843b0804077846083470d9c0d183b6840f123c24691a883db121424384812365036e19f80da838f1e1c416419da1720a4c83e40dba4d60d1c1418083095e08ac06d810b845e3e7206dc29901b503b63ab87591bd1039607280ec820f1ae4360811481b70d141a3825b0456036c95840ed9ad605146cd40e585b647946ae40db886e023c10b805906ee033426d91e50f8e3572068c48f091a46c2066cd9905b637a2037d0f120fa122c8894067869e1c72032c38b16d9016e00b876504c218da02cc1ed00b24e3414180e5019a022402d829f047647dc0dd9353050e035c033825b170e019414a90bd21b6406c86e858b07224fdc3e64065819a0a0c0f68059271a08ec8fb81bb26a6035c072808900ce096c5c3861718860a1c02d829f218e43dc8158033008a0b0c87f8e2b07221f343c6806505b203446ce80ed00d310d46cc40678386042c9d34059850607b41e480cd01ca0ab402c806f0112016c03390e721b6)) (q (ReplayFast.packedGroup 6 0x8fc00c8eff245623021edc03d02b62a1216bc23f15410a4e12b81cf80a206ae01d8072831f162c14941778ed21d9480040a98dd2222a02bc8bd076a1c7c15c81cf00ae22f42a683b503564d6410a87670152005c0bb82b90e3a070c16b871f1a464bcc2728335031e13120e7c68707b5063e343868509ea0ff416240cb807603640e7409790b20f9a02bc0ad086e10a457081a9012e0b5c38f9359092a15ec01f8081058213140c7805707fa043c065457b835222f438f849705720f6a2bcd1f501350d3e3b992da826f165408a834f026d0d6611983590d321f822bbc7590ea6344217ac4db03c20bd40a44575873a15ce12c807480e701d41ce80728ae309640ac456f88e203a21d1c44f0746153c39b931486070c34181450b867e142a2b6c015003a01ca2b3c341067e01da2b2d39d246113fe02984fe8abf0b7c577455d969a266c53c454995e62a2c571812715f50efe1df83bb1ab915165fc8a8b05ca2fa22a1cc6f165631cc2a0cc4105471d64151453d98da31a428e8ba68a772b8c1c48afa8a7325445fd44bb897613da29bc831088d14b600c852c8307060c016452d873a148e6598ce919ca479459c4499898e2ebc24c4521974e2fec2e08bf8873b02941a08439068a05b2109c21324c904fe09f84c485af1cd49bc416d803205b2130c2d7073904f609e8260865704f429081dd15d1075e0ea81d6846b315c61782d1152d04c60408131046a0caa290c13d04c22d9a266c4cd10a1146e931901d047e40c21e0c3c120ad036e06d907884c307941304399810200b41cc80ae8a0b141459e4515a5da08e415b415982b201d2289c16500e91436126825120150e660bb80f484331c1410c40cd898e0332170c41f05c1099e1cc82668117070c04543018ade0c021b0c41f06c10e16197838489ab020421c891e8883020421c899c81cb1cbc07243678ade0d9a1e2c5950881020e2f5808284031c54100420b84160f12150c595054108662c48218824322e409084d48a174e3404d43818702303c60a851718111426813902d091240721c0c3810a4a146471145079576341c1728cd8899b0784266450599ea32dc8f28cf8827f1cbc09f4501868e0cea02ad1e10f9e0152157c22d055d09be116826e89ff00f40ac8070896f005470e4335896e12d419a44fba2ee4cb48714387868e0e1a279c0531425045e15d8117261d11b64bb84a288cb070c21342b581920ad2157c2af04dd0e061c08e28878f1d6435743c184a2093480e43038606061a1aac0a5067729cc65a4339806600dc805432795ae0d4a179c095014e00b211ac2f3064e0f02119c33b067211941aa83830675015656e8233046a015421340c381860f1a1c5c59f188d0d9627d84f281670d941c5846c80fb01f4059446d972e43e219cc3391b3d0d9688f8b9321e501f603e846d09120d92236c07d08da46ba27dc4fb08fa11fc8be44fba31612248ba40b398a202cc8d9846b239113ce8c3918f090645da26acc110a36301a1c5c48908e244421c3c34900e904fe39b873f0e8604fa1c2c33100e90d9623991a085b7195c16d8462852713542fd427986b60d92139c29304e636f41c58bec84e70e1c1c28c1084371d6464587590d5504ce099821a837f06fc1398278893b127462f44f180321b52254c0370fa50c8e3b2806684f306fc25442658bfa489c132413b802a0c8a032c06502762c5a032c38500c903f607e827880cf10e4040806689d70d3c914413b870e2c8a063c13b018d13a62f1804a8547078415144d780322ac2063c0c71345027e9e8809f16e9135690883e483af075c53e44cd83ca076c53643818a3e387a1bcc37916da0e045ac42c7858e1332268c1ff0ddd08c630b823084e709cc15f44cd9e0e2a6a24dc61706fd0406080849a8837163420d821087eb11cc1fa44cb9656136463944c38032307a256d2ed158912ae9a38420866b0cd408444a9a6960afa24fc5ab19250de61c3837916c11026054802c85a720443548408823f047c169402b99e200aa090c0210a420482066c0cd03d9117e24f845f1b560e0c6bc44a79b3637c45fc81271bc5127e22f838906f6362222ec3b3164901d603b80a500ee10e403a93b90076010c22e449d8e2607321e9c68109450a1e83881952185091e12383d3091a0a1a19ac1c50669126e3d88b70820f17b42f58106825f4c0c097449999c62ce42698ce885ef31d46278c6f05ee2e9a243c5230a422ff222ec35708b911b623891c688cb0e246bb445f97ca300c1be8bea84f309e4667445d803232847f28c1e85c30b8415d4231846209ba22cc3a506a5114e00c8f1087db1dac1f644518e9e3402103c487040d022e156808a816b1d6c05a43eb89160faa1f1c75b07c50dfe644837e86df107c1b7443380321a821b0c56106c10c6620f831885d30064174442183b649e20c1c0c10305087e00c821e883f4fd40404175842e05d21f9c17f08b90f8e2698628850b0a143f143d787062e7a1e7c49127dd010e00c80428783032c08440cd88fa03320f6c3c103da2f3a06fc03701bd0f068d491af091a429a066c48301990ee65648c5d153e0b3461b42c7858e0b2416f8d208027004c20f43b788421d4c6e1439da7fa41a21c6c80b07cd08ae11585da850f11d414391a686eb131c4e243678b4e16a427c84f705821314229805c86cb) (q (ReplayFast.packedGroup 6 0x3e647c6812702c32f047be412780f6396c7c685a300f211fc24684731f0e3a5c0938f8280f7168c03c807b091211dc1ef8bd91cd63f3c093d40907b6013c026812680f701ec7f98ee70072054e2c38fbc80f7168c03c807b006e025c73a803b02a63ffc0b08fe709063ecc27281051de9058603c8037012e168c0a98fff05263cb401d80f702c23ecc2cf857e82c3168c04085310a5e199c02984050942067403884e71c05054e01d8079006e025c04085790abe3f9c7d9805300e205040a98161040a058c016407b8b460b4c03d85710b5e00e417845af80f2025c2af8eb31cea3f9c7688fb28ae301e47ff8eed0072025a03dc5a305a601ec178c0791dea3b847408e45179a5024a14885700a63af43bd857f1da501ee03c8039012e3acc73a8fe728160a4c03d80531e5a0a0c7d982f11bfe15fa169c0790b5e3acc73a8ef500720b4c2b88ffe8b5f01e42c78bcd10b62f722d1c5350a5e006421b842d014a33b204bc58f012d16860d4859fa43e48222cec0790b1e0f9c408885b0b0e2f347de4097812e2f322cdc033006e38fa2b2c5350a6614bc26f884710961dec40885648b2f01e47f38ea51f7600dc24785868b23123c299852f15ce051c71945879d262f2a2bfc5350a662852241c0790af23ffc24185330a5e3bbc40588110ef6212c0d484df1cea05042b9457989060b4a2b2ce1107e10b4e299852f05a5157e777855da43e2f22169c2d31ddd0f7e244848f1d5501e603c9006851b2f2c8f7814a80f301e477d41a98a6a14cc5dd407980f21ee440b8bcb1f8d01e603c80310b1a0064a1740799cf63e7c7e3803b01b201e429a85310a66178c206882910461f0c3ef8221047a2cc40d58fb7008201441fb85a31e6501e629a85310a5e0a0c14682971e823dcc7e380790352178c0c58f9f1ff6103407d882683d320845e5409583d20e74040809507bd0ee63b88636825b0ee42e9812c86331a1433983188a9f2ea463f8c5d037e320a289c58d0bf109ee9ac85b704f513460218578878715949e54249878609220adc3c302b5032e1e180ca826f0f0c09b4131878604c219ac3c3066904ce1e1813280d70f0c03542a1878613420e8c3c303a1041e1e1810681070f0c041420187860802047c3c3011d03961e180e484bf0f0c15042438786090a0aac3c302a908161e1820483ff0f0c0ff41cd87860732077c3c301dd053e1e1814e822b0f0c08a41098786042210ec23d0a25075e1e1821c824b049412f81d6824b0f0c2a586e703ae07342ca81248a4b0f0c3b286e7039904869d2844f159500860908f8b0042381c2928e0281f7122c07d453f83be4d6a0b3c3c302cd14ee9b790e71b1e45ea278d23116ba02d21c5c587071513b6094816f0a6a02dc0da426f84de0dfa25fd08120250bb611e82ec87fb2a5411e807506822a5411e803b05290bb617682e319a1058e06e8162852b01d41ce856d05290b5e235932c8093425c02490a121463cfc83b404985ae0124149900e85af421c16b90768093012483b40fb891203ea1b6c26d06da070c2cb42b5845a0ad21e4d1a9227e419c88983fd23950f0e1e483c300cd127625984ee88c712cca0f4403899e2b521eac58b08c50e8e02385a3048a2ffa1c7c4b3071d0d6608d83588713045c1a9432b85c206ec2a742fb9b26157c634420783da081c066848b239d0b1e5d08a8a858b0cfc033427d8032338460f427b858a1c720a5c58b243101ee03d814a825701ec09542638796019a0ebc76704c5072e27083a2834b05fc17d413d865614fc09e417b83b6075a097c575171102be01f80af024f069403d83d481cb13b4072406b8e2a1272034c1cb025d0196032827a800f001c035406780ce10e400c80a50afd019e1638347058e0cbc034817b059a100c54589a700ce1d9457d872f08a625cc0f3928115b24b9494d84c70b22136c577855d24fe10fc227812715e505ee4d380670eca13c40348d3702f60e2413e417b89e205ec13ec0ad17a105ee034845312e6269c033876504fa34da033c2c709e201a44d38ca302f60b3431b84bf1a6e0ecc03344bf80d205ec166840317a2114c4b981bf871209f20bdc4f1015a05ec56f89a7058e13c4034845312e6079c54581bf15f60e862928f2910c2494c64641bf8766019c02d417b934e0b1c278839b02f62a2c0df83a100b506fe034845312e62bec29d827c82f713c41cd89a7058e328c040817b0c6e173c2e581be87430e84033419f8b361082034c2c709e212fc4d38ca300d2367c3b283b300ce18da034c9a700d2100c2788be915c63ca49a38d770736218c0f2853f097e4a043a782c7068a0cbc2ae802b033e35722cdd3471aed12fe1a382c688a710d44d34403815a13c21bcc4c1097e16c420142fd942600ec1a2807285db2bdc69982c918e1064e0c9807281f703ec8424295858e126c19d40fb88a642b205fc77101f501fe03f80be827f0b0409f426b86f20a520accd9f18ea0b7c57d407b80f60bb400c815910d1080e17e839d13222664267898a82b308f40ac8202838f09ac0e38d0a88c7065464e415b82b612dc50984f903e6013c02681ef07a906060c0846283ab07540ec8b368b2f4d84456459195f22bc42678af48b130d0c562458184a601d22bec5a90af71654a0c4385870a3e72272c57516610ff62cf821f0f761df43dc91e90b26) (ReplayFast.packedGroup 6 0x3645b783111e1a3eb474d819d1e42087a039c03b0012036404084f309fe05940af81511d4a3b84102847900e502160048fbb17963f9a029c07b001200047f18fb11ce23bb402980d90076164c5988fef281601c40408085047a3abc0a0802d0916309a03dc001007a396c7bb80d902ca13ca028c479178a22c201ecf870013040c03d816102a6014473885a900f21654004803d090a1b1408285da80a3002401e8485028e01420b0c153001200f42428161028e312c722415382a601ec004803d090a00dc06c84f30282058c0b0c009007a121401b85330a5e38cc0b041639f7e161c7ff4153807601ec12c84e48207002401e8485006e3bd42c38ed6812f062c081407b800201ec72f8009007a12147698051028215cc6258fb080f70004004803d090a00dc299852f028e137c425881107ce162c7d9403d80023ddc004803d1cb600ec06c8b310032054c41487c31d9a08f4609403d9d9a01e401e8f930012051c04b86c50b5201e42ca807b0bb6189431a86331f3208f426a81ff00320afc2f0835e812f00f47c985a900f2165436283450bb500f60a988290f863082004c00902c63a5a004c163001200f404b82d30a6214cc2978ddb1862378204bc5350a6214cc218819b1b8d00f601e80971c7d066e6e4844f05a6371204bce9f1d6607a444f403d85a6000474d84f3028201447404009800214c4299852f02c63a8c74d846b012e00242798141007a137c0028537108d00260b18ea308d6000474d80790a6614bc2cd819b1d5e00242ca85a909ba1a942ed8e81047a0b5a0cdc1631c7e3a8c235812b80f222c4405883101c60c14746409782c63a8c23580011d3601e4299852f087203642cd800909ba1a9403d8eaf18963a0203dc595169501ce00085350a6214cc074880b102e20c4223800d01ba103c01680531f450146299852f1c6603a201ec5330a5e11ac26f80098a6214cc423884b1062204471784448003000401e8009033500f600080510a6a14cc01d8073007a3f4c75780d901d6020400483f1008204ac016403d9792002601e807b001101ce01e800100f601cc7f1809702b7122c7ef4073807a000424280971dda00f424280970002164c0748565101605043bd857f0b023c9a01ec0011f26056c5e4400180f600047c38f8d02a6208c3ef857f007a3c2474b80730526396a000c07b000200263bd880b035200247dd41a99036209429a853117b6154c20640099f863ef42c5847d07c1000629a85310a6606a42bf83f107de0024000855107ca202c40b840f1cc60a4c789408780620904108407b80f6021c72d81a902b7206c412815382a63e62043c07b00f23e647be8bcb10461f7c2bf8bc91e123bac7c94085810a021c124407b80f616140ad8bc880f706ac40d877b104a202c44b8ef5179601ea0d5c5350a6214cc0d4857f07e20fbc0048001008215441f2880b102e103c73181ab00f23bb47758ebc83572f5c0d5415b8ef62f6c405807b912e3b5a028c07b00a201e47c382ef1d2e125c0ad42ef85e201ec0288f870a6a2f0c41987df0afe3c241ed838d1f2603641778e5a871b15fc784838d07b701e42ca86c316d50e362bf8f090a6a3e4c1778b6f1cb50bc6028846702b63a5c23a8f8c82b701ec0288f8717de038c41987df0afe3c240ae815b07be396a0adc0790a6a14cc023931707ee3e4c2cc85950d86175421a84f880f7014403d84691f1901ee02885330a5e056c41987df109215fc1788e971e1201ec72d84df00762e32178c8330fbe014401ecbc9007a3e4a0adc0510a6a14c42998447088a0034005855b0ab20fdc40d882508263df2028c5350a6214cc028846b02b6111c222800505e1056e29a8533106620dc3ef881107de0fc42a88e1080a301442388fdf00a211c423c838d01c620ec41987c30fbe056a1c6ceab00f20c2c7a9405180a2202c40a877b10621f0c0d4857f17922f0c1c640518a6214cc0288447088a00147174051907620cc3e187df035215fc0288bc9071b0e340adcbc90afe01e41ed83e90d863bac2ba8e87092e056a1f4ceaf1e4e0f7e06c942887b715fc0d48e4b033601e42ca86c3257239d4722823d007227fa028c8330fbe15fc0d4883b0f8601e404b838d00a239c472585950d864ae473a823d0b163f047224051806e025c41987df0afe20ec3e183db1e4e014477681ab0b2608f47e043db8afe0a4c1f48f2c871b399c78e82931fc50bc6005855517460fc2169c48508fa3aaa12bc4791785072e0e5872f0e5a04820cec4751785053e2ca8635029e07342ed4073890201ea01ec5350a6615fc0d483f11e12396c0208257007a01ca0cdcbc9035239c2071c64701c611320b1c31100f105862c283e6824f14c4297848b006e162c55240978aba380203dc5330a5e051c40e81a880f301e403d8097024e3e647c6848d1d2e3b340b087b9246a306a0b0c81702a72f2c7be4127812e01ec03c848907be3fcc77381270f72205c5e58fbc824f48d41868f68812f049c03d803302c2025c0a98ff2812f01e42c783e71022216c298852f012e14a4383830d1edd0586093807b006601e40b0819d0b221684418816317aa167490485971fae20540cd87c31e5a3bd41208268833b049c03d803300f2163c1c6416380f23eb404b8fb282c301e475580971d65049e03c8f9902c23e3203dc07900f6))))) (q (q (q (ReplayFast.packedGroup 6 0x84c8db91a504221ee43df8831111248f46159169060e45ea001c2590ba608f43128019086a040c1098003016a057427c84f708ce124c252802f00c6416c89d80870f7a2204186812680c7189410c806320aa45dc8d19137010e1f0441c923d060e459a031c70304c900be00c862521e643e41fa90ee8007040c1098439010213ac2e984351946006412c85cf0b9608f4312812b0c6a000c03f82bf0bda0a9c08a887f110a221c0d687dd0f1a1f0c0a0834b02ae43cc80e907901b643e4875802f0e06011c0aa806301ca04ca0aac317064a401486a4133803233ec6d58271059a34ba03fc07f09f204cc2774127803217f409391b315ca45da095c1030426174c00c82590b9e08f43128003054e21fc44391e90f86055c80e90cd21d60e8c5b590be82070c3c2e98ca3003209642e785cb047a10e4040862506460f3c0958467092e05542c681570f7a22042fd85e10205055e1088f2b006240420aad0f3203a41e486d90ef005e1c240ca80e10bfa4f8c44241038cea0afa041c255227205048db90f70ba6328c07b85cf0b9610e4040807f057e020c0d681150bda467414291508107096482c85d30b9608f42708103232e0e8c1149151062e020a0a9c77101e105462338491089603848d2414986120c8a09bc12b061e0c8a095c5d305421dc445441278e061c248be41058062280a081c42f0d4d03ee2e785d30872020409b876527dd03a601a80e881e307441218401096a0712074c2690f821e643dc8831163611ec28f920681c717843e940d98032148a069c13b03e502d62e985cf16d502a62c78aa68137092c1229070810b46a4434911280f705d411b4053887202041674025976a0c441da819126b2085400a80ad01460ebc03d802500a501ee00a80ad014605da012c0a9013d0006000802480e700047134057800206d2011c0010f0500565da868700e600540d383b5064500561978bb5015a0ed405183af00f60c440c88085176a0c4433d8019015a0d1402b8217002a14140118f11011344742459082804702b45da867b00320ebc1a2807b0dee028c11e83b50622064412a8057042e14142688b750bc219dc3e885ff110e1f0c1078aa900dd00561298255076a2ed4188819100320ebc056834500f608f40518081002a1344044936d045a102200ac3b5176a0c44691867b060a015c05687d101460054011801d0732026c27c91ac81370ed45da8311032202b405183af01362dd4268409b8cee2ed402b86f70bc22b4c2ff8b5110fe221c252877b0f86083c80e90f521e24c5c1c790ea810b490c04d407b976a0c1425840798ce61a1418e4073876a0852038d2130bf9013e027939880a712b48004051819a07b410380fb216d01063ac8a7109b60784094804100a2218c56a805315820ebc5de91dd0a322ad455c86e707b9014e56a86910dfa108428b8ab5177a2ae40be843a80a3010434881290eb2136c3d087eb11464f2c18f8c61067e2a42020c69102521d6426d81e1155e010402880530f421fac451853f029248c418f80b522463184022802f0c7e12342c1866b23a6226a029caaf09b6218c10440518252136c90d92cb05ea0ddc43180f700a1010634884db03c21bf49728ab5177a04740208ab90a2e486c965837710c601463f588a309e1010626d92e5177a078434886fd156a05f402885111d42010421f8ab702d24b2a028c6f3155a012e1be92208083136c9728bbd02fa1444750843f156e0f8c3ea87070f2a2112004c0091bda2fdc2938dd08013121c0b58dd6800700242f1800321e618940258ccd20a9000e00485e30b52189400c842b23f606142da84a50966146c00190ef09fa010420b887f0bf617f41098709061e436a020d07b062202ca001c0190bc6163402585fb20a221fc44384fd000500f62ca81ff057d00262d486330c6a1894215928f23f606142da8b87003612e408a919b209e44cc00c824521da16341af8087229e1ef41b48881080e45c2000c0790082165400085a90012014401e40098012014c7f380790082165400085a90012014c03885d9047a00647dd8bcb10521f0c1108ee080e30024029862500320a347dd40538082000403c85950b52014636185d500a6010421c8081000216a403c85950a6a14c429784350856110c6fc400180023b4c0008fad000201047bb803900123ea47d980790d8601447d2864d09221bbc7d186f7024e3a1474d829706263d82028c0011eee01e42b7880b1062095c0718e9b06163d2a020c00100a23ddc00080511f6201044748ed280a3010403c8051007a1b1c7c98ecd06223e3474b80531f0606745f1883a80a3010400480511fc63b84004807900e20c4475240718012056c127405180f214d429986c7062201447f78eaf091601c47e984910966118c6fa84f501e210940aa40719dda095c41b88110add014603c83110d8e0104029807100a23aac238812a80e33a8c76e8fcf0916312a029c0790a6a14cc24884b31b8e10a4277404180f214c4297807b00a6010472283111cd638fc24580e91022216c2958195061e3952020c0410076002406c8b3109e6094c0b28f1d1dc202140ab821e808301cc01d8009000201e47d48ed31f4a0364363821d02ca00e4248930516de01c427c84f51e1a0104026854d0a960cd400c80d3053e0e2a039c009000201e40398fa91da6) (ReplayFast.packedGroup 6 0x25e0e68082811f00ec105408995f62bd457192e51515021e15283148107176c00185d480ff046c036406f89460bea031c03b032501660b780570fee0d8a027c019167210d40568b77037e2c62005d2c10f82002c20c404d80060032023c5a9008315ec0018c5e807b000c0a7400d808e0d0c00c8c1f001a00f41ce8041001a011c00c8299182e013410b804f0596329c65591e500dd013e0238299009a085c1ce800d182e010400c8c29184a479460c404d8032307c00686250bba0ff2020c4370446003201ec2e309ad0036261801908820034673804712ea011c1a080191672011c3b9834108720d0c021801900822afc68482c900c20cb41c98cab197e329409486370b56127c13b81f7007a4cd413385768083011c1a08439003201040238773008600641648061009a329c1968c9b0fda0bfa026c0470686011c19680430ee60e4c652821706820362006c047003200345de937b008e00640068bbd01462af40268343003234341a0832d25aa2d1465e877500c21a4409488d91a0d013601280191a1e0d0c686865b0cc633dc08e8341065a4b541d38b45197a1dd418a80610252341c5a382eb07850036023801906822ce4027842b003201340278435008e0d0402c800d00832aec020888c801b10d402c82c9008e1dcc0218637065a011c1a1804300322eac0068b91194e0a2c64d400d8b56003424f4059808e0d040bd80630686006455f8ccb19de018405b816f077a4f9c02c406f865a326a031c435008e00641a0834303ed01660118e72809f0064673404d803210e402684371a0d013600c8439199205bc1ce8b45008e0d0c68684db2766343c1c1828e808f09f421c816c805f026c805823f2019009e28684be802b000c12d4007802a001c3b58432802b001c3b58439010218cc013801524ce059c35e80bd013d00562e4800302ce1cdc00a83330471009e21c800700061622003c0070d8a001c31985cd00060c0404c80ad086a1dac21c808108aa009c1a186bd022a0fb4017835d0666145412e8358805f0d0c3b58439010204541f6934d053a0c341e980510259009e3668007860202b421a876b087202040138637164e184400383470686390c1fe8278802b1dac21c80810c2e4b6c8fa83ed013d003602c827e800710d41a285d3002a000c2e5800d016a173c21c80810332191401f801903ee02641608351005e0afa018c0411555005619f8439068a174c651800d007e02d400a84b7008d00562e980151946003405a8031007e0444023c37f00cd00c6001800d0c4a08f41888005068a003401f80ad0cc2000c03e4015801a10e41a285cf0b96000c0408625047a00c400c8435008e00140698015034210040e38084808f1894019c467000900c6316804f27320134057400d8006003412c85cf0b9610e404085d3194618d404782bf04aa119c21a8019068a189411e800503ee00be1b082c4801b174c21a8ca3068a172c001823d005e1bdc31a8199003210e40408625001a00f42f080310066099487884a920f900ce88b8d8f235900c601890b9235a122c8e640318dee0064132806e801b0064312800c805f066400c862504be0036028800d235a429c87891a9235e00d420d400f886a0662006cd8f2206445c56d907c800b00641d48d8f233246b427490528007000c00c802e8007003400c8005000609642e584390102189419c800f0c6a18cc09b803d08ce038a007c0050ba6328c09b8491221e003418290d904b2000c044911d0672441c05d80fe801b0c44002c019001a0964001802f0062084c0029125205643fc244803307ce202c41880030912172c21583ff220e1294259910f0c7a13f422240058c4a000c0178031001a10d42e98213000a00cc007880f1102052c1559108801f0f9c0548467016612748804005886a174c3128259000600bc0188ca30426173c2e58004801b10d42e9862504b2000c01780311946084c2e785cb047a003c0318005a05a1424155887f110a20c440983e724120014805815d001a13dc81184a527b1003e12c8003005e10d410985d3047a40ac019804707ca003c40581410ef613dc25280b5247e431a018c4350006096401790270ba64474109823d0c4a00c487e8063808e00cc1f2818f001e202c2ab81410ef6418c9894031800609640179027006644742e5862508560ffc88284b301661f6a017c23d10d2000a006c4390102124c075815309f1000e12c85cf0ba6172c11e84390102000c87b91b120b200646518031005e42ac031814100fe084c8db821101a203a43dc8c2d0896469440b9169001a037436785e10c6a03c48ce84e3083a104203fc0630282000c01790ab0ba610d46518019236243dc11e807f22d2054461684ef08ea469425a80fa80ff018c0a08003005e42ac2e9801921ee173c2e5823d0872020432782bf02a2052471d4063800600bc85585d3086a006487b823d09f213dc23384a500c612448d280e100fe1554224883b0f86304a03fc0030ba610d427c80630922469427b84a508ce43dc12c90590062006411e82110f7220c4182923d22d1018e2e98003086a13e4233802f215643dc12c9059006200648d8823d0872020427582130942084489887b90f8247a43cc86350106025c302402f800643dc12c90590062174c21a8019236208f40ae84f909ee0c442338493094a)) (q (ReplayFast.packedGroup 6 0x2a2424a84a502e20374097829d27f20a7c01c8045218641c486390bd07aa42fa022c039008a1f343e4881f110248fc87d90ff01ce43aa022c391044e011480f4039807208343dc87bd23d2220405180990722417482f80e72099026601c80992071028e10687b923d20c6c10687c1102602648a2913907d6422a04cc5130bc644f47429089051244ca04bc125087a11949b8408789221b0c2ca83cf008e000c03e8087151208040f588a8810f009409d4047810e01f404086c30b2a011c04d85dd00d60f3c1878435009a00f464f80ab27f204fc27b83410061021e36185dd009a0c3c14e407d814a010a03ac0a5087901ae001807500d6004a03acb0f008501c63c4854680db24145de4053845e4e32028c1f509ce2e6a005c58d028e002c4ff402189b61a4491883c705d6196c656400f869e0e94002c635007a001c30b804d00060a741368021194a2dac1528315009a0a7413680070c6a185c0108003068201d49aa83d104ba00f40148013050610e431285b901ee00fc2158b8700da01c4007800516e2191429c9249023601440298b7b0eb21f5c8ea407188ce198403e400f80ea10e43128005001e288c32285392492046c02885f500c22bec1c18ade800b0ea4002824b0552414a036c0f7036e074c03a84c709ee13e45428225098a119c287868d00da01c40438d5b07022f7c1eb8d74810f021c45386b30eb21d3c6b8408790ce40646b440718376074c0948f1b177101b6302805100a613345bd4053963a2d6c1c18b9480a3438c822824b09f50086003804d00060144010803f02ba0f6427c811104610086028812f007a013414e826d0026000c02980ab00da47dc24d81c3004203cc18a4021848e143c250854f08be0084894406d809a0a7413680070006021c5b54053815a0132028c03d00a6128c001843900a20bea029c04d053a09b40038003007a004c046803f00a611b4118832680a710e417d823306c900f600983050b2a185c0148007009a10e40018b6b045647dc18881c3037603149a982fd07120f3c07a80ab0935004e0268337000618cc04d87650872189414e80130e3e04bc2ca8311008e028c01e8b6b0a4a1ba49fc829f194a009437b828308ba014c01c8f110a36083413287b922723fc48cb405380a6146c85f90f721d601c41c8405380a60bec29e848b005d014e871806d1601004e02683370006319404d8765004a10e414e871f0b2a028c029809716d6169c29286e900264fe46528389060a07c2009c07502be004c2b681890195025608480ef0301024e805848f2059023e128824d20550236056800c811731bc2a08b2a810b133c9e292b5080501e605881b1249a0af2032c113014e025202fc761076d010e026805f0d9a024c2ee809b00860cfc34184af270d017e36680930bba010c15b82c48023004415a40398072041202ec4e10395015693a804f874a003201ec6330079012e054808500cd00c6006826d00cd005600c8ce9001a01540018625010a0a7c0218019067e0cbc31b813d0e9a00541bb81f70032012c0188b430f8e2cda025ccbb0f8e32c2018c00d047a00640de850319b20ba404691e523ce1f6200ac01919ca00341978055002a47dc10b803123ca01e2018c00d00aa010c00186370eca0cfc00c8b37009e2d2200ac0550086003400180850c6e1d94396833f027a0cbc20f8019018a0304025805d002a00c2025c1c3042e022c1b9804b16862cdc5998b491cf206fc08f81911779012e02f804b19760a4466c404ba3ca32c40258cae80bf0ca4685401580aa010c0068003010a18dc3b2832f0032005402f805d00ca33049e08b4880cb021402a805d001a005402f80c5039206ec0588043000618dc3b2833f027a0264032880120310196032826b011e477a04cc08500aa0174006801500be0cbc19f8019011a013c59b408da7824884658405d801a0cbc00c8cbb00ba2d0a02ac00d067e02140068055068e1fe202ac01900d20214046800d068a0cbc09e809909b601541518377037a336c77891e52782218c10b805f114618bc12d4055803201545554099803248cc5a2408d8032141a042c085001a010c2578217028610dc2964085868e003203cc019196501a63ad875719b501760068347068a0cfc02180170032000c31b87710eca4afc8fb805d021e064202ec01919b2003413981f70379015665882e5197900b600180be803f02ac04c80ad0506196c0578081067e159c1968311060a007c21e85dd00aa01a402e8079098e2aa427b84bb07f200b4159817f152a0bda03cc0af01020a0c05680ab067e159c18883050bba0cb402a805d013201e40c68085005a0fec06382b10bba0c1418882830102119c19e86870cea2d0456882d9057e061c1ae852118ea17bc1c182710469021619f85dd062202bc2b380ad010a1a1c22b811b0791021605685dd031a0ac203cca951445017621381c30392030c159807900ba1914046819880f31a143b4827a80d31cfc211807905ce017427b8a0f05820cf40d7405d831a068c04240338e62261200fc77326a60a740db81b9037600cc1a7801f0c6d00ce312863318ca2eac0518595007a0d9c2d385a90b560174170806906ea4d341f982f9006502be05280a9867e0032051c5950105027e1688d34806f2be46f782e51b3900d601b80352475026e2b485610105) (ReplayFast.packedGroup 6 0x23cc57583ad17f203b46f48b7900c205345928dd2802300246cd801919ce0cfc63882ed2682360c12e8011002a1fda008c179002100560048d9b0032339c19f8c7105da4d046c183431bde219c00a8bf917c237a414d9274802b1fd41a08de920322de2008c0ad17f100261e5801100520024172802d1be21b643aa801503c60cec13183bb068a0cbc1a383cd004e35ac01b88050ffe04a43488145037a1fc4039821725fa4b5c26986031bba01e402e805702e6378a016c3cb0d060ecc00882e50052002400a833b0072378c1a38037005a009c19781eb1ad64b5c0de40398796004401480090dc200942a2816f0d060ecc1728015053a09741b187f70f562c943a0851d167d00561be837b1be200945fc401187961a0c131801110ca2b7a008c01115f61b641e580150a8a05bc1bd802d004e2bdc3af80390676098c1dd832f068e239456c8037100a1ffc09486910fe2015c980807280230f2c00a854502de0dec016802700722bdc341833b04c60eec1d9832f068e239456c8011100a04a40fd805705d602c418c831480730f2c0f381df03b22bd401382b9151500461e58037007e03dc341833b04c6020400880390012078c1728d6b007a15141bd816f0db620143d58196807b03dc0128113023a37c40138451167d00e6040826307960cec341803f002200dc56c8adf00722a2c0128113023a2bec0138b3f06fa13640de40398102098c1e5833b0d0600fc0088adf006e1a441cb81d906f61b6c40187ff0f4200e4137810d0222009c59f812905a900e6301807306de2bea008c26d073606940088182805b0f2c1a2833a80530f2c341839b0796098c341826d053900561e580ad0d0500266bb82e51b05000e19f80670c2e000c19783bf068a0d1c31b802d17322c9c64c813d0e9a005443280ad085600a4119800917d2366401c8d9e80130f34402803d0d321f1c91080090702131c0908644807b2bd46e58d691b0213b45fb403b9b3235746ce82a316c500e61d08d76804f2d8c5bc82e514f1007e815801f251a009a018c0a5009500a65be8b1916c606fc5bb4027847e40e200fc08f27d500761d2829c802f00e40668305061e002c14e801d003e00c4013833f068e096c03382ad06da0c64116829d055a327c00b8467098e0664016803b0052029c1198049006e121426c917922f618ac5bc4029898e005c64f829d055a08b42338199007600b416082af0052158c01e84670852066201ec4670332131c1bc843f012a116c01b81ef0a92129c26c82e516c500ee04e843103f2024416080ef06f1009e01880cd0016007401380390996001c1a183548063007c066800b003a009c2338349068a0144506402787821214013401f80720334187829d002e002c233803b0df60404360867b068e19fc33780070686041c15f806700620cec30f80a101aa07e40eb8233003d00ee1ce8349068a0d0453a80670676185c1dc401d80720334187829d193e005c005830508ce00ec00e803d00820d141a081cf052901061c386fa807b0e1c263834d0582102c39f85b117322f1c2d6838501ea0cfc1a281c3014a0aec588401d80720334187803b053a327c00b8467098e19340208043007a011400e845b0c461cfc1ab401d870e118400e82fd073a1bea022c387061e005c00584c7050215a471d84c900b607ac1fe804526b2188a022c5bf01f20d2c101404380720334187846705b6007405282fc808319341878305098e400c0c3837116a21cdc66f803d8b5a0d143f2403988ce00640068347068a12f2014d3ef0d161924260400b80522a8c005402980160c3c1a0803d00cd007e23780488017002c36280410cb601341d8832f067e007c3438019177a075425e8b3919d232cc0368069073d007e005830f009a0ec419f86c50b2a020c020803901ae119c00c801f0b4a16a424c802900cd007e07e82d88017010c21a8043003e0a0c18883050d8a165404185a50ad615cc5b5830f008200e41d8823d0156011443282e100520dfc19581c301ba03d43b393ef08ce08cc024853b05b208ec01a81470016037c86d4045803e019a021c045008601d2022c01f0d8a000c1a9859516d60f140e08041087207f402183050106169c187803d193e02ac098401f8d8a0c3c581801e80871b141878043008a10bc00f830f008a327c362859516d6010c0018017078a02ac0854045809a010e216804507621b14021404580820ec419f84290ba21b142ca8b6b271a0c1404185a50b52026c18780170072196c64f829d0502061c21680ab084e09d40e18641023626444cc898b00be0212021c59516d6142a020c6c50b2a0c3c00b8b6b0082000c9bd8353078a04e409a82f3009901063628595010615ac5b5830f0622177419f819105c202e201cc045008216ac2ca86c3008e000c30c8039062200a402182bb0156070c064830501e90116029807d08a60112029c33f008d01162dc84c70d8601f402380030afa00e402085a71452011404380971bd2372c57a82d100a634c204bc0190cb6025c55880ad1516076c10d86910d1e2b6470b8af0812f196c0f2809704361a443478d6b1c2e377204bc65b0c761d8a043cdcd1bde2be4029809e808b011c001807d082a10f201cc5950d860f3c3268491010e0ecc02382830dee000c2be823d00fa010404d86190b3216ac04b8b510cae))) (q (q (ReplayFast.packedGroup 4 0x22008c4350009002600080670c2e00b40038003001a019408b821706620ee40048029002200dc161403980ce00040168003001a0c34987829b25d900de1b58260802f01bc00b8020805b000403386170006018a014c00100062bd466b8c6e804f0004001802705be2e9c2558c4e804f067c5f44025886a0002011c00100060562010c0010006005462d8c7318ea31bc0918c4e802b022416f8d9917d235dc2558d9e802300040018011002a2bec545807115e1005616f81e318e60d6c63587890db500268f08008802300040018c4105be2b62004cb99272d000600480150d0600040568be88003002400a80211aba0cec1a280270252019c34188651aee008c01b83bf15c600440b780011b3e0ecc01d81eb164a365c59f851d05aa1e7c4a9400183ba019c00080cf016e4f046c884291b3100061c186d902de04a43ab80590002097430392eb1b21008e00a850080430054197833a802b0cb41a1834100220cfc00a8c730eae31040068a9b05a230cc9a08c4f077a2cac02a81dd0252288c63793b702321d8c06780f710c6217c3f588a3004600840b78ba6802b0cfc006801106860b8c2ee8af907fa170410b832d15b20d0453c84590dca49d457a4011801200646738d9b003a00246cd801919ce0cfc63883431bde2bdc0088df1004a) (ReplayFast.packedGroup 3 0xd04163824504960a1a008c01903661be485e82452035003e0008003001a007400240098002000c0278004800f0004001800d000a10d400740058012002c00a8001000600340338007004a001418683b310ca008400b40098042009401480090002019c0038617034e008c008802b037e14e200ac001086a0084000800300ce00b401184c7001a21940148015004e2a6a010c00100060232004c00100ce000c0068009005a02b4010402d8c2e01ac0d34021801200040338007000600344328435098e00040018021002a0bec27182c2802300040338617000600341dc827910ca0052004c00100ce185c01c8011034e)) (q (ReplayFast.packedGroup 2 0x2e0008003001a001400780070686026c9fc8b03074a004c196928d068201dc1d5854300160c0c03f400b8002000c006800506820cb41a18b03074a150c003928d001600040018007000a0d0403b8625003200bc28d80350022005400f8017047e1be481d401781261f6c81040158002000c00680050756) (q (ReplayFast.packedGroup 1 0x1c00080050ee6000c006800f001618dc593861100120ff416e832100f6006c14083950065002600283430002000c0028341001231cc93a832d0115) (ReplayFast.packedGroup 0 0x62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29802 : (runProg 6 (evenMask 217) (s29802,get4 s29802 0) p29802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h70 h82 h88 h90 h92 h100 h102 h104 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u104 (R u102 (R u70 Z1954 70) 102) 104)
  have u98 := (R u104 (R u102 (R u70 Z1963 70) 102) 104)
  have u118 := (R u104 (R u102 (R u70 Z1966 70) 102) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R Z6704 u118 118),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4534,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),Z5174,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2779 u38 38),Z5842,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3813,(R Z7050 u82 82),(R u1 Z212 1)⟩,⟨Z1075,Z4749,Z1075,Z1075⟩,⟨Z2149,Z5296,Z2149,Z2149⟩,⟨(R u90 Z3007 90),(R Z6103 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z481,Z4056,(R Z7264 u82 82),Z481⟩,⟨(R u92 (R u90 Z1315 90) 92),Z4885,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2313,Z5407,Z2313,Z2313⟩,⟨Z3191,Z6242,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z657 79),Z4268,(R (R Z7708 u101 101) u110 110),(R u79 Z657 79)⟩,⟨Z1509,Z5040,Z1509,Z1509⟩,⟨(R u49 Z2542 49),(R (R Z5668 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z6546 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z6756 u82 82) u101 101),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4572 u36 36) u100 100),Z935,Z935⟩,⟨(R Z2002 u40 40),Z5201,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z5865,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z287 70),Z3858,Z7125,(R u70 Z287 70)⟩,⟨(R u24 Z1130 24),Z4780,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5317 u36 36) u100 100),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u127 Z3063 127),Z6146,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z507,Z4112,(R (R Z7290 u82 82) u118 118),Z507⟩,⟨(R u92 Z1369 92),Z4919,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2360,(R (R Z5454 u36 36) u100 100),Z2360,Z2360⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6278 u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u70 Z702 70),Z4306,(R Z7754 u98 98),(R u70 Z702 70)⟩,⟨Z1535,Z5060,Z1535,Z1535⟩,⟨(R u49 Z2608 49),Z5728,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,(R Z6568 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z6829 u98 98),Z88⟩,⟨Z973,Z4656,Z973,Z973⟩,⟨Z2084,(R (R Z5237 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u49 Z2927 49),Z5960,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7183 u82 82),(R u79 Z340 79)⟩,⟨(R u24 Z1184 24),Z4798,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2238,Z5351,Z2238,Z2238⟩,⟨(R u92 Z3110 92),(R Z6174 u82 82),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z565,Z4166,Z7389,Z565⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4947,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2475 u40 40),Z5494,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3258 127),Z6347,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4356,(R Z7807 u101 101),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5082,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,Z5751,Z2665,Z2665⟩,⟨Z3495,(R Z6620 u101 101),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R Z6860 u101 101),Z158⟩,⟨Z1031,Z4716,Z1031,Z1031⟩,⟨Z2133,Z5264,Z2133,Z2133⟩,⟨Z2976,Z5996,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4001,(R Z7243 u82 82),(R u1 Z415 1)⟩,⟨(R u24 Z1200 24),Z4841,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2269,(R (R Z5375 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u63 Z3140 63),(R Z6215 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z609,Z4212,(R Z7485 u110 110),Z609⟩,⟨Z1470,Z5001,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z5603,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),Z6499,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4470,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5127,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2700,(R (R Z5779 u36 36) u100 100),Z2700,Z2700⟩,⟨Z3559,(R Z6676 u110 110),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z6712 u118 118),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4544,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z5185,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z5848,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,(R Z7060 u101 101),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1080 24),Z4753,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2153,Z5303,Z2153,Z2153⟩,⟨(R u90 Z3011 90),Z6108,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4072,(R (R Z7271 u82 82) u101 101),(R Z485 u26 26)⟩,⟨(R u90 Z1321 90),Z4891,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2319,Z5413,Z2319,Z2319⟩,⟨Z3197,(R Z6255 u98 98),Z3197,Z3197⟩⟩,⟨⟨Z669,(R (R Z4276 u36 36) u100 100),(R Z7725 u118 118),Z669⟩,⟨Z1516,Z5045,Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z5692,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z6552 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z6761 u82 82),(R u65 Z31 65)⟩,⟨Z941,(R (R Z4582 u36 36) u100 100),Z941,Z941⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5206,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2870,Z5871,Z2870,Z2870⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3864,(R (R Z7133 u98 98) u110 110),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1142,Z4784,Z1142,Z1142⟩,⟨Z2198,Z5324,Z2198,Z2198⟩,⟨Z3085,(R Z6154 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z518 15),Z4124,(R Z7349 u110 110),(R u15 Z518 15)⟩,⟨(R u92 Z1376 92),Z4925,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2369 u38 38),Z5461,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3241 63),Z6284,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u70 Z714 70),Z4320,(R (R Z7759 u98 98) u110 110),(R u70 Z714 70)⟩,⟨(R u90 Z1539 90),Z5066,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2623 113),Z5735,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,Z6583,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R Z6837 u118 118),(R u1 Z100 1)⟩,⟨Z980,Z4672,Z980,Z980⟩,⟨Z2107,Z5245,Z2107,Z2107⟩,⟨(R u113 Z2940 113),Z5966,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3951,(R Z7187 u82 82),(R u79 Z346 79)⟩,⟨(R u24 Z1188 24),Z4806,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2243,Z5360,Z2243,Z2243⟩,⟨Z3114,(R Z6192 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R Z588 u28 28),Z4178,(R Z7395 u118 118),(R Z588 u28 28)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4951,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R Z2479 u40 40),Z5502,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3262 127),(R Z6412 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4366,(R Z7839 u110 110),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5086,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R (R Z5763 u36 36) u100 100),Z2678,Z2678⟩,⟨Z3501,(R Z6628 u101 101),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3763,Z6875,(R Z166 u36 36)⟩,⟨Z1046,Z4728,Z1046,Z1046⟩,⟨Z2137,(R (R Z5270 u36 36) u100 100),Z2137,Z2137⟩,⟨(R Z2989 u26 26),Z6012,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,(R Z7247 u82 82),(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),Z4855,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2280,(R (R Z5380 u36 36) u100 100),Z2280,Z2280⟩,⟨(R u127 Z3154 127),(R (R Z6220 u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,Z4236,(R (R Z7595 u98 98) u118 118),Z618⟩,⟨Z1482,Z5009,Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R (R Z5613 u36 36) u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),(R Z6519 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4490,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1737 u38 38),(R (R Z5138 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R (R Z5783 u36 36) u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3574,(R Z6684 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z6738 u98 98),(R u65 Z19 65)⟩,⟨Z887,Z4550,Z887,Z887⟩,⟨(R Z1896 u38 38),Z5189,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z5855,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 Z276 70),Z3832,Z7081,(R u70 Z276 70)⟩,⟨(R u24 Z1087 24),Z4768,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2165,Z5308,Z2165,Z2165⟩,⟨(R u63 Z3025 63),Z6125,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4084 u36 36) u100 100),(R Z7282 u82 82),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4901,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2344 u110 110),Z5417,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3203,(R Z6262 u101 101),Z3203,Z3203⟩⟩,⟨⟨Z683,Z4292,(R Z7730 u118 118),Z683⟩,⟨(R Z1525 u26 26),Z5051,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2550 49),(R (R Z5709 u36 36) u100 100),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3395,(R Z6558 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z6769 u98 98),(R u1 Z38 1)⟩,⟨Z960,Z4624,Z960,Z960⟩,⟨(R u104 Z2065 104),Z5211,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),Z5890,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3874,Z7158,Z300⟩,⟨Z1171,(R (R Z4789 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2214,Z5341,Z2214,Z2214⟩,⟨(R Z3095 u28 28),Z6160,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u79 Z543 79),Z4140,(R Z7353 u98 98),(R u79 Z543 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4937,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5469 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z6290,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4330 u36 36) u100 100),(R (R (R Z7764 u98 98) u110 110) u118 118),(R u15 Z732 15)⟩,⟨(R u90 Z1543 90),Z5071,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2634 113),Z5741,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z6591,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z6842 u98 98),(R u65 Z117 65)⟩,⟨(R u24 Z989 24),Z4688,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2112,Z5251,Z2112,Z2112⟩,⟨(R u113 Z2952 113),Z5978,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3982,(R (R Z7198 u82 82) u110 110),(R u24 Z370 24)⟩,⟨(R u24 Z1192 24),Z4811,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2249,Z5365,Z2249,Z2249⟩,⟨Z3124,(R Z6198 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u92 Z599 92),Z4192,(R (R Z7451 u98 98) u118 118),(R u92 Z599 92)⟩,⟨(R u92 Z1440 92),Z4960,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2509 49),Z5506,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6432,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4432 u36 36) u100 100),(R Z7848 u118 118),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R (R Z5092 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,(R (R Z5770 u36 36) u100 100),Z2688,Z2688⟩,⟨Z3517,Z6662,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3771,(R Z7037 u82 82),(R Z189 u100 100)⟩,⟨Z1053,Z4735,Z1053,Z1053⟩,⟨Z2141,(R (R Z5274 u36 36) u100 100),Z2141,Z2141⟩,⟨Z2997,Z6019,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z450 65),Z4024,(R (R Z7252 u82 82) u98 98),(R u65 Z450 65)⟩,⟨(R Z1256 u26 26),(R (R Z4862 u36 36) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2290 u100 100),Z5396,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u127 Z3165 127),(R (R Z6225 u82 82) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4248,(R (R Z7689 u98 98) u101 101),(R u15 Z622 15)⟩,⟨Z1496,(R (R Z5014 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z5649,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R Z6528 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4504,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1787 u36 36),(R (R Z5150 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2755,(R (R Z5787 u36 36) u100 100),Z2755,Z2755⟩,⟨Z3589,(R Z6692 u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z6751 u82 82),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4562 u36 36) u100 100),Z922,Z922⟩,⟨Z1990,Z5195,Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z5859,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3847,Z7119,(R u102 (R u70 Z283 70) 102)⟩,⟨(R Z1101 u6 6),Z4773,(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨(R (R Z2183 u98 98) u110 110),Z5312,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u127 Z3051 127),(R Z6132 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4100,(R Z7286 u82 82),(R u90 Z501 90)⟩,⟨Z1355,(R (R Z4911 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2352,Z5440,Z2352,Z2352⟩,⟨(R Z3225 u118 118),Z6272,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z693 u6 6),Z4299,(R (R Z7743 u98 98) u101 101),(R Z693 u6 6)⟩,⟨Z1530,Z5055,Z1530,Z1530⟩,⟨Z2594,(R (R Z5713 u36 36) u100 100),Z2594,Z2594⟩,⟨Z3418,(R (R Z6563 u98 98) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3704,(R Z6777 u118 118),(R u1 Z45 1)⟩,⟨Z967,Z4636,Z967,Z967⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5218,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2912,Z5942,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R Z7165 u118 118),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z4794,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,Z5346,Z2223,Z2223⟩,⟨(R u92 Z3101 92),Z6168,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4150 u36 36) u100 100),(R (R Z7360 u98 98) u118 118),(R u79 Z555 79)⟩,⟨(R u92 Z1427 92),(R (R Z4942 u36 36) u100 100),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5484,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6310 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4344,(R Z7773 u101 101),(R u79 Z743 79)⟩,⟨Z1553,Z5076,Z1553,Z1553⟩,⟨Z2647,Z5747,Z2647,Z2647⟩,⟨Z3488,Z6600,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R (R Z6846 u98 98) u118 118),(R u65 Z128 65)⟩,⟨(R u92 Z1016 92),Z4700,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2121,Z5256,Z2121,Z2121⟩,⟨Z2961,(R Z5990 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u70 Z392 70) 104),Z3987,(R (R Z7225 u82 82) u118 118),(R u104 (R u70 Z392 70) 104)⟩,⟨(R u24 Z1196 24),(R (R Z4828 u36 36) u100 100),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2258,Z5369,Z2258,Z2258⟩,⟨(R u63 Z3128 63),(R (R Z6204 u82 82) u101 101),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u92 Z605 92),Z4204,Z7478,(R u92 Z605 92)⟩,⟨Z1454,Z4991,Z1454,Z1454⟩,⟨(R u49 Z2515 49),Z5591,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z6448,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4456,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5101,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2696 u100 100),(R (R Z5774 u36 36) u100 100),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3545,(R Z6668 u118 118),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3794,(R (R Z7043 u82 82) u98 98),(R Z193 u100 100)⟩,⟨Z1070,(R (R Z4741 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2145,Z5290,Z2145,Z2145⟩,⟨Z3003,Z6026,Z3003,Z3003⟩⟩,⟨⟨Z460,Z4038,(R (R Z7256 u82 82) u98 98),Z460⟩,⟨(R u90 Z1265 90),(R (R Z4866 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2294 u100 100),Z5401,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3183,(R Z6230 u82 82),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z646 79),Z4256,(R Z7694 u98 98),(R u79 Z646 79)⟩,⟨Z1502,(R (R Z5018 u36 36) u100 100),Z1502,Z1502⟩,⟨(R u113 Z2538 113),Z5656,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z6536 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),Z4526,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,(R (R Z5154 u36 36) u100 100),Z1809,Z1809⟩,⟨Z2775,Z5828,Z2775,Z2775⟩,⟨Z3596,(R Z6698 u110 110),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z6706,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4536,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),Z5177,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,Z5843,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3814,(R (R Z7051 u82 82) u118 118),(R u1 Z213 1)⟩,⟨Z1076,Z4750,Z1076,Z1076⟩,⟨Z2150,Z5297,Z2150,Z2150⟩,⟨Z3008,(R Z6104 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R Z482 u26 26),Z4058,(R (R Z7267 u82 82) u101 101),(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4886,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2315,Z5408,Z2315,Z2315⟩,⟨Z3194,Z6244,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4270,(R Z7719 u110 110),(R u79 Z658 79)⟩,⟨Z1510,Z5041,Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R (R Z5669 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z6547 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R Z6758 u82 82),(R u65 Z28 65)⟩,⟨Z938,(R (R Z4574 u36 36) u100 100),Z938,Z938⟩,⟨(R u104 Z2009 104),Z5203,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,Z5868,Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3860,(R Z7126 u118 118),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u24 Z1135 24),Z4781,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R (R Z2188 u98 98) u110 110),Z5319,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3068,Z6147,Z3068,Z3068⟩⟩,⟨⟨Z512,Z4116,(R Z7291 u82 82),Z512⟩,⟨(R u92 Z1370 92),Z4920,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2361,Z5457,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z6280 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 Z705 70),Z4308,(R (R Z7755 u98 98) u110 110),(R u70 Z705 70)⟩,⟨Z1536,Z5061,Z1536,Z1536⟩,⟨(R u49 Z2610 49),Z5731,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z6571 u101 101),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,Z6834,(R u1 Z89 1)⟩,⟨Z974,Z4660,Z974,Z974⟩,⟨Z2095,Z5241,Z2095,Z2095⟩,⟨(R u49 Z2929 49),(R Z5962 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3914,(R (R Z7184 u82 82) u110 110),(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),Z4800,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2240,Z5352,Z2240,Z2240⟩,⟨Z3111,(R Z6182 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z567,Z4168,(R Z7392 u110 110),Z567⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4948,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2476 u40 40),Z5495,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3259 127),Z6408,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4360,(R (R Z7814 u101 101) u110 110),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5083,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,Z5752,Z2669,Z2669⟩,⟨Z3496,(R (R Z6623 u101 101) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z162,Z3760,(R (R Z6861 u101 101) u118 118),Z162⟩,⟨Z1032,Z4720,Z1032,Z1032⟩,⟨Z2134,Z5265,Z2134,Z2134⟩,⟨Z2977,(R Z5999 u101 101),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4002,(R (R Z7244 u82 82) u110 110),(R u1 Z426 1)⟩,⟨(R u24 Z1201 24),(R (R Z4849 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2272,(R (R Z5376 u36 36) u100 100),Z2272,Z2272⟩,⟨(R u127 Z3151 127),(R Z6216 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4214 u36 36) u100 100),(R Z7486 u118 118),(R u92 Z610 92)⟩,⟨Z1471,(R (R Z5002 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z5604,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z6504 u101 101),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4474 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5128 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z5780 u36 36) u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,Z6679,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z6731 u82 82),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4546,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1887,Z5186,Z1887,Z1887⟩,⟨(R u63 Z2820 63),Z5849,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R Z7066 u118 118),(R u65 Z232 65)⟩,⟨Z1081,(R (R Z4758 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2154,Z5304,Z2154,Z2154⟩,⟨Z3012,Z6110,Z3012,Z3012⟩⟩,⟨⟨Z486,Z4076,(R Z7278 u82 82),Z486⟩,⟨(R u90 Z1324 90),Z4898,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2340,Z5414,Z2340,Z2340⟩,⟨Z3198,(R Z6256 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4286,Z7726,Z671⟩,⟨Z1520,Z5047,Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z5698,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R (R Z6554 u98 98) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R Z6762 u82 82) u118 118),(R u65 Z32 65)⟩,⟨Z948,(R (R Z4584 u36 36) u100 100),Z948,Z948⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5207,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u24 Z2872 24),Z5872,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3866,(R (R Z7135 u98 98) u118 118),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1155,Z4786,Z1155,Z1155⟩,⟨Z2203,Z5325,Z2203,Z2203⟩,⟨Z3092,(R Z6155 u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z519 15),Z4126,Z7350,(R u15 Z519 15)⟩,⟨Z1393,(R (R Z4927 u36 36) u100 100),Z1393,Z1393⟩,⟨(R Z2370 u38 38),Z5462,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3247 63),(R Z6286 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z720 u110 110),Z4324,(R Z7760 u98 98),(R Z720 u110 110)⟩,⟨Z1540,Z5067,Z1540,Z1540⟩,⟨(R u113 Z2624 113),Z5737,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z6584,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,Z6838,(R u1 Z104 1)⟩,⟨(R u24 Z982 24),Z4676,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2108,Z5246,Z2108,Z2108⟩,⟨(R u113 Z2943 113),Z5967,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z3976,(R Z7191 u82 82),Z349⟩,⟨(R u24 Z1189 24),Z4807,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2245,Z5361,Z2245,Z2245⟩,⟨(R u92 Z3115 92),(R (R Z6194 u82 82) u98 98),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R Z590 u28 28),Z4184,Z7412,(R Z590 u28 28)⟩,⟨(R u92 Z1437 92),Z4955,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u104 Z2497 104),Z5503,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3263 127),Z6415,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4368,(R Z7843 u110 110),(R u79 Z752 79)⟩,⟨Z1606,Z5087,Z1606,Z1606⟩,⟨Z2680,(R (R Z5764 u36 36) u100 100),Z2680,Z2680⟩,⟨Z3503,Z6654,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3764,(R Z6878 u110 110),(R Z167 u36 36)⟩,⟨Z1048,Z4732,Z1048,Z1048⟩,⟨Z2138,(R (R Z5271 u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2990 u26 26),(R Z6015 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4010 u36 36) u100 100),(R (R Z7248 u82 82) u98 98),(R u65 Z441 65)⟩,⟨Z1235,Z4856,Z1235,Z1235⟩,⟨Z2281,(R (R Z5381 u36 36) u100 100),Z2281,Z2281⟩,⟨(R u127 Z3162 127),(R Z6222 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4240,(R Z7596 u98 98),(R u15 Z619 15)⟩,⟨Z1490,Z5010,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R Z5614 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z6524,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4492,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,Z5141,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z5784 u36 36) u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,Z6686,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z6745,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z4551,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z5190,Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z5856,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3842,Z7101,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u24 Z1089 24),Z4769,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2166,Z5309,Z2166,Z2166⟩,⟨(R u63 Z3036 63),Z6126,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4092,(R (R Z7283 u82 82) u110 110),(R u90 Z497 90)⟩,⟨(R u90 Z1333 90),Z4904,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2345 u101 101) u110 110),Z5432,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨Z3210,(R Z6263 u101 101),Z3210,Z3210⟩⟩,⟨⟨Z684,Z4296,(R Z7732 u118 118),Z684⟩,⟨(R u90 Z1527 90),Z5052,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2551 49),(R (R Z5710 u36 36) u100 100),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3412,(R Z6559 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,Z6774,(R u1 Z39 1)⟩,⟨Z964,Z4626,Z964,Z964⟩,⟨(R u104 Z2066 104),(R (R Z5212 u36 36) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2891 104),(R Z5915 u98 98),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R Z7159 u110 110),(R u15 Z305 15)⟩,⟨Z1174,Z4791,Z1174,Z1174⟩,⟨Z2217,(R (R Z5342 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z3096 u28 28),(R Z6163 u118 118),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u79 Z545 79),Z4142,(R (R Z7354 u98 98) u101 101),(R u79 Z545 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4939,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5470 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z6291,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4332 u36 36) u100 100),(R (R Z7765 u98 98) u110 110),(R u15 Z735 15)⟩,⟨(R u90 Z1544 90),Z5072,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2635 113),Z5742,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z6595 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z6843 u98 98),(R u65 Z118 65)⟩,⟨(R u92 Z1004 92),Z4690,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2113,Z5253,Z2113,Z2113⟩,⟨(R u113 Z2953 113),Z5980,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3983,(R (R Z7200 u82 82) u118 118),(R (R Z375 u6 6) u40 40)⟩,⟨(R u24 Z1193 24),Z4812,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2252,Z5366,Z2252,Z2252⟩,⟨(R u63 Z3125 63),(R Z6199 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z600,Z4194,(R Z7452 u98 98),Z600⟩,⟨(R u92 Z1445 92),Z4962,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2510 49),Z5507,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6435 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,Z4440,(R (R Z7849 u110 110) u118 118),Z758⟩,⟨Z1659,Z5095,Z1659,Z1659⟩,⟨Z2691,(R (R Z5771 u36 36) u100 100),Z2691,Z2691⟩,⟨Z3525,Z6663,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3773,(R Z7038 u82 82),(R Z190 u100 100)⟩,⟨Z1058,Z4736,Z1058,Z1058⟩,⟨Z2142,(R (R Z5275 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u90 Z2998 90),(R Z6022 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4028,(R (R (R Z7253 u82 82) u98 98) u110 110),(R u65 Z452 65)⟩,⟨(R Z1259 u26 26),(R (R Z4863 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2291,Z5398,Z2291,Z2291⟩,⟨(R u127 Z3166 127),(R (R Z6226 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4250,(R Z7691 u98 98),(R u15 Z634 15)⟩,⟨Z1497,(R (R Z5015 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z5651,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),Z6531,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4508,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1788 u36 36),(R (R Z5151 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,(R (R Z5788 u36 36) u100 100),Z2764,Z2764⟩,⟨Z3591,(R (R Z6695 u110 110) u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z6753 u82 82),(R u65 Z24 65)⟩,⟨Z925,(R (R Z4564 u36 36) u100 100),Z925,Z925⟩,⟨Z1996,Z5196,Z1996,Z1996⟩,⟨(R u127 Z2847 127),Z5860,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z284 70),Z3848,(R Z7120 u101 101),(R u70 Z284 70)⟩,⟨(R u70 Z1110 70),(R (R Z4774 u36 36) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R (R Z2184 u98 98) u110 110),Z5314,(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u127 Z3056 127),Z6135,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4104,(R (R Z7287 u82 82) u110 110),(R u90 Z502 90)⟩,⟨Z1356,Z4916,Z1356,Z1356⟩,⟨Z2354,Z5442,Z2354,Z2354⟩,⟨(R Z3226 u110 110),Z6274,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z694,Z4300,(R (R (R Z7744 u98 98) u101 101) u110 110),Z694⟩,⟨(R u90 Z1531 90),Z5056,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2596 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R Z6564 u98 98) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3706,Z6778,(R u70 (R u65 Z62 65) 70)⟩,⟨Z969,Z4640,Z969,Z969⟩,⟨(R u104 Z2076 104),Z5219,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2917 49),Z5943,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R Z7169 u110 110),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z4795,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,Z5348,Z2224,Z2224⟩,⟨Z3105,(R Z6170 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4152 u36 36) u100 100),(R Z7361 u98 98),(R u79 Z556 79)⟩,⟨(R u92 Z1428 92),Z4944,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5490,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z6338,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4348,(R (R Z7774 u101 101) u118 118),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5077,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z5748,Z2652,Z2652⟩,⟨Z3489,(R Z6611 u101 101),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R Z6847 u98 98),(R u65 Z130 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4704,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,(R (R Z5258 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2965,(R Z5991 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u70 Z394 70) 104),Z3988,(R (R Z7238 u82 82) u98 98),(R u104 (R u70 Z394 70) 104)⟩,⟨(R u24 Z1197 24),Z4832,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2261,Z5370,Z2261,Z2261⟩,⟨(R u63 Z3137 63),(R Z6210 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z606,Z4206,(R Z7479 u110 110),Z606⟩,⟨Z1464,Z4998,Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z5596,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R Z6494 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4458,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5117 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2697 u100 100),(R (R Z5775 u36 36) u100 100),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3547,Z6670,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3799,(R Z7047 u82 82),(R u1 Z206 1)⟩,⟨Z1071,Z4745,Z1071,Z1071⟩,⟨Z2146,Z5291,Z2146,Z2146⟩,⟨(R u90 Z3004 90),Z6027,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z470,Z4040,(R (R Z7257 u82 82) u101 101),Z470⟩,⟨(R u90 Z1267 90),(R (R Z4867 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z5402,Z2295,Z2295⟩,⟨Z3184,(R Z6231 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),Z4262,(R (R Z7695 u98 98) u118 118),(R u79 Z647 79)⟩,⟨Z1503,(R (R Z5019 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2539 113),Z5659,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,(R (R Z6538 u98 98) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z794 79),Z4528,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1810,(R (R Z5155 u36 36) u100 100),Z1810,Z1810⟩,⟨(R Z2776 u38 38),Z5838,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3602,(R Z6699 u110 110),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z6708,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4538,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),Z5179,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2811 63),Z5845,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3816,(R Z7052 u82 82),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u24 Z1077 24),Z4751,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2151,Z5299,Z2151,Z2151⟩,⟨(R u90 Z3009 90),Z6106,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4060,(R (R (R Z7268 u82 82) u101 101) u110 110),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4887,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2317,Z5411,Z2317,Z2317⟩,⟨Z3195,Z6250,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4272,(R Z7721 u118 118),(R u79 Z659 79)⟩,⟨Z1514,Z5043,Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R (R Z5671 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,(R Z6548 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z6759 u82 82),(R u65 Z29 65)⟩,⟨Z939,(R (R Z4576 u36 36) u100 100),Z939,Z939⟩,⟨(R u104 Z2010 104),Z5204,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z5869,Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3861,(R Z7131 u98 98),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u24 Z1136 24),Z4782,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2189,Z5320,Z2189,Z2189⟩,⟨Z3071,Z6151,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),Z4120,(R (R Z7292 u82 82) u118 118),(R u15 Z513 15)⟩,⟨(R u92 Z1371 92),Z4921,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2364,Z5458,Z2364,Z2364⟩,⟨(R u63 Z3236 63),Z6282,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u70 Z708 70),Z4310,(R (R Z7757 u98 98) u118 118),(R u70 Z708 70)⟩,⟨(R u90 Z1537 90),Z5062,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2621 113),Z5733,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3443,Z6579,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z6835 u110 110),(R u1 Z91 1)⟩,⟨(R u24 Z976 24),Z4664,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2104,Z5243,Z2104,Z2104⟩,⟨(R u49 Z2930 49),(R Z5963 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3934 u36 36) u100 100),(R Z7185 u82 82),(R u79 Z343 79)⟩,⟨(R u24 Z1186 24),Z4802,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2241,Z5356,Z2241,Z2241⟩,⟨(R u92 Z3112 92),(R Z6184 u82 82),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z576,Z4172,(R (R Z7393 u110 110) u118 118),Z576⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4949,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2477,Z5496,Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R Z6410 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4362,(R Z7833 u110 110),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5084,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z5761 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3498,(R (R Z6624 u101 101) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3761,(R Z6870 u110 110),(R Z164 u36 36)⟩,⟨Z1037,Z4722,Z1037,Z1037⟩,⟨Z2135,Z5266,Z2135,Z2135⟩,⟨Z2986,Z6008,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z434 65),Z4003,(R Z7245 u82 82),(R u65 Z434 65)⟩,⟨(R u24 Z1202 24),Z4852,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2274,(R (R Z5378 u36 36) u100 100),Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R (R Z6218 u82 82) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4216 u36 36) u100 100),(R Z7586 u118 118),(R u92 Z611 92)⟩,⟨Z1478,Z5006,Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z5605,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z6512,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4476 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5131,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z5781 u36 36) u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,Z6680,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,Z6732,(R u1 Z12 1)⟩,⟨(R Z885 u26 26),Z4548,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1892 u38 38),Z5187,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2823 63),Z5852,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7078 u110 110),(R u65 Z237 65)⟩,⟨Z1083,Z4760,Z1083,Z1083⟩,⟨Z2155,Z5306,Z2155,Z2155⟩,⟨Z3018,Z6119,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4081 u36 36) u100 100),(R (R Z7279 u82 82) u110 110),(R u90 Z488 90)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4899,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R (R Z2342 u101 101) u110 110),Z5415,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨Z3200,Z6259,Z3200,Z3200⟩⟩,⟨⟨Z677,Z4288,(R Z7727 u110 110),Z677⟩,⟨(R Z1521 u26 26),Z5049,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2548 49),Z5702,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R (R Z6555 u98 98) u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R Z6763 u82 82),(R u65 Z34 65)⟩,⟨Z949,(R (R Z4586 u36 36) u100 100),Z949,Z949⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5209,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u24 Z2874 24),Z5874,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3868,(R Z7136 u98 98),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1167,Z4787,Z1167,Z1167⟩,⟨Z2204,Z5326,Z2204,Z2204⟩,⟨(R Z3093 u28 28),Z6158,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z531 15),Z4128,(R Z7351 u118 118),(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4934,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2401,Z5463,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R Z6287 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4327,(R (R Z7761 u98 98) u118 118),(R u15 Z727 15)⟩,⟨Z1541,Z5069,Z1541,Z1541⟩,⟨(R u113 Z2632 113),Z5739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z6587 u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z6839 u98 98),(R u65 Z115 65)⟩,⟨(R u24 Z983 24),Z4680,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2109,Z5247,Z2109,Z2109⟩,⟨(R u113 Z2946 113),Z5968,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z3980,(R (R Z7192 u82 82) u98 98),Z353⟩,⟨(R u24 Z1190 24),Z4809,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2246,Z5362,Z2246,Z2246⟩,⟨(R u92 Z3117 92),(R (R Z6195 u82 82) u98 98),(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R Z591 u28 28),Z4188,(R Z7442 u118 118),(R Z591 u28 28)⟩,⟨(R u92 Z1438 92),(R (R Z4956 u36 36) u100 100),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u104 Z2498 104),Z5504,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3264,Z6416,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z753 79),Z4424,(R (R Z7844 u110 110) u118 118),(R u79 Z753 79)⟩,⟨(R Z1629 u28 28),Z5089,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2684,(R (R Z5766 u36 36) u100 100),Z2684,Z2684⟩,⟨Z3505,Z6656,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3765,(R Z6880 u110 110),Z184⟩,⟨Z1051,Z4733,Z1051,Z1051⟩,⟨Z2139,(R (R Z5272 u36 36) u100 100),Z2139,Z2139⟩,⟨Z2992,(R Z6016 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4012 u36 36) u100 100),(R (R (R Z7249 u82 82) u98 98) u101 101),(R u65 Z446 65)⟩,⟨Z1247,Z4857,Z1247,Z1247⟩,⟨Z2284,Z5393,Z2284,Z2284⟩,⟨(R u127 Z3163 127),(R Z6223 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4242,Z7622,(R u15 Z620 15)⟩,⟨Z1494,Z5011,Z1494,Z1494⟩,⟨(R u113 Z2532 113),(R (R Z5616 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R Z6526 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4496,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1783,Z5144,Z1783,Z1783⟩,⟨(R u113 Z2744 113),(R (R Z5785 u36 36) u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3578,Z6688,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z6748 u82 82),(R u65 Z21 65)⟩,⟨(R Z889 u26 26),Z4552,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1977,Z5192,Z1977,Z1977⟩,⟨(R u127 Z2840 127),Z5857,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z281 70),Z3843,Z7106,(R u70 Z281 70)⟩,⟨(R u24 Z1091 24),Z4771,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2172,Z5310,Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R Z6130 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z498,Z4096,(R Z7284 u82 82),Z498⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4905,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2349,Z5436,Z2349,Z2349⟩,⟨Z3216,(R Z6264 u101 101),Z3216,Z3216⟩⟩,⟨⟨Z690,Z4297,(R Z7736 u98 98),Z690⟩,⟨Z1528,Z5053,Z1528,Z1528⟩,⟨(R u113 Z2569 113),(R (R Z5711 u36 36) u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3413,(R Z6560 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,(R Z6775 u110 110),(R u1 Z43 1)⟩,⟨Z965,Z4628,Z965,Z965⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5214,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u104 Z2902 104),Z5930,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,Z7162,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z4792,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2218,Z5344,Z2218,Z2218⟩,⟨(R Z3097 u28 28),(R Z6164 u118 118),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u79 Z550 79),Z4144,(R Z7357 u98 98),(R u79 Z550 79)⟩,⟨(R u92 Z1425 92),Z4940,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5471 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z6292,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4340,(R (R Z7766 u98 98) u118 118),(R u15 Z741 15)⟩,⟨(R u90 Z1545 90),Z5073,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),Z5743,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z6596 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z6844 u98 98) u110 110),(R u65 Z126 65)⟩,⟨(R u92 Z1005 92),Z4692,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2115,Z5254,Z2115,Z2115⟩,⟨(R u113 Z2955 113),Z5987,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u70 Z383 70) 104),Z3984,(R (R Z7217 u82 82) u98 98),(R u104 (R u70 Z383 70) 104)⟩,⟨(R u24 Z1194 24),Z4826,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2254,Z5367,Z2254,Z2254⟩,⟨(R u63 Z3126 63),(R Z6200 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u92 Z601 92),Z4196,Z7458,(R u92 Z601 92)⟩,⟨Z1447,Z4963,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z5587,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z6438,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4444,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5098,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2694 u100 100),(R (R Z5772 u36 36) u100 100),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3528,Z6664,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3774,(R Z7040 u82 82),(R Z191 u100 100)⟩,⟨Z1063,Z4738,Z1063,Z1063⟩,⟨Z2143,(R (R Z5276 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u90 Z3001 90),(R Z6023 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z455,Z4032,(R (R Z7254 u82 82) u98 98),Z455⟩,⟨(R Z1260 u26 26),(R (R Z4864 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2292 u100 100),Z5399,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3175,(R (R Z6227 u82 82) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z643,Z4252,(R Z7692 u98 98),Z643⟩,⟨Z1499,(R (R Z5016 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5652,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),Z6532,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4514 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1789 u36 36),(R (R Z5152 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2768,Z5817,Z2768,Z2768⟩,⟨Z3593,(R (R Z6696 u110 110) u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R (R Z6754 u82 82) u98 98),(R u65 Z25 65)⟩,⟨Z926,(R (R Z4568 u36 36) u100 100),Z926,Z926⟩,⟨(R Z1998 u40 40),Z5197,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2849 127),Z5863,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z285 70),Z3849,Z7122,(R u70 Z285 70)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z4776,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2185 u110 110),Z5315,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3061 127),Z6136,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4108,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u90 Z504 90)⟩,⟨(R Z1364 u28 28),Z4917,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2355,Z5447,Z2355,Z2355⟩,⟨(R (R Z3227 u110 110) u118 118),Z6275,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z695 u6 6),Z4302,(R (R (R Z7746 u98 98) u101 101) u118 118),(R Z695 u6 6)⟩,⟨(R u90 Z1532 90),Z5057,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),(R (R Z5715 u36 36) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z6566 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z6790,(R u65 Z63 65)⟩,⟨Z970,Z4650,Z970,Z970⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5220,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u49 Z2920 49),Z5958,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3883,(R Z7177 u82 82),(R u15 Z320 15)⟩,⟨Z1181,Z4796,Z1181,Z1181⟩,⟨Z2236,Z5349,Z2236,Z2236⟩,⟨(R u92 Z3106 92),(R Z6171 u82 82),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u79 Z557 79),Z4160,(R (R Z7373 u101 101) u110 110),(R u79 Z557 79)⟩,⟨(R u92 Z1429 92),Z4945,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5491,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6344 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4352,Z7786,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5078 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2656,Z5749,Z2656,Z2656⟩,⟨Z3491,(R (R Z6615 u101 101) u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z6848 u101 101),Z139⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z2130,Z5261,Z2130,Z2130⟩,⟨Z2966,(R Z5992 u98 98),Z2966,Z2966⟩⟩,⟨⟨Z406,Z3992,(R Z7239 u82 82),Z406⟩,⟨(R u24 Z1198 24),Z4835,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2263 u36 36),Z5371,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3138 63),(R Z6211 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u92 Z607 92),Z4208,(R Z7481 u118 118),(R u92 Z607 92)⟩,⟨Z1465,Z4999,Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R (R Z5598 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z6495 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4464,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5124,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u100 100),(R (R Z5776 u36 36) u100 100),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3553,Z6672,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3800,(R Z7048 u82 82),(R u1 Z207 1)⟩,⟨Z1072,Z4747,Z1072,Z1072⟩,⟨Z2147,Z5292,Z2147,Z2147⟩,⟨Z3005,Z6028,Z3005,Z3005⟩⟩,⟨⟨Z472,Z4044,(R (R Z7261 u82 82) u110 110),Z472⟩,⟨(R u90 Z1268 90),Z4882,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,Z5404,Z2300,Z2300⟩,⟨Z3188,(R Z6232 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),Z4264,(R Z7696 u98 98),(R u79 Z648 79)⟩,⟨Z1504,(R (R Z5020 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z5662,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z6539 u98 98) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z810,Z4530,Z810,Z810⟩,⟨Z1811,(R (R Z5156 u36 36) u100 100),Z1811,Z1811⟩,⟨(R Z2777 u38 38),Z5839,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3613,(R Z6702 u118 118),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z6711 u118 118),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4540,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,Z5183,Z1817,Z1817⟩,⟨(R u63 Z2814 63),Z5846,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3817,Z7057,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u24 Z1078 24),Z4752,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2152,Z5301,Z2152,Z2152⟩,⟨(R u90 Z3010 90),Z6107,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4064,(R (R (R Z7270 u82 82) u101 101) u118 118),(R Z484 u26 26)⟩,⟨(R u90 Z1320 90),Z4888,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2318,Z5412,Z2318,Z2318⟩,⟨Z3196,(R Z6254 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4274 u36 36) u100 100),(R Z7723 u110 110),(R u79 Z660 79)⟩,⟨Z1515,Z5044,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z5688,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z6551 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R (R Z6760 u82 82) u110 110),(R u65 Z30 65)⟩,⟨Z940,(R (R Z4580 u36 36) u100 100),Z940,Z940⟩,⟨(R Z2029 u101 101),Z5205,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u24 Z2866 24),Z5870,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u70 Z290 70),Z3863,(R Z7132 u98 98),(R u70 Z290 70)⟩,⟨Z1141,Z4783,Z1141,Z1141⟩,⟨Z2191,Z5323,Z2191,Z2191⟩,⟨Z3073,Z6152,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z517 15),Z4122,Z7296,(R u15 Z517 15)⟩,⟨(R u92 Z1375 92),Z4922,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2367,Z5460,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z6283,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u70 Z711 70),Z4318,(R Z7758 u98 98),(R u70 Z711 70)⟩,⟨(R u90 Z1538 90),(R (R Z5063 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2622 113),Z5734,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,Z6580,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,Z6836,(R u1 Z92 1)⟩,⟨(R u24 Z977 24),Z4668,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2105,Z5244,Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R Z5964 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3946,(R (R Z7186 u82 82) u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1187 24),(R (R Z4803 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2242,Z5359,Z2242,Z2242⟩,⟨(R u92 Z3113 92),(R Z6190 u82 82),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z580,Z4176,(R Z7394 u110 110),Z580⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4950,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2478 u40 40),Z5497,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),(R Z6411 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4364,Z7836,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5085,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u36 36),(R (R Z5762 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3500,(R Z6627 u101 101),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3762,(R Z6874 u110 110),(R Z165 u36 36)⟩,⟨Z1045,Z4724,Z1045,Z1045⟩,⟨Z2136,Z5267,Z2136,Z2136⟩,⟨(R Z2987 u26 26),Z6011,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4006,(R (R Z7246 u82 82) u118 118),(R u65 Z437 65)⟩,⟨(R u24 Z1203 24),Z4853,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2275,(R (R Z5379 u36 36) u100 100),Z2275,Z2275⟩,⟨(R u127 Z3153 127),(R (R Z6219 u82 82) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z613,Z4232,(R (R Z7593 u98 98) u110 110),Z613⟩,⟨Z1481,Z5008,Z1481,Z1481⟩,⟨(R u113 Z2529 113),Z5607,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),(R Z6518 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4484,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1736 u36 36),Z5137,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2717 49),(R (R Z5782 u36 36) u100 100),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,(R Z6683 u118 118),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z6737,(R u1 Z18 1)⟩,⟨(R Z886 u26 26),Z4549,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1893 u38 38),Z5188,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z5853,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z275 70),Z3830,(R Z7080 u118 118),(R u70 Z275 70)⟩,⟨Z1085,Z4764,Z1085,Z1085⟩,⟨Z2156,Z5307,Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z6120,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4082 u36 36) u100 100),(R (R Z7281 u82 82) u118 118),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4900,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R (R Z2343 u101 101) u110 110),Z5416,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨Z3201,Z6260,Z3201,Z3201⟩⟩,⟨⟨Z678,Z4290,(R Z7729 u110 110),Z678⟩,⟨(R Z1522 u26 26),Z5050,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2549 49),Z5705,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R (R Z6556 u98 98) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,Z6768,(R u1 Z37 1)⟩,⟨Z950,(R (R Z4588 u36 36) u100 100),Z950,Z950⟩,⟨(R u104 Z2064 104),Z5210,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u24 Z2877 24),(R Z5887 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u70 Z294 70),Z3873,(R Z7147 u101 101),(R u70 Z294 70)⟩,⟨Z1168,Z4788,Z1168,Z1168⟩,⟨Z2212,Z5340,Z2212,Z2212⟩,⟨(R Z3094 u28 28),Z6159,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z539 79),Z4132,Z7352,(R u79 Z539 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4936,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5466 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6288 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4328,(R Z7762 u98 98),(R u15 Z731 15)⟩,⟨Z1542,Z5070,Z1542,Z1542⟩,⟨(R u113 Z2633 113),Z5740,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z6588 u110 110),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z6840 u98 98) u101 101),(R u65 Z116 65)⟩,⟨Z986,Z4682,Z986,Z986⟩,⟨Z2110,(R (R Z5248 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u113 Z2947 113),Z5970,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3981,(R Z7197 u82 82),(R u24 Z359 24)⟩,⟨(R u24 Z1191 24),Z4810,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2248,(R (R Z5363 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3118,(R (R Z6196 u82 82) u98 98),Z3118,Z3118⟩⟩,⟨⟨Z593,Z4190,(R (R Z7445 u98 98) u101 101),Z593⟩,⟨(R u92 Z1439 92),Z4958,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2503 u110 110),Z5505,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3265 63),Z6428,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4430 u36 36) u100 100),(R Z7845 u110 110),(R u79 Z755 79)⟩,⟨(R u92 Z1644 92),Z5090,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2686,(R (R Z5768 u36 36) u100 100),Z2686,Z2686⟩,⟨Z3506,(R Z6659 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z188,Z3769,(R Z6881 u118 118),Z188⟩,⟨Z1052,Z4734,Z1052,Z1052⟩,⟨Z2140,(R (R Z5273 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u90 Z2995 90),Z6018,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4020,(R (R Z7251 u82 82) u98 98),(R u65 Z447 65)⟩,⟨Z1248,(R (R Z4861 u36 36) u100 100),Z1248,Z1248⟩,⟨(R Z2289 u100 100),Z5395,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3164 127),(R Z6224 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4244,(R Z7629 u110 110),(R u15 Z621 15)⟩,⟨Z1495,(R (R Z5013 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z5647,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R Z6527 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4500,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),Z5145,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2750 u101 101) u118 118),(R (R Z5786 u36 36) u100 100),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,⟨Z3579,(R Z6691 u110 110),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z6749 u82 82),(R u65 Z22 65)⟩,⟨Z917,(R (R Z4560 u36 36) u100 100),Z917,Z917⟩,⟨Z1989,Z5193,Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z5858,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3845,(R Z7118 u98 98),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1094,Z4772,Z1094,Z1094⟩,⟨Z2178,Z5311,Z2178,Z2178⟩,⟨(R u127 Z3050 127),(R Z6131 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4098,(R (R Z7285 u82 82) u118 118),(R u90 Z499 90)⟩,⟨Z1341,Z4910,Z1341,Z1341⟩,⟨Z2351,Z5439,Z2351,Z2351⟩,⟨(R (R Z3224 u110 110) u118 118),Z6270,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R Z692 u6 6),Z4298,(R (R Z7739 u98 98) u118 118),(R Z692 u6 6)⟩,⟨Z1529,Z5054,Z1529,Z1529⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R Z5712 u36 36) u100 100),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3417,(R (R Z6562 u98 98) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,Z6776,(R u1 Z44 1)⟩,⟨Z966,Z4632,Z966,Z966⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5215,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R (R Z2907 u88 88) u118 118),Z5935,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7163 u110 110),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z4793,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2219,Z5345,Z2219,Z2219⟩,⟨Z3099,Z6166,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),Z4146,(R (R Z7358 u98 98) u110 110),(R u79 Z551 79)⟩,⟨(R u92 Z1426 92),Z4941,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5472 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z6298,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4343,(R (R Z7768 u98 98) u118 118),(R u79 Z742 79)⟩,⟨Z1550,Z5075,Z1550,Z1550⟩,⟨Z2645,Z5746,Z2645,Z2645⟩,⟨Z3467,Z6599,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R Z6845 u98 98),(R u65 Z127 65)⟩,⟨Z1006,Z4696,Z1006,Z1006⟩,⟨Z2116,Z5255,Z2116,Z2116⟩,⟨(R u113 Z2958 113),Z5988,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3986,(R Z7222 u82 82),(R u70 Z390 70)⟩,⟨(R u24 Z1195 24),Z4827,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2255,Z5368,Z2255,Z2255⟩,⟨(R u63 Z3127 63),(R (R Z6203 u82 82) u101 101),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z602,Z4202,(R Z7459 u118 118),Z602⟩,⟨Z1452,Z4964,Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R (R Z5588 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z6440,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4452,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5099,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2695,(R (R Z5773 u36 36) u100 100),Z2695,Z2695⟩,⟨Z3542,(R Z6667 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3793,(R Z7042 u82 82),(R Z192 u100 100)⟩,⟨Z1064,Z4740,Z1064,Z1064⟩,⟨Z2144,Z5288,Z2144,Z2144⟩,⟨Z3002,(R Z6024 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z459,Z4036,(R (R (R Z7255 u82 82) u98 98) u118 118),Z459⟩,⟨(R u90 Z1262 90),(R (R Z4865 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2293 u100 100),Z5400,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3177,(R (R Z6228 u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4254,(R (R Z7693 u98 98) u110 110),(R u79 Z645 79)⟩,⟨Z1500,(R (R Z5017 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2537 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3316,(R Z6535 u98 98),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4516 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,(R (R Z5153 u36 36) u100 100),Z1791,Z1791⟩,⟨(R Z2774 u38 38),Z5822,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3595,(R Z6697 u110 110),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z6755 u82 82),(R u65 Z26 65)⟩,⟨Z934,(R (R Z4570 u36 36) u100 100),Z934,Z934⟩,⟨(R Z2001 u40 40),(R (R Z5198 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z5864,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3854,(R Z7124 u110 110),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1129,Z4777,Z1129,Z1129⟩,⟨(R Z2186 u98 98),Z5316,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u127 Z3062 127),(R Z6139 u101 101),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4110,(R (R Z7289 u82 82) u110 110),(R u90 Z505 90)⟩,⟨(R Z1366 u28 28),Z4918,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2358,Z5450,Z2358,Z2358⟩,⟨(R (R Z3228 u110 110) u118 118),Z6276,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R Z697 u6 6),Z4304,(R (R Z7747 u98 98) u101 101),(R Z697 u6 6)⟩,⟨(R u90 Z1533 90),Z5058,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R Z6567 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R Z6791 u118 118),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z971 24),Z4652,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2083,Z5221,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z5959,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R (R Z7178 u82 82) u98 98),(R u79 Z334 79)⟩,⟨(R u24 Z1183 24),Z4797,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2237,Z5350,Z2237,Z2237⟩,⟨Z3108,(R Z6172 u82 82),Z3108,Z3108⟩⟩,⟨⟨Z562,Z4164,(R Z7388 u110 110),Z562⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4946,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2454,Z5493,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z6346,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4354,(R Z7793 u110 110),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5081,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z5750,Z2658,Z2658⟩,⟨Z3493,(R Z6619 u101 101),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z6854 u118 118),Z141⟩,⟨Z1025,Z4712,Z1025,Z1025⟩,⟨Z2131,Z5263,Z2131,Z2131⟩,⟨Z2971,Z5995,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z414 1),Z4000,(R (R Z7240 u82 82) u101 101),(R u1 Z414 1)⟩,⟨(R u24 Z1199 24),(R (R Z4839 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2264 u36 36),Z5372,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3139 63),(R Z6212 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u92 Z608 92),Z4210,(R (R Z7484 u110 110) u118 118),(R u92 Z608 92)⟩,⟨Z1466,Z5000,Z1466,Z1466⟩,⟨(R u113 Z2525 113),Z5601,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R Z6496 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4468,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5125,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2699 u100 100),(R (R Z5777 u36 36) u100 100),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3555,(R Z6675 u110 110),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3810,(R (R Z7049 u82 82) u110 110),(R u1 Z211 1)⟩,⟨Z1074,Z4748,Z1074,Z1074⟩,⟨Z2148,Z5294,Z2148,Z2148⟩,⟨(R u90 Z3006 90),(R Z6102 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z480 u26 26),Z4052,(R (R Z7263 u82 82) u118 118),(R Z480 u26 26)⟩,⟨Z1287,Z4883,Z1287,Z1287⟩,⟨Z2312,Z5406,Z2312,Z2312⟩,⟨Z3190,Z6234,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z656 79),Z4266,(R Z7703 u118 118),(R u79 Z656 79)⟩,⟨Z1508,Z5039,Z1508,Z1508⟩,⟨Z2541,(R (R Z5667 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3324,(R (R Z6540 u98 98) u101 101),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4531,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),Z5173,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2778 u38 38),Z5841,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3614,(R Z6703 u118 118),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29802 ok29802)
