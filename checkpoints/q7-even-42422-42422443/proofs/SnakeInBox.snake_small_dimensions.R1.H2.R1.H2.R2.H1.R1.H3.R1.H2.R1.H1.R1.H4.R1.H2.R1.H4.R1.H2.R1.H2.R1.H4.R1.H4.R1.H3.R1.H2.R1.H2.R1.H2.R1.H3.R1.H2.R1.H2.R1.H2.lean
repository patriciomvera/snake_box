import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s33406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326229) (lf 882782500026875916) (lf 90117)) (node (lf 2214797329) (lf 6862945479326081286160) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 1135002775152721966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 860280998456541222) (lf 7047258149) (lf 7047258149))) (node (node (lf 92918464454789) (lf 3178833) (lf 9002956945263654748180) (lf 92918464454789)) (node (lf 10920940888539839889416) (lf 9298167898639304491024) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 6510223439) (lf 8265123229802647207990) (lf 6510223439) (lf 6510223439)) (node (lf 1639378441600868458) (lf 891820491177246788) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 44531361882121) (lf 3441023) (lf 91266713518118) (lf 44531361882121)) (node (lf 7583637521) (lf 1080980466318344216) (lf 7583637521) (lf 7583637521)) (node (lf 1098999269653364932) (lf 8855419057754612645974) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461525) (lf 122609640243282) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361555) (lf 981880387217866798) (lf 8560181070686570725444) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 9298167905236374257692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839492374438441861148) (lf 1044940126306500620) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609204125884) (lf 8560090965708674318344) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1044912086612508684) (lf 1204363)) (node (lf 352291) (lf 1080958478233501712) (lf 352291) (lf 352291)) (node (lf 860231) (lf 1080980470345105492) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 1004418176765280294) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 3178845) (lf 7231925407792333471780) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 864783491727163416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 8265069192104676802624) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 1044957722250641476) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 1008895936393117712) (lf 846774591849726002) (lf 5570224147)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120885333) (lf 105014501302310) (lf 8120885333) (lf 8120885333)) (node (lf 16577880279) (lf 134148204101727) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 1008919577168183374) (lf 9003056050843736145988) (lf 51131384569877)) (node (lf 1423205656064114716) (lf 7084333443002902364200) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16980353181) (lf 882810540257738772) (lf 16980353181) (lf 16980353181)) (node (lf 2023663) (lf 8117450172732132589576) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 7231925398996240449556) (lf 10000343173)) (node (lf 15369347237) (lf 8855274904083629555728) (lf 15369347237) (lf 15369347237)) (node (lf 12175256455500754599946) (lf 7822239238048180518958) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500754985) (lf 1004423674591936554) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10537246859) (lf 3342691) (lf 8117450188125295378468) (lf 10537246859)) (node (lf 103915460059277) (lf 136350985551896) (lf 103915460059277) (lf 103915460059277)) (node (lf 8929206032956583854226) (lf 9298276011418640646208) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17181843688) (lf 1044957722384859206) (lf 17181843688) (lf 17181843688))) (node (node (lf 46731190542357) (lf 136350381572120) (lf 1098976173398556722) (lf 46731190542357)) (node (lf 2007205) (lf 6862972507520915324956) (lf 2007205) (lf 2007205)) (node (lf 8120967193) (lf 882780300131205128) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 7231790284410349322248) (lf 8389615675) (lf 8389615675))) (node (node (lf 6936696433977169445004) (lf 1080983768276009050) (lf 9003056054142271029322) (lf 6936696433977169445004)) (node (lf 139100905906333) (lf 7822284270745919422504) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709958095008) (lf 122605479493652) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050873) (lf 1098953083654373384) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 8117450179329202356244) (lf 10134560903)) (node (lf 100617059360903) (lf 9150512881256066826256) (lf 100617059360903) (lf 100617059360903)) (node (lf 13557596300) (lf 8855392014166615818286) (lf 13557596300) (lf 13557596300)) (node (lf 1117024664621449384) (lf 882810542942093372) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 3154239499) (lf 3342709) (lf 9003056033251550101540) (lf 3154239499)) (node (lf 96218744414351) (lf 927847081589604376) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433477) (lf 8855446074954330406990) (lf 7852433477) (lf 7852433477)) (node (lf 66528306159701) (lf 115455096930384) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838921751) (lf 123158389948512) (lf 8117477222917199183932) (lf 5838921751)) (node (lf 1581239) (lf 9150449837458353291292) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029675162) (lf 74774039224328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 9002749773083725561864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1008885487810838544) (lf 1099005860212736104) (lf 1826977)) (node (lf 565315) (lf 9150548923247225389096) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 909832139095752740) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 666609717912698892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 909804095912099852) (lf 90119)) (node (lf 6509830161) (lf 7895963147455695224848) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 927847087897952320) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 1004406082137194534) (lf 7852564549) (lf 7852564549))) (node (node (lf 92368171745412) (lf 3342673) (lf 1044916484659019796) (lf 92368171745412)) (node (lf 11342766217) (lf 94568469200920) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412305) (lf 9150449853951027707962) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211047) (lf 909834883244310596) (lf 7584211047) (lf 7584211047))) (node (node (lf 79724190736521) (lf 105564055560256) (lf 8560136020396645777450) (lf 79724190736521)) (node (lf 1369155863667130384) (lf 1008923970718318616) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1098999269653250196) (lf 9150593984532266614870) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040563618513108) (lf 1044956066809110620) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12550627475) (lf 1116999921649516590) (lf 8560199085085080240196) (lf 12550627475)) (node (lf 138001260044443) (lf 819749701456150568) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218715) (lf 1098955282677751820) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 7305757404690416893960) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1089541) (lf 3326247) (lf 738671708118220820) (lf 1089541)) (node (lf 1400995) (lf 7084333429808762830864) (lf 1400995) (lf 1400995)) (node (lf 7047094341) (lf 1008923975818674262) (lf 7047094341) (lf 7047094341)) (node (lf 16577798375) (lf 1044957720237375526) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624369291) (lf 3342685) (lf 9002812838871671652388) (lf 13624369291)) (node (lf 102815948431499) (lf 1008898681950502936) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 8855392024062220468288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 1098986074036666436) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1134996725959720976) (lf 882803388868755506) (lf 10403094675)) (node (lf 1466533) (lf 6862945485923151052828) (lf 1466533) (lf 1466533)) (node (lf 6510272537) (lf 666607518017028104) (lf 6510272537) (lf 6510272537)) (node (lf 2039929) (lf 6936606350433440595976) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 981901277938794580) (lf 108858899562566) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 8264925063722461151272) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 1004413777510744084) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 891787498379329544) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 8117369114535909539860) (lf 11074117765)) (node (lf 30239724216359) (lf 7822284257551779889168) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 9150422825756193669166) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 1099000916034355242) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940485) (lf 3244397) (lf 891802891542118436) (lf 9731940485)) (node (lf 95119165653132) (lf 963865983540641816) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933445) (lf 8855392031758801862734) (lf 5704933445) (lf 5704933445)) (node (lf 7986896947) (lf 1099000917913403462) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 9003056040948131495986) (lf 10182981046450943836164)) (node (lf 16443023509) (lf 9150368772665060474908) (lf 16443023509) (lf 16443023509)) (node (lf 67626206978123) (lf 909832137216704520) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 8559955857719852957704) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 1117024657037197347) (lf 115455969345616) (lf 8117414155484147122316)) (node (lf 516155) (lf 9150449844055423057960) (lf 516155) (lf 516155)) (node (lf 876645) (lf 860278799299035172) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 8560280116893024223240) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 891794095449096212) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 8855391997673941401616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 8855401021365870575662) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 105015977574460) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3424633) (lf 846767994779959334) (lf 9731956871)) (node (lf 1071961176664260774) (lf 1080969471201902616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995510293) (lf 8043744303011894837332) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681428) (lf 122610311200848) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642887) (lf 136350985904248) (lf 1044938474622943292) (lf 14429642887)) (node (lf 1581225) (lf 8855364982673246896156) (lf 1581225) (lf 1581225)) (node (lf 53332555817045) (lf 860277698176778252) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 747672310303211528) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826971) (lf 6198808649475800924176) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 9150593959243499175976) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 122606553006116) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 6936723446222775697420) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1044912086343876620) (lf 1138821)) (node (lf 15100813469) (lf 9297915697060171284496) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1080969475228827712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241477) (lf 891817740720455718) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3293523) (lf 747687703466000420) (lf 1006739467)) (node (lf 15637749925) (lf 963856087935844376) (lf 15637749925) (lf 15637749925)) (node (lf 7583965201) (lf 8265123232001670463546) (lf 7583965201) (lf 7583965201)) (node (lf 7449927727) (lf 122608700489796) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724123619464) (lf 756694357259911184) (lf 882798992701292586) (lf 79724123619464)) (node (lf 63225878470707) (lf 1008926169741606936) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 9150593986731289870426) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 1099000919389798492) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698373275) (lf 927847087293972544) (lf 107759387934788) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 954857690277511208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 860278798225293332) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 8117414143935113560072) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 7231871355800711905300) (lf 4630585349)) (node (lf 1315106069458231330) (lf 8043564121643404345360) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 7046995977) (lf 1080983768879988826) (lf 7046995977) (lf 7046995977)) (node (lf 16040911015) (lf 1099000915765919782) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206973497100812292) (lf 3473761) (lf 846766895268331556) (lf 1206973497100812292)) (node (lf 129205167055019) (lf 95669054717976) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361361107) (lf 8855401031261475225664) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194641) (lf 1004413780866187334) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161207443) (lf 107214061027352) (lf 9002902918560800620594) (lf 14161207443)) (node (lf 16443220147) (lf 8264898035527627112476) (lf 16443220147) (lf 16443220147)) (node (lf 794709) (lf 1004392885984198664) (lf 794709) (lf 794709)) (node (lf 16712130793) (lf 8117197971152999383048) (lf 16712130793) (lf 16712130793))) (node (node (lf 103914386186381) (lf 1117009268907638868) (lf 1044943972449714246) (lf 103914386186381)) (node (lf 12953559213) (lf 8264961092519480180776) (lf 12953559213) (lf 12953559213)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9002902895471056437256) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 846758099175309332) (lf 13221798021)) (node (lf 56628540203047) (lf 8855301925681393827856) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 7896071250339426730030) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 1004411580500721714) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95118293049477) (lf 3285391) (lf 909817290051633188) (lf 95118293049477)) (node (lf 1433647) (lf 1135002771930857496) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 8265105228598277226574) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 864783498371137576) (lf 7748515319844572790844) (lf 10537312389)) (node (lf 65424633258023) (lf 8264979100320919928860) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 74773166686216) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 6567779555349635563528) (lf 16846250203) (lf 16846250203))) (node (node (lf 221199) (lf 783705503086870544) (lf 1098999263142838352) (lf 221199)) (node (lf 1564859) (lf 8855364989270316662824) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 1004400584444756004) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 9003056017858387312648) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 8560199058696801173524) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 8855401004873196158992) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 9150593962542034059310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 1044940129527726140) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3219847) (lf 882796791798988838) (lf 13892706443)) (node (lf 4362461225) (lf 963883575726948376) (lf 4362461225) (lf 4362461225)) (node (lf 134705007206611) (lf 8265123246295321624660) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 12818677840) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677893641) (lf 138550008840259) (lf 9002956967253887303740) (lf 1677893641)) (node (lf 136352328237224) (lf 9298113862040845713436) (lf 136352328237224) (lf 136352328237224)) (node (lf 51133398294557) (lf 860285394758287372) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 765686708812726280) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 837765199745728558) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1044940127917113380) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 7748434228663000907788) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 945832894810177548) (lf 1138823)) (node (lf 1008911880453062800) (lf 864785696119324688) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4765294601) (lf 1080977171810222158) (lf 4765294601) (lf 4765294601)) (node (lf 15369543845) (lf 105014501179430) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885902347) (lf 3391835) (lf 9002758795676143108132) (lf 2885902347)) (node (lf 1400875) (lf 1116978477548142616) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 9298239979323086733370) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194319) (lf 990899682979577924) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 819744752043212816) (lf 990885382684540970) (lf 1204243)) (node (lf 12550856883) (lf 1080987063388209176) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553853078) (lf 9298276025712291807322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143888187405) (lf 1116998271643877440) (lf 8560280149878373056580) (lf 18143888187405)) (node (lf 68723839311931) (lf 1080958479844114472) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101304989) (lf 860285395295158292) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 7305793433487435923464) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 7453250299084138692628) (lf 2483200005)) (node (lf 11611218085) (lf 9297942718657935556624) (lf 11611218085) (lf 11611218085)) (node (lf 860169) (lf 1135030262943416416) (lf 860169) (lf 860169)) (node (lf 9076870068535266164902) (lf 891817740988891178) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720907) (lf 3162467) (lf 9002857874867945439268) (lf 86321394720907)) (node (lf 8633913990596238000266) (lf 116559775957016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092909203) (lf 9150593972437638709312) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 1004418178912763974) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7748434236364146507923) (lf 117658683621400) (lf 945853783786258482) (lf 7748434236364146507923)) (node (lf 1548453) (lf 864785696924631068) (lf 1548453) (lf 1548453)) (node (lf 696345) (lf 860285394489851912) (lf 696345) (lf 696345)) (node (lf 17249018089) (lf 6051198663690790535176) (lf 17249018089) (lf 17249018089))) (node (node (lf 121508719763613) (lf 1080981569252753494) (lf 1044946171204337738) (lf 121508719763613)) (node (lf 139101174472877) (lf 8264979106917989695528) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 1044940126843371540) (lf 6510321745) (lf 6510321745)) (node (lf 8658034753) (lf 945830694042075144) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 7305793440084505690132) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 7896134284241535614992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722061) (lf 9298023799943902789678) (lf 14832722061) (lf 14832722061)) (node (lf 9150666052579048063144) (lf 1044957721042681906) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6346382602072256233604) (lf 3195253) (lf 90167201890340) (lf 6346382602072256233604)) (node (lf 3154436111) (lf 981886979388424216) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 111063493083210) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 95669055676462) (lf 9002893916859104002108) (lf 954848892909928580)) (node (lf 12282388647) (lf 7600923335263932383260) (lf 12282388647) (lf 12282388647)) (node (lf 120410684874907) (lf 1004423672310235144) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 738665111048454152) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 927820693310210064) (lf 9003002015344788996178) (lf 1319067)) (node (lf 11806492703664705601568) (lf 9150539916047970631720) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892581) (lf 882795693293994020) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751602697) (lf 3293515) (lf 81371108868116) (lf 2751602697)) (node (lf 2751766537) (lf 9150566924451595370512) (lf 2751766537) (lf 2751766537)) (node (lf 1071978770998051014) (lf 7822284278442500816950) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727060930667) (lf 122608163848252) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187857) (lf 3539325) (lf 909818389563260966) (lf 1187857)) (node (lf 7583834159) (lf 1117005965339246616) (lf 7583834159) (lf 7583834159)) (node (lf 134705007206597) (lf 9150593983432754987092) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 134155384815696) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378251) (lf 864786790463569966) (lf 9003056046445689634876) (lf 1946378251)) (node (lf 32439015923739) (lf 9150566931048665137180) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 1004411577950584844) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975676) (lf 7231925392399170682888) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214830105) (lf 9297861653864642740240) (lf 2214830105) (lf 2214830105)) (node (lf 1026937276495052932) (lf 981880387821846574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 122606553235492) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 8560136003903971360780) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 9002893890470824935436) (lf 155653)) (node (lf 4362346521) (lf 7084306408210998558736) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 1080963977670688822) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 860285396503117862) (lf 7852630117) (lf 7852630117))) (node (node (lf 756683911430455428) (lf 3211601) (lf 8560280123490093989908) (lf 756683911430455428)) (node (lf 11342766245) (lf 9150666003643397701648) (lf 11342766245) (lf 11342766245)) (node (lf 7583965263) (lf 7822284280641524072506) (lf 7583965263) (lf 7583965263)) (node (lf 1639378441399517284) (lf 891820484734795844) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5435957261) (lf 3506559) (lf 1098969576328790054) (lf 5435957261)) (node (lf 7583834129) (lf 1117009263874179096) (lf 7583834129) (lf 7583834129)) (node (lf 990909030104334484) (lf 9150566962934502342742) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549861) (lf 1098993770618060882) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361547) (lf 1008901984982138926) (lf 891820485607211076) (lf 10537361547)) (node (lf 103916399648939) (lf 9298239962830412316700) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441811996) (lf 1044912086343999500) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056887) (lf 801715507710803976) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3326245) (lf 9003056020057410568204) (lf 1335443)) (node (lf 417827) (lf 1116987275252531216) (lf 417827) (lf 417827)) (node (lf 581641) (lf 1117009267364134996) (lf 581641) (lf 581641)) (node (lf 7047274535) (lf 990896932522786854) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3244381) (lf 7305712384087305895972) (lf 13624254603)) (node (lf 102816082665643) (lf 927833887449874456) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 8855365002464456196160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 107764958199876) (lf 16040911023) (lf 16040911023))) (node (node (lf 3422773267) (lf 1080953530431176720) (lf 7748479285549995622450) (lf 3422773267)) (node (lf 133603213598867) (lf 1135043453861691416) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 107764958093380) (lf 5839167513) (lf 5839167513)) (node (lf 16577781975) (lf 134155384815724) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569869) (lf 1008919579315667022) (lf 1098986069003436100) (lf 51131384569869)) (node (lf 12953559227) (lf 7600842277067709333544) (lf 12953559227) (lf 12953559227)) (node (lf 9298167940976811344028) (lf 882786897200971796) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023647) (lf 8560172030501967134728) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 7305712375291212873748) (lf 11074084997)) (node (lf 15369281669) (lf 9150422809263519252496) (lf 15369281669) (lf 15369281669)) (node (lf 12175328513094792527882) (lf 9150404811357684154414) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121098345) (lf 1044940128319766570) (lf 8121098345) (lf 8121098345))) (node (node (lf 11610988683) (lf 3211625) (lf 8560172045895129923620) (lf 11610988683)) (node (lf 103915460010125) (lf 138550008840216) (lf 103915460010125) (lf 103915460010125)) (node (lf 8929206034056095482002) (lf 7896161339924160348238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 108864469827654) (lf 1990771) (lf 1990771))) (node (node (lf 10182728842672787832836) (lf 136347495456792) (lf 8560280139982768406578) (lf 10182728842672787832836)) (node (lf 2007189) (lf 7084333436405832597532) (lf 2007189) (lf 2007189)) (node (lf 991257) (lf 891817738707189768) (lf 991257) (lf 991257)) (node (lf 8255135803) (lf 7453151213295266594824) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117288054694580748428) (lf 1080987066810892384) (lf 1098989367538319434) (lf 8117288054694580748428)) (node (lf 9298023808194401632412) (lf 7896071247040891846696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564941984) (lf 1098983322371915796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 8560235080896750436360) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 8560172037099036901396) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 9298086833846011674640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14765605004) (lf 9150539919346505515054) (lf 14765605004) (lf 14765605004)) (node (lf 1925227) (lf 882808887433527356) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3252619) (lf 1098968476817391652) (lf 3154239495)) (node (lf 131403384971431) (lf 954868679756480536) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704818709) (lf 9150593980134220103758) (lf 5704818709) (lf 5704818709)) (node (lf 68727597867093) (lf 122609640030288) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 131952939393136) (lf 8560199080687033729084) (lf 12282159251)) (node (lf 1499305) (lf 9298023790048298139676) (lf 1499305) (lf 1499305)) (node (lf 9224371956933029609626) (lf 1098983321566609416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 6936723444023752441864) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 1080943082922508304) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 8265123222106065813544) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1004413778584485924) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 7231862344203410636812) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 9002920912068589207564) (lf 155659)) (node (lf 6510092321) (lf 8264898028930557345808) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 954868685662224448) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 882810541465698342) (lf 7852564517) (lf 7852564517))) (node (node (lf 92368641532038) (lf 3162451) (lf 9003056024455457079316) (lf 92368641532038)) (node (lf 15637749927) (lf 783712100156669976) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 9298023806540972556346) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211023) (lf 1004413780731969604) (lf 7584211023) (lf 7584211023))) (node (node (lf 88520417976457) (lf 89619861536784) (lf 7453367404769078444074) (lf 88520417976457)) (node (lf 1369155863667081232) (lf 1080981565829988376) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 5839151175) (lf 9298167937122211463254) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 1044957723861254236) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 1135002774548742190) (lf 909834884116725828) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 837764099965665320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853205) (lf 1099000914021089292) (lf 14832853205) (lf 14832853205)) (node (lf 974943) (lf 7453331357280361742344) (lf 974943) (lf 974943)))) (node (node (node (lf 872488965) (lf 3375401) (lf 8560027921910960783380) (lf 872488965)) (node (lf 1466531) (lf 7600842263873569800208) (lf 1466531) (lf 1466531)) (node (lf 5436383241) (lf 1080981569856733270) (lf 5436383241) (lf 5436383241)) (node (lf 15638257863) (lf 105014501408806) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 3318163) (lf 7231970443788607258660) (lf 13624500363)) (node (lf 129205167038635) (lf 1080956277062172696) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953392339) (lf 9150539929242110165056) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 1098986069003329604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 11544059928) (lf 8560172053591711318066) (lf 12013707411)) (node (lf 1466517) (lf 7084306414808068325404) (lf 1466517) (lf 1466517)) (node (lf 991319) (lf 1004384089891045384) (lf 991319) (lf 991319)) (node (lf 8121131113) (lf 7231754255613330292744) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736230924) (lf 1008922875703066708) (lf 1098987168514834502) (lf 85837127663781805736230924)) (node (lf 16980091067) (lf 8855220874082240544808) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 81370236452884) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 8117459179931387346952) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 8560090972305744085012) (lf 13221601413)) (node (lf 30239321546759) (lf 7896071233846752313360) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893197963) (lf 9297996778346138517550) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 1004406082942500914) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293082253) (lf 3260781) (lf 8560181053094384680996) (lf 95118293082253)) (node (lf 103365704237196) (lf 1008901980485435416) (lf 103365704237196) (lf 103365704237196)) (node (lf 7852433491) (lf 9150539936938691559502) (lf 7852433491) (lf 7852433491)) (node (lf 8255332403) (lf 111063492853834) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537312403) (lf 963877533110681628) (lf 1098976173398786098) (lf 10537312403)) (node (lf 1098981675118133396) (lf 9297942725255005323292) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 51133398212635) (lf 909801897895477256) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 666607518889443336) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615890572) (lf 702640708586242064) (lf 1098993765584617552) (lf 8117414157133615890572)) (node (lf 516151) (lf 9298023796645367906344) (lf 516151) (lf 516151)) (node (lf 942181) (lf 1004393987374891044) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 990866692060708872) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 8560181044298291658772) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 9298113855443775946768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 9150548926545760272430) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 103360469008444) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 3449251) (lf 8560136018197622521894) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1116998268757737496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 8265105231896812109908) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 127556167467088) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429905047) (lf 136352529481848) (lf 103361341423676) (lf 14429905047)) (node (lf 2040001) (lf 8043735265026314502172) (lf 2040001) (lf 2040001)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 8117315064743311228936) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 774704907478597648) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 9298167911833444024360) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 945860936114782244) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 7231925394598193938444) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 76973062357004) (lf 1204357)) (node (lf 12953329809) (lf 783720902826508304) (lf 12953329809) (lf 12953329809)) (node (lf 5436399685) (lf 1116998272247857216) (lf 5436399685) (lf 5436399685)) (node (lf 15638241445) (lf 1004411579695415334) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3342675) (lf 8117315080136474017828) (lf 2885787659)) (node (lf 128104447385737) (lf 981870486713761816) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 9150566947541339553850) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 945863686705791044) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970662170764) (lf 94568939913232) (lf 9002893906963499352106) (lf 87970662170764)) (node (lf 11289668611578869858322) (lf 1080983764853276696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553951430) (lf 9298167939321234718810) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 127556167499880) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 954868679756505152) (lf 1098986069003206724) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 963864889532268584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305045) (lf 1004393986301149204) (lf 15101305045) (lf 15101305045)) (node (lf 2105583) (lf 8560136001704948105224) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 747678907372978196) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 8264925050528321617936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 860241) (lf 1135026964408533082) (lf 860241) (lf 860241)) (node (lf 16577781959) (lf 1004406082405629994) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206980094371930122) (lf 3490145) (lf 8117414159328276348964) (lf 1206980094371930122)) (node (lf 6862972516324592599178) (lf 100067101294616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410819158163) (lf 9150548936441364922432) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584161873) (lf 108864469598278) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 105564055535640) (lf 8117477217419641045042) (lf 12013756563)) (node (lf 12013838485) (lf 8855193845887406506012) (lf 12013838485) (lf 12013838485)) (node (lf 8120967253) (lf 860278797419986952) (lf 8120967253) (lf 8120967253)) (node (lf 141303956283625) (lf 8559919828922833928200) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730843) (lf 1008923975214694486) (lf 9003056051943247773766) (lf 121508719730843)) (node (lf 12953559197) (lf 8855256902879259574312) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 909801896888844296) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7231862348606289805445) (lf 3277117) (lf 8560136008302017871892) (lf 7231862348606289805445)) (node (lf 56628540137479) (lf 9150449830861283524624) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 8265006131814288850990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 105015306485810) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10537246853) (lf 3457393) (lf 945846087204864036) (lf 10537246853)) (node (lf 3154468903) (lf 864791188308672536) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 8855401038958056620110) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662547) (lf 1044946177043005514) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 1008898686447255592) (lf 8117450201319434911804) (lf 117108525670533)) (node (lf 11437260579116744491030) (lf 8855274910680699322396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 138003542139091) (lf 122604673957896) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 6936714436824497684488) (lf 16846250171) (lf 16846250171))) (node (node (lf 778267) (lf 819734300642705424) (lf 127550597431376) (lf 778267)) (node (lf 1564855) (lf 7896161319033439420456) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 860290893927120932) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 1098953083654602760) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1122313) (lf 3195211) (lf 945837291111841812) (lf 1122313)) (node (lf 57727112241189) (lf 9150548910053085855760) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 9150666020136072118318) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 1044938474623066172) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3375485) (lf 8560172046994641551398) (lf 11745222791)) (node (lf 3154452497) (lf 981897974504865816) (lf 3154452497) (lf 3154452497)) (node (lf 121510330785941) (lf 8855419056655101018196) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549875) (lf 7248535632) (lf 16980549875) (lf 16980549875))) (node (node (lf 2214797321) (lf 819750800632234030) (lf 8560280145480326545468) (lf 2214797321)) (node (lf 1531963) (lf 8265105201110486532124) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 860290892316508172) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 8560054936911655288840) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826959) (lf 8264843985735028801552) (lf 1826959) (lf 1826959)) (node (lf 11953940565910645915652) (lf 864786797510000686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 1044925280483532836) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 9002812825677532119052) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 8560280119092047478796) (lf 1204359)) (node (lf 1335331) (lf 927836090902626320) (lf 1335331) (lf 1335331)) (node (lf 663623) (lf 1117005968829251662) (lf 663623) (lf 663623)) (node (lf 1099005867796758692) (lf 91265841102886) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5033517067) (lf 3440987) (lf 765702101975515172) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 1134992876326060056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026200147) (lf 9298276008120105762874) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194287) (lf 990899676537126980) (lf 16175194287) (lf 16175194287))) (node (node (lf 1543675923) (lf 837759150552727568) (lf 1044928579018293290) (lf 1543675923)) (node (lf 12550824083) (lf 1117015860944044056) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1099005860212703327) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477269) (lf 1116999922857476160) (lf 990899677409542212) (lf 33537319477269)) (node (lf 68723570860061) (lf 1116987276863143976) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218653) (lf 1004400583371014164) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056431) (lf 7453367386077380771848) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 765693305882492948) (lf 4630683653)) (node (lf 125905692598437) (lf 7084369458605781860368) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 1117024660526923888) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1004411579963850794) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3228003) (lf 7305793448880598712356) (lf 95117487743115)) (node (lf 8633913991695749628042) (lf 117659287601176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056162730178) (lf 9298167925027583557696) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175186152) (lf 1004423676470984774) (lf 16175186152) (lf 16175186152))) (node (node (lf 1220629) (lf 117660831105048) (lf 990889780731052082) (lf 1220629)) (node (lf 1548437) (lf 1008900885000749084) (lf 1548437) (lf 1548437)) (node (lf 8120868889) (lf 860290892048072712) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315284712) (lf 6272559592575707807752) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386137229) (lf 1117010368419266646) (lf 111057922818122) (lf 103914386137229)) (node (lf 12684992669) (lf 8855274917277769089064) (lf 12684992669) (lf 12684992669)) (node (lf 106390194929471084095471648) (lf 1044916484390510612) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 990866690986868744) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 7453367392674450538516) (lf 2617368583)) (node (lf 100617059377319) (lf 8043708236831480463376) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672909) (lf 8855364992568851546158) (lf 14832672909) (lf 14832672909)) (node (lf 1080992019110461608) (lf 122607492759602) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 3228021) (lf 1098968476817162276) (lf 1171471)) (node (lf 7449468967) (lf 1080966172666970136) (lf 7449468967) (lf 7449468967)) (node (lf 6241820741) (lf 8855419053356566134862) (lf 6241820741) (lf 6241820741)) (node (lf 9224480056519836713138) (lf 122609103372362) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 102266125443130) (lf 891816085681651772) (lf 1237015)) (node (lf 12282388631) (lf 7822284264148849655836) (lf 12282388631) (lf 12282388631)) (node (lf 138003407855771) (lf 1044940126038065160) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 8117306057544056471560) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 954842291477086224) (lf 1044956067077619804) (lf 1319063)) (node (lf 12953559201) (lf 9298113868637915480104) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 1004410480049553444) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 666609716033650700) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2751668233) (lf 3342667) (lf 1098959680724140052) (lf 2751668233)) (node (lf 7046766629) (lf 9298140877041540218896) (lf 7046766629) (lf 7046766629)) (node (lf 999912930287337614) (lf 8855301946572114755638) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13429788193594314408036) (lf 1098983325056270396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973581) (lf 3359103) (lf 945847186716491814) (lf 1140973581)) (node (lf 7583686673) (lf 963886874261880856) (lf 7583686673) (lf 7583686673)) (node (lf 121510330671253) (lf 9298167936022699835476) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 1044950575089516626) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959660571) (lf 927837191689322542) (lf 1098981670956924988) (lf 3959660571)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 909832137485139980) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 7453286321284087955464) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830097) (lf 774711504548462608) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 1008901985586118702) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1098983323445657636) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 846753703007846412) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 891789697402585100) (lf 286725)) (node (lf 6509830169) (lf 7600815242275805528080) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 864793394579767354) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 1004400584578973734) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174032212100) (lf 3260753) (lf 990873289130475540) (lf 79174032212100)) (node (lf 92919941079177) (lf 9298239956233342550032) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465169) (lf 8265006138411358617658) (lf 5436465169) (lf 5436465169)) (node (lf 1639378441600868452) (lf 1004411581708681284) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5435957257) (lf 3539327) (lf 9002812842170206535722) (lf 5435957257)) (node (lf 1369155863667130408) (lf 1135023662652096536) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1098999269653364884) (lf 9298140915524447191126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 1098993765584724050) (lf 16980549845) (lf 16980549845))) (node (node (lf 12550643867) (lf 1080959579020197934) (lf 9002902928456405270596) (lf 12550643867)) (node (lf 103916399583387) (lf 9298275991627431346204) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890978005) (lf 1044957718492545036) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 9002812823478508863496) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1098955282677858316) (lf 1597587)) (node (lf 1351843) (lf 1135001673762045968) (lf 1351843) (lf 1351843)) (node (lf 7047012361) (lf 1135023665873649748) (lf 7047012361) (lf 7047012361)) (node (lf 6912794663) (lf 1004423674323501094) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3277149) (lf 801730898994544676) (lf 11476787339)) (node (lf 96218878664843) (lf 954855485616750616) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 9150512907644345892928) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 107759388057668) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 1116982327450206224) (lf 8560136024794692288562) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 774711505353768988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 794711) (lf 120959097626716) (lf 794711) (lf 794711)) (node (lf 16577781943) (lf 5460866824533992112136) (lf 16577781943) (lf 16577781943))) (node (node (lf 85835946946058649289785356) (lf 1080977171206242382) (lf 945864778902536262) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 7822203205952626606120) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 1004410478975811604) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 882780301003620360) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 7453286327881157722132) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 9297996761853464100880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12175328519691862294538) (lf 7822257252446690033710) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584161833) (lf 122606955888682) (lf 7584161833) (lf 7584161833))) (node (node (lf 86321394720901) (lf 3260777) (lf 882795694166409252) (lf 86321394720901)) (node (lf 846771849111306380) (lf 864786790262095896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 8043735292514105196622) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 122608834936902) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980732527781374738436) (lf 136352529055768) (lf 9003001997752602951730) (lf 83418980732527781374738436)) (node (lf 12684927125) (lf 7822203199355556839452) (lf 12684927125) (lf 12684927125)) (node (lf 1794139) (lf 891787499385962504) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 666607517010395144) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414157133615939732) (lf 1117015863829921888) (lf 990907372917112912) (lf 8117414157133615939732)) (node (lf 1564735) (lf 8265006128515753967656) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 1098959680724262932) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249050849) (lf 945830695786921992) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 882786898073387028) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 8043735258429244735504) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120959836651660) (lf 9298113871936450363438) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255283307) (lf 1004411581171810364) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301985295) (lf 3375481) (lf 765703201487142950) (lf 5301985295)) (node (lf 131403384938639) (lf 963875879145439256) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433429) (lf 9298167932724164952142) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389332) (lf 120959097602128) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 131952938975299) (lf 945859281344397372) (lf 14429642899)) (node (lf 2039991) (lf 8043708243428550230044) (lf 2039991) (lf 2039991)) (node (lf 9224371956382669815962) (lf 1098953083654496264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 7231871349203642138632) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 1116971880478343184) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 8855419032465845207080) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 105014366961700) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 738667310071709708) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 945832893065330700) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 8855193839290336739344) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 981890283426496576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6778560549) (lf 882796792805621798) (lf 6778560549) (lf 6778560549))) (node (node (lf 92368641532036) (lf 3227987) (lf 1098959680724369428) (lf 92368641532036)) (node (lf 128104447402121) (lf 837755296490422296) (lf 128104447402121) (lf 128104447402121)) (node (lf 7584096337) (lf 9298113878533520130106) (lf 7584096337) (lf 7584096337)) (node (lf 7584210991) (lf 107764957970500) (lf 7584210991) (lf 7584210991))) (node (node (lf 720655664502898824) (lf 107212047581200) (lf 882798990822244394) (lf 720655664502898824)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 9150666042126304673878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 1098999268176199772) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 990899676335702084) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 864785697729937448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 860277698713649172) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 846751502105542664) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3408169) (lf 738671709997269012) (lf 1409359877)) (node (lf 1351717) (lf 7822203192758487072784) (lf 1351717) (lf 1351717)) (node (lf 860229) (lf 1117010366875762774) (lf 860229) (lf 860229)) (node (lf 15638257831) (lf 122606687453222) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3375457) (lf 7305757420083579682852) (lf 1155085)) (node (lf 129204227498123) (lf 1116985074618007576) (lf 129204227498123) (lf 129204227498123)) (node (lf 133605092925651) (lf 9298113881832055013440) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194665) (lf 1099000917779185732) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 13087637528) (lf 882803390747803698) (lf 14161191059)) (node (lf 2007219) (lf 7822176177757792567324) (lf 2007219) (lf 2007219)) (node (lf 712729) (lf 860277697908342792) (lf 712729) (lf 712729)) (node (lf 13872528070710259515496) (lf 7305541231908302716936) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86322065875085) (lf 1008922877850550356) (lf 8560280150977884684358) (lf 86322065875085)) (node (lf 103916399599773) (lf 9150368779262130241576) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 122605479264276) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 8560181037701221892104) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 9002812830075578630164) (lf 11074183301)) (node (lf 56628540153895) (lf 8043645186436697161744) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772377291) (lf 7600923345159537033262) (lf 15772377291) (lf 15772377291)) (node (lf 132506789404841) (lf 882810542271004722) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537279629) (lf 3309933) (lf 891802893421166628) (lf 10537279629)) (node (lf 846771849111306380) (lf 1080959575597105176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5704933397) (lf 9298113889528636407886) (lf 5704933397) (lf 5704933397)) (node (lf 7718199347) (lf 111057050402890) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670547) (lf 94569275613224) (lf 7305793462074738245692) (lf 117108525670547)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004413776705437704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 9002677715489687502856) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 756683904919994384) (lf 1044956066809086032) (lf 778273)) (node (lf 516143) (lf 7896134297435675148328) (lf 516143) (lf 516143)) (node (lf 827459) (lf 860280998322323492) (lf 827459) (lf 827459)) (node (lf 17249018049) (lf 9003001974662858768392) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 909808493958610964) (lf 13355901063)) (node (lf 1384489) (lf 8043744265628499492880) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 8265123225404600696878) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1004418178241675324) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3539321) (lf 9002857875967457067046) (lf 13892722831)) (node (lf 1071961176664227982) (lf 1135012667535654936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 8855401042256591503444) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 127550328922192) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870385950048390) (lf 138550008840227) (lf 1098981670956695612) (lf 963870385950048390)) (node (lf 2039977) (lf 8265096193911231774748) (lf 2039977) (lf 2039977)) (node (lf 53332555816989) (lf 1004393985764278284) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 8560036922513145774088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 9150666016837537234984) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1004418176631062564) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 7453286323483111211020) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1098955282677628940) (lf 1335429)) (node (lf 15100813457) (lf 819749699845537808) (lf 15100813457) (lf 15100813457)) (node (lf 581701) (lf 1135012670757371968) (lf 581701) (lf 581701)) (node (lf 16443547845) (lf 909832139229970470) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3490135) (lf 8560036937906308562980) (lf 5033271307)) (node (lf 15637749897) (lf 1008892084880637976) (lf 15637749897) (lf 15637749897)) (node (lf 12396716473473078771728) (lf 9298140900131284402234) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194347) (lf 945863680263340100) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970662170760) (lf 783715955024183312) (lf 891806190077001770) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 1117012562409111576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 999917328870719638) (lf 9150666044325327929434) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 127550597431391) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 1008911880586788928) (lf 8117513256112264724548) (lf 1286173)) (node (lf 1548349) (lf 981879288041783336) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 860280997248581652) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105567) (lf 846751503984590856) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 6567806583544469602324) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 663561) (lf 1080987067414872160) (lf 663561) (lf 663561)) (node (lf 16577781927) (lf 882810541734133802) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 8560136017098110894116) (lf 1206980094170578948)) (node (lf 8633913991695816810658) (lf 105564659515416) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133604958691475) (lf 8265123235300205346880) (lf 133604958691475) (lf 133604958691475)) (node (lf 111225898279995991999184976) (lf 108858027147334) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161240211) (lf 107215269134360) (lf 8560199075189475590194) (lf 14161240211)) (node (lf 16443138213) (lf 9297915703657241051164) (lf 16443138213) (lf 16443138213)) (node (lf 6510256153) (lf 1004393985495842824) (lf 6510256153) (lf 6510256153)) (node (lf 17249018101) (lf 630578721870413832) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 945866977925791818) (lf 88521223348365)) (node (lf 16980123837) (lf 9297978760649094119464) (lf 16980123837) (lf 16980123837)) (node (lf 1827023) (lf 990873288258060308) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 8117477194329896861704) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3350935) (lf 846758101054357524) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 9298023783451228373008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722117) (lf 8855301942174068244526) (lf 14832722117) (lf 14832722117)) (node (lf 136905372803241) (lf 122607492530226) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11610988677) (lf 3482023) (lf 990882084149657636) (lf 11610988677)) (node (lf 3154468879) (lf 1116992771199516696) (lf 3154468879) (lf 3154468879)) (node (lf 64327135158341) (lf 9150548944137946316878) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1044946171204460618) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 1080956277062172707) (lf 8560172059089269456956) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 9150422815860589019164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003542139083) (lf 945860934235734024) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 7231862342004387381256) (lf 16846119099) (lf 16846119099))) (node (node (lf 778263) (lf 837748699420622864) (lf 1099005860212703312) (lf 778263)) (node (lf 1564847) (lf 8265096200508301541416) (lf 1564847) (lf 1564847)) (node (lf 876611) (lf 882795691482013732) (lf 876611) (lf 876611)) (node (lf 9482761497348356702400) (lf 6051198665889813790732) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 990873288056635412) (lf 22541666230281)) (node (lf 2751782921) (lf 8265123208911926280208) (lf 2751782921) (lf 2751782921)) (node (lf 113813078204559) (lf 9298239972726016966702) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 1044957721713770556) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3391869) (lf 882796793678037030) (lf 13892706439)) (node (lf 7583686697) (lf 1008919572671741976) (lf 7583686697) (lf 7583686697)) (node (lf 134704470319301) (lf 9298140914424935563348) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 14966161488) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330320810210796666888) (lf 837765199141748782) (lf 990895279363031100) (lf 10330320810210796666888)) (node (lf 33539064487979) (lf 8265123215508996046876) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 882810539720867852) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664395965) (lf 765686710691774472) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627507527822) (lf 8855139796094808195088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369674949) (lf 927837192293302318) (lf 15369674949) (lf 15369674949)) (node (lf 1597603) (lf 1044957720103157796) (lf 1597603) (lf 1597603)) (node (lf 3375377) (lf 7305757406889440149516) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 990868891083964428) (lf 1335431)) (node (lf 303139) (lf 954857688666898448) (lf 303139) (lf 303139)) (node (lf 7047094343) (lf 981901278542774356) (lf 7047094343) (lf 7047094343)) (node (lf 1892455) (lf 122606687223846) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3490139) (lf 8560054952304818077732) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 94569274605592) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 7822347334334842257472) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 1044942878508122180) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 93465736773674) (lf 3422724115)) (node (lf 16308986035) (lf 1135030259721961496) (lf 16308986035) (lf 16308986035)) (node (lf 6510272597) (lf 9298240000213807661152) (lf 6510272597) (lf 6510272597)) (node (lf 16712130775) (lf 1099005867393450088) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 1135012670153392192) (lf 9003002007648207601732) (lf 33537050976269)) (node (lf 68723839311901) (lf 1135001675372658728) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980353237) (lf 860290892853379092) (lf 16980353237) (lf 16980353237)) (node (lf 2056415) (lf 882780299124572168) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 8117333085738890510356) (lf 4630814725)) (node (lf 15369314469) (lf 9150404794865009737744) (lf 15369314469) (lf 15369314469)) (node (lf 58829979639883) (lf 1135039059036438640) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 105014769614890) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940491) (lf 3260771) (lf 882795692287361060) (lf 9731940491)) (node (lf 103915460059301) (lf 123156845821976) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043744303020015894674) (lf 9150666030031676768320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181843694) (lf 1044943978019749958) (lf 17181843694) (lf 17181843694))) (node (node (lf 46730922074131) (lf 123156241842200) (lf 1044932977064804402) (lf 46730922074131)) (node (lf 2007229) (lf 1080958479038808092) (lf 2007229) (lf 2007229)) (node (lf 991329) (lf 882780298319224840) (lf 991329) (lf 991329)) (node (lf 2056315) (lf 6567707497755597504520) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 1008926174237950042) (lf 1098989367538090058) (lf 121506572181645)) (node (lf 16980091053) (lf 9297996775047603634216) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474209) (lf 1044957719029415956) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969217) (lf 1044909887320621064) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 882786896194338836) (lf 4765048839)) (node (lf 96218610196615) (lf 8265069165716397735952) (lf 96218610196615) (lf 96218610196615)) (node (lf 14765605060) (lf 9150512897748741242926) (lf 14765605060) (lf 14765605060)) (node (lf 1117020816129425576) (lf 1098976173398679602) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3154255887) (lf 3277173) (lf 9002956954059747770404) (lf 3154255887)) (node (lf 25841409253391) (lf 1116994970222805016) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852499029) (lf 9150566958536455831630) (lf 7852499029) (lf 7852499029)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 105564660326464) (lf 8560181066288524214332) (lf 3691192343)) (node (lf 12282290327) (lf 8265006121918684200988) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956933029675210) (lf 1044909887320743944) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 8560027915313891016712) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319055) (lf 963849490866044944) (lf 9003056064037875679324) (lf 1319055)) (node (lf 17248559293) (lf 8265105207707556298792) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 891817740586237988) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 8117234002149041668108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 8117513229723985657876) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 8855446040869469945872) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 9150449851752004452406) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13429788193594314408036) (lf 1098981670956818492) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140973577) (lf 3383707) (lf 990883183661285414) (lf 1140973577)) (node (lf 4362412049) (lf 981901273039798296) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206549) (lf 9150666041026793046100) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 1044950569250971730) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107144219) (lf 954858789453594670) (lf 7453376426261984362564) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 8855446047466539712540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441861204) (lf 76972189941772) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606779068) (lf 801715505831755784) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4362346525) (lf 6420223621556246741008) (lf 4362346525) (lf 4362346525)) (node (lf 5839118407) (lf 1080959579624177710) (lf 5839118407) (lf 5839118407)) (node (lf 7852597349) (lf 1098968476817285156) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 882782498147827724) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 8117459182130410602508) (lf 548869)) (node (lf 4362346513) (lf 7822176171160722800656) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173319) (lf 1080966176693944378) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 860290894061338662) (lf 7315693605) (lf 7315693605))) (node (node (lf 756683911430455428) (lf 3293521) (lf 9003001981259928535060) (lf 756683911430455428)) (node (lf 128104447402149) (lf 9298275985030361579536) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 8855301948771138011194) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 909834889686761540) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 95668450910254) (lf 846770193803214890) (lf 82209907356971112272592904)) (node (lf 1369155862459121680) (lf 981902372551442456) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 1098995421161226388) (lf 8855446079352376918102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 1099000918718709842) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698127515) (lf 1116988376039227438) (lf 909834882237677636) (lf 14698127515)) (node (lf 138001394393259) (lf 783720904437121064) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 105012756578316) (lf 15101305051) (lf 15101305051)) (node (lf 1056831) (lf 7231970428395444469768) (lf 1056831) (lf 1056831)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7231862348601457147924) (lf 7158066364012550996100)) (node (lf 1368227) (lf 6862972500923845558288) (lf 1368227) (lf 1368227)) (node (lf 663621) (lf 981902378054402134) (lf 663621) (lf 663621)) (node (lf 16040927463) (lf 1044940128051331110) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 3293533) (lf 801730900873592868) (lf 11476885643)) (node (lf 129204361732267) (lf 963862685005709336) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 8265096213702441074752) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8855513644349823500462) (lf 122608700719172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 1116999919636250640) (lf 7305793456577180106802) (lf 10134659219)) (node (lf 1548467) (lf 6420223628153316507676) (lf 1548467) (lf 1548467)) (node (lf 8120967255) (lf 127558314950719) (lf 8120967255) (lf 8120967255)) (node (lf 16577650871) (lf 6051162634893771505672) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 963886881576763476) (lf 1044943972181082182) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 7895990182247599030312) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 1004411578487455764) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 9002893888271801679880) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 801722102901522452) (lf 10000375941)) (node (lf 1368103) (lf 7600923328666862616592) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 8855274920576303972398) (lf 14698537163) (lf 14698537163)) (node (lf 8121032745) (lf 1098983323848310826) (lf 8121032745) (lf 8121032745))) (node (node (lf 95117487743109) (lf 3178861) (lf 9002893903664964468772) (lf 95117487743109)) (node (lf 103365704237220) (lf 954858784151683096) (lf 103365704237220) (lf 103365704237220)) (node (lf 6241820755) (lf 8265096221399022469198) (lf 6241820755) (lf 6241820755)) (node (lf 7852679219) (lf 1098987168514957382) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 783715955829489692) (lf 1044932977333436466) (lf 10182981044251920580612)) (node (lf 16443220117) (lf 8855220867485170778140) (lf 16443220117) (lf 16443220117)) (node (lf 51133398278219) (lf 1004411577682149384) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 8117233999950018412552) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 1117015865977405536) (lf 1044950569250865232) (lf 8117414157133615939724)) (node (lf 532543) (lf 8855301938875533361192) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1099000914557960212) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 9002956938666584981512) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 8265096187314162008080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14765555852) (lf 8265105211006091182126) (lf 14765555852) (lf 14765555852)) (node (lf 7315742795) (lf 1004413780195098684) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3408249) (lf 9002812839971183280166) (lf 9731956875)) (node (lf 855780147877691534) (lf 1008911876090232856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045637) (lf 9150666037728258162766) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681444) (lf 120952655151184) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159239) (lf 131954482970736) (lf 990895278289190972) (lf 12282159239)) (node (lf 16711606441) (lf 8265069172313467502620) (lf 16711606441) (lf 16711606441)) (node (lf 1810525) (lf 860268902083624972) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 7305658325498614562824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 1134986279256260624) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 8855446054063609479208) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 90166329475108) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 738667311950757900) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 990868890010124300) (lf 1106053)) (node (lf 12953329821) (lf 9150341744470226436112) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 1008911881190768704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1004410480183771174) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3277139) (lf 7231871364596804927524) (lf 1138699)) (node (lf 11342749833) (lf 864776894657298456) (lf 11342749833) (lf 11342749833)) (node (lf 6510223377) (lf 8265105217603160948794) (lf 6510223377) (lf 6510223377)) (node (lf 7449927759) (lf 107758515519556) (lf 7449927759) (lf 7449927759))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 8560172049193664806954) (lf 720655664502898824)) (node (lf 32439284424723) (lf 1135024762163740696) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 8855446081551400173658) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 1098999263142862940) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 1044942872669454404) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 927836092513239080) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 1004392886789505044) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 7748479262460251439112) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3424553) (lf 6567788569145960087572) (lf 2483101701)) (node (lf 1315073083908046852) (lf 7895990169053459496976) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 565257) (lf 1008926174841929818) (lf 565257) (lf 565257)) (node (lf 16040911047) (lf 1098983323579875366) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 7453331372673524531236) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 1134999473395925016) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 8265105220901695832128) (lf 118211795902611) (lf 118211795902611)) (node (lf 8657969261) (lf 909835989198389318) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013723795) (lf 95668450738200) (lf 9002893911361545863218) (lf 12013723795)) (node (lf 12685041813) (lf 8043537106642709839900) (lf 12685041813) (lf 12685041813)) (node (lf 8120885273) (lf 738665112055087112) (lf 8120885273) (lf 8120885273)) (node (lf 136905775554793) (lf 630578719991365640) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572230805) (lf 1080980466318344227) (lf 990900776921169990) (lf 121506572230805)) (node (lf 139100906021037) (lf 9297942731852075089960) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 945860935041040404) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 891787500258377736) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7231970434992514236436) (lf 13221666949)) (node (lf 30239724199943) (lf 8265006115321614434320) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698504331) (lf 7822284274044454305838) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803301) (lf 882803389875388466) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11611021453) (lf 3342701) (lf 9002902910864219226148) (lf 11611021453)) (node (lf 103365704188044) (lf 1116988373152940056) (lf 103365704188044) (lf 103365704188044)) (node (lf 51132995625029) (lf 8043744299713359953998) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 122609103142986) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 783718705078321192) (lf 882808886426894396) (lf 14295408787)) (node (lf 30239992635415) (lf 7822257242551085383708) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 105012487913480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 6125057697579801018376) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 94567663861776) (lf 120953527566416) (lf 221207)) (node (lf 1581247) (lf 8265069178910537269288) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 1004396186398179364) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 1044909887589253128) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 8117477200926966628372) (lf 13356032135)) (node (lf 2751782949) (lf 8265105194513416765456) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 8855446057362144362542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1044938474622804028) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3187075) (lf 7453367402570055188518) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 954876376337989656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 9150548947436481200212) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250566740) (lf 127558314950736) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1677910037) (lf 138550009159804) (lf 945859283089244220) (lf 1677910037)) (node (lf 16711688361) (lf 8855392004271011168284) (lf 16711688361) (lf 16711688361)) (node (lf 68725718605909) (lf 860280996711710732) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 7231889363602151653384) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826967) (lf 6862891436130552741904) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 9298239969427482083368) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1004423674189283364) (lf 1925283) (lf 1925283)) (node (lf 3260685) (lf 801717704855011340) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8560235083095773691916) (lf 1597573)) (node (lf 15101075617) (lf 837764098355052560) (lf 15101075617) (lf 15101075617)) (node (lf 7047012421) (lf 1008919577772163150) (lf 7047012421) (lf 7047012421)) (node (lf 16443547813) (lf 1004413778718703654) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3359067) (lf 747687705345048612) (lf 2885804043)) (node (lf 1044928033423917192) (lf 1080949679992307736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1728595) (lf 9298167921729048674362) (lf 1728595) (lf 1728595)) (node (lf 16175194343) (lf 1004418178778546244) (lf 16175194343) (lf 16175194343))) (node (node (lf 87970662154376) (lf 783705504496336912) (lf 909820588586516522) (lf 87970662154376)) (node (lf 11289920815357025861650) (lf 1135026961187029016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951382) (lf 9298239996915272777818) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 127558314983528) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944730714125) (lf 1080969474624847936) (lf 9002956971651933814852) (lf 15944730714125)) (node (lf 35738222026781) (lf 1008900885806055464) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980386013) (lf 1004396185324437524) (lf 16980386013) (lf 16980386013)) (node (lf 2105535) (lf 9002857859474782650376) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 7231889370199221420052) (lf 4630618117)) (node (lf 1315106069256880132) (lf 9150368766067990708240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7047094281) (lf 1117015864433901664) (lf 7047094281) (lf 7047094281)) (node (lf 15503777959) (lf 882798991828877354) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206980094371930116) (lf 3539297) (lf 846766897147379748) (lf 1206980094371930116)) (node (lf 8633859947400709554314) (lf 113261241024536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361377491) (lf 8855446067257749012544) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 122608834707526) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161436819) (lf 116561319460888) (lf 9002920932959310135346) (lf 14161436819)) (node (lf 16443138197) (lf 783720903631814684) (lf 16443138197) (lf 16443138197)) (node (lf 991317) (lf 860280996443275272) (lf 991317) (lf 991317)) (node (lf 16712114409) (lf 9002641686692668473352) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506840682645) (lf 1080981565829988387) (lf 990902974870585418) (lf 121506840682645)) (node (lf 106115557073053) (lf 7084387486198430908456) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 1004423673115541524) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 9002920909869565952008) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 9002857866071852417044) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 7822347307946563190800) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13624713357) (lf 9150449847353957941294) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621465828) (lf 1004418177570586674) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11611119757) (lf 3178869) (lf 1044925280483409956) (lf 11611119757)) (node (lf 7449468971) (lf 864793387331960856) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 9298122896727891165262) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1044957722653294666) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 1080956280485314600) (lf 882808888305942588) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 9297996768450533867548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407855819) (lf 1004418174752014344) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 7305649318299359805448) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 864770297587499024) (lf 134148204101712) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 8855392010868080934952) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 882810541331480612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 6567707499954620760076) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677860873) (lf 3260747) (lf 1044916484390387732) (lf 1677860873)) (node (lf 7046766631) (lf 8855419019271705673744) (lf 7046766631) (lf 7046766631)) (node (lf 131405532684431) (lf 9298276001523035996206) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126030764498567338) (lf 105015977803836) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892968591) (lf 3416479) (lf 891803991053746214) (lf 13892968591)) (node (lf 4362461201) (lf 1080977167783411736) (lf 4362461201) (lf 4362461201)) (node (lf 117112149942421) (lf 8855446078252865290324) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028069) (lf 134148203995216) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269787) (lf 864786796906020910) (lf 1044938474891575356) (lf 1269787)) (node (lf 67624059232307) (lf 8855419025868775440412) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 882782499154460684) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 6936777487219280986120) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1318945) (lf 9150287701274697891856) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 954858790057574446) (lf 14295801989) (lf 14295801989)) (node (lf 8929278100447367282850) (lf 105014367191076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 846753701128798220) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 9003001976861882023948) (lf 1597575)) (node (lf 319523) (lf 1008900884195442704) (lf 319523) (lf 319523)) (node (lf 5436399625) (lf 1008922876307046484) (lf 5436399625) (lf 5436399625)) (node (lf 7449944167) (lf 945860936248999974) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3539291) (lf 765702103854563364) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 783718697226534936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 8043708263219759530048) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 1044942872669577284) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 1044928579286925354) (lf 5570207763)) (node (lf 16308920467) (lf 1117024657037197336) (lf 16308920467) (lf 16308920467)) (node (lf 712789) (lf 9298276029010826690656) (lf 712789) (lf 712789)) (node (lf 16712130743) (lf 134153237332076) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 1135012667535679552) (lf 1044942872938086468) (lf 51129237020685)) (node (lf 1423205656265465914) (lf 6862972514117985091624) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832803997) (lf 1004406080929234964) (lf 14832803997) (lf 14832803997)) (node (lf 2056383) (lf 7748515291257270468616) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 8560054943508725055508) (lf 9463472261)) (node (lf 11611185285) (lf 7084387473004291375120) (lf 11611185285) (lf 11611185285)) (node (lf 12175328519692063694914) (lf 1135043457082949752) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8121032807) (lf 122606955659306) (lf 8121032807) (lf 8121032807))) (node (node (lf 95118293049483) (lf 3309923) (lf 7748515306650433257508) (lf 95118293049483)) (node (lf 95119232770189) (lf 131952938975256) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 9298239982621621616704) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541480) (lf 1044943972181205062) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944596496389) (lf 123158389325848) (lf 97863783284786) (lf 15944596496389)) (node (lf 1351829) (lf 1116987276057837596) (lf 1351829) (lf 1351829)) (node (lf 794649) (lf 882810539452432392) (lf 794649) (lf 794649)) (node (lf 8389615707) (lf 6936642379230459625480) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 1008926176385433690) (lf 8560280153176907939914) (lf 121508719730837)) (node (lf 16980091037) (lf 7600923341861002149928) (lf 16980091037) (lf 16980091037)) (node (lf 140752589668572) (lf 105013293449236) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657838145) (lf 74774039101448) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 7748515297854340235284) (lf 9597689991)) (node (lf 127005338443943) (lf 8855364976076177129488) (lf 127005338443943) (lf 127005338443943)) (node (lf 120959836651660) (lf 8265096203806836424750) (lf 120959836651660) (lf 120959836651660)) (node (lf 1117024664621465768) (lf 1099000916571226162) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5301739535) (lf 3309941) (lf 1044925280752042020) (lf 5301739535)) (node (lf 61026049810471) (lf 1135009369000722456) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241820693) (lf 9298140911126400680014) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867123) (lf 1099000918181838922) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 123156846370912) (lf 909830484191166524) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 1044957718224109576) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558077) (lf 738665112927502344) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564833) (lf 981863889643962384) (lf 1098999263142969436) (lf 1564833)) (node (lf 1153027620231151776) (lf 8855401018067335692328) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1004411579561197604) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8559955859918876213260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3490127) (lf 945837292856688660) (lf 92918464454791)) (node (lf 7046766601) (lf 9150593946049359642640) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998018190) (lf 9298023804341949300790) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1639371844329750628) (lf 1099000917242314812) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1140957193) (lf 3408255) (lf 1044926379995037734) (lf 1140957193)) (node (lf 7583834153) (lf 1008922871206674456) (lf 7583834153) (lf 7583834153)) (node (lf 134704470204565) (lf 8265123247394833252438) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114389) (lf 1044957723190165586) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107389979) (lf 963865988708352046) (lf 891820483728162884) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9150593952646429409308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 122604942393356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1139548161054572732) (lf 8117369107938839773192) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6509830173) (lf 6715371526736136437776) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 1116988376643207214) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 1099000915631702052) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 8560172032700990390284) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p33406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4922360c3d50d81486e1e8921aa42f186490b48798c2621e2174c3d505d10bbe1ea82ee856708a415942b784520ada15ac229056915762d8855c88a70fb4229447b8b6a11ea23cc5b508f111fe2da847e86bf0f4c1af44bb87de12ea1c9c3d107250e361e8838c87170f441c54269844e09a2132c22704c909ae113826a857308a415c44c387de130a25ec3ef0979098e1138262881f0fac207451b8b66146a28cc5b30a31145e2d98516864b08ac19242bb84520aea208c3eb082110361f5840c88130fac204440b87d6102a260c3ef0981144e2d985128a2b16cc28a530b8d3247ea2b2c5b10ac915862d885608abf16c42af45638b62158a2e0c5af0b8116fe2d785be8b8716bc2e152d787d64c2a960c3ef25ad17d611492c0803f17d400f52278b66489a340c2270d0123ae46b86ea900723ac401531781d6020a408c81103ad1ffe45587ff028d20be475882e912b22d444a484591d6211298ac69b0d714c4e43588dea623083c1ef530fa556237a986c7ab05ca07d2985c06f0c6e1042984c22b0e961d14192530781e603bc013530589961394270905e897f0fbc25f530387aa03ac36053018bb2091297fc1fd072e4bf60bd81a6a32b13648ca480d90c6203297dc9fb06062e6297cc74b07190fe602283f8a5ef18b432e52f58a7614cc2908b08a5e71a5c34a85f691d323ac47452f19f263ccc0ce8f48a5df4bbc97881a103463c92978cf47033a3cc2977cf3f1e52067c7c852a98c324aa2976d067099a465a26bd087233a135c8ec44bf8db212fa975c7c30ef112fe09b84bea5d32bac1cb8adca5cf0fb433a85f6803f179c00f8268871f0f441c752e580c6020a41bc6690126175c14f88c110aa20da8f4d1f523d2126468452e3825a1302970d2d525b14b7e00d8082a5bb37bc2638deca5b70c9401382af031a0e4296cc06304d14b5e2d885b309754b5631a86310f554b4e151838c862b088c18a52d185f6315a967c74b071d49663e19258a59b0fbc25f52cb80820222964c16701114b1e1f5862b08194b16113862d04c90e461e88390a5870f443a58390a58319d405582b8a57f0834065811285db0f5417652bd93fa280c17c8a0ca31719a4335918aa5770ba495cc6a30d3e17da95bd2130fd14ad63d8876aa41b0f94335920d25614ace01b92aea563088404d82a0a55f18141f9486b915621aa956d223028d4aae45587fe9003215440052a980a20912953c5e30bca1d5a8fec63723f911f62d780ed08f94a963e985c2a5471f1c3be52a18fa6085c1ef529f81d6044a94ec7c707bd4a6e3da83d8a533169c3dd84930b754a5e10983dea52b024c925510b8c06442a949c6070cd208840498237053e4a469098818a51f1ac485e528d8d8e139408e8147062a045c3fb528ba4d21f043d5528987d616d42d98410a4cb085493245c58fa61712943c7310e721eaa942c17109ca051a941c09b053d20fe36384e5023a1bb49048316822f23bc41f4111822e0774088528185ea0bfc51445c58b5e085c2e2527fa4fe182c30391a2a4ff431430190c6a4fb09e413a908ea4f749ec8c8860923ad49ee3018605232549e609b84c286ab0f2c1aa52778c26091293ac35923f949ce3099271857e49be0248244a4db077c0f8810ea4d722bc403c8f7100d49a63a387450bed499e109926581d60452122c2250489099e1138266a3fb089c8fe52638c1e1cdc32c526182fa153a3c0c5b501ee1e0292fc0eb0221497642f88b3916a22ca92dc3d10ea6496634a87aa839716c41e887550f5507260e481d9039549162eb92450d05495e276811d029108d63008234a4ab206c3f3c8f10fcd494e34d86bca4a3087440c8234a49f232440e524d8ec21a0a925c02b020202c2924c5df0bb21032923c5d7248b231c47788b8a4871ab433f52418ec213ac3764237843a00d411b523f8d5648f6333867ea477087411b52398cd219fa91bc7630b9148d643388c991c62322919c7630dd948c60ca81588fbb1f7446e86eca45f0064008808490e321c44778818a45b182401d84ed07e548ae26c811f029148a63058236a44f1c9c0b58516a44b0524911c81f0ffb23443fe473390e223bc3f4472f8e5e1ccc3d55221833e02da90fc6990d791b0634d82ec811b028406c408b811a003c04546858b5e1712340c62d05160d7403582688b931a142e486808d771aec3c986c0a43b199c341521b8ea60e3290cc129024e07d290bc61121bd482641f88ef11ad1e06352847c85d70f54175477f8efe1e3c3c048298b6a11f23f2c7e5105120ce9048832a42b23bc438520f800a000c907521391de20ca908c005000219a414f510b8ec61a0a461c6690cce442a447c7dd111d1f663ec88c2a41f0dd43638316908321d4471888c904f209c4788840a41b110c3f0c7e11069482e3418871241323bc46352078c2618648cf48798c1e184486342e787aa0b9a3f0c7e110f14816813833b215520964778824a4070fa41fc520182ca05a401351ff82ce058c01343df879e0f7a8fec06f04d147ee2d8844708f947e642588fd11e547de03f8081004d47d629a85330a3a2c328f9c43322a908ce10e8232a3e31e5c3c78185071d47be35886b322ed47b617c8303146d47ae14182cea3d347a4299852119fd47a6688851d1a05479e26484db20f94796016803300723c9a8f1c20b07b1) (ReplayFast.packedGroup 6 0x2a629fec53f27f9500e2928aa6a80305ac28d53ff8ad62a6a9fec53d0a4a2c32098c135026207d29fdc04501114fe62558512a7ef004400c8088a7eb0bac17386a306d20d8496c53f3876a4a729f8d2d924cd4fbe3e89252a7db06141c84ce7a7da12142488ce6a7db2a0c2418a60a7d7061c2268562a7d3167c06983f708cd4f9e3c786bca7cb120c67153e38902339a407c6a501ee11fa404c84d10b1200e42583808cc308e4167465f8cbe176433041758956145a07ec17b079207ec07e81a501f603fc407880302e903f6404880510061f8c07e8174a79f1a949e753e185ce07ac1af53df8ce60ae29eec73f0ed94f069e081a6a7b7010404253d985ce0abc8ff432186424c1a0c0c181029a070a9ebc16b0a314f561808b9a909321243c640dd81be037462e52ed8f664bb29e9d30705d94f369e684ab0f3215829e8c3ef07da157a9e7c0f705d94f36255855f0a2e113c90053cb8f0217d499153c9888e1e3c3c993c78ac64f160f28828a7874d7c0d453c19016213a9dfc7d3277b164c2e153bba6be1daa9dcc04701b10a9615282eaa76f07942b153b58c6e01bc207537d874a4df2991c0f726454ece96d8026a64f010499353b183ca04529d7c80703514eb627f9202a75706441c753a99016217a2cdc7c50b354e9e3e79252a74b1f0c929537da6fe0a8c1ef81d903ba4df29d1c79b26c54e86309865ca73f1f4494b537982f64de20c1c1810306009a9bcc39b26f14a76109929ca73b1fcc467539b8f8a1d2c3be53998e421eaa9cbc20f272b1f441ef53938fb2206a9c8c79305d94e3e01b80b4a71b0194042538b8ea60e429c4c81924754b0e151936303ca4b0a9c3c17b072e06a29c2c1fb27061a461cd8690a70715e49c0c7b30b754dfe151878f0f260e440f29362a6fb4d8c3cd8390a6f705ec9bcc74107014dde3e785c2a6eb185490153738f9e4b829b8c7d10d7d4dbe46e8858a6db12cc0135349830e4d229b5c7c50b2e4ca29b4c2e705da1a7c15c40c78eaa159205dc0c70176009a348c74102f60f242bc87b303fe169c45688af1096201c46e838106fe069c0d4876d0ed6498404986690d8e047433f88c72426045c45c829f062a1c5434888bc8d13045c45c83150e2a1a2445e43238e9e0c8a9b3c0e902290c8e0c4832307254d96075936385460baa9b0c45308c14d7e40688f8a6bb08540768114a6b705fc3a18380a6b30aec164535785320b229aac06304cd4bb697685baa6a718b4133459b8422166c2e153518b2e170a970c21125c14d3e3158478a69b0794087534b82fa15cc2a7c73f0a9d4d262238562a68f181c9a2d3192687493c3415341888e1e0299fc0cd02254cf6223933b83221d542b153398282069a99bc0cf02254cd60768112a66703ac17553318e021dda997c17d03514cb692e85baa657006415c48638f7e218a994c2150b854c9e96d8086a64b1a6c17553238d4a0baa990c62d25b14c7e308862b0cb94c764478868a61b1cfc2a652ed8eda237445752e18b32170a96dc05f00c207d240ac7df10294b4e0eb88c0a5771a6423f52af8032020a952c8d10bad4a6e34c86b6a51b1cfc45a52858d360ba2941c851116d4a0634d82c105d149863b586030ed9496611592daa4af0f549864837844220da8f4d2f523d149361ea92baa483089c970483f844620fa914c2232519488698292eca41b00b494251e380664882482c6032481240e30592329203180c92647478e8e496247fc09b241923f61ea92d291ef0c0494048f58b5e4a92478c3c7253523be1f092ae91c719ac94148d58fa21af245ac5a924c122ae01c9228846b087411a489d8076495a189c223062508be10e822e853b088414e42a184420a8214fc221053d16ee2d385ba86af0f2c1ab4257843e095a12cc21f04b1095610f825488870f94221435387960d4a1bec3c906f908c610e82308537088414d431784460c5a431c3c723c50f661e383d887e70f841f944a587ce1292200c3e3080112861f384a089530f9c25444a387ce128a2a7c5a90a9d11be2d6846e9027218c409486190c62182428c86310a12126431884883af22d40eb480b916a202a43fc8b510fd215645a889c801b2154006482390aa208a3f9c8550fe51f7e45587de914f22ac45348879156221a3f8c8ab0fe12246455889091a72354469483191aa20c246ec8f711e9226647b8898909b23dc42648bd91fa22f23f1c8fd0fc5225e47e889690fb23f443e484b91fa212a421c8fd1085234646888dc914b2344452485391a2214a451c8e3114521d64718874907b238c41e47ed91c61fb2441c8f1110520ee478883a917323bc45c47d791de1f5a445c8ef11151e36482878c91f723fc3c648c192061e3245fc9010f1922f647d878c8baf22f42eb48bb9176175a45cc8b90bad205e46085d6902b22fc2eb41d7902a075a409c81703ad203e40981d68fc7203c0eb400d8fc600323efc7df00191f6e3ed800c8faf1f5c006437f87920dfa1c0c3c9070115362d4854c8a1b16ac286446d8b5a11b2238c5ad08e111061f28440888b0f94222443f87ca10fa253c3e7094d479e27191e6a5f30f4497c43f987d20fe296cc22725b14b9e11492e6a59f0f4496752e387de4b8a93ac63724e94a661049298a56319ac958531b84264a7a93cc6d924f148b61f0922ca633181c11b524980ca)) (q (ReplayFast.packedGroup 6 0x2324070833d1c0e0e743414c7f81c207f4a3886ed0dd60e743da8e0707b2216c19388451c06504c18a40e396c6038c6e44c7996c6372401c80e32475267e6998b631b9209e4a1b499390d60fca070c0e11c550c2e39584e50dd50386a2f8b631b9203847138601061600e491d881d119219fc3558e18861703847138d91068638bc3958b631b9203847138601061609b4118881f11a236441a18e2f28e20cec70386e70ec638aa185cd9106860ceca3280e11c4e2d8c13d8dc885ab1ca41b840e196c6372407080e38c0e38aa070cb631b920c2c01c923b104251dc71782d5194e4aaca3c8b631b9200e410e8d2107a20f141e983d5079e051c0a481f901c632b46418c4f18f2264c37d817b02ba32ac070941281c74aac5b18dc9007251e40a4814703f2087469083d1078a0f4c1ea83cf0dfe1c14660899f191631fc62c941302f60574070c84703ae038c07087de85ab51dc7178b631b920c2c01c923b10424aaca3c83d1079e329c0a482d51c020cf4703839b034250ac7114e0187a20f4c1e78c8318f20e6c1888e070662380a653d4771c5e2d8c6e4830b007248ec41092ab28f2138c70584df1c02388c0a1845b194d51ee36987089c0313140b884e31a6651147054ca79ad6380418542d5a8ee38bc5b18dc9061600e491d882110d64aac40c888b28f2051c0a48ca705aa35ac700c19d067a381a16ac56703da1e941e782d50dfe13c428b85430a5a32ca16ac0ad03f234841e883c507a60f541e78c0b1906313c63c839b02f6057470381a90582201470082d50fc5329e185947916c6372401c879703be0f3c71185790ae60fcc2538e0b1c3e13d42e18ca6a8ef2d8c6e4830b007248ec40f88d110424aaca3c947128f6388c2759476a8f751c45b18dc9061600e491d881f11a2208443587f1255648b4705947d28f551c636394711c0551f6262845b08aa35ac70c8e15288a02549258d32a8f70c2ca3c8b631b9200e43758543028d51e608f811d1c3e51d4701547796c6372401c83d3079e1bac0a3872906e20a540b88d32a8eb0f441e99473826e1b64192547187a20f4c36186c5064a04dc70f5357815a4d5a185cd9106760c2c1958e02a8df2324341545f8cd2517c700430b96c6372471586071c0e0c2c3cf879707a60f541e78343052a38bc3bc946506e21b1c3b18729182a316437382c705ea236ca2f88c90cf951b61a18e2ea89b08bc1bbd45d01610c2e5b18dc91a6600bc7038d2107a207c41e281df07a60f541e78279045e207441e944d1ad6043407f8a03147e28ec514830b06ee1a341b689d714a61c3ca0987b7109151365b18e07289a0b1c7038b631b9234cc0178279045e207446483d107aa0f3c0508e2b0576181ca2f85e30bb651b4a32947128de2edaa38cbcb0cfa1bec3548658a8df0f3c1cd8767165606f471154659c56381c3cf8797079e5194717546d96c637247158d33005e09e4117881f11a2381c3cf8797079e0d0c1b68e2f0ef21b1c481876315da14ec660544d87a20f3c602944d28b30f441ea9458a8d70144a34c61924052d8e5b181f103be079c19c834106520cfc7038e2f1c063644a348d6b03820674a358e0b25520a3c699810d01fe27aaa35c19d07c213b444e87fd10d24acc715546986720d045b1946b0522389c7178e070f3e1ea43cb9468a8d701241a08e2f0672381c5b1879f0f521e5c93b8e2728d31ae471587790d5a1d8c61e4b638f3e0f443cb83d5079e08e41208b6324e20b0c7008e2b1c0e0d041948e2f0ef2380c3b18375177a312c1788c8aa8cf051c98786ea96c70cfc6c88d6b04721e7c0ef81e707aa0f3c19c83411c0e0704717819d28ce2cac5a182f516be4bac5b18e2aa8cf08e47178e070f3e1e5c1ea8e2b0ef21d8c5a582f116692d8e3b18b62a8cb1de43b18bcaa8c717ec9215461812602d2a2fc3d107aa198c33382bb01563852a2ec7ed10394eb602793aca8b71844901545981420acaa2bc81b0fb2207446486010d5a19fca2ac5cf0c91514e01c8147244608ca9d6c6152759514691d86eb289f234440f544d86ea3802a25c04f2405512630a83f8a88f1b1c37554458c220fe2a21c3d307aa018c131544187921d0445e543f807a00e481b543d8452089c174543b8f92195435c54398e821db2152c027260e0a92a1bc039045d50d63e79328a8670bac17682a704be17daa18c7910a3150aea158593190950be10a942d8f9e1a12a15c6ff0a7a3222a14c1e30ac9509e3d086b8a84b033410681c6a4ab4954119542381ce03a401354218f9650829a8c7c526a10dfe0bd874106fd23d610b88f48e4b1c941af54218422170a9dec7cb2779507e1db83dea83b1c5c0b08356a7eb0e6c603401f81d6007c9fa9266a83715e40d45415a16e09e47ca4bb18e820f243d88b3117622f3c9bd870f282923ee42688faa82b21342d69414902f208c40b54199f9e09e486f54178af22f6aa0ac68b11f54fc60988026803f0d841b4931b014208a4075821327e20f7c3c7879305da007c933803f00c64b6401385e3282a0ae40c4831b86360e3aa0ac0cf26354fc61b4931b014203ac1d183b126d20ae42f193f0a7c712349f14b69891a12045b4541382ba1c3c1ab54118a5e14ec675540fa8162c6ca06c52b1611502e29685431a11502661b85431579501e29f853d0a622c0aa02c53f0a7a) (q (ReplayFast.packedGroup 6 0x21ac73b88ef09c6367216ecd3311810a7671e80e0853734ec14a8e708133025c04c8d751b2a359a0cdc08f0575026604b8b630536368401c8e4d01c20d2c04c8ea30c0e48ec40c881b24261f640cd8e351a9e176c2f5870904de1ca439b8e9d0c4635220cdc0e106ea19a4169829c813336843ac8ea30072348c303923b1032207c40e9213022e214c46480991c6a37346a74099823a03841e283750cd20a741508317073e0e84189867d05be0b7404c86c90d961ef40cd834f25a50a6e1a5829b1b32365601e860d2476208443584e307e50a6e01e860d247620744648819022e484c70084e3053636546a78dbf0cc6176c2f5868324861d646dc87370e110a6e1ba8de5053a0a6c2e98dfb80160c5a6f2c2d301c132563348682812f025c6eb4b57992a325c2b68b5685b323444654097884e379202dc0e1078a0b6416d92d2801b087c04b805b001937ae09681589b9b198c3414daf8a5a12926c6c2570ba20c525b1cb63065236341968dfa9b1b2d8c1948dd71b5e35a46e694651b1a51d46f58ecb1bee356c7784dcd9bee17ac6a78dcd0cd251d46f584d50d8a394c6c6832f1ba61d8c37688db1192442a729d4751bd613543628e5311be1bb43b18ef1864e374a772c23917953b2e72988de9d5f0afca2c4e39904a09626d7cb631b5e18241948dd69b5f2d8c19683291bf52d8e6d7860d0c162d8a6d7ce39065636bc01e80e109c63aba4c9c03d13253b0e1f98ebda46a19fa6d7d4751b5e0cb46e184d5007a0384757c26f13253a360f881df0225394e435922c9c730caca3a80e11d26368401c8b631c7238f613782329c731b1426c811f1032208440f888b2556234425281470a5e1baa6bdc6b11d19356e26c86c52465353e1e883d51c5d264e1198993104134de1698e3496c70cb475448ff8cd22402142c0950a8e1112070cd3711fe03845b18d4f1af6389c6ad82850cd2107471c428591fe1aac14286011c15356e6a78d7b1c4e38f43348d5a9af70a1447f860101c22d8c6bd8eb31d5e1aac3338e0b84623776927867e9af723fc20e8ecb0cce356e47f82850c0208c440e88c92485353e47f827b050934de07088ff16c63b0c20e8ef091ff0a14a4080e11a6e510c1368f130c0e23fc118881d119235ec33f4d37a902356ca4080e116c6353c75e48ff8cd2199c7218e271da50a161428d3711fd35ee3588eea9adf35bc7138d7a9a931ab43244d378506038247fd4811be203845b18ddd083a3792142c285290203845b1944311fe37c46ee84251a5923fe1e883d501c20f4c13285e304c6006415d944329021ea43cb930111fe390c69b8d49019e1ae471e8105257923fe070944329022d8c47f8ebd1ab6353e20f8eea91ff23fc6a4c0e126020f541e983d104ca178c13180190576350e19c82ca91ff03849808e0b288652045b187a90f2e033c16186b91ca6350c69f8d391a76115c1ba8d4f1a9211ac47f4e539dca4af40828e529dcb0f447728ea31cc209fc356837517753b963cf83d10f2e116c3be92bd020a3bc47348ee50d5a0dd43b38c98a57b0f541e7827f25790a16a4080e116c651f41428df1082e3772a3ed47d01c1521e17d8303158952163b08e10a9071d9c708548181c20f4c1ea828b258951f65b1947d01c22d8c20c842b1d6551fe01e80311a5951f66a184131a9d51e604980951c6a389c743530187a60f54131800f260151de1ba8c04a6030f4c1ea930104c90a161429442a8e351c430085ff1bad51c674e860d1be151b65c382f7171951961e883d302560c92a2fc30305f6313aa15c8d10dd5382e1e883d307aa098c132801b1c1538be05082ba9c57024c0584e2787a20f54711c67501560aea70fd44f1209386646b89049c2b19ac2214e0b8bca0c92703c11d18f2380e987920c9b93150467f4c798bfa31e26c8c5291a2135ae297854114dd29fe53989e50a5229fa699c5ad01ca075a63cc6c706152d8e1e983d501c718dc037826a81c32d8c6e48e2b0c0e517c63c920b1c06382c5b18dc91c0e00d46b58e2b28be079c071879f08ae158c70a802f1a66000471180e11b2211142a38e1f09ee4b8c2ee83f89c0f38ac7018e0b16c637247038d6b08ae385463c8e118c0e48ec927921c98f3038c71180e11b221d8463c4e07a8be2d8c6e4860701c6388c0708d91263220744648683120231e63b38c789c07038c71180e11b22380c273946c9c072d8c6e48e01807a18341f9886d1917208c91d4c799c0e0d1c71740e39c322d8c6e480e31c16115422d8e2b1c2a35ac303945f006a4c6404a899f9032208440e92150fe2232422180b1091619fa071ce1901c236443d481f103be10a4209842b1c4e3844699862b0082019420680851052116408940e19c3203840718e2f09da382c715945f09d6388c63c88210fe251f4713881d11922d8c6e4860b0d5619fa071c0e1098a51e45b18dc900721e7c3cb81df03ce038c6458e2309d2382c30a83f9133e20849558143033e15dc2b88d6b08ae158c2e18b109a4301942074ca7813619ac2224c8b98f220843f880e1098a138c705845b0c2a35ac1fc8d3308aa385470c8c7f812a492a071c0e116c6372401c814109be138c7118e0b18f2116c4108d6b08aa1fc470a809501690386a3c8c791032045c40f88d116c6372401c8821255605240a380e318fe38bc715945f103a) (ReplayFast.packedGroup 6 0x1fb402a805d015e38a407c82890105043e3ca87a30e76357c6c2814303e616bc2d981e11dde043c0808a7e85ab3c7416a84e51b790b5678e949909963bfa006cf1d001a131416a400d801a00ec01e8dbd067e37d216fd46f11b5003678e860907e621a4468800d0d8a1bac78e800d05be050c362860907e62194445811f26850b7e78e860907e621b441182df1b7900366c88f1d0c120fcc43488d110ca045c43681431a4e16cc2d285b11dfe0fbc93c8e590d8e00346de947d09e61bac7858f1d0d8e050c29785410b5e16cc376857302aa2dca006c6c7100218241f0889d023a1bb437581f902fa1b2c18b83150ae615341cd815d1136227c42288511026504c006937a9b23050c3ca85af0b661e8c2d8873b1b9236446814dc98b5e16cc2d8852f1b9152be36386eca95b019494442d589da135416a8dbca957199c2a3843ea95316cc2da9464a93f1f7443451e9a93e47a2a51d44b1b79526627b947ca3d310547604d378b5e16c45b88cf50ada33ea57ec3490ef12bc62d885b515df02ac33a84528eeb1dd42d14815807634dc916414382862054a4c8af102862bf424c87a70f2a3bbc35b8aee95fb16bc2d88b110a3a2bf240ac1430f2a1e8ca51873b1b7a47a416ad47d1dfd050e0a18af10b6616d4a5483e909f613e4277845b08aa36f478e82d51dfe361478b8ed729560f9c24f850b0066025433386031d824b5c204840b1c52187402a821f102952a65788525295152ae2d985b1093a1b1c77f92791cb152a6a5487a30f2a1cec57885af0a562c6a16fc33f05be37d2a54cea102862bc42788eff0a163b04a4fc5b30b6a10bc20580651abd39d62d785b51ce92bbe2d785b515fe2bbc2438b00a3d32bc42d785b30b6247a4a4f54a39e3a2bc43ca85af0f461cec272949f9606149c57f4e7595ea149c57c42d58b5e16c45888af10f2a1e8c39d94a28287050c78585af0b62527c54981e103d20b541a181c485ab0cf40a1c1431b7a3c7478585af0b62527c5498155067651f473a8eff0eca134458241439e3a3c2c2d785b1293e2a4c0ca81e103d204ec27581c5064e0ce41d98e591bea047436380390c16050c3fb87fd2556045c40f88df062a08cc375834d04da0b52a53c5b30b6251d2a52c5b30b6216d4204840b0bc6006422954a38a4e2c52a50d30f0dd9527e3ce8795293b1df419e8776a93707840f485b1162a15b42b48a9916060efc0aa81c4962f16bc2d88a9303c207a42b58569160a05540e180d715852a4e549949b162215e458b549b8ada15cc58e4d379a6e21b2a4cd4811dfd525e66884831a0d52562408cd2a92716bc2d985b10b6a33fc6808487199d52463d387950d7d2bc63d387950d7e16d42d98af10b5e2c2458584871ddd523e39485af0b661504a05548d80c60222a45c2d304b1522609684c2a8fb16cc2d8947ca9031b4c960547d825a12f2a3ac3ef24f135e61a683149adb35e496b8d6ca8cb01942054b6b8ad62daaa2ac75503220e42a15c39d07362b5a9ffc6671d87181476146cb8d961d0418b52cf87564b3a549ca9327fe2a52a13c4f507f14d360ec934c9ad71f2c9944a7f9ad629faa00c5fd06154e4e1b982b891234aac4488147268714bc252530180ba096295ec65b0cba1a649435233a632267e04a8667133d482e0a487ef8ffa1fba778c21d104622aa765c87b242a208c46382330cfe09b4354865a9d33208c98c4e538f92509c39d4de5833a48aa6e6c19d244a48ea6e1d393046536fe1e082ce8cfb515433e4daf85a2367616482cf074e0aea6ccc0950161110e04a8667088536566ad819d11be4aac9154d8d86b209a26a7c6670baf50ac2eb4d379002051a632d2ad263131063818778968b02a4055839092f31c9ca004827812a199c90584428d9300d40178f2a878b0aa40c6838a824b049418b882724750e862a892e2862700f412bc60d07e5026618b889d07361bb202dc09700b602642628e0080b70264262809716c603847268d751b42095c1a783510d922d147518d4f00722d8c726811d1aea0e8471a923b10424aac0a4814703f2207441e881f11a2206408b8669072a348c070821f078a0f541e786c7062e1bb4482837906f61d7418981a900b625e4402826f0d120c125a2c60b1a9d1b266d080390d9248ec3038ea28d9339847268da1023a00e426288191042222c9558149028e068474c834b023a13142788e930d9a36ba12bc0e104de047401c8c651d52095c730822f023a131440c8821022e4aac18a81490d9a068474984f11d31095e01c811d01c2310412b409981321b245a28da098cb182c3638233188b0c54413c1171031095e62288190466172c2e38315104e095a622c825022e36325a2c097168a35d46228d4f01c20e8471a821f09d63a6445588192426238c22c8e86988b03846ba8c41874234da5a2cd751b2a2d8c72680e11aea31041d08e35023a0e5410f83d107aa0f3c6228c4f067a0c447548d9907760ef44558ea3168a319440c81fd0ec2045c1894d9987aa2fda6cac3a11acf379471a4c41874238d407083d307aa0b4c6204d4f867a3aa2364c0990d92025a125c21f0496093440a47e38fc6215a6a4d34304651b2670084e3067a13846e143a185825162189c31706f206a49d488f0853b049414e42df807a48ea14ec6cd094d026604b80991cc200f4306829d1042)))) (q (q (ReplayFast.packedGroup 6 0x16c42da80a308a5203633388b889fb3c8c78887671cfd127624e8b82828710f427e81bf02862bc400687a70f2a16bc19f8dcf101a37bc2168ddb293237b496e89c91bfe13fc35b8de90d5616e467b49c98bf61cac36288ff05b226da406c455085a376a3c6c80d0f1926de3b086e4935f0dd45ab44fd801a13f40a147db86ea1d945ab47758932331a27ed4a508423b1224dc49b1679127668b856d1a39126e2d785b1186a15b461841bf801a08dc40e88c90c02050c57881bf1b2e126c6e041bf95e208b405682c90f4e1e5435c800d046e207446488210fe200d430081bf093a39143ba8e2a893b16bc2d886ad2486172461a8c310cd215ac720449b8cd2490a0dfc7a70f2a1ae40068237104221ac13d80350c0236440df84c509f613f41f98ead1d4e1caca2b41bf88aa366c24d4143801a050c21e81bf006a08dc41087f1093a3b6c04a80b10eeb040c77a449d801a08743008035046e206c3ec827b0d5a12746c28d4d1dbe1cac324449d8cce02546c88db3098a13ec27e8d568937126c74b43ff885a10cc74841bf828610f41ff81be893702b40f981e11d22044c35981030ee90ffe00687a70f2a1ae40158037005236441ff8d9f0fb617ec01b8007000200142d98e8b0a96199c3569243118e485445c84450d8a127424d8ead09fa33b23edc02b09f61f6c69894a90842377a3edc02928d11dd62d985b11b510ffe6fc8ea709f651a20dfc143087a364400687a70f2a1e8c0df83ff0dba1ae4780873b0e56132c2168ea709f633f43598ef4893f097c17643ff887a06fc6fc83491e4506fe21e8143001a1e9c3ca86b90eea06fc26284fb09fa3b7c6db8eac837f36444e483ff0d5a06fa1ffc6670bf6490c46687f11b32040c77141bf815a16cc2d883ff1bfe06fc1678c211856126461843ff8cce02541f285fb0b5e16cc2d89243118e233446492150fe2110c2228d99016a040c0ca85a30eb226dc4d78ced093a127c1ff92450fb6187402a92891d6d26de2fd85b30932126c4db92450c4618841a48cca9393378c1a48ede8eeb1e9c3ca86b9001a050c21e8d9113921dd476886ad015a07cc2d981e10b623b3c08981031b511dd66c88d5f009e3644a3487749abf199c04a83e50f4e1e5435c800d0bf616cc6af8e970a961b143569243118e485445c8445135e12644db49c9801a050c21e84fb1392199c2168e8a9393050c21e84fb098a00342fd8d9113923b4474583e70d5a3af495949c98f461b743ca8143087a1cec27d84c50f4e1ae40068d9107ca27246dbc6ad27fd27262fd8e970a961b1439592430d5a231c4e488b89aaf0f9440c882110d60fcc74b8ead0a961b1445c4775801a17ec3d387951bd21adc91f8d570eea231c90a844308d652a46ef4db38b5e16c4410881d0fe2232405a8683032a1d642d14d4d89fa00346c88ed1104221ac6d98d4d008236dc9ba8e8a9b6f0f9c26492b29b6710dc7674da994d229dc24c8a709aaf02542fd923f273a492a3bac5fb0b5e16cc6a68d571aa6025433386ab247e231c46692150fe2110c2228d99091233dc24c8d06837f06fc2d785b109fa1dd26cdc431082e10a46c9ceb72952354a6c8c4f328f934ae31186211b964b5c6ef4143828610f2428c5b30b6a188c3108d9325ae369a21ec00d1b5a10746d394a9086e34aa0a1c14310a210f46c88d9b001a1e543d1873b0baf52642eb85470872367e2108d5729523ae26cdc851028610f46c89499001a1cac2d785b30b623c1c2a3853d0a5633fa6c8c00d087210846a694a91d6136162d985b50c46188470b92d71d610ffe24f83ff0fad152e2d985b50c46188470792d71d0910f64288143001a1e543d1873b1abe3a2c756872b0a96383c21e85d78b5e16cc2d88d031a2214a458a443d8c46087c39584dd0bfa0f942a38e97113e10f436185d68a9716cc2da92d708423a122a4c54b0a924b4a6afc42d001935660208d2785125232665c5b30b6a38c496b8ec8887b16bc2d985b5087a338c66a85291ce9227e2d985b12911226e03292ca90a30034409c43908423564a548eba850b16cc2da86230c42389496b8eba8287050c0068285021e1854a254285a90236dc6d48db31b8217ec3338285242a231c9214143801a050c6db8da9012a1314409888b0682363c3008035046e20843f8886b016a0fcc0d18da51b3e13d41988db308ca366a409c819046e0d046c742378c0208da232c5470539050e27f810f815a1192006c00d23d23a82006c10f001a050c3d3879509f213d427f8f0b1dfe36f40b88d5f29523b04285881308ae3b5c35b8eef0a8e524a409c10f001a13d477f814309fe36f40b88d5f29523b0428584f91e1616bc2d981e103d236140e1819f0d9714fc5b942d585aa16bc2d98cef0a5233e216ac5af0b661504a08410f801a47a47508615294600348f48ea10c2a050c0b883f91abd0036087800d1d423c743ce87950b5e16cc16a845b10250b562968142821f050c2968f1d001a3a8416a8d85021e1e8c3ca873b1b221b2c76b879d0b5e16cc22a88139e163bbc78b87770b721d8468546cba9523b040a186cb1e16204c77f850b10a211ac77748518b6616d4a478cd49027050c2d985b509de3bbc2358ccb0a5e330a365c09529523b041f1804507d216cc2d885471dfe49e4a4c8e591b7a088c08e8033033e05243fb87fb0fae) (ReplayFast.packedGroup 6 0xb94972838d07224fb41ac8d8d03b2027c920800f022a0362972c793281a09fc9728049007e3d62972d41f0f260b8ca06827f0f361e9c972941128661ab488e8fbf284e0d849205433967a4fd461e54278d5a0bfca3b913ea82309fc3cd87a70f2645ac7c686ad24820d943238c3aa5cb507c17180cd25ca5042a0fc5dd0bb20d646c6801b06494b969728f711f7e3df4356941b86ea301aa08d2e51f1950369f393eb964a2e645ce8b8b0d5a0e6c8b553e7819a4bec9888b8c9cb300bc72c4e0b8c0e382a092c6cd0249319601a8c64854b50f415253d7a57250ca9dfc79b27cd26de30189b69b9b00d46e64d958c06365297ac27b28ad4a460ff941aa483510c9204ea1a522244a73acea11ce9385e97a8e169b3f15b46cf5393806a08ca9c3c039046537960198de4a70700dc1f9537b8c0a487291fc5fb247d34ce1e68d32a663167499853498c2a509a364c03d0d910dfe1cd837ea68716449f54217842e4efa99bc1ff27054aee2c89348a5670f8495948e38442238a455c21d115547a602191e89c5303b495d466b8cd638a296ec1d903ca044a965c6210c4643da948c2f312994a264ae82f1129949e600a801725e549560498669053d492e39393d6a487189c31487aaa44b083ca0f43558e1e0d52911c2a328a947d6050809d05d547a61499276830f061c2b04fad8422170278ecf1d091e121466c4f1d94ea120452d4f17808a0212788c7a10f361b6c9794ce180da102a52fc1e303b6070a52eca5f14ba12142488ce094bb297c52e848314f93c2e336845294bf123c246848114bd3bfe14a808a9ddf18bc2064edf80d207d276dc48519413b5e27384ed21053a5e76b8edb1d42109474b4edb9dae39d47ce841d1f453b5e76d8ea11dae3a5a76dce751f313b5e750843722fd3b461b2836d04c93b0686b841f21953a5e74b918e9d4310ac7504ebd823a272212cc62304b13a862188419234d3a5e21b841f230139d673a8fbd082e3ea273ac42908263eb272cc27124aa01f2724c26f01c124ee2da80ed03e924e649c893b0bed39060fe82070406272a718c72928165032712c8a3111938761058203163534262d385ab1a11385e8fa8b1b23ea148c6844e138d3a17da707c587088e4f242e181d903ba158c6fac79b105137be05082b89b931e4c3cd87769b831f0439d4dbd842a044a6dbc0ed1b53084c99b4d9f82fa35b26cbc1ff034d35b60ff81a89abf07f49c34d2b9dbe2bc472443158d8e0c52665c421037d2c5e08f811d1cad272601c9225046519ae0df841d1c39152e1478088887b0874455929111c50f9e262946a837f06fc21c8d348617003c90142d5a44621420dfd4a91d6e52a416a81bf0682377a0dfd4a9061639942a585e30c0206fc13d8d6d0462272440e8eb1119248fc762430b867a0b520dfc2d50a96179431d8601037e0c2c01c8dcd098a52042668d96861716cc2d88119023e130c6cb42d58a96179c665830b29520b52185c5b30b621b143638d9724f22c5a16ac2d51bbe08747098063199617f42a585e90bce17942f1827d0c7634ac1858143087a09ec6b68041113e27246cb8eb107ce22e43358e3b0142009c0958d5f162d0c2e16a8ddf199600e42fe827b0466207c468830a9a57384c2fe881911ae34ac01c82330bae3a1427686470dd5171e02180888a97171c2a58b169b3713643754d5f8446357a6c2c117044622e418b86632725357e5788eb107ca08c440c88b90cce3b122e3d4ad1c26357c2e382d51bbd171e6958e130512018c2d985b10c0200e413d82331032045c2e386c30d9a365c2618013011135e65f3848117a134ae709863b1ab210f258bc5b30b6a366a2ebc0451a4d171e1a683591ca2047418a42d59c260a3c021948c850b513c119427d9b3e0b54310862304fa332c39587a30c761e5439d8da90b8e10f458184fb0509171e16a86210c4609f4665872b0f4618ec3ca873b1b52171c14284ef16050a162d88b150b5e2c6c142949b162d171e2eb83e905aa1884311827d19961cac6d485c70ba21bac46f92ab0c3a1e9c3ce87a31b2e1b6c08f920d10a2051c69a8d2b0066089430c828f1ada17dc93884570ced175e16a86210c4609f4665872b1b52171c2e886eb11be4aaca5383291b2e34ac08f885085ab1884311861d05aa05c46bc8d350a9752a4709828900c6363216ac6230c421e8c31d879504fa1cec6d482d519961cac0a1843d1ada10b42a584fb08ae0a142eb8d849af31884311827d19961cac6d485c70ba21bac46b81170c3a05c469a94a91c2639446af811d1af109f6310862304fa365ca4084f51b3d214601c814684fb367c24b8da90c42188c2e385d10c3a07bc0f4834106860cb419e8d2b10a204e401c811f1b6e051c3fb87fd022e207c119827d1a6a52a47098e511af2357a6dbc03907d21e9c0f981711a6a52a40228e131cca089c144806326aa37340138d6d01420baa6d9c3430a0536a63108623098a36cc66594811b52365c264854a9b671884311863b099613742728d97050a364421e4da9898a1884311863b2902365c26684c702860a1422d8d6c9b3f10b42a54d9b9ca24b5c7024d978b6616d471092d71d7134d62d985b51a8e4b5c69a4d6d8b6616d46b64d5f85124b62695c5b30b6a34aa6abc22105a6238a6a6c0a1056d33b6662857519bd2d5e03193fa9393)) (q (ReplayFast.packedGroup 6 0x528c9fa4c318c2e183c85a8c311b1b1c0c61e4c318f361e4c3ac839d27d652b459e4bb18fe236621adc35b00e922d618089ea90f3176c2ec87a9269a043449d80eb0d4d0d6e30b860f016d090e5cb8a9d0a522e4a041c4c50b4501d63cd87930ef2020c121807506b630f43b190e110f20a547b0842b21b50d6e3cd87930ef2020c1218075016e184414a86b1251e03162178f58816f1ac486b40b3816e000405940758f2622d461e8b9927d61d8c0628c1107be084c55f8a2100ea022c7b040c59732177c2ee87a90f361e9c1ce82fd05e22cf45108bfd27da061410680eb282207d41c7909906b604bc195827503823d8406292db24b122d63c986b1056a1d8c86d424381061e6c3c98779216a090c85c468980ca4b1a121c6112156090c14a8f53085642c2121c793048630f415acb9d1fce0bfc94b8c14848718443c9875d0ec21d6c1218b99056a30441ef8213157e288403a808b1ea50ad617e82f114422ff407590b321560ad42308113087607dc106821507b22afc59e8c3510be14d442a8c21116a162c61842b5a16617e40568459019a42bc59e866703fa19fc1ec88cd10be21ac405922d0355090e35890b08443088450c82ff13f508f61b5865e84430c041818b8c81071e6c3c98779047a0cfc30986190bb61e6c3c980831b1a0884a5d82ff187a4fac1ce9488844345e48aa9053007613b41108c3d17324ffc610876105fa0bc48b1917317fa1a9422c8ff9256621b42c587f308a6023c05842218d6245a2041c79b0f260f7c0ec808329765204a1340838f260f7c10981dd03b2184c2ed879b0f4e45e41108b99157e288403a82f31f262ff4121832906c24904041838f26560b9a110c613067e414c30c91550f260f7c10981d903ee4c4495085f90d0e1ac43578fe70ec21d6c916886510d2234411086790c264424a0890eb043e045c30c9155067e414c27683e11ce639bc2ed85f90f360ca41b09125071e1b1c08e8689056a22e43758315062e22b4352824d0b762ec2110c33f20a639cc7378329044244927f3cb9d06022892110c11d0d8e19a411086af0d6213b401d83e10ec21d6c916886510da045c34488b910020c5418b88ad100a1c5444e814706f216ec460815d0352075c07d8a1e9b1b184c6088c150d6245a43b191d4855f0b94157860f0c2e437a157c2e5055e08f486f82951ebe485c862842b21b11d7e07582e6855f1e6c3c9877905ca42dc2ef87a90f4e507c871875f187a2e649f58d8d18220bf4178839d14422ff459e80eb27da08340c29411055e07d41c79097025e0cac13a81c11ebe03149d94d8d97320f7c1098abf144201d40458f5e8ebf42dc3cd87930ebe0f5c17f94bd28de4b9497d838f06564f9c7f3475fa42e431486f90b70f261a1c6c69097213e4a841ef82130ebe09d477f8f5e8ebf2e745cb89fb0ebe1d9494c84931162234c35a509f971a0bd413a8bf31ebe1a9420a9249219936363cd87932822427c6c683df03b20e44a1394c09b1b2e342178d8ca83f1e6c3c987790c264784a0f8c3d27d60ca41c781d9030a0f7c59e839d1821507e309833f211252ec90385db0f361e4c17f82f50602507c194914728660f7ca2b9426a86713b460a8c0b17e628643b280eb23b60b9ca5a9021033a167c59c541fa976184c3c994112866447ca0f9427180a0dd48a350b7a2ee184c85b54c785ee2ff2a62c6b321b1530e20b90c4a8df2e345ce8399171551a6a34946ea983507c5c58375214d3f9e7f390b7205a067459294bf841a0702a5dc79b0f262e74a5d8b8b290252f65ce94bb171607640c283df25c952ee1cc839b171a4c4459242e588660b92a5cc065081952de371836d187552d69168def0d8e04744328373022e0c5aa59c5f508c152c6363811d062d50ce2ed9432a95b0614a51c32d071d526e3528eeea823176c2ec9410a927190c5cd5489967a0614a40c329071d36362ed85d90f263d7c03193551b1a0b8ca3790a7213e4faca13837505fe3012a3bc1492887002c05a5433865251baa0dc11d06294b965ce8b25073a2e325a2c2fd18210b961728b4518824b943568c3d0ec6506c86d8615085a42f2a0dc6190c2e0a3ca06d19308623f029f5cc3d180e50cc1cc931118214b9686c8619051e46442188fbe968b42c430c828f229e10c47c642e585ca50343cd8793168a09dc880909121d21ab430b877925c92d162ed879b0f262e6435690d90c32185c230877927d60ca43cd8b45071a0e3c15b81910d4a3c2aa08c2e304ce006415b540d8bb61e6c3c9944304fe5044a3b946f281a1de430a861708c2436485285f50d5a506c84d54778f361e9c3c9835924820ca47ac546f8f360e341c782e3014e0adaa34c3592481510e5cc86ad202645ac86c86190c2e0cfc233919123ae41e4276819d1722167c592540d8bb61e4ca0f93eb2822509ca0682e30569509e1ef931128660c0410989eb142e0e6c512540da81a1ab461e8c0707323042a06d13f223a0dd4a138c06a7d72e645ce8b8b27d61ab4988916b07322e32172cc4105ca1e4c620940d28861e6c3c993e717322e7459286ad22d643641ce8b8d06520f7ca2bc1d9071d5036a06944384ee440484890e90d5a185c972cc3d0ec6440a620c79b0f263102172c63b0bb6176417282670d4e4d54033806f08f6115c74b42e58bb21e6c3d3879305c6) (q (ReplayFast.packedGroup 6 0x30d4178820b0f7e2ff40e7839501720f6459e885f101607446af83ab180d07463cd87930ace15dc3bb87011841073e3cd87930ef21c0437b8c210a6630ea0bcc2ff181e1e6c3c99331181614d4884417780ea06c413c826f116a05e46088c35187a0bc410587bf17fa1a9460c8177072a0f6442f88b301722cf424093368173176405c417785e22ff43df820b187a02b42ef879b019a2cf41ce857907b2216c42f88451016357c9488c07039e05dc1c7839101920c34a0883531ec6300c085832082f309e4137827b015a17e434382ff215e303c60a86a50f76302424380cd16724cdc0ff88ad115e22c443e880711a61ad433c82b5072a06ac9488d9f007207440bc923b08de21c422242b58d0e42bc3528c09090e1eec99b88b111a61ad407585db0f360ad41cd8763180a1e3408a8a1721fe183c8814a178f361e9c3c994688f1b0764085838f065a3f0215ad337115e201c05692911b3e05ec6068c0528aa504487441b1916a02b40d880cd164a1e4c10983df072a2e6434393f306d60d841d18b9d17362e245c587b10e1e0f2c0bd8741056a17145cb42b58b4e1e3494841b1973242bc3528b8f171a1ef405688b50bb21e4c15a8395067a02e459281fd07b2217c459880b03622e5c99485870ace4cbc5ca41b1890e16ec99b85671b922e7205cc0eb041a02e40d883a924ae4da215ac8b5056a0f6c5cb4a158f261a1215ac7931732310485786a5171e121c9f38b25171a0ad497288bfa1324cda45ac075116a28845a286a51832037c2d682210d0e528c59e81fb06d62afc61d93d50a824a8461a48b5916a2d1435282210602286c2d6826f0d0e1ede1b58361249242dc50a87b707961c3c2a09413143e211495088bf07460ed450b87411fcd528e110879307664c4245ad4a3295a08841b5836107460ed45cc8b450d4a1a1c1e4c3c9116923ee9bc874111f50f264fd8b8f1fce2e2c54e8b9b171207ec2d680df0f620f240bd8741277952b6a5183b30441528e11092a106d6526e5cb9493953a15045cd52578f361e9c3c987a1212e495a0d5c579266e49ac0d55489823a4832816c4ed1c0122d645a8b24968b40b45cc8a2105e62ff2110c22117322d14510546f881a03cc1735433a7b201bca4d531b80d609a257dc52b0a6e2bea84fc5db0bb24c6c84f8112a84f017412c540ba7fa502c58c541f80c2146a9ffc53517cd4fd62578026a7db163c3bb40c5818a10d42138f54818b031485e53b3a7662c7c67e85351a354fae0c88392a7b301bc1334f4f9e9e09dc7ae4ca39946120465b509780d6425a875c0ef21d539ce3cd87931ce54ece9d98b190a662c029d9c5410a7633da190c32103d64f62190c7a90f4e1e840fa832106bd4d362c584ab0a0142768ea86ad23ad185e3569190821b185c0864e319c6233e27a8d0631dae422a30bc6b30d624222086d0790d5a41da03ac10d1ea204349d9865f0c2e043403a808b276630ec9a68b990bb61764323801f17fa4d5484a82d3213a4fdc15b53d587460ed41d98361180e30f459e8c03079205ec3a087af277b1c3c0ae92d2a7670dac9a6cb9918220bf451083db25f730d429f8abe87b71e4c92e424d80c601841af4075821a185c03a824d06d24bec1ed865ea6573f9407f8f5887b72e64308860f07b62afc03d8f611eaa138429f8c21277a30d297dc36907b60dac8558c3b1732288432380791eb90936086824d1ea30db44b2cc3b11d7150c55f424d821a30440868b9905e22ff435282fd1442185c03a833d06760c9c97d865f0c222e644b285f90e520d946018abf156e01ec8fe92c71eaa3d8479c8f511e9e1d7c00c84e30d8e04741268d8511d54bee03a833d021a2e6430b929718762afc03d86471eb94a5e3c987a10e75499e86f94c3219940b681682f50602284a92ccab105ea2a7290bc53f172d42ae2ed85d92155429e91a88eea12f0d74134502d93f60bec5c34b9380ee01ec4fd4ab7956e3d5420a8f56956f108c21790ba95672ad417c8ab091d3304c3fcc2f917fd1abe5c98b8e821b185c03a833d021a0da41b583610cbe1e6c3d387930c361abc92087f9242e425c13b94928d5f186c35787f98d621ab486b46afa42e3d7c13f9492821b01d4193833b067a185c1ca85db0d0e496405b861124ce4a5c136829505160d8c3fc86af205a2b0485c8ab515660f1c17c870f15621a943af8ab70b5a429c1ec853d10b6215c55e88e9117a0854396810d0eb637bc1d58ac2a14f176c0fb81fd021a2a241d48deea05b0cf419d8327016e18443fc86b120520cf419d8327016e18443fc86b102e23d623fcd0c521c640b48538f5f212e00ec276811d00ae05c485c814701f21fe43f3807ca52f185c05b92670cbd4a3e0168f54a4cf1e4c1b682212212499c17f853f24ba2e5a933c2210a7e303c92ec2150d0902de92c80b721bd2e4e1fe8b92a4b31ab4a625249939e0c0454e5109953a0bfc55a50eb81420b9a85ccab50606273a85bd3d5144542be85782f905fe2e1a857cb8d05ea2fca43cc6471731043643c81eb021942ae9338115213f03b43535099a4ba218a739c5950eed39be6098d8d8606288a618d01301fe3efa30bc33900e90d6e2ce877685cb0b9417d82f914310b965f9830314250abe09884c280eb0b94157879b0f2601d43078617216a0d6c6188c1107be4c440ec8b3d1b1a) (ReplayFast.packedGroup 6 0xda419d833d164a530ca5b8e6f12cd52de3718141296d52ee15a94bb1c270da470954bb856a0da42a094baa9970be45fa54c9830a0ea418c838ea98f167c0e44e738e0a39caa62c66f1a992c9659282f5166d530e5ce82f5180153063cd8793077e1de2a5ec6270cad52ee5cb82f517f552de354865f0c86422aa56c2f9166d44265fb82f91815384e5ff82f51735259e5fb82f517210f6e3508e1285cb0ad43548b4506d20b9215ac69b07b601d415a8abf0d36258c4b392b90d4a1a8c88487a1284d0ad634d83db18420ad41b6869b07b652b455f54b5863a0e3aa56c69b07b614ec61d54818b324ca21edc2b506da0f6a85bc4b1030d39be2c9932887b752041ed8e6e984742dc5608539184542de2a194ac9cdf42dc85c90b71cdd52b629b8ab8a9030ad4a40836d2811528e1a08778a9031a7c35186a500ea1e8429f85310a4a2aec43c9427157151b63cd87a1095a1bd436d546986725202a2ec04702b1509e256941d8a2e144c0b4840ca8270fbc1f58512a5f708ac1f786d90bed49260568460a16f0da415a4961a7ba30c455c4879925624b42fb43c992be25842fb42b58d3601d4351865b07920884a0882b512ce4ae443c90b6a21314b461550b78d3625925c9c03f01110ad615a83c90d360f6c11048798f261e84378873a856b0f2488482b505fe14fc60743c9803e0f223dbc53f183d0f2634d80750d46196c352868728260dac9509249172642dc43c808b1aba42dc92483c90f6e288460c820125f51ede6ae83010f6e0ce41378f5c87932e641da83a307660d841e454138d3649245c9808b00ea1a8c32d86a514ba3ef443c836b216d21e63218878a82308a4113875ea7cf480428c53dd8a7614cc55e5249a4922afa85bd0b718754f561788bf6a72f288c17b8bfe9433286450f50f7a19209bc87b535f8dc61daa50dc481143543e628c90f90a25284e05282b6916b15940f1851a909b1dac9af81a68feb2134408437d8e820df203aca1300ea50bc3fa8075116a4e5c56048b580ea22d49cbc64f0d754d565fd82f1181d3db613d826f1ed94cfea5c82968feb284c03a942f0fe92ac699f9354953b2a741788ab08feb150c3fa5355a1ae09bc87f533f84f609dc848509584fe09d413c90949427284c03a932f8ca21aea5c7cab105ee2ad250ccc0f05ee2fea509c0750d362e3c4fdd32f13f628641788a1293f727ec997d46d05fa0bcc5f9532da23610c4886521782d60d7a5c7c0750d360dac9968b8f0a864cba5c7d33101161a6454e89fb171e2c945c98485242e4a8410b833b172205047a2502b84f240aa998c3b3272d4cbe4e782f315614cb65cd8a2305e62ffa980d1d504f6436a92cc36924b143ae8759368a5f7037c9ea52e580ca11ea424c3cb0e2e2124a0e52cf841a4cfa965c3190695495e2c385bea42307642b051a98a8614e467e51158a86346a87ec5930b7d39be2a18e6ea1f3059426050e586324b3a855d0ab04fe09ec7ac50af8ac615740c592cca157435c13c8fbca13f1efc9968862a1330b9451094c718210d4e1a990af18220bc45fe4fe7956a2ac417c8abe9ec700f41f94e39a43205b2650c483194130c629a8541184502e62a18c3a80eb178405c807507b630c2715d19f0842460a616c52d185930c61b68b94980b120c2468c16972b22d456087f58a7a2af2364cab50a86304a2ebc2f917f510063128400864306440c484c0820f00f401a900080eb02e403a832114421a945fe82f706d2304203ac0b90642175c308860f1832176c2ec86a7052a01d405c87f506422884242826d0bf230c436482331042207443588c9020e03fc7e08f9d11de52dc2e448eb8cce382a2ebc07501721fd42eb83211442306424285db0bb21a9c13685f9180a52e41448dc92726206440d9213104a1f645ca85f91442121496588eb0c91372680284212021301616880b904da01d411685f9052e0b8c083939301fe20647b8921324a9041e1b481068baf0c845108c19090a176c2ec86a705a209b42ec91d3202630c411b94b9103246a44128417284e46442eb9100972b176c2ec86a729720b448d3925522360b8c43890fe86430da41904b8b807a08ca5c4ce391031285e00d80848feb02e41b487f490fb21f47df48d39f7e474c21291a8916b14fca0448b18cd219fc46388cf2426208c908823290fb464420c91a890e3189498047f590e2304451082f717fa288405681078d4a30646088abf090a037c103868700ee041c3fa887d08e20fec1fe8c2b0f261e8429f8519186a22660ed868490e30c8405c483b8922120c50d478da21a445420c8f7086430db41908e6e8e03108c8d343218a8642e205cc8b501720c84109909e8def20ec40d82328d6b07f421ec39d11e10c8619080b9116a10f460882f117fa03ac6de92fa8cf3226442c443d85fe42bc0758dbd181e14fc8844321916a02e41908353a15e2e62190c0eb0226085415ad2171539074601a81b11c55073e01a80b303635174119417982fa4f0c9ee40b98172171405c8179186a0dac0d5cabf0a8230ea0bcc0b9116a4fcc2ec8075116a02e40d882f5019a1e4c10983df072a09bc13d85db02f2353459b8c0117f642ac9aa848d03fe15e405681ab21fa43fc87284590c1e43e421e910282f322d400f80b882ef30840a08abe817322d41ed81b1015a22d40bb81791822))))) (q (q (q (ReplayFast.packedGroup 6 0x53bc2a189f681bb150c06e47838452089416240dda9de28f463b82b504724b4434c80dd18d653bc53085ad124e07e40fb8a4318ba0e9c99792f306c61f8c3c187870f6a315c6448c7d02f605740eb8847109e54441ab47e383f21a1c3f183cd05ee322463e817b0e8205740eb80fd109e23040a0837f0e2e32ac186946d19651f8e0fc8c571892310c1e387e307b1317616782b494870ad41ca82ce947b53bc968869914c228dc0728c7714a60e743da83c7124a16b449381f9056a0f6442f932f25e607e43cd8a4303ae05741b18a3c94c3298462e82f7194931de63b8a86aa3b08e4a8d5397a72e17daa8dc3a7059d5466a43854123d928c617c8a30aa2f05540e4551582aa531a99cc57b267127be4f789f1073628faa89c58511e954461699378a16f42dc9bc4ad195a20bdc576550fa7ce4ff24f7c399073a27ba0fbc1f725a1542635986b123c1517ea2f95091951543610181f913e1542ea7e82f718e9542617b8c60a5a30da49684989949229a417c8a2c87230e9c1c841f783ee1aea353c6a714a9249e4c4892696932d8417b8b48aa0f0ee42ce92a298ef31dc17b8cc0a9a31e6ca6894f325e5541609b84c0aa07116c8e754fd997e0bec62c49318c4e0bdc4984a4382fa05ec52154f3877a3102200c05d0801266e01f80849313266c17b898898d7266417b8986926b248c17c891c83ef0ad406b81f68d4f28e417c8a8483ef189c3d086a729fa194434c85c503ee31aca7d893105ee24d449992f30a6e14ac571942715c924c634c87a1126224bc97985370a562b1ca138ac898d707dc35394fd0ca2189c2a185c50d321e842968c6b05ee26644cd8cb30a724bcca138caa98d71a643d08987131231ac9798539284e318a0fbd4fd0d32194431394ef0f4207dc4f2890d12164bcc29b852b13b6509c4ee41f78a861e4c35394fd0b7e159c34281f70b8a1a6432880ad29de0ad43cd8a53124a27dc51b892714c24bcc1b194d1147a2a1c0ae839d11e2217c4058d331abe05f4521ca4329e629e2a7ec6a70b8a4b46a778c51a3da150ca434a2f98a2541c5174c6998d253f2628cc5105f60bdc65846a78d4e0da4a814c69a5a20c0ca824c5198a20c0c63454fda9fa29f2a83ca4b05f229c2a81d4ef2a06541c29e8ae705ee2b2aa83c53d13c1540e4f294fb95d60bdc56752d1996e0bdc63751eda9f647b465e82f718e547b68f692d0a9f753ec5415487aa06521c4eb82f913a1541617d8c52aa072ba44f182f71599298e2408a62aa03199c92254ff8b16130c2834edb9db6293a353c6270f424ff4a0986a70ca21a64a0e854319f212b44e292f2a9fb28cc17c8a4ea9f747b45294cf98a8633e2353c3690d4d4fc616383df01420764a6f46a7a7fa53bc15a8219018603543d094130c4e1ea43d386a70cae178490093e70a2e101423b93f0a9f314a463554f78a8214bc63354f584720a5a45ac79b0f4222d2a79c3a7272d53bea6d94ef052a1aeaa78c48d09062bd2a77c79324ba0da404f54ed847253ae1dd82cea66b085499a49c5938a14fc4a054e98f720f625aecb5d190a0e6c65d477b8e0a1dea208c62f0821539e8b586ad22d15396a7286b30d5a3efaa72cfbd0d623f3aa71c0ed08f553860748070a9bf1e6c160838f281d53762578516a9b7533415a54d3841607fc1028a8e99df2c3421684391f0d2c368aa842f1f252bee57d852d0a8614e46774afb95f62c0c28f8b0ca81f19bc15d409fa9a6027c2a1940ea9a714fc29e94d2a9b3492c9fe54d78c2252f2a6ac62f0811534ea698b1e990f32fc5af839b190d534e57582f9159d503e58c8ae705f22b2a9fed3fd281d53461de86f325d54f9ea0993e69c27076c7094e3195ce07e45ae4e179c2e501c71854cf8452089416454cd819e04429f0c2cb071e0aea353c7a90f361e9c3c99243297a176c3534cb98f521e6c3d3879327c1027e68d8cb905f231c204ec09f013a07d2a65c04b01b1530e5058481140952ee034840ca96f029c0fa53e1a5aa09aa9d8c1d9276133e629f853919f14f7600882b6a5f700840ac51f98b16157261bc1db186d42de8fc943897f301240464b918b1a42da34fc229044e08ac9f042e58f4205ac172897907d64ae4113822b06bd0b9634f86a30f420fbc97d92b9044e0d7a15ac2b506da0b9215acbf90d2e1a6434a80750f4252dca5d82b5285e2af41e49427153b14b461442b585ca0ad454e82b527ba14e45c854bb85ca0ad429f8a9d953a0dac55a54b785ca0ad4a40c36b13f53da67b4827921212fe615a82e517f24f761b582e4a7ab189c32d5259891e286a4b5c01d081924b625b86da85cb25ac5608c2305ca2afc34c8075125a24ac97986970f42509c2958aba92d7150c61182e518761a6403a896b12d24bcc34b87a1284e30b23f1c15d02f61f8a5c8d25917214eae0ed8516a72f0c749d55259a7aa302a709c1eb02290606066859f0222044c96e818103860104a114c3783d6044a5c7cb8f139d30c69cb8c12981b12b428b484d8af621324b0c961158230c461b4961a7ba258460f4c098d2e1972559cf0b08c10b9615a82e515660ad4172925897f30db41a94b25a9963022172c2b5164a1aa41a9836d05c92c961b582e492cf2fe417c8c0c85cb0ad4172854311d10b9615a8e1329761e4c172948129760b949b594bb0f260b9410983df056a) (ReplayFast.packedGroup 6 0x2206358810309290a762d488811112222c411829d1cba0ccc98c8dfc9137226c6b2c4351ac9226e2148f1b08263b1c14a889aaa1b1684a8644458cce111271ec60d1c79427e105909e8e3f0f4c38f87aaaacb01bcab243bf877e1dfaab4c64f0c9617daab3c79308fd559631b840caac71c8c28c53df870e4f7a077c0ef05d155862f185db0cb951463059450a78305ec9e093788dab1b5c36a87aaaabf1c843d586d70a3503be07782b88def4b1c31594bb00de1b02182c6f70609557636886cf0f55054e14592f6829b05340a99306aab7052c0a89306aab31f2492952699a160e64647449f8f36127c934471b8e361c642fb55578e3a1ceaaaac1eb08fd554e2e4939d01651446288806d081d554638e8518a8bf012ca2d4bab97422eac50682f7178d2626a2f8988aa9f18cc3d5554da486195a5d0cba106060be44fe4ba197420bec501554ba76a0bb435294d4aa9350f4013930700c60bb2aa3cbc9141e0c0c5f642ef844e0bba043c015003a021a20bc41720ed55162f28656aa8728746058303184125ae2f4896aaa6b1794a5d5531810e017c032847eaa5b103c0348828aa530194043550d87821dfa518c7492a1a29e4518836b149954363a4854313bd53f63828a778b3a1dfa518c749277e28c453b54db8f1e1e6439d54d38df653061de877ea89b193c32592689997332c00654338f961a12a0fc62b0cb54f663339462a7a32c9c59982f916552ca61cc8b28a79b0ec49504417a0ba105c834435b87d60d6a18dc0ab1c460c6c013534396562f2c1cd8bb696bb0e645c14ad195a22d72997cd0f1a3a15cc5be52bd97d615cc59852b7a9a651326adc6031ab536560198d9485530aa4a9850df8c1a437a93cc1bd29f90806100950c981b1c8460652418c0e4e4a5c8c74d17213b2e31b93d89ce71d449a14dc18c0e3b2a2a4c5a90a91224608f8890994716d495e4ab3a7a24f32379c065283d18c6318943286b718bc2fb42e585ca536c997869b2a6a54b43d0835b0e061bcc37d92791ce50d6e1728ca329b61a6499787a1256e4fdc9208dc106b6163ca228ab2a593004c00d8088a4834cbca6d93f70f361e4c3bc83ab2982328c3d487a7007e042c044858f24814ade3cd87930ef20b9434d932f29b654d4a9687a127c650bc9fe4e73aa524b241b842e5a56e0b941de890a85cb536c99782e50f2639cc997879b0ef20ed435283528f6f1edc55c552ba7c64ff2739ce7329b64cbc172d3f30df61c1457d86fb0de61c0c1b8816b05ca54d4a9553698c4e184432d4e739ce61e6c3c98779076a4cbc1a94e73a9b654ec73952418036064c96d4e73a65e536c3cd87930ef20eac07587a727ee4da492083652496308c73993fcaa83116c16751a7a34e45fc210918ea34f10b420a91a69487290c95c553f802a0074044553d80ca4feaa9dc0651ddd4c1620a842d084e469a910d221260a138c2649080aa7308c4a2786eeaa6f18bc23994b8aa6b018ca8248a383c615822acc57d1146219a054c0a90ab2064aa99cb9f164e0e5c5d05531831a0e42a97c03b007a40a2630c2f105fe3182a96c3b5273d54ae1b2879b0f261e84a94835f064e1de2a94d4a306e1549e3188264a9a7534c17882ff18dd5136a268bc4aa4b2aac55082f9153d548e2918bdcaa43189c309865aa9470cb41af52b78f361e4c19c94a2a52b4a5495b9254a3b3139c1f94e159af2120c2468bce8137026c70a5095899a137c8ec507d89ca1374265907c96932d246084f6d845208941634f4fa12a3db47a7551f974a2f0417c8bd6a1bb132486e551d86b20d2aa88c60123c1437e30285ff21bd542e30086070c1a467aa82c63104cd53f602384f31bd553ee46894ef8d8a1bb2a69ccb705ea314aa4ecbbb072e2ccaa26cbe705f22ea29f2c35f06e1396602b8e5898831e6c3c9877918821bcc97953e386e20c9c90b4f739ee64e5e29e932d8a7e2ab27b9caa90a862fa26e0c6fb1b813dbe2158f489887310c7b78f7308523dc2621d32d086e310a997c36d06b64dac63552d1899213847e35283819e1e1a718c32d0ef11b6636c95049a37024ca264cf980723d02652c60704653286302927e86b71e6c3c9870506b5080e1018ca099471e6c3c9949c9943534c7184b4996922cf264dc7a10c5e5074a6a4c97a0fa13548304c7d9946123465049c5938a150c29e893c98ef18040e84c6ba80e33e457f85371635317628c93fc989304ac0ac4c438856443a5aaccf9280e2b9a5a4c397180d2b4e29e94088407534c10181fd15292b465688399073a2d42568cc97072e2e02545c0cf08c1298609b850694870ef4151831d25f128f639f817d0ae615324fbc0cf1b7924c615183a7058d249e99b928326f124369f193e51a35242e06782ce91f723ec1cc839d16a923ee5c2839719351f8e4f78a5483ef542c18194fc81bb0ad406e81f729d903760fb82b501ba1e1e11c8697877a0b3a06ec69701ba0da43c38a8f05ee2a2a3c3c2b503ee4b4406e932f2a3a1a5c1b494fb04720d8c56887af0d321a1c16486bb053224c45708ac515a62b5c2d683cd0e1e23ea34bc36929de03744e589e713ae0e74720836329de275c968869913b216b44f287af13a20f34485890d056a1a1c4e9870f29d2215c45e94410e7e27544ef86970d2a1e6c99783a7272d03761b480dd0f0e150c5a4478781ba)) (q (ReplayFast.packedGroup 6 0x16a42d58d890046164c2df85c10f261f2c3e781db042a12e432b862b2ac6333a25cc43308fa10d420d83f71aba4e3475f447d886612e2011c12d1b1210cc254829d0b4a008c92e942f26d608543c987970f9617040988747098211f42f284550cae12e62138e9e804704b414e85a9004616fc3e587cf0f8a34a2011c12d1b1212a42d685a90b4a12e434281df0b7a008c57985391989008e34c80228b7b16a492885bd0a722c4a2dec5a9092214e44ef402387de1b5423f8829097613042018449004617da25cc12d0b2e362421984a9053a16a42d287930f2e1f2c2de87cf0e8e12e4098847f1052124425e840319e6195c7784d89853a16a40ee85c128661a143e787c50b261d1c0768d29897212446798d150dc6345a3a3c5ad0b52398c66244b994ca29e43718a7a825b12a414e85ad0b5216ac2d38cff19b24f1420284030a1e55ac0f880ed01e211d453a84911a1e34a4096846101aa30ba096c5a70b5226f42d58cff07de169401384b9095e04b42fb8cf109ba1d1c6c484610b46035c6174d298b4e16a44de85ab19fe0fbc69493f5240534a62d485a707ee013c0228cf11a5201dc588556b8b5a16a42d38cd92ad620a42d58cff278a143c2018405137a0fbc21984a9053a1694224844b0bee12b436b84b919e2009c77895712ae634443e486550f561c7c5f183d501c232041248c6caae716a42d385ab19fe12b429b8cf0aae3169c2d48d0f0cb6124453a80c92ae13bc6778845509c23a7aab8c5a70b5226f48fb8110aad716a42d385ab19fe26f42d68cd907de12a4ab5556f8a722c429e2c5a70b5226f42d68cd90b5633fc1f784a9278a11fcab5c3db095a54a658894e38a7233c29e2c5a70b5226f42d68cd90b5633fc25481eb2ac614643d0872108f23bf622485f69b631f2490f4da39b463a542768db09b4713546d14edd898a3bf426a84d91db9368e26c8da2a76f4d142d585a70b1e342a537c47929c61a6453784911a0d4e2623c847b0f364eda9a2c55d0abe1e6c9e240c78322031a98ec58b135512c62d585a7136616b466885a919fe26d43cd83db096247e297dce0f19ad398e2d685a91cc522d645a8478a4a329942488cf2a4631d343a885f69e431a644144f1b8c1613443b294ee9e133afc2098e9e9e0b03b423f4ed58b4e16a42d68cd91a1e124453a80ed06de196c9ea8ed49de33c2427384eb1dbb3a7ca258dba9dab18ac23f451b9d8e3a9490081590a3604ac31586db0bed3b1e00a802302b13aae00892fa9d4b18a439085f69d131f0c35e4e6399ba1b8c66f4e4f809e13dc9014e25905203b404240d980920362706c41d1d0537f6020938c9be7012c9014db58f9616fa694c4e51a5136262728db49aef01942a5c0430a9512a614e84a90c2235dc2198f149aef186430885f90bb216a42d384331be610d420d8d5d1d7e52e41fa8d7708aa111c784876109ba33d46788d838f8a16fa6bbced5110221ec90a8823118e35dc7848761243935de22d93191b05226e440889b10e931962e7867a911b1f24aab488580360562254c4a9053911062d685a908810e8627983a090eb16a42d38884894316a42d586c5094112a621384a908663a7a254c4270952106c741457d8b5216ac36284d10afa3894250457d8b52169c3b084d10af912a621386131bb2319474a84a91b46136473e8ef1112512a62138c651d2a3a943098dd90bf221d46a0802f095235dc446806f1c1a09c492886c50b5216ac90a888b1102128474484d108b23a6a254c02f0d8a16a42d5810126322064410888b0fe212a400580b0911b00bc36285f9008e393c9c448758d8a3a943098dd91a4617842ef85a90b4a16ac3448065008237f46bb8e63004e0464254888d10ea220474484751b124862731c065017a266a727c5e10bbe16a42d59215111622042548e89023238de05180269bfb010436285a90b5600d498c88191042222c3f884a1095213140058119246202d2632c4271d4a184c6ec8d230bc2177c2fc85d90b4a144421a8d4100ca31946d18041025a009c0478dc51aee00d498c899f1042207474487f1119202ac0588e37092248e26e2c09d1b13042c4cd4c65884e184c6ec88ab084e3a9427285a90b4e208463288a7110a3a6a6b2c0a1004d319630984271bb200e475284e50bf2206440f881d242a234446488811d1211646bb8d650ec6398c6c494510a86319408e83271c9d36262138ea50bf2174c358867e9acb1bb42e99344910716a42d584d50d8a220c47748858ec215f2441d31d094122062d685a90cce10fa220c09508810a7614e84271d5521ce14985c6853b35944408d89053a37140228f210b5a16a42d3843308363c6c76386b108ae3b74333843f10f621cc4118883092a03e4a94826d052637f4303938691032204a22956a91030a746e28f05110a2202787c19f1cfa38942bf48819e4216b42d388809e0b13142d485a7111e229473e8f0509de3c3cab6c19f0afd39f62d485ab023e128a72ec44111374854450429d9e42226c75584331e36184414e8edd009e480c2d685a90cce10fc43b888f2ada22842d384c509f613dc7878f050afa11943b38e5d065e39f2ab6c5ad0b52485421f86671e410a7614e889b1d56013c90186112ad710cc78d4ccf88fe333a444c7cf0b7d0a7644d8eab09ee3c142628f210b5a169c22b8d89053a) (q (ReplayFast.packedGroup 6 0x1b4c1cd87091612185408740c780d216ac2d3858f1a1616a467f84c500461b743c481d3039a26cc30a860f2536341c2b384470b2211845b980ad16120e541cd8c8f0322031c25f86f096134f0c95a49b383961ca426280230b1e01a42d585a71a1616a467f86dd0f12074c0e687850e121b4c2238591018e2dcc647839b14de2c222c7c5a90b4e16ac0348cff0046163c2d485a70b5633fc3a484c5088e42bc36993448dfb0644378c755071d072e034850f1a12008c2d585a7136626d42d48cff0dba1e240e687850dfa1bec378836b1a160f6c65781cb19ba23e443088f099bb13143b58567088e11746f98462839716ac2d389b3136a16a467f839524d230a4a2a82ab0e36072a287ce0f0a1d33561ce8a6e8a1f01a42d485ab0a722c1a22fc71d0046145c260801326ea1a6423e87470caa54c2034c45f00d2143c66a4cd78c1e1ada66ac5a90b4e154e0768a750922487c687450f80d2077434244778f32143c23a445f9c1e13146358477088e11e420183eb00d207c42d280232aba03d407681eb098a1c743d58751002a145c2a9845f13361d1a23bc06903d61e8423b8518927b185449e4a6f8af64eec99c40158c2a480c00a85f6927b183c49e4a598d42100c23f493d9e1210a47064069804616a42d38069127a1e8452c86d30a2e076c342956e94b31e84a09869d098a008c87c840514b21854901801506b529660118a5908e60f6a49ec069098a008c2d2882908fe0a742018405127a296423983ed1df929662d485a7002a26f43a3925d010924f61f686152406005477e406980d247ea14ed55d0da61b3c0f6851680d312a4011829d0da61e84a09869d0d4201a42fb44a980461854239c60f08f90a763d08473025901a62d38e0f0a7224f2011c02300d2495c01180690b0e12a4011806914b21e4466a8d230f9e1e3c14e85ad0b82076410a856314de33242488a568953008c0348a590f22335469184a92406161c00780150b82076c28c8cdd081933562c2817519a7076c2e04cc38bca17a4201851a94b301a401185ad0b56296466187cb1c1e3352661c06924ae008a52cc06900460a742d685ab19e629643718cc30b7e1a142c481dd23f6335a661c29d14b21b8c03480230b5a16ac3e292fa94b301a401185ad0b56348c66185850b7e17043e7821519a6124452c4d2380d2383c0114cf380d2008c3c9925698db062c0134a6f89c213742658e9b0aa23a52034c023095216b42d585a700d233444d089a314de12c46368cc707f2162c2558ce38e46157691884b70bee11342ae4cc7883610d46a24c6d8b4e16b40348a6f0b56334401193f9198e14e457a44b7896e338a537c5a70b5a01a44d085ab19a233745378c6d19c71c84a0e4cdd804610cc25487230c5611f421a8d5d07f201142c5817503c62aca636c5a70b5a01a44d189a10b56334401184a9246217dc537941d0e3a338c6368ccf889a47e2636c5a70b5a14dc6634a6f881a003ca5c8023095212ac90187468a370f6c23c847f08a207ac21fd5630bed01a628d802300d212dc25583ef095210fc2589203088e00541ed84788963106c2138e82887f008c22380690806146c01184b709560fbc21984a909620fe49018015005201442fb8663086a16b42d48d4b1aba34bc6b08dc1087d12c63c080690806146c287802309560fbc25485a708fa109c3a384b1105203b4636865714de196a636cd230b4a31ac3e486550f56021c9184a6f86de31a2258c699052a4f52034c023088e12c4034847d0c5634843a344b18b56169c53740698046111c28d84a9083610d403493891a8a13bc1fc40698046111c2d585a71366146c21984a918da103c0078069240612c44144c6d87de1a8431584071052357407883f9008a4db228dc023088e146a3a3c435084e350228dc5ab0b4e146c011843309520a749db87470aca07944148699096233ac3718edd1a120db49ea474780464d142d585a70a3626cc4da843309520a743cd923108f218ac76e858b19d516f60f181eb1bea159228dc023025a146c3d084738f3611cca1485168a37008c28d81eb23f5146e09680230a2e1e648fd847583ca11d42b2412d8a2a144c0f587a108fd008e096851b025a16a42d380231a22150c5884023804616a42d385ab025a33fc38e8517137a16b466c89bf0b7a1d1c63684550a0931b6027844b24011d1e2d485a70b5604b467f85ad19b2008c38e851703d612a441487810f261a6463695571a1e3b5417c8cb48b7b169c09685a9084e10d401185ab19fe1c7428b816908fa141c6a08041052a022228dc5a90b4e54a2096c5a90b5604b428d8d030f9643f4583853919d1146e2d585a9025a150c583412d8972008c21984a9053a16f4262812d07d61d1c73184031b123b7432b942d0f9e1a640ed82110b7e20a428b8449089611543cc8ea51b46005428d4747a8661c749d545bd8b7a008c28b81db0d0a1f3c3c994330b8207ac28984b909520a742c98747080620a432b8b1388aa11f22dec5ad0b521e443d085bf0d0a07742de88290b2633122dec0230f221a140ed851507d616fc391871d0e4212e4254829d0b2616f24d4d3a907b116f62d4874713523bf225cc7c50b2e16fa096c5ad0b5204b40ed81dd0a3255443d0847f198a337429d8af2825b50cc34287910f261f1428c95550e8d008e09684a90b5a) (ReplayFast.packedGroup 6 0x93c17d82f701fe34fc19a8dd7057a39842ae88cd0fe202d46d083491d521de43b18ee4816b00cc0ce80b48abb3a8c2a98d750a360f541e88e231d0e199c19a8dd7057a39840ef81e7079e442ca3185c91d523a743ac8349052607049a143358c0e3774920424f8aa635d41ea83d11c463a1c751824f0667375c128d241006a2ec4410424f9d46154c6ba851b057a3984128824f1c9909461e883d328e60cd41998e931d5236546d0424f8aba146c15e8e6107aa0f447118e871d46199c1f280e1043e1e7c3cb83d3049e0d2475487790d8e1d8c922823904a22ed2127ce6107aa0f447118e871d46154c6ba94790cce0f94070821f03be079c1e983cf1b420704019811d033a36643f487f30fae233c127867f05f22d322aecea30c060d04754455381c2146c15f8dd704de3a8c1ea83d11c463a1c3338d7b1c15146e28d945907a252ca28dce351ace146c730833b0a36398475183391bae4a4c02d451b87aa0f445f883cf17e61e7c3cb839507320dd46008e311c99143e19d805a896318ac14986130cb61974254c7c90d79129e0f985af03c216d423e4477822611da23ec11314b911de35e8a5c88eb3ba4409800d08be106c75d44738fde051a22fc5b30b6a008a228c28d16ad0a16305828529dd10fe08f84d907db1b1425343b7971208ca1adcecb01ee55921aac71d0a250cde1ea86a30f55074e97986be825b124466440238c56102200ac337004604b400a858706b618542e085bf03b21f2c1aa81cd8da613d43844015804604b419b80150f1216b42d481d3039a1e141db84f9198a171464f86dd0b2e166466f8b6519aa2bca1dbc5ad002a16a419b85c5193e17042df82150f9e296c1818cda86b71f142c485be86ab15843c785be831f063c6364347807e38da19bc12d09520d1c90183f90096044400a833709520d1c901800f081a17949638eef004629741aa86b6868f169c00a85ad0952268c4d085ab19a216a466c802309f212ac1fb855d15661c8c0f18174866f12a42d685a7002a268c4d085ab19a216a466c8023025a331c1fc934909f2338c9fc41d5876e4e52096c0150e8e11f434484b080d34f0c3b54015895200540ea812d00d21e5c3c9878f004616942d393c9088e4aec3b8858b10521c241aa81e501da1f343978347066e34742488a80868f33dc2488a66866f169c0ea8015087e1e3c01186dd0f12074c0e6878506b604ec19b8347109a0e3c568435b8b4e075421f83ed06b510fe5be849113e50fb60a084331b750d6e58c849113c10d563e487c30e110756707812d86b600542d485a707da04b468987c30d62343a096c12d08a223b443088e510860d6c00a878f0b5207340ea85a7087e32d41aa94e8887f00542d485a70fa2343c248845e87db04b4228835b002a008c36e87890b5207543c285a7087e0fb4687445f94ea36dc617443f8f861f44689843f1969114601186dd0f161e14219872c887f1e3c47288e7108623743b48355872a0e741cc8b75192247c4a64830d06aa32021f6c5a90b4e16ac67f812d0e52008c35484910c8629d40768f1514b2183c32b435b802a16a42d587cf06b634042488a6d01da27dc613435b802a1f143e7812d0e5201a43c8802309521c241ad84b108fa100c32b435b89ea13e46698516825b04b400a80230b52169c39a8d10825b01a400a80230b521f2c3e787c51a2a12a4248870914f2043e2c980c7842a1702034c015018e1f2c034810f02590a763b5936f29d104b62d585a9160e16ac2d485431a05043e00a80c70f9e1f2c01186d30bba17943c987910a2e195c0ed81eb0b822c4c41440c780d2008c2d485a716221bd42d485a729c501a601186d3002a1e4c3c7844708f211d44144015804601a4063810f002a1b4c367829d025a16f428b412d804616a42d3812c853b008c00a80c700d216a42d38447025b1bd467840158952043c096835b002a031c03485a50b4e4c7414e435b87de0fb41f588b4853b0f6c661851b246217dc228882903e211dc3d5412d802a043c0638069004616a42d285a7137e33c44de84f109f204b4201847d09520f6c2fb829d0f321e9438e921f2a990a7628b81eb03da20a433887aa802b008c087835b08060a7406385a70b5200544de806919e21bd44df84490e0e17da1adc5a900d2169c063801519e2008c37a80c7021e00542d485a706b60a744de89bf07b611fc0f58449087d0d6e49e8022853b031c00a85a900d2169c67880230dea031c00a835b0b4e16a44de89bf07b60a721adc0230c2a117214ec5a7002a031c2d485531051005608780c700d2008c2d38447268a4e241f786d30956100c4d5829d278e1d4400a845c853b008c34e835b002a11ca087c10f00d2031c2d385ab19d616a467f8023088e4d1427a845c839750dc01c811d2559043e06385ab0b4e01a467585a90b1633fa063c5bf0b26031c03485a90b56383c67440c79c1e16fc06386850b26076c07c8069004616a42d292510d32165c14e8cd708be1c22063c5bf0046031c27c925d08fa3bfc3a340c780d216a492e8e0f14c901a628781cb0e5201a426280230b5216ac2d38cff0b1e031c0878b730da21c2430a844708b91b4636886d3030d043e2d585a71a1613142d2857b1a4a043c34c955d19ae1c22087c5ab0b4e16a467f878903a607346838d0b0dba111c99e9345191e)))) (q (q (ReplayFast.packedGroup 6 0x430a30bcab30d66185a559d18f0d62467a54cd54715320c0417f8a5295332a0c17e8cbc94f3304c6c68c3a94db29a45368bd694eb29d482784e120ad29d627184e522b129b617e8ca894b70c041818bc094b347bca734a43895e141a51acbad05f6283a516c1650a2d27ce83384dd20c126fe27184e1211926f6339838e936708a403283eb007e359214fc2d30cd20964004829e9357355c88649a385a60a7a4a1c8c90b912506081819d016516762ce8508927b1c7428b48f398c2313c17a8ca891db23b417982f1149123b662782fd1459239e473908f04ee430a473c27b04de43ca472c8f711ca0bcc1788a5091cb28d417e8c54916f1b1c18b48b58f861afa458d4ff0a112246067926e909b1a6c06e469d859e028416345a5857e3532094c1290b4905be34e8ae2823705bc08d8850899b133444842a186ea37ec15047e181361f8447144118d321042421c0eb05d91f1e0768f208b7707fc2b685ba8f131f2c92e45958e4e485a278c5950f8a170a260c4f109811b4e2f285dd0cad1306369855109811e16341883325611cf60bd839b035105e62b98178880b1a64202847e8e6b004401f804326b11cb63968a1106062f2a396c2ff06022952388c60704de0b4c35888b08e070b4c92a449f89ce4e0a1dcceaf00b507562f584c081971e2458f873507721e2458f81d5128a2504075884d253a032c57582ff155a2b0438193d681971c4407582eb05321cb43c48b1f03aa25144a0929d0ef21dfc575873d0e961d242b382ff15ba2c545568ac102fe127c11d82cf015a032c54c92e90f0a357a396c789163e1cb40ea43b98f122c7c0ea83b90e5b1f1c575830305fe2794556928315810ee60ea87450f122c7c38883d5108627941818aeb15820ee41ef872d0ef1210e38880eb05da091c1ea81d50e8a17742f287890cae210c3bc884d83aa0ef4560484399965572401c5b327311e269d281d48f0b200c402475f8bca177432e472d83c255720eacb230ebe2c6c0ea8aeb0f12279417e8ac1155a210c54c8579073a213407b8af909121e1499b88af100e08e439680ad0591213638882eb091e1e12421c1d515d61e244f282fd155a2b04409c0d729d91e263c48a9901d64b3a3c4c8130f122c7a409cb2303aa2bac1ce875f163615e438880eb05d60a643d98ac126ca1e1456e86b1216d1fbe1ce88be8f132c8c0ea8aeb073a1d7c58d85790e2203ac17582991c3a1ecc56093650f0a2b743a0937902f64f04427884b101621544798d5f24c21dac01984e50e5e153458a848126162be20eac1d5003e27920eacb230ebe2c6c560937d15ba1e2445688af1096201c0ea8a990af20e6c0bd93791ada0a6405683b105951e26560875f16361c443c481d515311e2659185792532235458f41d583aa2c7c1b4830115591d7e3f789e50e221d7c3a38b1e8ebf0c0c57593cd15811d1e3e786bc819303ac1768dbd24ca032469347118e222bac3a3875e8e231a6c58f87890e222c6c3f7c78b15811d7e34d8b1f0e222c6c3af8aeb15821e243c5c0eb13ed1e2618189e48ed353cc521475f8e224a8458d474787622b02388c7110e8e2c8a388c69b163e1cd434d8b1f0e222ab417f801f15d51c4634d8b1f0d4a2be424382b50ed22a643c2875f266e22dc43088af11ba201c45681ff0f7616b434382d11286096c56a871115ba4df421e8aea8e23212c2bc874102f64de41cd94412872498494887110e2a20da3c2c2990546249c56e4769856a1a6c58f8793244a2bac18182ff13ca2ab406594ec8e8f1a6c58f82e50e6b2794181830115d60da4556420f847224c20eac20f03a91cbe362811f28cd062e0c584b30abd1cb66af8d9f15ba2c54383c3a724451bc607082751a591b460f1838e8d3b1a7455c83b10da24a8457f46d18e52501a367c74f29691a8e1d8939e8d3b0dac58143bf8b420efa159c2b3014a52da2b0c6070ac1196630082308b7b195435d45a58f320e3a2c7ce3903e9162630285ff0c1247822b0c035246515762f185db0cb1154e2f185db0cad0bbe11482ee8a3716647d6450f87aa1f3c34d87aa85271e6c1c7424981c20f441ea851b049238d46b385531aea2d8c726850f052634fc13a855d058639841ba8291173d143e2a98b631c9a35d41248d671c6a146c75183d10f521e5c1ea8e9d0d721ab462383751cc20b0c28742938526157628d8249058e154c28742938aba154c5b18e4d1aea09246b38e350a360f441ea82c3052639841ba8b9e8abb154c5b18e4d1aea09246b38e350a363a8c070879f07a21e5c1ea826f1bae0b0c730834106ea3aa43bc87631895154e124851b015a0cce6a182c8849f03fc05842498a363a8c3cf879707aa154c124824f0666375c15e8e610aba0d2475487790ec608e45d743338aa635d419980ff1a7e093c12483d507a2388c7438ea30cce0384920833510321ab441292151d3a21c42218e8108d21a22199c24f0aa635d41ea83d11c463a1c28d8ea30ac2398415e83328ac3093c12485530a360e54167833f0abb0e541e881df03ce0f541e781c1047254ca127c2490aa635d428d8ea301c21e7c3cb81df03ce0f541378dd7057a0cfc7308da103820d040ce8ea90ef21d8c5a5424981c21ea43cb83d3079e093c17882f504921af463d424f87aa0f447118e871d46154c6ba94790cce146c3cf8797079e) (ReplayFast.packedGroup 6 0x1d0449f897703fa1ef41e385790af6260c4be8e0f0dfe25ec4c385ad0d1621cc4b9870f117a215c21e4873927e25dc1e3822b044e16544bf870d117a215c35a43ad8ae621ca0c2c22b04520eb40c24945877a3db2166c2250452035c166493f86d624bc2a189868bdb06442f643ab845608a41d592f88ed3005c3b449398c5a0a3496c4887871e0e2c3398d4c90bb221c42e8427082a3ea249bc0170e9e1d4cab4488790ba3e6420d8f9c90bb108c21a842f22fd15c62b8857b0aee344a2f8cff722ce067c82845ed845608a43aa83928bcf15e43b645df91ca2eaa1f7ca6d14b62c4450343eb95c62baa1f4c0cf186d0df616093de862b161c3ab41ab8b5a06aa16ec39b25f906ae34982dc82d7035c583401787d60fbc0b58017282614543c881db0b8624fa012c7cb0b85005e0b585f10bbe17b42f381ab062a24e44da801728420df44dd853b134d005e0b583e907de005c6d98500802f0c544a585ed0bce177c2f8893902d600941f4801707de269c0ac814123ce4184263905e862b05ac42e8315126d2176296852b128906ae2f885df0bda179c29289b082d705ac292816b10ba2b5a0b5c16b0b2621744c989b482d705ac4e385f10bbe17b42f3888703562b644d34887910e14dc42e89ba82d705ac4d64b51886646025a6c26f1ecd271e2c989378a5a147c49b485d927e21742c98b4d126d21760d58593169a217249fc1ab127e14fc2a189c6927f06ac49f853d12892d3629c81ab0a6e251256cc53912712b5e2f885df0bda179c4d84ad38f9a4c42557d171099245624d8c53f1271264e296893e910f26c42a18936834f07f40be81a690e71cfc3da876a90bb150c4d8483983d21eaa418c60d171520b61b98316905753ec4654185830a0e2a40bc7290cb91f1e2ff86ad10651eb610e86070cce205c91d47278c1a264a364c02f0c0e377411946918f321de2281c7050efd1256056873c87930f24234c53f10f10df61f483ef02aa140a18ac3e907de1bfc28043098d224cda101d01f01fe3f320d5c71d282505ae2988539127d048e8fe93ce80e706ac364816b16ba0f54a5491fd0e4e01cc9df87ab0f92143ca048ad30a7e032a039c073035605ac35d9559263e01945c9846680e72d340d5816b0d920d6c992829923fa2d741a6956508d24d8c12395590d520b4403280730ace022c07c87470f8e1aec95f86bd274a23540448b93087618ec98f887325ee183c10187ad00520b3c2fc83952616168c262831506fa0a0491d8819103a045c41e830907b2217c42b885910aa212c46e812310564a3456c8495192520aea028b50892b4a342a08c9086fb080c415882d1062212c46e885d07b20c2441c81170246322456b854119090c5618a8203050220c442e83d9155e32ea18ad23b1c02208440f881d110e234446485c92322468c24a853d0ddd048e3a0837d07021dac0918314969b05ac5ae86bd035605acaac87cf1ee52c6e58d8be90a6e2f5258dc53d0a622f62404d37910121ad20b5c16b03561a249e7932106ca197a557c53f15d9130629f8aae82d713040b5496586062f122e3d3cf1dde0bb2260c0650b8d05ae364816b035655948fe808b00ca2e4c34b92dd21ca4f2a0b5c6c9276a47f40b587270a2e5594045806517264cd40448045259206ac99186310c6e0d6c089820d10524d0423384c10b46186c60692e691cf0d948fe46c9835601949e78eef05da03ac04541ab8356022a258cba905ee2f120e9cb4d17cd06ae0d586c91b6e06ac36481d300ca022402184b111ce3b2c3519397156216dc4868481091a150c57b47d386320d7a364c6c90357074c473949311ce0ad40e984b11d961f4c9b881ab05ea14f45ff47d38d762c6a393c6330e4e34820e9c0650112010ca9f8b930962239c76583eb16e61f4c5be840d0bb217945c481d312ca2fd45fe84831561259617a896497130ad45fd82f105ea303c9b88c3496fb03b499a811304264d523e9cb7300ca2e4c3e99335172d1f4e5b98b9700ca10342f186330bca176447382b52a7e12c476594a907d6074c58d83cf0fa61eac95093f307461d5ca898c2296e72dcc36441d38f9e074a5b9c8e7279a3dcc47393cd16e60bd4351911516312dce47386c9279a1cd6638854315951b26032808900862e4c4738ecb0d92519499a93fc8d930dc439393e3059d12c647380650cbe55845ae84b10d7a1f3c3e88b9301121cd4a4d86c905e22b4c5ff4b658af207fc97643878ce60e1c15d48e796ca0dac4734b658f921af45aec6992a75239e032835316ba042c044804311ce507c2ed873491cf019476588e68e6b546c39a48e78f1202240228043256e2df45b9842711cd2d76765806516ba044c07686890f12044c0768b65256e2df6044804315622dce29f952496cb4adc2408c7d091a316c1788d7896bb033c1a94b5792ae253c17c895096a72ebc5f782f917952d3650582fb17512c6e58d83529647254448882f7129d2c7e54f82fb13992c6e1108b15856a210a571cae306020bfc4eb4b13950a0bf465f4b1185fe2922584c2fd196d2c1e1dd81c895d72bac5554b038aa2168a57fcc8715fe2d4c1ce8c9895ff0e5c5ae4af9837a3eb2419d2391066238a579c7cb25c12bae4f182fd15d12b8e4e68aa106062aaa56ec16512790c6e71183a706352b5638e94dc9567542c86f90c50bf6)) (q (ReplayFast.packedGroup 6 0x15cc33c408784a60b6c043848504a6036c17b899084a7247c188892305b62444129848112410c4616d84910906247a184c4ab0a290b6e16d86a90612244c3b6835086130b6c17d80da85b70b6c4228309030a0c441d88185074e263a184c8450612036c17b895c86130b6c0c283a312b50b6e16d837b0bc2036c0c2884505ee22fc18483b1132922fe0c283b112910c2616d81850762036c42282f705b6086c484894506122672422c2db06f617840c289210eda21141de8928908b24744878185072a22fa3b6c3d710890b6e2f0876d1226036c17b895f12ba0dbc16d437b830a036c1bd898305ee0eec4ae4983830a0eec48945e1830a17841a883b112c5260615a86bc827f04fc59182f1123917862f082531223244406d876d05e221122f0c5e104a7094c3a345e1810e04fe06d82d105e62c8a043c18507620dac1b480870bc204fc4a6497f80da3b7a4bec183038525ee0558675056d1ade3c7879b126e1ada4bbc24725aa18b4665497581ea009a4b9c0cd297d19e60be930d0cf21ad24b7cecb0f0255922f4d44f046117862f485e10cb925a62f4862d0c5601c401349598e921de218dc5850b86076c0ba42598c5e553a0cdc82504b21f5c168819a802f005c18d4953802e4f4a1a3c017068d254600b9230929f005c752418f802e063a4a5c0172a91053600b814c8307005c0c14947802e513238dc0170e3524fe00b955a926b005cab44933802e3102497c01729a10f6e00b83da8303005c0c0492b802e3c42152c0170549246e00b94229233005c9eb4915802e4ae205dc0170175241e00b92f291f3005c92648f7802e4a2a43cc01723fd21ce00b920090c7005c8fb4027802e009a2fbc0170bed21863b085c890931b1ca284847823a1b1c6224845830a0ec448e43b5876a25ba41ccec11eb90eb61d68460906f079c41c434f869e2d5a3efc3af258512de2f284b68f7f00f471e471991ee2e8221ec0a108790fee38c83fa8f7b1c841fd47838f9643f2378ce490de1101607a8404893f182424f450f8b5e143a3b6cea101b50df6050837c802b00546d5476b802a3a3a38ac0151aa11a7e00a8eec8d0f005477345ef802a386a2f6c0151bcd16f600a8d7c8a9300547794493802a3b32245c0151dc1121e00a8ef688e3005475a446f802e0b4406d930687970f2c9de4469806a346a21ed4df29890fee2f2942687b316ac42443b389ca42521d6c4670b22114a1bdc3b303090de61d9895c86af181433d435181b60d4417b82fb132d0d4649a80da81db03b4414434f81b60bc417a899686230bdc06d42ef8b2e1dfa16dc92b0a8225a2166c36912b906167b681850be617842f785e910f20db42a1896884170054735417f8e1e05741e685a902fe075c9de884705b60d5a0c2c225030a08a4163928901b506167b692a1030a17cc2f085ef0bd211a20c2cf6d12bd04fe11282271e9d036e09f818501b6504418882ef091210f449140db830a0f6409f83510456089c1149411287a4a1417389110f421a1c3cd892301b6079434f839306d21eec489891d0416246c48c85a7059a0d3c1de8929117e0eec487434f879608ac11382292242441c1a790e8859b0e5416683ac86a30d441ec813f044e08a4a1e82e70f2607741bc895107be0ec44a64379830a0d441b4836d126615044cc4351830a04fc181822504520bbc21e8351072a0b1c4b1435181be08241138229287a0b9c3d086870f3607940f5869f131a1efc1e38863213e217c2b3887f08e211bc1fd843b0a32158c4dc89c10e2e05842a442ef85de089c1149285134906160c2813f07b2254c21e89c328222484181836913290d3e1bc837b069e0d44969443d844e08a494243d9827e089c1149285027e0bbca0883d9087a0c444918489134910f62f085e904da0894113865b15610f6609f9411030a270c18089208623061409f82ef07b20c4449043d9830a04fc1778493091626821d6c91d12360e5c4874311890e247a187c6e322d90bbe07b86a505dd061609f943d044e08a417381dd142904fe4ac822504520b1c09f83bd131504fe1ca876b128e24fc4bb83a712ea05ec09f89830af2533c05681851ad904fe09f94cf0e8e033c48a893f12ee0bf44a782538b7a21320c2c80710b2218a09fc185027e094ca86894684a704fc1878975030a24fc4bb89850f7a08ac11281fd02f60e5c1de834b02760f6442f880b04a50c3e1158229075e4be209fc98b127e25dc3b58947073a07f40c2822b044a10f442f880b027e0d2c09d830f12ea17b44c08573034d0c3e49f8977073a07f40bd8253834a02b43c1413f93161dac4a38185130a0e9c4ba833b125e08ac113813f12e616541b2897f0a5e261a09fc93f12ee07f421e885710964de41bf874102f6216446e885f1016216c422839d0f7a241c10d830f062205741d6813f10c206a43b692610126495441b88350e2a1f7c129835690c324fc4bb87bd0ace15e42b989831302383c4bd85ad0d160c0ca2089150e1e35ac4c343ad927e25dc0fe843d10be202c1ce817b267225f497f85670ae6260428284ab0a5a25fa0c2c93f12ee25144c583ad073a0e644a3818512e90eb61d689470ed70eec16643ad928a262c36e893f12ee1dac4c0886107591dae49f8977130a25144c586dd0f7a17b44ba874110e61dac430c8f910c21ad2439c5ed12ea) (q (ReplayFast.packedGroup 6 0x149c4f241bf819a035c84c414384f21b22069c0d30ace16cc2da8143048e4b5c28081bf001a3adc2f084351a6917866ac85e10a12183c39b81528bc30a241fb948c8a0314040a1879501a61bfc3d1873b06ca24e40f445b18c5a196a0a1c4bd001a050c39b85018b5e16cc9fe44bd88660ed621084391b2507be2b58b2e83d3108c20d8d528287050c2d985b5097a07a40118ec883d312f40f481ef0f2a1e742b387770286034c262860b0a0216c422f8da71d8a52643b08eb90d8a0ed437288d711b6485444588c90bc23ac42a3844500160fb22f0caf111fe38ea2d8c5b30b6a008c7424501897a050c2d985b50a021d840118ec48a0307a430580d3098a3d8c43488d107e212f40a1856709fa14042d985b5294e008c72844fd8c1652ba25ec4bd08363bd225ec7950f3a159c3bb84fd0ec216bc2d984bd0ad3342c29f8b0e897b16bc2da852507fa33921dac53d0b5e16cc2958d0a83d307bc3ca879d0ace1ddc0a181e90b6616c46ff8dcb1bf2363c3b083b508be377c20a8ddb293237b42f0850b1a090ed66ff8df90ec20ed430184bd294a377a25ec66b043e15a20f7c1e9097a37fc6e58df90c06087c3b0866b03de19e46f194a51bbe15a61f185688cf337fc0f7821f1bf21db433c41ef8d8a1b1c0f78dec8edb16cc2da861d0c4a10246ef467987ca19ac6ff860311723862335c6670cd2378c5788dce897b12f4303860b1e4512f60a184bd08be3b2427ec41b1df112f609d80d30ace12f424b8504897b00e425e8e211c5a529c70286c709fa241225ec26f097913f664588e0897b034c01c84c50466207c40e88d1119213f43b084bd023a1b1ca298571a91e1baa27ec0d3098a1bb42e986c70d0612f62d985b11cb651d4780449b8462207c40e88d1119211f637685d322150ed636186c5113e37b20f7d4a71ba1050e33581e9093600342b3879d0f2a16bc2d8949102861ddc0f78ef50d5a1d8461e8d1d1a2e035c2b68b8283df16bc2da8a5d0d6607ba0a1d491001a0ed413b84bd028607cc2d781e10b6a11f46f444bd83e616bc0f085b508fa35fa0a1c00d01a613140a18035033e08dc41089c90fe2510a24dc00d076a37fc13d94910936362c0a1819f039e040c77c449b8b5e16d477c8a5d2a1207be06780cd093507a60f48291051e0d04006949103de07cc2d781e10b6a045452e8d5283df159c3ce81f30f2a16bc0f085b5022a1ddc52e8ef91dea1d843568a8500ee2c820f4c3410f2a159c0f4833f097a034c0f787a30a0a1ceca5393e483d312f406985670b5e07840f485b1067e0d0419c83290cf207142b887291526117c2b3879d03d20e3c0f081c50b5e13f43b685b91cfd1db63ce81e9071e159c0f081c50eda38247258e651cce39e410f86c707c6189430187612a011db62d785b98a7e2b422b4c625248913f63ce81e9071e034c26285af08762bc427e85690c061d8437788db119232547198e3f0b722b422b8c7a303de0ca41af84bd06e115a63ce81e9071e16bc2d88e791cb61f6c72244fd8f3a07a41c785670b5e16c472f8e7f09fa26bc69544bd8f2a078419c83de89131cdc32f4257801e2212069c25701a616bc2d986fb1c2d095e3ca879d0ace1ddc069c0d30912095c69b44898b5e16c42b884890ad215bc5c044898b6216bc2b88b7b0aea2dd212bc0d30b5e16c412b8b6b16d9095e2d785b10af215cc67840d381a60cf424440d389120ce419387750ace07a40f0876d0386034c3ca87a30e521cec12b8d8f1b8e182c26e88450dd6237c4358f6328b6369212bc7950f461cec394819509be12f445f8dff007205243fe88691212095c75649098f2a1e8c39d856703d207843b681c301a6516a45fc4bd09be065442288bf0292483401d80391a6251146ed48bfa556237c37589b70c1637e225ec5b30b62046425e8b16908b1b0c36286c72582395a3bac5af0b66385a3b6c33b0913159c0f081e90b62071c06b876d09121264612856b183912662ba8569186512260f4856703c2071c06b84890b5e16cc2d88c29185e126460f44898912159c0f081e9038a51f477144898eda159c0f081e9038a51f4a1285af09121dd47368909108a22fc67d49098b5e16c468988bf8eca0d0c78348458b5e16d42b7877b99ca1214540477583d2159ca12876d091216bc2d985b10b6a1dec66c877519a11dee3b681e90ace509424485af0ef61214533477b89121dec2d785b10b6a15bc78e477b8b5e16cc2d88d0b1a26126467d44898b6a1dec2b4856b199a1224535477b8b6216d43bd848919d91dee532857514f51db62b3879d0f2a1df233cc79d0f2a1dea2f0cde30a8e37b21dac5fd0c0237fa1d1d42b151a0e64547437b80224aba1bcc7c3125e1af21a8c351158e150463143518a6614d4567431185ee0bf45d4430b9d96492a16dc6270c2253542068c0d06150b3636386030ec619a437688d72426045c150421b85224aa209fc60909ce1d84a4f88ee810f021c06d82f3010e09b44884087830a021c09f8929077a244a09fc08701b60bdc09f818507620ef44ce413f830a0ed44ae4087827e036c16d82f7059a036c16d82f706220bec043818504360ec41d38351121225244c786990e8e26542479384862306141dd837903090b6e043818512260ec41a8869928761d1c492853d124104fe4a681850762036c168813e84a7) (ReplayFast.packedGroup 6 0x257e51982f1149d0abe14a82af0115158e92c8485182d0ade50d8a1e855f114414a93fb00c2017c1578113042636f436086890f564ff415b835289871cdc32e83710c52528a157c29527f61a2403087ab0036090c09d94450c22116c22b810b12be197c32d93690e6e1cc439c85e50a0a0abc26185b50f3e158a4afc45b052a1a249fd80610f56257c9fe87c91301265e2f18d9c932b0ad417687472131264e35885c89323182c9c3498f833e181c0e7498da49e08ca121c2950485262e16c867a930f493c430497f820606c601a81b1123923ae35888ea92b71954497c78314b924a64398514923b00d46cc46cb8e3a50722b8c6670669093635785f68487022c365824327f60074a22805f00c61b04308824d09fe0dac1a987c90ae21af2126c65d0cbe0ad431488d50499090e121845b018e4fec34480610f564ff49fd806300be1b04365824308b61ce4398873702160adc9b48353055e0f3c2da42b78e722602121d3fb00be018c36086cb056e1a2403087ab1b7a044c10993fd288a077c8f4801d03020d4c37f84c5056a090a2b8c4f7065624aa121c7c90d5e24d436186110e36192c39486eb0ae224a41e1892f0486106c8564243806a090c137945121d90936195824d06e11b2e9fd82b700be018c3608019019e36a44fb92dd0d96253430882e512221974ab086270d7a1e3c47b49118f921af43cd869511ef063419c93e085cb0b946ce87c90d5d1b2e9fd868900c21eac9fd805f13ee23dc15b46af8d2a1af2172d5611b390ade9fd805f00c61b04030801d00321a24022808b0d9640cc172902904de244483486af170e55441699561056e40ea488d06913ee256caa8897e85cb41a4312821f07c651142628045255236a44fb895b0e521bfc83d82e509de115483c907320da180c3628d4e85cb41d4172891d20f21d843018b5312220bfc17a8c58923b1aa448e907892b7184432e86292a1d0b961728e8929a6197a365c33f288a13ec06393fb003a060427f833b0efe1a249fd80610f564ff41b5895b0ad315a42968525152a2c741ce8ae68ad31b2c4c3839d0ad1261e572853f195d1b2e3658a90930b24ac35e46c18d824da4176498385ee2e9a4bfc97f17ba14fc553497f8a4a25fa4afc0c70115256e4ad868927f601843d5895e92ff0ff45e7495fa7f6018c344895f0a5a149457a8aa907fa43da4afd3fb27fa018c02f895f17ba0dac65782ff1a0e1b041788c6692bf14fc5488b0f0af2427c1b58ae492b74feca22801d0302022a4a6cc7d256e0bc417f848118b525264a6895f12b6402480989492029257e83c906d129241ea4adc11f033a25124a6d15f22da45ac4a4c6c500092516019920b016524968e4907f203224948b7492f88363fd2492c19d124924a6568853f0a4a0e8c587492596d224942418b66924b2c642968d068ab719c422942af83ce4fec030805f0d1251143d58505055e156c41b49238ece17223c2c6690f09248686c90d50ece42c23bdc77b091e298a415c6030ec220ac430438987120aea48fc66707ca180c362924724792476301891092274cec26149118ec2218416c86ee8dd70f4449b84bc800b199c1f286030dd6235c46f88db11721fc44648005043e442c6cc8fe8921f02542d94473806611cc6cc4909a1aa067c7f2418d864e0ca41674189831a062401348938c2223fc022889291ff1a649ea47abaac655443d548f791ee1204551852d179923de55488e18a5a2f7245fd4c3090a123c5e7424f8056093a44fc5c10b7e076ca1848939e0a54c2442c885091a120c5058f05179d22165f38a0d09023c145e84845881212dc57747fda5ce11823edc4ab199d1eae308865c8f4f09e413d8fd0894f15ec253406b80d6019c0fa47a38f461e9c84084e720bd1e9e26784d120cd1e8e64b90868f3b029c0fa479585c6503a3bbd5450e111dd63038230801b00344bf4259801a09622c7c00d0b1d0ace00682b2866f003419b476d801a371238fc00d2abd0276006809c8dab003436a46c9801a557233cc00d0e3d19ae00692428263003409845e1801a4c9a2dac00d25b516be00692868ae3003447b4529801a496a28ec00d243112f600687aa83eb00340fa4181841a0602253c7af26bd11d60fe839713524bfa22fc2f105e6292a157c00d0daa0aba1ffc3ff08be2f542948bd288bf14d4a9143ff954a2a9c28e8aa8876b00344bf840c84fb1ac40a140b18016000c05841e98f96555a069c2d103c10036069842701a6105433584bd00190786031828d26a5034e3d387950d7a034c23a81e103d2116c25341e983c2034c23a845507fe3be477a8ecf0c06199c0f4827d1dc507a61ff81e11df21b14069847508b635fc0f494a91d6e142c26583b5001a511427d8dad023e00cc22f84a484fb07a4a548eb707c6034c23a8d91294e13bc6d688451caa5114111800d04fa4a94a004477a49e48f20f9c377046d07863d387950d7a3a4475386b11d2216d40f494a91d0a078474585af14ba11ac5458c1883c315c474887a703e61e542d781e10b6a11da2d9d319006a0dda1ffc5af0b664ff439b85e107fe00322f0c0d308ea17840f4457181a6116423a41e98cf207a400684331aa5117e08f86c5098a224c445880111ae15c40a341e988be07a46a346798872108c21a800d0cd7117c75b45e189f25122280c9e113ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e5a78b7107322d6a5ffc1df03812a0e15a836506d624e4541822097f7554454e4a8390860d4a51aca8314692fb65f682f5060228e25f6ca8505e631d2541ca8305ea0c0451b4a8398e60bcc5414a35946a2fb25fcc91505d92fd6322864317912d1e9e882f1168d2d0e9e882f516852f768d084eb23312f3e18c838f0f321f4a5e6d2270db20c2a5dec01325bd2ed60398b50976354f4a6c4ba1803a022a25fc4c5097d2e2619e82ce95ab0ec41b84a6d803a0ad453649b583b6070224ec5b7093921162f288448dd71f24375476992d626d21d5c3ab0ed1254ea1e89529233271448c48f9938a23e23a7c74f17411f6e15f8bf88ea31d443ed489391260012537c16515a91a8e3518086938b5044043417f8e8605fa3d9c1f914dd1cbe4e2950e83570f340d544d989b21cba3b6c0190ed9179e3d985e6906718144194ad787364f02499c185126527ce26d8ad6939327244f94af1803a021c5784ad789c22b5a4d0c8ed1341281e5c482ce8ffb17ac3fe49a19782281c17b8ba48953118422983c98b16119a00ec6bb095200743e7921f0792001406783c9003a50d43e7921f0e8e36f40738a8b0b0e3c2a00ec9a106ca007258ecfbb04f243524d0c9a109511c96392865c93432ec400e8b1d134201cc714438385920e0c15d4a6389a6298c8cb4bb18792033c5d8438385920e0c1674bb1831a0f2214ec7af05391b5636a8516934f0ef44d34bab875e0aea099c13303e92e2e5c58248974f36649ce923c96970e9c7114b4196962d0238fd3fd2a1e1e9438f4b29974e2ca25a5c2f1073a0e5c6254b4185e22d041cc8b4a974f4d0c1ce839717792ca659a8b2916552e8618e838c972f51b44834b8b885e34ea573cae70a5a32ba5c4c3a7170f388c2304b7ba81e006465c4b7590e6145a578c90715e1007600e89a18d760a542544947928e4baa26bc4d7134246543d146a38792033ca67401d879200743518370803b0f2400e94cc895353341e4401da7ee1aec49c930309521e6c34a83c9019e007496e818d27c12dce963868926cd1c8e39184bc95d70f340ae817b16f61c3c3a081aa95871a6ca934abd95d63dac1378f5a87930f245b9488d95862ad21e4d42f153a1edc37f888d0c96193c3e486af243e0fec1e44a9d96ea2a7455e47b78f6e14c429c8abc953b2dd454e477d8f8622d43cd877c96fb052c0a8802696f71ee43da8c3e95872b0c1ce8a8896eb149429f8aba96e750bc5ca4b2f96e610d45974b739f1a2db6211915a83e700d40f947ad80824b240ac459587ca1eb2185c30b0b292dae2b78c2e96d3555c27a893c96cf063c2af458fa82e2cb22bbc1830b1d12fe25f92208a3b14740ac45758aee15d459a4b51a34e4c1420d8b508e3f1c7cab185f696bb00ec7ea42458bb2178c9ee824496af21e41b847098bb2179438448d391a62d5c8d884371f5d2d5e20e841f1f9d2d4e59190c908463d62597c41b1f1129fe1e1832714fd2c8e21a841b1ead2c769fe94d92aca165258bc019258d09860ab814f04c2009a588c3a315352b8e0858ae2961f50740f588288d0307ac34082ec9553500c5544b079436119a581c58726c12bd623084670b0e2bba40ac4ed10292bc633b85f695d709e413a909295972b2ca7b8c708e4b4bdc3924ae3821214744314ad98c12183465090e295af2724843435186a2317c565853b18e12ac636486d50a0d2a8e193833b0271127624e85790ad62dda54ac62b2ac52a460a78026951b2a347d284271f7d2a36217843523210e161c282b28e371c6c39d4a818a4a2b9253fc75527d529ee1b49098938f00644e34a6da6e227ea134c44b1051019e1ea82e905d6019c13448038032200a535c32706bd299e2f292cc8cf31f0433c49778d360b4406d83d50f921c6c25e426992ee09a2532c21906e20d740fa4a6389d21e8a4d0c7a309da135a401c00f13411c8e40187230bed296e4a890bb0842430a4a8c42d082a432a496c951125928be2a88aee94372c0c23049c989c6139426f919c8a0329fc28049c7804205b24e1c13908dd0e161c281f480eb010c122807512a60bb400d9316938352ec1764949929227047c484131f0d270620f842b229926ee0ef81f1022926e69a48138936f52840a449b590e633824d7c9af1f2626d47c649af935e457420f9168935f26bc4dac41d086e3e224d8d1691f1a26be212915a935b07749c849a9811a0ba24d3c6fb134b1f043bc49a18036252a4cecedb0902291a0e2c1e503ba07124cbc4571051253613d82791f2525268ad8f8d0832453a492c0452719244621b8f948427084c08948f780ca266a3d5c12b004d01a60be873f00d11b3e02f92e48d8347342b1c6ad239d0b5616a9436856f158c15b45578186118c05582c887d301841f4808488a31e443d086bc85cb00cc95587f128ed0abe8f682438a5628ba002c29527f6017c1578eff019e114436080190c22265c002401d86720b92002c61108a20a549fd80611dfe017c1578da90986033c96e89f7288a00740c080f90d121eac3608019048604ec26282cf0596155c23184ef000a178cab089110cb50016167832905960aec47b86cf0f321e3c3cd85f706be1af430e83710e5225344a491b5227224948e586c7000925364a688848aaf033c22a8aef0cea14142ab88f6932f0ce417289970cb526663b3876523ad) (ReplayFast.packedGroup 6 0x2aba5e4ce4129d12f0e19586fc8fbf1f2c38d43ab87561f7a5dac03100763ce20d7c72b0dcd03460d78256817f02fc068802696ab2d547654bb1a76a489c07140f588f611e407a950495ff2bfc594872d060227ba5d6d3232aca23e4a9a82e696ab0d8c071425b84b60a5a4e1c2e703ca07ac4e1435196aa4ecc17c8350836f06dc5d6842d08723e725d6c1b7231e10bc7de4ba18a8614ac4ee4b979f4e10dc8d04b93891e1234506497581e225d25b0d40d23a918e63c9863896bb2c7c28b41b7886a109c2198fa2835f06dc0d781f4969f42f487882711f39132627084c91e0521e643c835e968f067480d458f8b1e2f52190cbeb17b62f1209ad4550db20c82054c13501512d0e01b8fe4963f1e643d087a50e452c562bd8b308eab51cc3aa86d8926700340fa83b501e2009a3e1c7c312661af23ced0a70b910296052879c94c7119c5318460870b284c1c2435789ce1d841ab477d8b2e1df2588c07715412c1e3348ab286af0d5c4774af7803a021c5cb4aed940627a41ce8a1095cf00dc7614adf8cd23b0a259c4b3030d2b460fd89e0841308240ff89ca86af48d41ab4ac18ae634420f7c57903dd2a06573853f150128b6192947314592aee3e790fc8483090430d4a9f953e27324c1c7832405253e4c18bc28dab2a542fb894f0da92ace3038ddd24752aa65e98aa50a5e2f621c8c2ab07212a7e55082f7153d2a9e5e482f717592a4606a80528dd3492c3744a838c22512a4c3c607130e08ca533d52d0045298e22385a29057134441548fb95a20e8c2a085f487470e8c5888aed072e2b7a2fac8fb0be929863e7931494b7198c705466b8cd617da4f9c59f02aa1422470caa90a7e2382377c6110b611ba698d85188b971bbc2e586e89393055c54849b5a3fa4c6caa84635a44e47f428985150c6a4c6a4a8c611283d17d62fa8c89073633024a5c6fb29b6269a49cc9f31391155623384610aaa156a45bc8b7169e32b41cd8c828953109c8f943ad875a12a247ac19f05c923ce27690da916f2d3c1ce8397191922c61d392ca912709cc11847fd877a53f23e9c5231a191e8e29d8aa68da3431c26590be8cef138426591508beb23ec5b0431986321b443e941b983c626d20d9c1b9036607d2014c08b003a19dc1e785f500511c7e61a8481183117d65c980cf0be919de014808b019e19dc1b587a28cef00a43fe8bb10cee116c47a46778052022c06780290116042c5c9806100ca042401f93f72a7e115c6358c5d07ea1e443cc87a1003e1c7c1ef83850ced0c26635830927f91ff60458029019e1e8e0458029172600742fa4671803a2c541a941338f4a1e5c39d412f825e04ca28fd15722b21d848a944d789ae1e8c2758a62882b14e428f8aa6870f10541c3466d8cda30b4560466d8a56150c55d455d8cda19c42d7855c8feb2c7c555434f9ea20d3c5ee4453945e0b220eac1d508a51996a788af709022c622fac2b510060d4a209c41320d514960958a60882b191c5fa8cbc870f2fd45e3434f9ea23b5c27491dc8427459c807819d20e9048e091880e83332d1c5a182ff27a1041e2f185db0ff901d63b381a32aa501762908b0a80870ec4167402984260dac0148341067a0cb416782b5020e2e8403985f48053084c1b58ba10052010419d833f059e0ad402e402980e6084c1b58ba1005213140218893008a4a5c9fb92c928d60fe4a4689530bb636741a94043805213145d0821306d60d3c039922100ea022c9fb92c9176a1cc40cc804304824f9c533865a83334884262869729d606621bdc4bd10860e1a0ccc789160d065e1808c1680eb01cc1098ba115062d42014cba104260dac1a780730052010c03a8893252e0dec964854b123601846de955117424fdc964894b032d01d601480431742084c1b5834f00e6022c964854b291a0184aa8807504822d44a90865b10861794458808991e6547a03ac07506a500a65d0821306d60d3c03980291126011494b837b27ee4b24044891b12960184aa88dbd032f4adc292853f15022c2c17f8aa6820f2e84022805d86a6200c044402980e6084c1b287291742022c9fb92c901f200a40c682cf05920e5414c89511272041c02e8197185e48140198fe2832f380401b8b5c80bb328407c841514b6423c9028fe31baa42ec86390a11bb2087c02e811d128a065c1f186250d8e511c0cc88d711be045c3eb88b92556506c45b80910cca051c0ae87f50701296e91d881f11a2296c8c2841b2325296ea239127083644a220ace0111de21a44688a5b288e10548514a5b882a433a083ca5b218a468c89681071091296e7008415219925465598c2912a2296c6138c2f806a00e47ec4c27984e4bd491d402980e60dac39482b515060d4c4a58ab3005230a44a88a5b2476208497a87f1184e418c7ff80b1064e37348aa49519c022542614d2671c0238aa613d0c3225621248d04b47968e2d7a2fac2b506a6088440784610bea4cca36dc7a10f361b6c1ed4c1d833a0b92254c4670952286a2fac5f50dfa2bba5c3c3a7170e0b22109c213176301cc5d0865f16a1084e022808b2a7e4b2448d8dbd04262ec41b84a07940e0b22517c461145e119a581cb0308cd0bae0f282ea97b70e645dc43218e9e0c841c54b2d97822f6c1ce8b2c977b18040e7434f938a0d3a1bdc37b177a252c2ef4c1785fe293a5adc09503e5)) (q (ReplayFast.packedGroup 6 0x10768a49141083a10a48988925225d29fe14780cc944719c44fd47238e4609624f5c74107362d923b8c51727f91dbe04a937b273a4e3a364c23900511a463c886908b43079c5ff43c1878227ac06b950d06921682335c7710ede1b2433549eb81ae36fa25dd0f9097526f6a30939d192926de7c18f770ec63e124aed3cf0ded221e14693ce87132a24443838892af1b1c08e89b6910f150c59f88870f1227aa443c887167a17141818b38910f150c59f82b50f961af21c4c53f16750ab6147890b00fe020461b82ad08c20fe42ed8389137a36f463543898f1631aa156c46107ea13bc16494cf08c24b7400e83f9021e0e245518027055a2d749fe483980fe00a23d5c02902211e3601481148eef2f4c5fb814117c1175e1248727012d163e30787768aeb15d42c7431b8b0a12ac18d85c30f3248422d0c5a10391167619d8bc28ab70da404542938526108421c8fb0870b2b4441c42b38a562f7a149d1b308463f42074c5a10efd03361b680e9070a04449d894cd05160cec19583690526221ca668b95030a044406680bd1c26007410a935d16e653844e48a8312922fd45a48b3714450a4e0758843052643aa074c11106d203a40678b9481d30e1402380bd042a045407487ab1c264ec4932935d26d60334067836306760614159838b139200745f08bf717a62bac5118b3714b10e161b68c0705220e142ad890b1729156e148890b021e308a1c2c36906da044460383851c264dac00e8c6b27fa167454a86110cad0e4e60785d718690e16a66838517290be64ae82f912ad0e1660394cd05160a44136926526ba085470993b1019a0f0c1b98327017a00742a98b73070a0e4c53f878f0ab64ca4737845b15b21e345fa926526ba00745fe853b17ed1e3600e8ab70f1a08c45fb8be117ea20640a09213256241b260ad4db1349304622d877e980f0db460394cd1729301e063811108b606da487c90f20212e165c29128921f435c48791d2883f107c21b841d1f55107e8d6841f1f91300e7e091d5084a46aa5fecc3b0906306a0b6c06d02d92fe66008c1505f230f2549c6ad060d15ae54985430ad52bae0fc8bfd1822300c61d8c07187a2bac60c4be197c22ce25fac01d17e92fde00e8fe6966f0be459b839717e117560ce90008b9b17542e6868297eb0ad46058c2110860be45fb41c78b42071a3cdc7930f361de2263c4c709ba472a509cbf51ed126f60738d9c8f47186c38d42b3942626f415946d18e961f143bc440f8f461b4212cc259081d20de217842d1eb9029e20494d50c66029a3b9c4cb1f3d0e263b983dc814f029c41b86730711243e48791b8831f063c9534be1a95a2cf25e9d10918412b6656c927e844f089c03780268b1316245e991a10c06467a5e9c5fb0bfa468a3a7d21b0e9d1be637c8a76970b2e147c084291ef12e1621b842b22552dbe124947f085e2dba5bfd09b05a642425bcc4371f492dde7aa843921852dbe69c8d63109234b258fc609293d1b962fe86e4962b18042fe85fb21c51d3e3a785f695a310e42108f568b07067c2c146e58e561b9255ac1f915a12ab693e8f5504de3d92257d01320f206748b54021804212bc5ba4aa98f92104225ec2b521320f5425e4a23956a14ec609441188221afa50eca1d144614ec4e743e387c20f8c8be4a8f9c822a3a290c521155115d62ba8b1517d5287e1798c5693df3f0407f90148c731e4431c456f96ee2dbc2b78b82938b27bc5e9489384f609fc79c449b8ec6126a14fc277053d1d4e30088928b1b27145fc44b38b1a12ca1c8c7530721258e1b18028805700bc0158fe48f5708ac3d54957810e00744b14577810e00744ab419b843e066a261c60f0985005e114801680d315cc034449b8c06126a2b5c57716fe2e142b58b788be3035ca2e45778aee15e42b68d18842717c410949ef820a040c79847a389c24372104ca1f186a0c0c6074205840a0822291c791163d14862908be10a462ab2290c5210f451f8e3f189ef148a0e5c4fc4c5b8c86473262ad179086e3e5a625c433086a3e4a623c82908f61a842074c4586065272620d1690e5645b261fd1d10e56473207ac7811d9603d2619c97507b620a252bca690906295a129c49704a530be61784ef113d30be28985150f2222625eecbdd006600e47f24bdda05200d47ed45f197ba17c2589c72d16262fba560c25d15810a9612e82a4976355943c08bb0985b0a941354c298f1e515a4d6c5bf135a170220bc2950051104e91684170852104a50bc013142d11fe4ba847e984f12b42834ac99d5637ac5ba4269804e25d413445019592140417d940a982f0db4014462f8c5e34821a3c975068e11ea5f6c0732a764f3c06e43dd87ba1f5203ec02f00f9038e20580e2972f0a2c2d84b6197da2ebc5f782fb14212b2e315885c91f30e8c2a185f48d4f2d845cb842908563f420fbc1f70d4d102e9918aca8647552c07980f708150b9e47c832305cd2eb682e907708623d12565cbad2aca1764a3747d38a761f4a564cacb182e2b245674c17959653dca7c4bf584ea09bc7ac49c388de270a5eec1a103463f6a5edd51918d11e9e3d390e104fe3d825ecc19f0346414a2bac5750b1d11be47c84b505cf11bc1734ac185c60a922bbcac11a3d05460a88576897712ec9104bd3a01e03fc7dd4ac98a4e15045644aaf86020bcc63746778cee) (q (ReplayFast.packedGroup 6 0x1314a3584d685431b1c15044d78ec6180c26b85cd0f0a0dd482084e72091173682d84e720dd135e81e84e7206d0d5e5448f3c81370ce41a0877f027e0cfc2eb8a190ec60ca41ab84d70b9a172481a9045208e231c90992151aae238c04d902f05a211ac76590428b9b1d8c36382cd1316199c81c44d786820cfc2eb8a190ec608e424cc2910d7630f21abc6b120760b34823413f81460d0419f85d70652116422b813f209241042738a6d06ad04fe19c834108b21dfc22b813f00920cfc2eb8a190ec6173426b8499069e0a449399277026a033c37e84e720ea105c2158f468dfb417481b841706ea3d040828a44893317341a0833f0bae1b1c19c84590efe115c50c8763065218ec533906120ba1aac2e488c72426045c24c90370cd20a8224cc2bf0cea16946f78c3d0dfa298424c4a6786820cfc22c85cd0bae139c2188a891e8d173619c834108b21dfc22b813f01460cfc2eb8a190ec630941668a67057e40dc214903a827f028c1a0833f0bae28643b186030652131422c845706ae29b436382cd0dda235c46d88c90b92173434186ab0b9e40ec83a813f20b929b68208429208d0d5e1a0833f0bae0ca4533904b20924104823829124e6105c81a8f3d0d6219a4018835694cf0d0419f85d714321d8c30186c7059a1bb446b88db119217242e686830b9e299c841903f20c604fe09f82bf00063612533c29124e61ac481d498b8c06262c3764a1995120cfc19c8f3f128f10d482843df87be40a40168f58898313045f5492d81ea2972486c7c924a63b4247ec2391651133608f8e031ab511fe40f88d1104200e436284cd08fd17ce0418ae28043181491e40138026008224ec5f309391db6041876c918b1f3c90f426380c6098a171c2e316f51dc60ff8ab487c70f941f143ad96060eb2209c3f108251c7e7638ac8868f00fc1a341af8bfa06ba24ec5e509391a863158a668ccb15e424ad337124e22bc14c8807092a0b2231bc1f903f607f44eb4453802e09bc9e74407882e04421fcc02929990ab6602871e802f305c5ca8c1700520a241478453010201fc0678c3725ba101c31b83f90bb2176c16494b90a321e643d088431b3a005c15685568c6f101c0148453051e033c31b8665095613bc57784628ccb00a403f80cf186e140231bc0cf0591114e014807f019e30dc20384530a03145c28a86330819114e01480cf051e114a203c01d0cca101c2978c17121910461b48028880f525c246949488073d242148f4087bf00bc01c8f44853f0b3c5d582c881e31a8423c862b01da1e04078829f14f61dc214fc7810d4203b423c862b01e2100c2038aa908224dc43e7829e838b167c0e240f187be1a8441480f108f2101c315863701da1e042f194f50472266c6ce43df8d4220a40ee8479080618ac076874d0d76177c1d885df25420f7c3e685008ee329b45a2474da79e18dc407418b888e4aec22e84630e9a012c6f9818b186509c630982708e43151422245d78bae105c7a6843520f5175e845843320f51596136802889e31e5c3d486be8993231446886e4893b1c8449643d384260e220e1c1e503ba070a14dc1c90711049624e932e812f3aac9dc40838ee2020c19f8096810708b419d8083015a1dc45b18249068607b41e8879703be0f4c3d283cf0b8606f493c84c90a2e10b4217812506e22bec27888f9053504963948c1716dd020e19d833f0bae49e40708771049202b404b87bf104221ac306803d0fce175c0de8b6306861e7c3cb81e711fa251c09e8e7b024a0dd47238e271e3e1de42b2808311dd251e26a872691fb1dc4124842f085a355420b8efa8baf0d0c4a38f0d067e1dc447e824909c2175a4a3c771049223f419f84db0bad23f619f87e784da00a437847718ee21f9c47ac1f103be1e323f3c7e707aa0f3c2ef87718f2e077c342836d18d607b43d284f70ee11fa678c87631e251f9e3d487970d79126624c8b6b18711f5e06b94ea8bab0c8c40744d982e2136228ec5d520c905460a8851c86ef00d41bb92408dab065c53e45b1a74623f223fc6c51b35107610a84f0862b061437d8946853f30c429e8a18850f18ac5338b0f0da909f61b589a084e717942f19351062a170a138c2870b6109be1448028843b0a2c377413da28204f48a4826f043a04f420e426f886e3e1210ecad121522a8c873813d229209cc8a58775228204f48a48ad121522a8c8a586b301f2439c1398819103a484c412883d11920a7c183923f220a0b4489b897b015619d40678d9c827b105c59c40af810e010450b847e80fb413413784c500fa3e14a2284e3225d01f68a08aeb1546439c56890a904e241348a0827d226e01f48a2845b1fe6040459b407da09a09f489b83e51546439c02b8ad1215209c413784c50072450410e945f1fe6040404a819f015e1fa43f587d70fce04f403e427d9546439c56890a904e2450422b84551fe6452c8a28101131d09be55190e715a242a4137827d0e4e44ba13ed04d082e2b4485491411f0a23d489b914b0cce09f259bc91d0fe22084a1b48f59546439c56890a904de115c7f9914b2482208422b84551fe623d48a244778c0e11dc3df4aa395463e140148aa305123e12551cb371546452259bcb3716733e1421a9140966f0a340144aeb885644ba568d141151210d47c24aa3886e4502131c28f12c6098a544c28f0051) (ReplayFast.packedGroup 6 0x894024927124de030c03e921f250a1d3c3b492c7004626845c5801b269a2aec0c9821912650626012862b0c260a4432d407d81ae0cca012c29100fa08f403e82910c26009493780cf24e2548413882e90bbd01f6544807d098a51ac42e407d86520ce454482910c260094938926f04c6035c9df87c3071a01f445b8b2e80fb009402482250522184c93780c308a24f9c938832906724efc1c687c31512098c06b8abb00fa556454088e116822cba03ec2910c26009493780c300920ca41128b5706ad01c61d18141116d0096122861305222a2419c8329068251ac53b9515004a07640f1807d272a0d5c19c81d9151201f49ca81e503c601443098291044a0d944c18731165e100c0c486eb158601c203ec1e703ca078c028861305220894377865f0cb6548403885af0312063a012c24528d60a441aa807d15761bbc32f95210b8a009408781dd05da177a03ec33915122cbc11f86a906aa0ce4122946b2a2a0d0453b84c5151201d4194833f089a104c10187670eca01f408e83e6840711f410191af08463f2a101c7630406047403e447da03a1d8c80f444d83424bbc0ce8423200d104e5c0853f1535098e1b58c0911a9080e1318c1d128a2334491820287cf40947e980ff12890b663b185c905b2172a11fc339048a51aca8a834114ee086c30982910cbe196c1b5873115120ce4597840306722a24597832907160a8c11f856886ab0ce4122946b2a2a0d0453b82911512164c2778b2f07ce197c1b583550ad10f9e19c8a89165e184c1948341044a24ac46a83e7071e100e2dc83a287cf0d043098329044a24ac46a833915122cbc35e878f28d223ea1e2c44d093a17da1c7c937071d0916544885c847f08941c58245047e0f149f34337866e0f9c17a854114650f9e2a08a7c866f150455742738b1a0cdc0ee827286af1c941b842df85fa3112150cc5917960bcc52a428f9ffa06748a742638342067480f41af8ec6180c23e40998c1204743638098827f1394271919281d33cac2148f32811b00743bb4075867e2a2403a8f4b011a422421b907881373f7c8418bd90711023619f8075082e3d2c21a907880eb0d0419f85d714321d8c0748075011a138430186ed26264aca046c075011a0cfc7ed84291fbe10ac20b8f2480eb01d419f808d1fb20d042eb8a1901d2026c3b186031fb61ac422a85c91fba232c26e87dc80eb0cfc03a813f035e105c83141af867e0d0450c85d70ec603a40d788db11921ab42e4413f851e1b249544075867e04fc7a0833f1432026c7a281030d62115403a8f46827f0cfc09f843520b904fe04d808d06820cfc2eb8a190ec60ce422a81c90efe044421a821301fe27e2074c08d06820cfc2eb8a190ec6180c19485d30d8e3f5c34188cd119621ac46880e90b964acc39490410e56412c1488417263e3cf4211904281d30d0419f85d706521b1c26280e928d64102074c341067e13842eb409b811a0d0419f85d714321d8c3018329013603a42e986c70d063f5c82088cd006e21ac27088ee81d30cfc09f80e920da10ac7a18429082e41c2074c13f07c20cfc1a085d714321d8c04d86030cce4dec46588c911a21b9c394826301d22eb4215840284c70d0419f85d714321d8c9bd88cd10d635dc20b8412827f0cfc1a085d714321d8c046809b0c063f6482d905d104e487423588cd20b21fc463f8d771e8103a6194833f0522184c32e92f70c3a22ec10f8223205d036614893a081370d0419f85d714321d8c06c86c70136199c2eb860328d6131416f86ec81370d0419f85d71432036436387630c06026c46d88c90b921ac483640d9811a0d0419f85d714321d8c30183291fae411433380950d0623343f8824f06ad026e1f386ec811b026c22d813f06820cfc2eb8a190ec60ca404682910c26173406c9045208240d49bd88c72426238c6ab82d1205e098c7658f3d0832410a06cc7630c06088c36382a1207240dc1f2866726f64914465861d11a2205c373408d813604fc0248341067e175c50c833901b21e6c074859709320a842d2907720c640fc15f808d01da005c7b745a586820cfc2eb8a19027e126415086c704460ce406c80e90f3622d402487630c061694124905b206e41741f28667057e023491f86ab248a29fc4658b9911a2190437345a586820cfc2eb8a19027e12642d2842920d916961f086c704461d8c301866726f6491426bc8cb11a218fc3734499867e0ca4536904a81b304fc1a0833f0bae28643b186030652036411c82bf019e1aec24c84d70542411482087c705a22d8226bd037086200a479d42a18ec6180c3348c95118e484c08b82a08933412c838903f069f0dd43c240d9827e0d0419f85d714321d8c19c832901b20d3c83b906308562a247a4434f86820cfc2eb8a190ec60ca41a786c714d90d3e3018683119623444b8896d248a1b9c320863d09322e7206cc6630cce19a4838906d20721aac05085a51bde30f400e931523e2036204dc13f06820cfc2eb8a190ec60ce43bf809b057e17341a786670d76135c836434f8136173415f833906821dfc19f85d714321d8c194834f0d8e1aec82384d78d6230f21a7c341067e175c3018a190ec61a0c46588d10136173419c877f057e25c44b686ed248a1b9c26b863f069d1736148927289af086c35d810d1879026e1a0813f067e175c50c83290136)))) (q (q (ReplayFast.packedGroup 6 0x10e404c4101813201c45448100814302640388a89014204065bc9190814302642fe807d00322a2403a833906520d04a3584c514ee04040508f831f2a3dd436389570dda48249074101a8d613142fe8a8900ea0ca435d80a11f063efc4ab86b3006630f415f8f34814317f40168957086e44fa04cc07100fa0064544807506720ca41a0809923a6467c8a391771e263f3c903946b023a00b42628a7702921fdc3fd81170fda52c41ba911f12820414810845708b649c415f818f019a1d94512409980e2006454483390652180c04c8fa31f023ef47c9946b0d8e1d8c26286ed11b623243589236813301d42728075005a180c03e801906720ca421a9169227a1d8c4ab407180fa0064544807506520264916886d100222740388f81085644f2038c32900ea026403e922d10da200444e8a8900e2028403a8099245a219c464886911a213b40d740a180320fc409f4099868200641f88a890d4d01f600c8a8906820284353810106520ce403a8a890032028403e84ed245a21a443388d11192026489281af228d0266916886911a221b44008865022e047404c881502e23e4a080c34106520ce403a8a89014201f408084291f1a3f047be8fbf0ec613b491686c7163d0406050843100f90266276809881430064544807506720d0419f946b098a02840b592f1004a11542778213020245a2109c19d202e40842669022820301d419c8329224a3fe48b1811d020205c4239416b803201d419c83290682115c22d816b031e06848bc912522ee296410d9162831f450c8ee91bf23b6012435886c70cce262a0b5d16903424732050d46b00ea0ce419f80a102d6063c8b584af0342540a0c7c4c500322a2403a833906520d042fd821308b6063c8af9167224245b452c821b8cce08f20c7c5fb0342474489d86ad031d084e23184ef0426067480a8f2f099a4032109d1651fee3e348b68c41006613620b5c45708aa084a050c33915120cfc050845708aa10dc97740a7814e06840ce901c814f3fec0cf917481430d0405380a102d6470a050c0a715120ce405084371f15028635585fb014e51ac262807506520d040d0819d0436063c050900a84373fb422d9132831f1d8c36386ed1286236a053c33928d6131454480750652029c0b586ab0cce063c22d8437047e06843b1821b1efd08fe7c88f77047b1d8410dc6c71315063e053816b0cce1aac2fe946b098a0064544807506720ca423184ef031e312a101c2230d8a047c2fe88d711b6045c44588b91192506ca5884a507da188c30f867b0e861d741ec41d5a246381c7c7418f833a1d8c33d88cb11a2356c37686c71fe105ae2fe946b151201d419c816b08c613bc0ea819d1e6a063c80c41d58bfa3e548b7818f805a1cac26c416b86722a2403a845b02d60684488416b886e3f2a053c07506720d04053917b034206748ef845b2049029e1948341027a51ac2628019151201d419c85fb0d560284053819d1895029e08e8f37005a05c40a387fb119248f2050c34106720064544807508b610dc62a81a11f9901f600c8a8906821a9c00c8a8906522e1403a80a702d6068400c833f04461b1c0508189031e466c8cf851d21ea1164141896f00f9063e053816b014201d40d080191512063c8cc8fff21e61164141896f1d2d063e0b587630d8e0d0400c8589031e173c26b910a831f029c0b5876300ea068411186c70142062419c818f086e0a3a0c7c07502d606841a080190b12063c22c84372319063e0ea818f07ca0f8c877828312dd07563338437230d063e111924483130d0400c858915123e847ce8fa51f463cac7b284590d561d8c141896f1f363e641f186670c420622050c6c7044601d40d083410032162454480a11f423e747d28fa31e56116435587630c463e6c1f28667031322e4463867a814300640509191086e467a050c075034209241a080190b12065454483390ec606248cc8fff08b246241a7910f057e02843ed80cd1122176c15c8373107d06263b186c7044606843118437051e463422c918707ca54020b5c019027f2a2419c8cee814f0064544807506720674677407d884a460a038c4311f0501268b991dd0ec6476a012c0250342067c7fc4025968e45ca00cc049067206241488613004a18ac32e83150e621f241b5807506520d04112807d003227cc55d840307a21adc1c786eb0e9e14a44bb8ca315ee029a00cc6130c56197418a801d044a05ac9638019001e118493b927101ae1d3c45b87e3165201c409f848505fa2d620b5c6131b62197203ec049067206241488613004a18ac32e83150e620dac1948341067e0894028821b28d601f44c1816b0a0a144420183d10d6e1bac65182db120d01f6a3586130c5619743e4822509de2612024c04928d60a4430980250c5619740c487c915120ce41948341067e089412685eb0c56197439887c900fa063c28286d7095a328c204418f88aa13bc495828680fb39a421a8d3a8093009414886130c5619741b291fd06d6062419c8341067e29d4024807c803318ac96380230032006c36583c503a901f600e895d1341012602480250522184c315865d03121f241a0833f0a0e01f490f8a2e80fb012401282910c2618ac32e836523fa062400e833905964a14a404049867e0ce41a0802514ea0a44309862b0cba0d948fe81890f920dac00e8a890652) (ReplayFast.packedGroup 6 0x242f041e7801216d20e3c00903e905d621c8700817705d425588a2801f00743e4921f001e071c05d89d70f0614e452440bb803a071c2428ae10f0614e405d400f801e55640f38c530a7e2b120f3c1e7001e1aec32a82f3178a07b629f8aa083cf003c00e8a4f0a7e275a028c0071425003e35d86552ab2193c32587c9243e1af40078029003a021c483869503ce260c008804b00a2284c6ce8b8c83cf195401481d500461ef40038a1303bf2a8429c8bc083ab00a442e400f80523b2c133800f130621720e8ca03090a2efa0e3c99d091e3b6a0e0c009035a2df40da800c8307060c4b941afa2ce45848ba88eb216506ae2bc81ff266e49ac39e413389d204ca052c009014a0aea0d3cb93141612445f340ef81de16320cecdc30c91066e00485ae833317cc014418f854a254a0afc15f035505ae8158f48829330442fa414589c2138c2eb413f84da00a40038f4e825b001c1a54115825a414c4a381148267139c2eb412d8866414208ac4171e7d03a615182e681c3121409640bb890a327205ac5730e7e05f40fe885f101621540d381a90a9e153408f8472814f0ebc368408385460e2c0f285b080b718dc1008a8e8013020c02d800903da07c43cb81df0f4a02d4053811500fe044c20b80e1002e3bac2108eb312d651945b4801301762e52070c0090f5207c44cb40b58f2e077c34240a7879e0f543d487970d7a521c29f8c6881070f3c1ea87a90f2e23d435e85de80b707c40ef83d5079e029c02d878d0bbd016e053805b000e0024070824703e20f541e782972892020c0998c2313ee0d42041c3cf07aa020c053c4f100b7029c003805b001218440f687970f4a480c00780b518d6487c32a92c701d102d63d48746814f0024a2281f103be0f541e781150107521c29c898880b7105c3784009827e001c1ea83d1014e388c1e7808300124264167833b031d00261ea83d1014e388c14c805b0492038407c80b50d5a00246b484771add002602d86ad07aa0f4471180e104ee09242ff83e1006e2e9c6f087bf03e6382c40c80090016198c0cd40b59b0e37dc5ad8ed8814f001c3cf87970f4a0f3c04182c90169020e02d863b09e1016e0a2879f0f521e5c3d283cf00b605247218083014e1ae405ace8d0979029e0a2805b0292390c0418d8107aa0f447118ed3014e1f9c6f8947112fe3baa053c0a7028a1e7c3cb8afd0f521e5c0a2805b0292390c35c808307aa0f4473883cf016a23f413688e5005249b205ac249028a016c0a48e431e26029c1ea83d11c463b4c0418d811ce206543b783490fd1029e0a2805b02920f541e88e431c463b4c0418d81012a39c412480e10f521e5c1e780a71b72067405a87f110421efc6f88f130d721dbc0cc875904da23f20a4c14902d60624041c0ad01060ee20c4c007059d05ae0a4813f000e0b1209fc0ad027d05260c484171375029e06b85a080b7001c0a480a70532051407083d103be079c1ea83cf00b602b40e082c507120b4c5f88bf3072e39da0a4c0a7053205140418007058a020c07083d103be079c1ea83cf05a62fc45f98e77072e0e641c481c71801029e14c81450f3e1e5c0d780830596029c1a48779028a03841e883d5079e0b4c5f98bf118020e640a440a7828a0a640d780830596092407083d107aa1f9c1698bf1014e2d8c6b983751ae1029e1e883d501c20b4c5f883cf17e6181401b80a702d6374c1cc89bc835f0a640a2824903be079c00382c700b602b40e0838902d703841e883d5079e0b4c3818bf317e2484c1cb88190f7e374a0a4c16b1ce105160a2833b000e052402d80ad07a20f541648e23031f492402d414980b602b40a481898f521e5c1ea83cf0d7a42620b5c0e1048e0f541e782911445029e30680370466207446488192426029c0e84149882e49b20a2c33b0492001c6f88db9067a40b478c413f8106001c02d409981320e22080ca1702b103a628c83fe814f48e417d9254814725d423d40a18a462dd204cc0a720aa3f840d1908480fb510c0a2407581fe04148094071803a2aaa02cc6bb141900b602c862504ea522a00ccf9108aa3e2a003c01915120ce41a0807d00e2001c0168fa71fa23f047cb8fd328d61aac2628a7700ea3cdc22d86bb1f9a1d9c5c180d7187901d61a08075065204f408e8103128900b603a83290682001c09e811d00e201f400c8a89005a02648ea919323ae51ac26281490ff62324050901513de2512050c45727b246f204cc075005a0ca41a08007027a0474038807d00320ce421b91a122f24784a3584c502921fec3f688c92a1225042e490230ece116c8ee4007827e028404c807100322a2403a833902023e1c7ce87630d56172446687f1000e25040744007951201c404c85fd0142040419c8f870ec63e74355832900ea006403e80070b92231c2b38f790d8e088c056845903123e6c31183e51019001e7bc86c7023a1d8c233845d1f42028c275890512ae0b3446b88db000e310c46482bf18ca3612080c0a115120ce4080816b0ec21d8c7c8416ba8d6131405080990e56172c46d88c900322a24a7285c882030d0419c946b14ee1314050809900fa2a2403a832908aa13bc2cf859308261d8c4db8f8b1f1a075463c83e50cce1aac10140a181322a2403a833906520284080946b027e3e0c7ca87651f96116c2778f351f8a31e49878de4827f)) (q (ReplayFast.packedGroup 6 0x8b44f7811118062a4c50682d102a1075e0bd81d7109e0e0219cc00729d5067613d860103390886446820f0745062e0c585c503160dac5ca418b844200a40888221005219c400e83531c26499419c845712de062a19cc339005206da19cc2210052007433883390dde239c42e433984420074338862d24c605ba110c22113f6556411089810f9e2e520b5c89302d50c462e28a5c85f3473c3b191d085974ebc16542a5854a257c50542db925e339a10fc66707ca17f4311821f117220643a942ab81fe39620fac2ab084e07d455642ab886a106c5a68b22850f20dc5bb42238f321c74111421b84363cbc20d8f2c843710d4211900483eb007404389070d324b1c03682da83c72b5416340138d76004614881f50caa004c008833b06950046009821b0f9e23140f180110d5e2c0a0f1c1f50caa078a009c1f50caa011c00981e395764dcc228871f15f5004e0fa8047043619443268655003a021c13693fd18d621345ca80c310e630342fb86630ea22e5406180d718d613149fe8047003a021c3548e8908a2078c9f3801324f2009c2b5806505f20ce4860421b83ea193432a8a8309ee013c55d93fd08a2078a0fac291069e0d241fb8655050e1f4422893bf06221944326801d010e4ff45ca801303c613bc25684ab0aae17dc397887303ea115c06b8af104320aac0c9821a869319541a783110ca21934148835108c24ff41a492e70dea309a1a8c2910caa11441a783110ca2193400e80870d5209b49fe8b950026030c06a802716ea1cbc20284ad297217dc5468a5b01890d3e32a831118d50d2e1678b9483eb2aec9fe845107ee078c27784ad08c64b9c1a441e3803a021ca0e8b750896144c28b81e303b607ac79081f486930b245ca4345974227942968a72868305c40e54099859e072404c43399eb610ac86a4329903e174c3ee431b805e33e218ac43d063a503a189c03913222084955881911160a1421f857324550c463e7828685f31c9c705919a85d31bcc4cd42e78c124762169caa705fa287a166c01d010e241a06dc2d101b6245200ac015079503f600a80fc8597005440841d7802a075a15cc0151181089600a88bc84230efc382859b077e1bec1e08960834701849ed418b97f62e5204ac2f901b500de80886ad2025008e31586cb0045005601b8715082e068c00a4037885e00563b58015012a116c34385ad08ae00dc2a48493295621040c5420b842237aa01bc0370c2a02546f984f5091502ee18d87910175005600a8343006d068e216869e812b068c34f82e90129068e21680958b7a00dc3b593ad012a005410594490345082e01b85a90b4e131427c84f50d0e3c3c24541a38e2a10e434f4095806e1dac04a8615275a16f422a80150d0e15240cf820b044a068c32b865f0c5618b413684710bde0b4c43787e50fe621c417d80b2844b1cdc01b420b8a92115434380370d521cdc0d1c0370c2a16a42d381a30afe160426284d30eb251ec24541a3806e185445088a51116232c0c585c909161d640e640958ed616f42498037275a005401b809528920b2a04ac037098a13e404a868681771e3c05d418b89a639f201bc037090e16f40c581a30416122c112876b09da49e400a4225806e16f422d818a8417135410541a3831600dc2de81a30417116c3b541a38316121c2a48603006e16f410585ed007a068c1f9420b806e16f40c584870a920cfc00a922d0347219490a888108b2124a0c5c4870a921a1c0c581a30ed621d44528869062648b42f6833f0029068e01b85bd0d0e062c2a4848708ae226c249418b89ba121a01bc48705ce1a1c26e84870a9200dc24582e70d0e1d84166876b0622005427b82b90bda186411285ad0b520d14105877f0346333467a818b16e10c4627587610b4e160c45288cb114e237c48285d312010ae626e82b885cf121c2a482e70ed610b434f82e9885e105c38a42e7806e122c22a84ef09260ba41884037806e1dac17384930afa115434342e7806e1dac2d6844310ee223c25084c505ce0c46a3585ec806f00dc44142b9857221d2174c5ad05cf110c74c887a85a716b42d5840085730ae498c4095812a16b42d48e5d0b52169cab642cd8b52169c24f84e70ab10b2e38a809508821ccc12742c58c1611fa15cc82311510a961888bc505e6314a141c279046509f63b0827189ba13f2034c1fb00d1022604483ef05a20a0a133c26704e209f2147c9a10caa2622143c84d0d7909d631d813e803f0a0c00f83d704ea0074044428385060a1c00f801d0f160a3c17f853f16010a3e00e82ff19ed0a1e1418275174a03ac14389f717a90a1e29f8aa485072ae429f8c1f0f12308a13bc007052d09d613a82710f6e49941378215142a210a13ac2710f160db4635427186da099e6318543158d05be00e8417019a197a00fc16f003e0dac6278c0b06da00a4067925e84c7001c34b416f8a8605ba00fccab003e318a12cc6071a9109361d9907d0bad03be12f80ee849303fc8f140e181c2295a123c36d18450916401808482a32d5414b40098012054211fc0090cd508f60048722819b0024066422380120962068c00901a1086e0048932825f002409741b3801206ca109c0090ab9080e004837a8403002455841ff80122992035c00900d507d600483b4801b0024006409d801202720f9c009127504c6004813083e3) (q (ReplayFast.packedGroup 6 0x1a7452c8c3a820304048b4408b821e022a092c6230b2902be0428185015e04940d783f5008a115c22d83db0d9e04ac28284b5095a25d4623412b88ae1b3c3d0804509ee1b6c0c1812b0c5e0d1a097c10b017a04ba0d7c0af008a115c3678e2483072dd405e82e8824b4d240c280af0c2a115c022808509f21b3c5b38183275a105c35d8a59035e061428186f5024a0f6c0e28828835f459c2199172815f001c05741838b26043c2e085bf124a0774ab340af810a0fd40c18455035e0b3c10f801d0d3202ba10fc185008a060c2258449010a11540d784f70142105c52c8c2b0a5a2afa0d7c11503920b3c0518389082e10cc0124183808a1b3c16782b51c4905de0878f16829b005c52e40af924a02ba080c42122b5028e0e483d2810b0214080804528d6511400e8115030a00a452c807f1216308455f814103060e22042c045288a512460b8925142e0214031821f0202045490185dd28d6296435d80a308ae072416781770711028e3bf808b04da285c0c280a308c6053406b812d06c6156c0d783252676083c2b789890af607da0a6cc3d144230ec0a6830f1841087ea35818508aa116c52c86bb01460b3c5108c3b029a30848b5916d22be45a485890e90dc2087a080c04528d60dd408087ad1216091a1bac0291026305c611435784da00a485543558eda17ca1a9c62b01dd0d4660b8b94869f04fc49690aa825f218c084812e869702ac6ce42d9908a4b9a156c03d1769088601d8039251d02ee2c280ba843b178c2ed80ee841b387c4c841f58ac6043405b86ad23ae0c4c8e4416f8582062a0a3cf4b03423f2a078c20d12f903be32e80110cad03a625c8c6a8187131c8e284cb23a1000e22b8003018600441b6821c8187517c22b804b0c2223fc0a380ed10521a8498f80870559000e074818b01e21844074865d0c5205bc043815300060c9c02580c310f22b52074c003067603c40b7861102a60c9c074945f009600441b486570aa61b4c07782c113863142077d09901de0ea44d4414d9076121460c40f1a8be18441b6800301d2116c02580f1019e062a078c19b06fa0cec282836b06da03c4316864b08de177a078c19b06da4efc32d40e981e2517c308862701d24da432e86a3120e1e0c1fd88e081d318440fa4003800e03c4001861101d205340fac01106da52f20a6c627030a0014a2f84c50c22115c22d93690cba1aa400e89070e521e0c36188bf06960b641a990d881d3053422d877f000a001c078800328be1314308845704420d2c0c580cf01d21bbc32d865f0c3a1ca41b581f481d3235407441f5869607d41a740e9803a1af43e487cf0c224bdc22d877f01e2012c0c580d715da2ca407482d30a7a12c2110c221003a1af43e788be8443254432f878304410d2e8b583512161088649780f91109053622d945f0c22115c008814d019e08844ad831114ba195c369862b185e0d8c1a5812d0a0a51cc09b89128697517c00886110cae18ac61780cf0096053c0c782ae844318440a68011000a08841a54353a8a200bc7df4221819e035c008845b0efe001c078800328be131422b861d0c5a0da41a783511eb2248485881f71262088403b87e286a3126c7c681af22be00bca42434fa1b245ac7df91cf2202182c02b802f0eca0edc16881f686970db432b4349a2d61d848b3414d80220014a2f828b030a03341b4909923ea0bb4a65814d03890ab65378974843b1844a6b934f0cad03c600380f083eb0b643b1872c81e303c420b8a1304da184431692f7121a1bba0f1c21d02a624ac9df819a81e309b420b80030c22115c22d82ad298203c497b865f263e19740a386270c52001c0678087018609b40258747157a1dec3b08765282a0c9c160887903c503c6003945f0c221ca415680cf04da105c22b873901e2192c9298ed103ea1af2156c26d28be115c1a48783069600749b480ed05590d2ea2f826d06921ca422b80f128be1e0c39c834b0d7903c6308865b01e20b6a1a5c26d0c2223fc15b434984da184432e862708ae4c7c0a3865f02de1af43e782b6865f2aec3c1865e80070d24001414791fe11e2001c0070006105c7e984571f6e199c2eb81471ec200e43588ab28007517c27b8457082e0d247e38fd31f6e116c7e684c500060cfc7b040038a8e181c19780010006111443d8877242a208c44788c70462128c91e826d0a161aa44a88fb0865f181c708923b0ece20641978f96869310d40a3432f91160cba0a3d45f098a115c22d8007237a475c8e890db028e13dc8e584171f8200bc303923b1c2220643b3888b22da0cbe232832f0279051e0038457237a116c8e8945f0bae0d2c86d803923ae181c3088417064e3f0409e8283023a131440c882111164aac23281470692472a1a5d1d7000e436c2eb803922da116c22b91d1290646f21a4ce4f02e2175a03ed1d500fa10b48c9407d845a4c0480a803523aa08d48eb881d11924f648de92f508aa150c11691d7202a4c0401a91d5046a4bd42338537045a4c0403e91d723aa1ab41a4407da3aa131403e43498d762c0203ec3490c761aec8eb86ad202a00d421091ab00ca00a414491030c460674295853d0a8601f42eb93db09f6031c58c407da02a475c92088191116208401a807d23a213bc8e5811f094a174c19a407d8fe24aac0cf807c869318ec35d91d70d5a4054920881d107a) (ReplayFast.packedGroup 6 0x54647b815082bb40a47ed907718ee40ea097c9e9141615e450841278c220d4a090cf8d087245a207ec12f031503de31582d881bf475c80a90db0ae246f2038c0b9155601a45eb80f7155601c4599806917ae14d45798be680e3037c555806917ae01c41ce8127178d01c60348bd7155601c40d693fe80e30484555806917ae050408a819500e203f45dd85df0082312404140fd81be2aac0348bd701fa2f1a090c0df155601a45eb80b907620eec1d38bc716662eec07ec7b5028215ec23a40df97de0844599806917ae05f40bc8bc7155605040388a0d06ca2ecc0ae818b0bbe048406f80fd177505f6555806901ee2f5a0bcc069030105561de82ee82430eac2ef406982420c3c0348be70a822aaa090c12106d62f1a090c07100d2069c0c581551666167c090415583fe2fbc03487ef17cd01a603485671b061e0c18782b317de01a42b380bb17ca3eb42b98b3281bf06540c58071141a0eac16f406982aa2ccc03480de82ab164c0c5812181ae088a034c18b0ffa01a206fc071035a177a034c1ad178e2fbc1ce87b5098a0f1c0388a0d03f625541af8be502fa1cfc129806902f206a44028897269628f421d878117a2037c0aa81210595094e2c98071141a02b4129435f81762f7c2968aaa84a700a44e241ad842e06065eb8aab024f0dac07bc53b061d01c60388085178d01c60c08b33024e2f5c1eb807101ee0c3c1b881ad083a02ec5f78be504a6489a0ffc7fd173106060938bd70aee0602093c0f7024e0c3a07bc78900e301c429f8be681eb539407f803681b30b1c1a440a3859e028c46a40a986be4f3c1a495590e9a0364167801124a64dfc2ea80f501ee11449f7869b0d02007428b80d7015207fa1afc4512ab21a6c34086f718b90d26008818a85d3049410e429b8536123c2488b188537278c24689e0848b01f486d41f1a3aa071e35680b88383210c12241bd882e478421991d68377181ca88400d83260032012c025053502e655f818b06da02e20dac2c9031506b600e82b282db0fe40c541558d8a180c48f923d0d1e231c112888b0e2612920a5c27f04f63d7a093c53b00e103061a4916c813b0a4c5a988d3093626ba035c15500130d7c00481bb15a500261af81bb030a011c0f8800906860e2c014835f00d6049c1b2800302da2172035c38b018206d40d681c703760614023814b127e246c2ef400986860d7c02381bb030a06b40da81bd0bb2178c38d837d001202740e081b5035a06ec0c282e90c7100260f5812706ca00240b6806b0c710df60dd8185008e07c61be81bb030a06d40f89550837b06b40dd81bd284a0e2c06085df06860d7c94b81b5035a0e2c0dd8185127e071c84b82ec87170db41afcaf918d507c604e81c08183004c1a1801d035a06d40f88047065606ec0c280c116fa07040359395030a0e2c5ab837108a20d7a1c5ce530703000c42e437d818221ca0d1d2d10345099e2ed9202825f04bc53d412b84ce04aa00bc0ad002d0dee1338b8e8627134418943758c0e48e2141c02f05050c6e01e831a84cf03245fb401f803e099a1aac4c5097508fe307823e868f2c2c1818ae48623111c07a430f97364cb45f493cd055e0074507932d17d24e9c16942e980d62df216dc0d706710abe54c83f902ed090e1d8818a84470eeca8b421f84461cea104c60b0c0e475a0d7d101223a355c8dd41a38ee63e9a0abc48f196d04963378673033502be02d8089162601340578b2b16660c0c4f440af8af62b5a026ca01176e0c0c5dd404180820134023833b059d01060ab82b5024a082405781250082068c0d74209824a01040d1818b002206beaa18a790a7604aa020c18b00820d0c06641a386d2062a0cec9bf20ca13948d14183830600f401a8ffc83072d0c85e4177987629e460980c90ff104be0c583690192062c097836d14f104be06482090a8204ae85c8abe819304945ca82b5019104961b6818a815f1afc3e7896081471e4c9f84085800e0212045c02900fe152a042c085019e010a042c36b172a4a8419e8411019a062a00bc13b0ace067c14d4005810a022c27c84ff002e072408a8007015e00141678389004a10cc0514017810a022c27f811509ea001c0578005030a04ac014883904de115c0bb812f002e44848b290b122d645a48af90e90d9a00e4092412b825602bc0028a590d76021404584f5008a061455f8925245e14b44948c2a8257001c34e8085011613e427a80af000a01140c286bb04de2494494810103060c4449781ae811706740d18729011604ac4928d59010a13ec27b8007015e001402281850d3a24a435d8c4103060c440d7c9ad055d068e042808b025613ec27b80af000a1aec16d8a5922ca459c8b6882b22d50676045812b124a021427b81a30a2a305c336412b810a022c27b80af005201fc0ce8501186e001c04580af0052305c0d78005188204aa0cec08b005206140ce83550be60d8c4e3419d810a022c27d8007059e06749948a9c833b022c208801d010a13ec3bf8c17021e1f52045c007015e001404284c5011606740d7c0af010a043c00b408b800e02bc0028085098a01140c281af25421aec0ce808b05b6164c14485bf245e24944d6879127ce090a0d7c007015e001404284c50306067608a8a59216245b48b48c41007206742e8945083071aec52e412b803a02bc00281850be6))))) (q (q (q (ReplayFast.packedGroup 6 0x3104004818b059e116c22b8b1b12de227c2904009800e2a0c35d8d59275a033402792030bb20da41b180e701de002422d8deb04ae025c061826b041e22da077c6bb059e02e407a8a1c81cf12e460882cf01f903465418d59000e4eb418780cd0d760da48f68a7902421f5c1078149059d029e31a88e080ef18440a9406d8c2203ba02bc4232355008e05f8417019a049c011836f279e04d2028c0570676015c016805100da061419580bf0c22393c0f1405180da105c028406d800e0d5a02bc00700ae09b401685652156284c308862d01cd015e136800700ae00a413c826d2156284c7a280bf258a3f041a683591156211c7be405784da40a402b90d7082e284c7ac83df017e4b1486d834d06b205c491490a480af18ec13a826f2155015698c823723a500b6016805700e63e7405382d100ee18ac079840b06460a8c07385f90bba183c3099193232242f401782790506206440f882511a2054432f87290e3a048cab2840d297643c402a806d04aa0d34516912904fa21248c684c501a2058a091c05700ee029c0a8865f06ca048a0a8c02d00ae01cc7ce80770c56029c0738613217a09e437b9559118a3dca073c65b2ab203ba02bc0770516029c016862b01e64f3ca5d82ed08160a8c206806d21e2039c7ce805705a209b405f927b052242f41418819104a09541a6802f076e173c40e88c9103e23448c99191193651cc894827d231a06441558150832305c482e84f301a105467fe82c12216453a073c8870d11029e03b80a701ce0da409ac01106da3142053c007217a029c01680731f3a05c482e802f00ee02fc8c985390a8621241959128814f00b403980071d962d3c0738a9f0b8a0dac7b940778d76185c03b80a7231e03cc09a8239005a102c191813504da3ff416890bd046e207441e830701fe3e740328289279e171c51781eb0a0101de01680e711ee03cc0a882c1229e0afc85e80a70546463c30b813504da46442fd82d11f3a00bc1418305103a20f4549807715b60e5c1cc8a9704222c820a8c02d0816029a09ac02d00e601c413f8f9c814f03cc09a8191059e029c01680e702a1064609a80f3170e464407982c1221a19a409a90bd0c2e029c1368e0a826b0644053c02d1d9604fc30b8070805b0754016829516a100b60798239026a03cc01680ad140d00b61369191217a181c7ce802f046620644128b5122fe03cc7fe80a705824434016828b21e1029e1369191217a181c7ce802f0466207c4298b51002204d407380f3229e0b1c34e80bf23261d8c17482bb06e60e7c1eb81f706da029c5ed4135800e04d20c8c23901e504d60ea90bd05a209b48bf91910c0e04d47ce828310322094438842521e20a2c8c74135882e2d42089cb111405039e09a80e70322042c0c190bd035209b420b918f046a207441e80f901e60b248c88461020e02ac6d78a9281cf039c70993b103e63e740d48135019a02fc8c78297084a55948bf40e781e6033c20b918f035201fc0dc8135217a00740798ffd25ba30dc167929f022608dc0f980e716a21034ab2953b0bc618cc14f82c92322080c97a872907b906e60d481b9080e0444089933500fe039c5a8840d0bc62c0a0dcc0cf01e506a61fc80f283235334079413581e6022ca6640f3826a062c145818b04da0ad48788135052242f40c882d1279e0bb407980bf052a49ec7ce8057005e0edc31292c722fd06460c58135002229ec20b818d817e033209ad191231e1aec0e3403f803a03245fc400182ce131491081a912c600043aa9473064e04dc0c684bf0db206441548135072200fa0d4c163028a06a421a8f40835305142728fa7086a058a0cec145204e1394863400182ce04b41d3922112c600041608461145e388c9e7828902450006096839502ce06740a28939000e0b240dc9205206e19a422c81630d6206a4559827b0002418a0dcc4e5218e444c01c8b070d62464a01fc22b000e00fc4d993e70a46105c30d4167898a091c0c54163828a464c272905c82730b3c1a440d59f82126c7df40bf817e105c39b860f159603ba05fc737067a061405f860f01de189c10e823f09f21c2205fc0bf0e6e183c077862b172a227c33640bf8e6e183c0a9816302ce02fc00887cf1132130a05fc16702c60d0c19680070e6e183c07786270c5618a42f2841702a60cf405f8489059e03540dc820f0b1a1a044a9827303ca04e43e281cd11f225220dcc737043a0cf430780ef000e1a741638167065a189c15d81b90e12164c2df8c290b8106e60c2823f2735059e19e80070e6e0b3c34e860f01de18ac31480d50e5d058e39b860f01de189c1b488d50cbd02fe39b860f067a0d0c0c28153038a004499883710986059c0b181b9017e0d220e2c7370c1e03bc2f28153067a0d0c32f83690422163c0e294c70b1a06fa02ec0d30fa6017406541ff8442409a0ebcb2b05e627c2083c1070591060600e808700220de40c540d3960206040eb8ca901a601c41b691a883af2c041b5854319f906b60bd81d726ae0b2a0c0cb01235214fc3c48cf681a70bf453440018586000c56c82c1007a00e419d943f06364194000807320b2116482d905d08d61c443f080d320610006136828d0462206422c9213007a00040c081a9222243d48c589a28353230c3588e0a8303461c4d590f082fb312c0904179a1ae47548e383132399) (ReplayFast.packedGroup 6 0x22e0038349274a494ca7587cf005a02fc008808b0ebe025420c80a51c020312052c467005a02fc2628a1b14c61bdc0684095830600b43548fbf1eb23f045598e01205a199c26a84e71e8a3ecc7dc83a11f75022e32787c9082e004490f81b508c203dc42e4085882e1aea005c00b010a10bc7974085801610b420b901080173ff40048fdb001605c4797841701023722005c085202a3ff400587290e56404420b81270435002e80980091fb6021480a8051000e3f944c8882125561394428811d1fde002c40f88d110324854162900d1ffa172c3b0900f08aa13bc80487210db1021600380bf1fca00247ed901101163ff40048fdb010a1314a2484391e5d022e08f900d01163cbc21c80bf2021022e9a48ffc810b022c79780bf0109022e028817105a902168088ffd01021084802408180462492034c591172239cc35193e908c60f2422783f50bee01a43c784b3030e13dc52f81c30d76105c4b4406997220b3435e40558e82129a01fc1751f5210847de403780d2120c2488a04804f182c0dd4023804e03240758023006e04446de8452806f02ac013c0270f5600dc330803f004e0db43d5403f804e1eac06e80370222020461b808b0592008c00e83a71c462a2c23180ed029a08542c98267014900de042801d0172009c3d58111080e03e401f808b04de00dc05b836d00aa23a440c86432426474c87f890f0e0625ec88d403f803a02e4246848307264cd45924027819e062c013818d007d02361f88008807f009c067803f031601fe5aa8276807f009c067808506f6007405c82b51e0a39d4592848329ca00240b8810c804f021400e81bf019e0e24042837b0216042420b818b00fe020404a801d01720ad407380bd004e0664098808b06da043405b808d02821c9c30b845b08ae2d9c4148967164a120c01f870503ea05e201fc01d017200fc0bb857318b5039e136816c8157033c06440a18aca067413c807d828a3e9c2728f408047033c088841701ce00b40038051001203e403e901321b2474c83c8bbd0c02067c0d88023239d01f620b80e7005a001c02880f900fa1154050901121ae09448dc40a181ce00b403e84550012001c5ee841701f217ec0508fe521a202dc5d340a181ce00b403e84550012001c5ee8051046a207446480a127b24022050c0e700a200240038bdd046a2074464883d01f20ddc0478a9328c60b443318d9c80fb105c073800700a2002407c846301d201f480790d518ee49041bb911910322074005808f0cea045c41e88c91526518c16885d30706388c416913a80fb039c0048051005a001c20b807d016e001c7f280f92052478c3f988cf0fd61f64484841701d217ec022801d247201c433f909b00fe173c11480f10c92150c54b407d81ce0024028802d000e105c074846317ba03e411a881d107a02840ae82290cea02ac01492dd186e1ab45498863130e0b4403e838313710286073800900a200b4003841701d22f7411a881b0fb2207446488210fe217ec02280f923c61ab433f89870b9e198c80a94cf0aae1924a2493490c2a1ca408780a127f903a607c901121ae47344c7907681cf5334014823900520204067841707e24c1414482c91516041c05595370382367206ac507011103468d284d52355033649c8088818f151495e81ef0ada2cd2053d3cf1b3902760a59418812f190c322830e80af006c0b28500809f2964038402388aa46ea004c33b005a014400493ad012e013c26284fb09ee027401180c300ae440c88090ff21f61cac30186c50dca236446d87d911921ab433e4057a75a013c27d8009012e131427b809d0046061405380070d76015c8ea91d7048a07c434e8199084237f48d540578186031c86b8057041217a2063c623162a1caca9c90d3016e1b142648648814f025c011800904ed015e8ea91cd1e36471a011d3ad0012025c02784c509f613dc04e84170522008c0538b5300ae0352053c9991242474424d91ce80af2d4c017805709360a148e4409d800a3e340be802316d9013e54180a7012e0db4027809d01d20cac6358afb0b8a146c2fa815902521c7a04ed3ad150651ac04e845b08aa03a406380cd01a21cac32180de81a3475486b849b23a503363718244818f14dc1678c24813b1dfc61f89990a6e150c5824097812e3dcc04b93ad009e0274a2d84fb0df2031c8b6916b22ce1d84260409d812e4eb4a6d89a5013a13ec05380c78982030e4cc82f8813b4eb4a6d89a5012e0274053804f240617749d68e5307fe1c7439d87cd0112030c971859d0a620c82053c00502f9027602792030bba17649d6809d000a048204ed4db134a4a5c0c2809d0b224b8c068893d0d962b740b48268813b05646f58add01a1025e9d6804f013a025c6da8af303d21f2ca6d84fb04ae087c4d280d102010276197945a812f0c3c2e28009275a310404b84fb0b3212e429b8b2c812f17143bf85c11f5a07640ed8371179e2ca2004c0970012061427d800703161a7404e84f7014d02766da85c5018e22241b882610bbd025e00484fb012e17040ed84f70b7e1e4428b93b5051635649d684c5000e027204bc00905161aec6ac93ad019a13dc262800701fa0b3c22b8bb101390026004836d009e480c2ec8009012e4ed49d68a83182a35644d880d187fe2bcc2e284151659025e1b289b480132a0c00393ad01a2)) (q (ReplayFast.packedGroup 6 0x74601181d080b7008c02d41ef80460a8202cc02300b10796011863683c7008c19b41d380462c4a0e6c0231e2d072e01186d4838b00ac11e41c380461dc20e0c023142d06fe01181f6837700ac13441b980461fd20dac02303a506c60118bc8834f008c0d341af80561f7a0d4c02b1391067e0118afe833b008c102419980462a7a0cbc023032d06460118a34831b00ac5ab418780460ada0c2c0231329060e01188be82fb008c22f4179804623920bac02311d905b601183ea82d3008c518416580461c620aec0232a85056601185de82a7008c4c441518046521a0a6c02b27cd052e011899a8293008c8f64145804648ba0a1c02314b904d601182188267008c4ed41318046278a094c023144d049e0118916824b008c5044123804627f2090c02313fd047e01189e8822b008c50141118046273a087c0231481042e0118a3e8213008c50041018046275207cc02b0bed03de01189ec81eb008c51c40f3804628a2078c023146503be0118a0481db008c51540eb80462762074c023148d039e01189e681bf008c53840dd804629f2068c02314a1033e0118a0a8193008c4e640c780462742061c023146d030601189e0817b008c4ee40b38046274a055c02313c902960118a10812b008c543408d804628ea045c02313e1021e01189f4810b008c4e5407580462a12034c02313ad013e0118a4a807b008c527403b8046294a01ac02313bd00c60118a4c8057008c043401b8dc61eca00cc02327b500160108017000a10b48ab4017802e001c7a940178062005c7c380bf01163e5a00bcf95006202fc7cb803b1e523e343038035045a006c08a88ab133e005c00c401b80763e341958f291eee006c22a93191f2200ac40f403b806200ec05f8f9680771b74001403198963e3200bcf29059e005a015c8d104f900868b48021000a12a2010d177000e008414b802a80431aec0108b0d0d763e4c00390b514b202e40a191eb0cce115c8b1402b8d7600860278007129a42d200dcf951e5215847c54011810a001c04a8021007a004435d806900264efc22882cf14262c74015862d26a60994765801b06b204b476892790be225e42c993fc8057143c054401d803a021c0928934804300ac35d80bf005a00c43938021028900c6018800721b100c604a802d0042004c354808d014a02ac3b1879d007600c403a40ab8022001c85840a5800e436a046c02d0042001c4799028804300440348189011a1aec010841715190086046802d014a116419f86a90156008446788231062021406240ab8d7610bc20b8fb2814b0234016803d0d7610bc20b8fba807b00f4016802b80561aec047c0bf000500f62b380110d761aa401e808f017e02ac0998727000e54bc3ce90d8811f0cfc01e856700221aec00986a9017e00a4055808f0e4e43647ac80310f39023e2b380110d7602fc3bf8013005601ac023803d098a139c26785752396082c9bb403d8ace004400986a9011e00f404a80ab005209e47df8fc109ce1e7204ac0bf0d75023e354800721b200448588923119a21ac35d80851eb202fc01882e721b501d60148f44805701a400382cf00231aec354800700ea02940058085017e004486c90d51eb2436c0158861119a1fc443582e70492023a008c6bb014a02fc042800b012a0824028939310421fc4008808f033e02cc4f784eb05c90046052800b012a014435d80bf04124e4c40e88c900ea1aa48e7923d236e0294008800700d2004c5a581b4814b029400980bd085e00a47df40bd814a030403482c100ea1aa404280bd018610bc7b840c3807a1aa426d8ade817b3eec05e911881830294003801300520fc406240a580d20b0403a80070d761aa401680511112029486c90d501ae115c86880c110c202fc86d40c1a136004c35d80c1118d029603a8889000e1aec034802d082e0cec1ef80510582035c22b80a520f23efc8e7817109be072c89f80c306620822061c0a5223a46ec35d801304662064060d215194e060406340a58d52181c4c680a4817b19a40a1408f800e1aec20b833b07be014403a86a920ea40a483c89870bad01d603a80c100d201d4160808f010a183405e82831032207490988c908b218341f880130d52029443e896f035d02f6047803d00ea01a416080850d5202f2060c45b005901d604780750d761aa400580bf012a00d4104802d00a20cec1199079103a232491e845520d9023e03a8007067640a203ac085027601a400986a900ea0b0c16083df08b61164016808f21b2434484d883305a22dfc7658ab6811f1aa404780bd9f7e2c1c7b8408f805a18343548283103a23240528a8c80eb1aec0058007017e023c7df90d923ae0254455802d104211543f891bb00ea2472047c00723ca1aec05f8011001601a435480bd005a014422a80df01820cd492086630cce20847d987f1049e023c6ce40c18c06001c8f2800b0d523d6486880ff174d02f635d80bf000e004400580690d520fc404a846121b613b45738adf0cc60d2c84d40ab81860302052d23d06ea445a04ac08501161aec05f842f1f81022e2708e008023001caac801080d30d2435d40118d76105c008805107e2022c35d4011a74e1aec008830f0d364fbc00e818b027206d4744839505320a8c04a8bc514162fac5dc820711e2215c425853726f24d6c5ea8b3100d22f8a04ac011272d) (q (ReplayFast.packedGroup 6 0x36418c8e2e803b1aec00987cf0d0a07640ed801d043a0dc45e786bb000e03649298e2e803b1f3c34281d90d76001caac834901b21af434e83150039015608380a6803f1d84275801e8017116c00540518df61f049f6404f86da0032026c39b00a9010600682ae807b06f47e9403b873a02d201bc1c9013500c61a380bc803f181c98c8329268d00560ec855e801f1244246803c8013050c00483f110b9000e00a86bb0006003c006815903224a8400f82f505e603742a08130803f06e40078159254206d400685410321005600a801b801a197a00ac18b001e0034003801b06561a740148041002a1144051818d10ba3b2c9f2401b8022003c0038015017e007c208801b25421f440188427155900c61088010803f007c0c580bf001a003c00382c7059e38bc4588370803f003410e401baa3a4b1200ac00f0316001c167808f0d76003c0c58007059e035c014800f002a4a840c58007059e115c0fb801b001e005495081a68037003c0c580072a8200a400a92a1000642ac00d8071036a0bec097811f254615b40b4401b840a473200ac18b001e001c167808f0d760562001c01f00360054007818b006203c495080f3006e03d400382cf0d7602fc001803b254203cc9b980f7002200a41ce8aad0856005a01dc00703c21f5c06380f700f60e7400b403783021df2018c00d003e14f4061401f801a007c29e853f159d007e00a82fd001e007c95080310035007e00687348037005400781592542006c55780f08037003c0ac92a1001a064400a801b0602078c566401b801a06442a080c6802b006c00a8ba88037048c00792a1006e0562007c18b0036003c09183b102b2007c5d480378f9e085200fc01b002b00349cb400f83160ec4007800d00360c3c17d807105ee2a842a081f3118a0744008400f801a006c187800f019e1504064400f8036062c1d88159118a03bc072869302ca01641dd8051074e00dc0bd83bd009a1d0408a81fd001a0c3c3dc8395019206c400a885f10ae048469980670a5e056c385800f14d63b2c31686e88037062c1d8800d02f2006c00f82fd05a614f40f98031918a013c626401f8036062c1de83a7077605e41ca800d01ee03cc07a81290186049c3dc86b503fa1d040bd885b10be215c42c882f1166202c42588dd26f20dfc02a801f157607cc2bc854127024a446cb85e7053a49843958033252a024c08e92930cd21b7c914824b0501006e0c583bd074e0eec00682f105e607bc0eb810b00761ebc3a0817b003605f438680310a4e07ca018c2f305e205e446280e905e207940af80ec8037062c1dd82f103ae0e9c179810b02f60ef40f78741001a00ec3d78179072a0794076801b02ea01cc0f988c5017603a401880e502fe0234193830a80e700342a0803a80371ebc00d40678e820f34425822505ae4de2028cb2716560bdc08f404f890a0042026cbcb175e0bdc0524037976e2e7c17b8108801f253c092400d801e00341b58158801b062c16d818b009e0034015c0071711003601b818b015e0144a6d9297001a1f0433c8067054e0af4015400d86d6003c0e98051001e00dc1b5800d00e6159c027818b000e0d9460b89310666090402d8e97054e06bc8fe93cf027e01c40c1804d1c2a125406f4051809e00341b58037001e062c0668089098a001c4988333014205b414c80508113003c1b580cd006e003403980890a0e1ce4027800d006e003c0c584610426154406a86a52646066c10082a30ead03565178332819b013c131818a815f062c027818880e71424066404f801a013c057800f06d6001c0c58931182e0d9401b8073017e33ba057cc17006e062c160840b10b901ce0968a7528e60352027c007031624c41b2800d06d600dc0078395033e1f0437d894b134e1a443cd89590e8a04b4039835504164c22006c36b006e003c0c580410052001c4988343067605b400680891bd6068c207867704f2067c0aa804e801b001c01b818b001e0cec34e8343126200a41b5814f03521be40e9819f002e02bc2c9858b026a003442e40af885e147a039d1fd0c564f3c4e0404f80e214d406f403786ca00dc308804f001e4f52027c00f006e18445cb804e80a30504038404f806e1ce400783f100e6203c340955105da0774342814300a2238201bc36b00e6003c014816d101e00fc0278539006e0382027c00f0a7214fc2968089032e013c37f81e880e70dac007895123fa04fc003818b00e604ec020894b12620d0c19d9297058e0b3c4a9829900d6053c0574073a3fa003c4a88073001e04fc03894e5021a05c40b64141815e05040c14199830601c206fc965019d013e0cc804f05fe037a0ccc2fd060232c20c1c11f06062caa076c06905e62b12007c7c90022494c90f818306d6003c17882fd01da12040788783018e14e40ba418383060dac007418380221f2490f86bb03061e0c92983d7033214e40f8421580221214929921f1745084690f8182841714940444209802e09fc010415782ae034204ac0e70a8602520ffc2e11231072e156831b03fd065e0e581971611081ea84909c840b1aec2b180708047008c14d4037804600da089c0230225075e01181d681fb008c07e420380463142097c023025d0136011804c815f008c057402b80561e8a0fbc023069d07d6011834483e7008c15241f180460a3a070c02301c1) (ReplayFast.packedGroup 6 0xc4006805f06e100fe1b6803b008200c41168019065a015c136802704622084955832b06da0c9c14b83590086550401f80310096018c107805480c751cc171824d0152034c0c78207021a539408c920c807f08b4020803100320a5c19380572a82010c34e832d00960cac282877f026e2b0411380d1012e00fa02bc22d064e0b3c037404180ae0104136801280af01041368019027e49d474b404180da0db41b4803b065a08b4020806305160d8c1b6832b126251cc283947300824f3c06c832500ae2bea031c06d00820c9c00c822d052e0cb412f861b00c60c7407c80db05620bac9c5406386d201bc116801906560cb4020825b0c360a5c12e825f064e1a74021879503fe0c7c5488c2c80830104001405f86b201c2020c36d06d203a2008c00d002100ce0198040806f006403e8726803f00647958fa51e823e9c00f8fa080570b3c04c80e5006d00662b2806d00560da400c402b80560d4200cc05f0032018c28d82570f06164c4d680e880bf1594036802b0172105c0868369051201d40e6805f030a019a03ac0b90c2e138c3934055814a028c29d80a8805701542b2806d051200ac0a281c1010201141b48c1701d226b40c785930f42053457d40558aca01b4015804507d207340a281c1102602041b48c17026a079c04f820f0612064a015c1450aca01b41448417045a2d44032802b02960b2402a8af480570a2460b80650296118416782c90d2e00aca9b8675019e186c0538555038901ce34b833900d101c609f806d801a0c3c2a1804f1ee601b495080cc80db090c066404d809a01b456280710a86315a036c06d07ae0292036c06d060601c42a180c280e30db4001406d811a000c2a1836d00ed01a6043808f00ea20240454031809e1844050806d00d203a43408a9503ea00c4065852d19660c0c03940318a8614ac018406f83160db401d406986d2008a02dc2fd060601c202cc5370a862142028c07900f6005201dc0b50a860382007c00d00a200ec00780de807700a406a805300763ef2028c051007700ec03c805880a30034029802929ca0144069878300de150c04440518a7201ba01dc11500e2124401d872901aa014c08980291f7900ee0ef830f03da1e0c5e2403583f607e400a40338e5203c2011c36b00a5005602780ab004600540738051026612e429980c0802b01a407a8015006a0214019803b0d6900ce07a808500d20e7400a80350e7e02ac02d80330dc60a72011c1110046024c9e680c0812704cc29980fc8067005401a80f5010a15b42b980c10972039a011c11100660e9407980e700464a840604023822200cc00a80350e7e03d404987bb0b6e4df4063868d079a021401185bb115a089417a80c906de02ac3878363016500ce07a8085042e03040e18111020203d4042805101ce024c2db8023006501463fe8110802b044400a80a5009b0da40014033a66e22bc46e8807115a212c2bc874107360dfc16e92b5061a04ec36e83b10259005600a80e7097203043a480510a7a02aa00ac015015600cc29580bc806702ac01980c1017614dc09940158066030470785870f96003400a85c3096e076c0ee89192aa21764329823b2aca4cfa00ac03301820dac03483c70f96024c70780eb0d16161c02687b1017a0d9c0598717002a0ae43a08707020100560b0871707fa225443f850d08da125c21d80150b8501360498483268203aa019c5b7004600cc07b80cc806703d40429337115e237440388ad109615e40ce82d126fa04040d589eb124e0b741bf9255106a0134019811d0ffd013607a8085009a03f61b580aa81ef03d40ce808504721c1c332810081eb0b6c08840f38e96541a078c647002102be0b380ae81df138c83b40ed8ec200e410685d304b1012602480210eca1d9c8f0409791a60a4c3b0841e8023025c03840098022002202ec01100b903a6008820281a700440694071802201c2072c011038d00c600880308173004405c40e1802204aa06fc01102ad037600881d281b3004436940d580220e1a04fc011013d034600881be819f00441ee404180220102066c01102d902d60088176815f00440ae40a98022054a052c01102a1028e008814881430044a5e409b8022050a049c0110261023e008810e811b0044566408b80220342043c011010d02260088cbc80ef00446394075802201d2039c0111a1901be0088ae880cf004407e40538022197a021c007058d008e00880228037006c00ec011003a2d7c17e8086803b0c0417f808a803700440cc401380360046009807300a60dc43e8921f003a019c0c38010803b0074021405380a60d84003807300ce007400986bb08a254ac09c405392c6001c0398067003a004c1ae86bb027201dc05f833b00a60224318956500de4ed41ad831108ce06ec0d98e891486168a044c0730d7601dc00981d480cf1f3c90f806700e7004c00640678f9e1a140ed801300522aec00e8afb00ce087454a806d10ba2c5c58140679112161c0098abb0b8a29845e683708087001c0214059822a01ec034401d802600a400e806700e6016442e40738d76556403b405980ce016400e80132aca05bc99140678026000a02cc01d0d7602fc00980591d960e0202cd3a701521aea00ec013003a4fbc001401d803a004c001928103150076009800d003a1aec0038013043a0dc49df84510152)))) (q (q (ReplayFast.packedGroup 5 0x34f47bc8f2b1f4e01f42b394b11d7a13f408d8373032a00d43ac875b078606b407d80910b65000619e826d045a006400281cb194a2084955800d000205c400a80ff200652247f54001867a09b41168019000a072c652881f11a220843f88819022e181c00685d720823f6413e800101fe1b1c27e80150162073c234831702e62b5a002c26d001a08b4018800506760d0c0138231103e23440058021059e116c01291470092478413891da804b0064005843908663efa010c36d06d200ea005c26d006200141a1802704622074464881f11a20cec005845b08ae008402180491325008640e88c900324bd49ec872b237a10dc7db400b8062001419d822d00320a5c1b6836923d600ea002c03104da003400c800b00423f3c7c18f4b0c02196440f88d1004a00f422d833d000a3f2c0a38040804b09b40188019001600847e78659103e2344012833d007900860058031003209b43038775103e2344015802f007e116c010845700963f2201fc00d003200c47c0833d1fa2116c13e8fc8805f00640188f33045a0da403782cf29da1e1c19983a7053253947de810300d100ae1368775103a2324303800b003200ac017845b002e115c02593d91f6900be40e88c900320cf422b92f527b21cac7db402b84da1dd441092ab001a00ac19e92f50e5604f42eb811d00b100ae116803100320a5c8f580e4801700c4136800d001600ac21c914721120d0426f845b23b500ae005826d005e08bc40e88c9006210e4015845b0042115c02a91bf11d64732015c00b087209b4017822f103e234441092ab00620cf422d8457008600fc47591c0801709b4017822f10424aac018800d0016009419e8439228e4224a4491e0804b08b40188019052e0da4006812d23d600ac04c400b845a00c400c829706d20034005812d23d60394012802b89f202ba012c0250055002e018822d00ae017c21a8455001603fc487405f80ae0da435680e529da1e1c19983a7053201a407f81050015015e19e826d005e08bc40c8117045a00c41b4800d0872015c8a1901b23ba420ca5880ff06e601bc199829900e61ac43604057867a10e4136802f045e20843f8803100ae00c412480ed2045015e19e836d06d23f7c2eb806f01fe1d843c38094809709b43ba881d1192003400c8767243a3d0c0258f7a80ab181c136800d0ece48748389135009706840204043801a44f48e6827d23a9010626f8ebc807f003401f920d023a10d489e403f801a412c13e9082807b003400c803d1f9e3d2c63c8f82801b00340208031003208b4195832d00be01b43d3818b000609e413d816b126222aca3982c51f8500361b48041007e) (ReplayFast.packedGroup 4 0x203c0044015845a004c16780d7001600040068019025a02fc09f82090006020c00792a106c247f44078019045a026c855400f801e006c02d82ff072e023a009c3950016000400c822d07760ec41d383bd001e007406e805b05fe07f4478808f00d2217c0bd829910160ccc05681a500722c1c009809c80170004036400580a201b2000c00500020064546400184da00640008343002a007c005804700d61c9c2628deb25a1002e11680010676002a00fc26d00020cec00c8015002e1dd440f88d1068600140068f791f4e1b1c48184c5003e011c0358deb0345007e13680010676006400a80170eea207c468800506863e9c0068f790d8e240c19d822d059e059a00ac42f0029000600f8019000a000401080bf036d0086002826d006d000600f800104da08b400c80050396329440e88c9005a008405f833d1f46005c355923f1f3611644918fa080430034002801f00323de47a0800104da08b40e58ca5103e23447d386c7120a3e8422c88eb1f35007e00a8021004a02fc00f4025800a09b4393842b02c500862188014803f09b4393842b01dd0056002843500590006000822d00170db41b482cf00750006002826d067a0004217803680030cf41ca826d045a006400281cb194a207c46888212556206408b860706d200340008f41003e)) (q (ReplayFast.packedGroup 3 0x6c14c8013001a115c00180728017013c1b4800b008a0a240a281cd010201840098025003a1e8462e814d0046164c013400b86d2013c5a880650512052c0a28bed0f0e0b2401280170016003c00c81eb075a1402001c021020a040c001402b85a201fa013c05d0099009616880e8804726b4026400180020e12010c0012655007e0008286803b200c026401b841e013200cc3230099005e9e7804c802b00040624013800202da007c2ed009900363c0804c80170a9c026400980023d72001cf27000300040c58001001a0064116800b00260b3c06b8015000609e40418017001e4a841b080230002000c00c813f23fa) (q (ReplayFast.packedGroup 1 0xc02780530066004409f8029000e0d848fe8000800b0014004400b8052000e11c800300620a5400a400380160a5c1b18369003e0004015956501c6) (ReplayFast.packedGroup 0 0x183690002062a001c06f0003001c0008003009e014c00580048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33406 : (runProg 6 (evenMask 217) (s33406,get4 s33406 0) p33406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h88 h90 h92 h100 h102 h104 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R Z6999 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4772,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1791,(R Z5326 u22 22),Z1791,Z1791⟩,⟨(R u49 Z2545 49),Z6234,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z179,Z3689,Z7162,Z179⟩,⟨(R Z994 u28 28),Z4900,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u36 Z2035 36),Z5643,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6534,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z366,Z3883,(R (R Z7381 u104 104) u118 118),Z366⟩,⟨(R u24 Z1201 24),(R Z5039 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2183 u108 108),Z5854,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3008,(R Z6668 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z645 79),Z4350,Z7738,(R u79 Z645 79)⟩,⟨Z1471,Z5189,Z1471,Z1471⟩,⟨(R Z2372 u38 38),Z6090,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3229 u118 118),Z6815,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z7034 u118 118),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4796 u22 22),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5400 u22 22),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2597 49),Z6272,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7217,(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),(R Z4926 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,Z5728,Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6560,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4034,(R Z7581 u104 104),(R u1 Z421 1)⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨(R u44 Z2245 44),Z5891,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3056 127),(R Z6711 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z4634,Z7767,Z690⟩,⟨(R (R Z1525 u22 22) u26 26),Z5211,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u102 Z2394 102),Z6130,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3257 127),Z6844,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,Z7097,(R u65 Z63 65)⟩,⟨(R u90 Z908 90),Z4846,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1893 u38 38),Z5436,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2656,Z6336,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z282 102),Z3774,Z7253,(R u102 Z282 102)⟩,⟨Z1110,(R (R Z4950 u22 22) u76 76),Z1110,Z1110⟩,⟨Z2134,Z5752,Z2134,Z2134⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6592,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z472,(R Z4114 u76 76),(R Z7617 u104 104),Z472⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5090,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u44 Z2261 44),Z5991,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3128 63),Z6738,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z718,Z4698,Z7816,Z718⟩,⟨Z1546,Z5261,Z1546,Z1546⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6164 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3291 127),(R Z6868 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z7133,(R u65 Z116 65)⟩,⟨Z960,Z4881,Z960,Z960⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5491,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2699 u100 100),Z6494,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u15 Z314 15),Z3849,Z7291,(R u15 Z314 15)⟩,⟨Z1167,(R Z5004 u76 76),Z1167,Z1167⟩,⟨(R u44 Z2150 44),Z5832,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2968,(R Z6631 u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z531 15),(R Z4300 u22 22),Z7708,(R u15 Z531 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5146,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2344,(R Z6023 u118 118),Z2344,Z2344⟩,⟨Z3194,Z6763,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),(R Z4747 u76 76),(R Z7852 u118 118),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5301,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6202,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R Z6899 u118 118),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z7009 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4778,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R Z5365 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6252,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3696,(R Z7170 u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨(R u92 Z1004 92),(R (R Z4905 u22 22) u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2039,Z5661,Z2039,Z2039⟩,⟨(R u63 Z2811 63),Z6539,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z380,Z3931,Z7441,Z380⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z5043 u76 76),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R Z2188 u108 108),Z5858,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3012,Z6691,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z656 79),Z4364,Z7745,(R u79 Z656 79)⟩,⟨Z1493,(R Z5195 u22 22),Z1493,Z1493⟩,⟨Z2377,Z6099,Z2377,Z2377⟩,⟨(R u63 Z3239 63),Z6830,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7046 u104 104),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4802,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1830 36),(R Z5404 u22 22),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2622 113),Z6284,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3749,Z7226,(R u65 Z238 65)⟩,⟨Z1057,(R Z4933 u76 76),Z1057,Z1057⟩,⟨Z2109,Z5735,Z2109,Z2109⟩,⟨Z2859,Z6566,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z4046,(R Z7590 u104 104),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5061,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u44 Z2249 44),Z5959,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3071,Z6720,Z3071,Z3071⟩⟩,⟨⟨Z695,Z4654,(R (R Z7780 u104 104) u118 118),Z695⟩,⟨(R u90 Z1532 90),Z5218,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6140,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6849 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z7103,(R u65 Z67 65)⟩,⟨Z922,Z4852,Z922,Z922⟩,⟨(R u102 Z1900 102),Z5452,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2669,Z6348,Z2669,Z2669⟩⟩,⟨⟨(R u102 Z286 102),Z3813,(R Z7258 u104 104),(R u102 Z286 102)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4960 u76 76),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u44 Z2138 44),Z5820,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u49 Z2927 49),Z6600,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4146,Z7631,(R Z484 u26 26)⟩,⟨(R u90 Z1334 90),Z5100,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2303,Z5998,Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z6745,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z722,Z4721,(R (R Z7821 u104 104) u118 118),Z722⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5266,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6170,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),Z6878,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R Z7138 u104 104),(R u65 Z127 65)⟩,⟨Z967,Z4886,Z967,Z967⟩,⟨Z1977,Z5496,Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R Z6506 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R Z7346 u104 104),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z5009 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2154,Z5838,Z2154,Z2154⟩,⟨(R Z2988 u26 26),(R Z6640 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4306 u22 22),(R Z7715 u104 104),(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5169,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2349,Z6034,Z2349,Z2349⟩,⟨Z3199,(R Z6772 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z750 79),Z4751,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5308,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6208 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z7019 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4783,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5370 u22 22),Z1817,Z1817⟩,⟨(R u113 Z2570 113),Z6258,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3704,(R Z7181 u104 104),(R u1 Z195 1)⟩,⟨(R u92 Z1011 92),(R Z4915 u76 76),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨(R u36 Z2049 36),Z5698,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2824 63),(R Z6544 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3982,(R Z7451 u118 118),(R (R Z402 u88 88) u104 104)⟩,⟨Z1248,(R Z5047 u76 76),Z1248,Z1248⟩,⟨Z2230,Z5864,Z2230,Z2230⟩,⟨(R u63 Z3031 63),Z6700,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4522,(R (R Z7752 u104 104) u118 118),(R u79 Z660 79)⟩,⟨Z1497,(R Z5201 u22 22),Z1497,Z1497⟩,⟨(R u102 Z2383 102),Z6106,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),Z6835,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,Z7058,(R u1 Z39 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4808,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1834 36),(R Z5409 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2633 113),Z6292,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3761,(R Z7241 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1064,(R (R Z4937 u22 22) u76 76),Z1064,Z1064⟩,⟨Z2115,Z5740,Z2115,Z2115⟩,⟨(R u24 Z2875 24),Z6572,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4064 u76 76),Z7604,(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),Z5069,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5964,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u92 Z3106 92),Z6727,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z705,Z4668,(R Z7794 u118 118),Z705⟩,⟨(R u90 Z1537 90),Z5243,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z6855,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z7121 u104 104),(R u65 Z71 65)⟩,⟨Z935,Z4856,Z935,Z935⟩,⟨Z1911,Z5458,Z1911,Z1911⟩,⟨Z2686,Z6416,Z2686,Z2686⟩⟩,⟨⟨Z290,Z3823,(R Z7265 u104 104),Z290⟩,⟨Z1129,(R Z4965 u76 76),Z1129,Z1129⟩,⟨Z2142,Z5824,Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4210,Z7691,(R u90 Z502 90)⟩,⟨Z1356,Z5134,Z1356,Z1356⟩,⟨Z2326,(R Z6003 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6751,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4736 u76 76),(R Z7829 u104 104),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5289,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6184,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),Z6882,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z139,Z3661,Z7149,Z139⟩,⟨Z973,Z4891,Z973,Z973⟩,⟨Z2002,Z5504,Z2002,Z2002⟩,⟨(R u113 Z2743 113),Z6522,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R Z7355 u104 104),(R u79 Z341 79)⟩,⟨(R u24 Z1187 24),(R Z5030 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2168,Z5843,Z2168,Z2168⟩,⟨(R u90 Z2995 90),(R (R Z6646 u104 104) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4311 u22 22),Z7722,(R u44 Z580 44)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5177,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2355,Z6050,Z2355,Z2355⟩,⟨Z3215,(R Z6786 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z5315 u22 22),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6222,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,Z6965,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z7025 u118 118),(R u65 Z24 65)⟩,⟨(R Z810 u76 76),(R Z4788 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1822 36),(R Z5394 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2577 113),(R Z6266 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,Z7187,(R u1 Z211 1)⟩,⟨Z1023,(R Z4919 u76 76),Z1023,Z1023⟩,⟨Z2084,Z5706,Z2084,Z2084⟩,⟨(R u127 Z2840 127),Z6554,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3998,(R Z7470 u104 104),Z406⟩,⟨(R u90 Z1262 90),(R Z5051 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2240 u108 108),Z5868,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z682,Z4546,Z7763,Z682⟩,⟨Z1504,(R Z5205 u22 22),Z1504,Z1504⟩,⟨(R u102 Z2389 102),Z6118,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3253 127),Z6839,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,Z7074,(R u1 Z43 1)⟩,⟨(R u90 Z901 90),Z4812,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5414 u22 22),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2645,Z6314,Z2645,Z2645⟩⟩,⟨⟨Z275,Z3765,Z7247,Z275⟩,⟨Z1074,(R (R Z4945 u22 22) u76 76),Z1074,Z1074⟩,⟨Z2125,Z5748,Z2125,Z2125⟩,⟨(R (R Z2907 u88 88) u118 118),Z6580,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z455,(R Z4098 u76 76),(R Z7612 u104 104),Z455⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5077 u22 22),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5978,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u92 Z3115 92),Z6731,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z713,Z4682,(R Z7800 u104 104),Z713⟩,⟨Z1541,Z5254,Z1541,Z1541⟩,⟨(R u44 Z2465 44),Z6158,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u63 Z3271 63),(R Z6863 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,Z7128,(R u1 Z92 1)⟩,⟨Z940,Z4877,Z940,Z940⟩,⟨(R u102 Z1959 102),Z5463,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2695,Z6440,Z2695,Z2695⟩⟩,⟨⟨Z294,Z3843,(R (R Z7276 u104 104) u118 118),Z294⟩,⟨(R u24 Z1135 24),(R Z4997 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z6622 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4254 u22 22),Z7696,(R Z507 u76 76)⟩,⟨(R u92 Z1369 92),Z5140,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2339,Z6016,Z2339,Z2339⟩,⟨Z3177,(R Z6757 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),(R Z4743 u76 76),Z7839,(R u79 Z742 79)⟩,⟨(R Z1629 u28 28),Z5296,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2525 113),Z6195,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z6891,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3668,(R (R Z7156 u104 104) u118 118),(R u36 Z160 36)⟩,⟨(R u24 Z982 24),Z4896,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2024 u104 104),Z5601,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2755,(R Z6528 u118 118),Z2755,Z2755⟩⟩,⟨⟨Z353,Z3879,(R Z7370 u104 104),Z353⟩,⟨(R u24 Z1191 24),(R Z5034 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2179,Z5848,Z2179,Z2179⟩,⟨Z3003,(R Z6652 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z620 15),Z4327,Z7731,(R u15 Z620 15)⟩,⟨Z1464,Z5185,Z1464,Z1464⟩,⟨Z2364,Z6068,Z2364,Z2364⟩,⟨(R Z3225 u118 118),Z6808,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z759 15),Z4767,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1762 u100 100),(R Z5322 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2541,(R Z6228 u118 118),Z2541,Z2541⟩,⟨Z3413,Z6989,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,Z7000,(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4773,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,(R Z5349 u22 22),Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6242,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3690,Z7167,(R Z188 u76 76)⟩,⟨(R u92 Z998 92),Z4901,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u36 Z2036 36),Z5656,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6535,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u24 Z369 24),Z3885,(R Z7382 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1202 24),(R Z5040 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2184 u108 108),Z5855,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z3009 90),Z6670,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4354,(R Z7739 u118 118),(R u79 Z646 79)⟩,⟨Z1478,Z5191,Z1478,Z1478⟩,⟨(R Z2374 u38 38),Z6091,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3233 63),(R Z6816 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z7035,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4797 u22 22),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5401 u22 22),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2598 49),Z6278,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3745,Z7218,(R u65 Z227 65)⟩,⟨Z1051,(R Z4929 u76 76),Z1051,Z1051⟩,⟨Z2105,Z5729,Z2105,Z2105⟩,⟨(R u127 Z2850 127),(R Z6562 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4038,Z7582,(R u1 Z423 1)⟩,⟨Z1280,(R Z5056 u76 76),Z1280,Z1280⟩,⟨(R u44 Z2246 44),Z5915,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3061 127),(R Z6712 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z691,Z4636,(R Z7768 u118 118),Z691⟩,⟨(R u90 Z1527 90),Z5214,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2397,Z6131,Z2397,Z2397⟩,⟨(R u127 Z3258 127),Z6845,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7098,(R u65 Z64 65)⟩,⟨(R u90 Z910 90),Z4847,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1894 u38 38),Z5441,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2664 36),Z6338,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,Z7254,(R u102 Z283 102)⟩,⟨Z1119,(R (R Z4951 u22 22) u76 76),Z1119,Z1119⟩,⟨Z2135,Z5817,Z2135,Z2135⟩,⟨Z2912,(R Z6594 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z480 u26 26),(R Z4115 u76 76),Z7627,(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5091,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5994,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u63 Z3140 63),Z6740,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z719,Z4710,(R Z7817 u118 118),Z719⟩,⟨Z1550,Z5262,Z1550,Z1550⟩,⟨(R Z2504 u104 104),Z6166,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),Z6871,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z7134,(R u65 Z117 65)⟩,⟨Z964,Z4882,Z964,Z964⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5492,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2700,Z6495,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3854,(R Z7292 u118 118),(R u15 Z317 15)⟩,⟨Z1168,(R Z5005 u76 76),Z1168,Z1168⟩,⟨(R u44 Z2151 44),Z5833,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2977,(R Z6632 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),(R Z4302 u22 22),Z7709,(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5147,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2345,Z6026,Z2345,Z2345⟩,⟨Z3195,Z6768,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),(R Z4748 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5303,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6204,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z6907,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,Z7015,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4780,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R Z5366 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z6254,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3697,Z7171,(R (R Z192 u76 76) u100 100)⟩,⟨(R u92 Z1005 92),(R Z4906 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2040,Z5662,Z2040,Z2040⟩,⟨(R u63 Z2814 63),Z6540,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z390,(R Z3974 u76 76),Z7445,Z390⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5044 u76 76),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u44 Z2191 44),Z5859,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3018,Z6692,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z657 79),Z4366,(R Z7746 u118 118),(R u79 Z657 79)⟩,⟨Z1494,(R Z5196 u22 22),Z1494,Z1494⟩,⟨(R u102 Z2379 102),Z6100,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3242 63),Z6831,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,Z7050,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4805,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1831 36),(R Z5405 u22 22),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2623 113),(R Z6286 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z7238,(R u65 Z239 65)⟩,⟨Z1058,(R Z4934 u76 76),Z1058,Z1058⟩,⟨Z2110,Z5736,Z2110,Z2110⟩,⟨Z2871,Z6567,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4058 u22 22) u76 76),Z7594,(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5062,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5960,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u44 Z3085 44),Z6721,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z697,Z4658,(R Z7781 u104 104),Z697⟩,⟨(R u90 Z1533 90),Z5219,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z6852,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7104,(R u65 Z68 65)⟩,⟨Z925,Z4853,Z925,Z925⟩,⟨(R u102 Z1901 102),Z5453,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2678,Z6408,Z2678,Z2678⟩⟩,⟨⟨Z287,Z3814,Z7262,Z287⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4962 u76 76),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u44 Z2139 44),Z5821,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2930 49),(R Z6602 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z491 90),Z4168,(R Z7632 u118 118),(R u90 Z491 90)⟩,⟨(R u90 Z1339 90),Z5101,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2304,Z5999,Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R Z6746 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z723,(R Z4733 u76 76),(R Z7822 u104 104),Z723⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5267,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z6172,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z6879 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,Z7142,(R u65 Z128 65)⟩,⟨Z969,Z4888,Z969,Z969⟩,⟨Z1978,Z5497,Z1978,Z1978⟩,⟨(R u49 Z2719 49),(R Z6507 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3861,Z7350,(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z5010 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,Z5839,Z2155,Z2155⟩,⟨(R Z2989 u26 26),(R Z6642 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4308 u22 22),(R (R Z7716 u104 104) u118 118),(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5173,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨Z3200,Z6775,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),(R Z4752 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5309,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6210,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z6961,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R (R Z7020 u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z792 79),(R Z4784 u22 22),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1819 36),(R Z5371 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2571 113),Z6260,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,Z7184,(R u1 Z200 1)⟩,⟨Z1012,(R Z4916 u76 76),Z1012,Z1012⟩,⟨Z2050,Z5700,Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6546,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3986 u22 22),Z7452,(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1256 u26 26),(R Z5048 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2236 u108 108),Z5865,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3035 63),(R Z6702 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z669,Z4527,(R Z7753 u104 104),Z669⟩,⟨Z1499,(R Z5202 u22 22),Z1499,Z1499⟩,⟨(R u102 Z2385 102),Z6108,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3250 127),Z6836,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7061 u104 104),(R u1 Z40 1)⟩,⟨(R Z887 u22 22),Z4809,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5411 u22 22),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u113 Z2634 113),Z6308,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3762,Z7244,(R (R Z271 u22 22) u38 38)⟩,⟨Z1070,(R (R Z4939 u22 22) u76 76),Z1070,Z1070⟩,⟨Z2116,Z5741,Z2116,Z2116⟩,⟨(R u24 Z2878 24),(R Z6574 u104 104),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4078 u76 76),Z7608,(R u65 Z449 65)⟩,⟨(R u90 Z1322 90),Z5070,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2254 44),Z5966,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3108,Z6728,Z3108,Z3108⟩⟩,⟨⟨Z707,Z4678,Z7795,Z707⟩,⟨(R u90 Z1538 90),Z5244,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6856 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z87,Z3602,Z7125,Z87⟩,⟨Z937,Z4857,Z937,Z937⟩,⟨Z1923,Z5460,Z1923,Z1923⟩,⟨Z2688,(R Z6422 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u102 Z291 102),Z3829,(R Z7272 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z1130 24),(R Z4980 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2143,Z5825,Z2143,Z2143⟩,⟨(R u113 Z2946 113),Z6618,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z503,Z4238,Z7693,Z503⟩,⟨(R Z1362 u28 28),Z5135,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2327,(R Z6004 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z6753,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4738 u76 76),(R (R Z7830 u104 104) u118 118),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5292,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6190,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R Z6883 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7152 u104 104),Z141⟩,⟨Z974,Z4892,Z974,Z974⟩,⟨Z2015,Z5506,Z2015,Z2015⟩,⟨(R u113 Z2744 113),Z6523,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,Z7359,(R u79 Z343 79)⟩,⟨(R u24 Z1188 24),(R Z5031 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2169,Z5844,Z2169,Z2169⟩,⟨(R u90 Z2998 90),(R (R Z6647 u104 104) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u44 Z583 44),Z4318,Z7727,(R u44 Z583 44)⟩,⟨Z1447,Z5179,Z1447,Z1447⟩,⟨Z2358,Z6058,Z2358,Z2358⟩,⟨Z3219,Z6790,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z755 79),Z4764,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u38 38),(R Z5316 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2538 113),Z6223,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z6970,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7031,(R u65 Z25 65)⟩,⟨Z811,(R Z4791 u22 22),Z811,Z811⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5395 u22 22),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2593 u118 118),(R Z6267 u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R Z7195 u104 104),(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R Z4920 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2089,Z5707,Z2089,Z2089⟩,⟨(R u127 Z2841 127),Z6555,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4002,(R Z7471 u104 104),(R u1 Z408 1)⟩,⟨(R u90 Z1267 90),(R Z5052 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6707,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z683,Z4548,(R Z7764 u118 118),Z683⟩,⟨Z1510,(R Z5206 u22 22),Z1510,Z1510⟩,⟨Z2390,Z6120,Z2390,Z2390⟩,⟨(R u127 Z3254 127),Z6840,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z7075 u104 104),(R u1 Z44 1)⟩,⟨Z903,Z4827,Z903,Z903⟩,⟨Z1871,(R Z5415 u22 22),Z1871,Z1871⟩,⟨Z2647,Z6316,Z2647,Z2647⟩⟩,⟨⟨Z276,Z3769,Z7248,Z276⟩,⟨Z1075,(R (R Z4946 u22 22) u76 76),Z1075,Z1075⟩,⟨Z2130,Z5749,Z2130,Z2130⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6588,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z459,(R Z4100 u76 76),(R Z7614 u104 104),Z459⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5084 u22 22),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u44 Z2258 44),Z5986,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3118 u108 108),Z6733,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z714,Z4688,(R (R Z7801 u104 104) u118 118),Z714⟩,⟨(R u90 Z1543 90),Z5255,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2478,Z6159,Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R Z6865 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7129,(R u1 Z100 1)⟩,⟨Z948,Z4878,Z948,Z948⟩,⟨(R u102 Z1968 102),Z5485,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2696 u100 100),(R Z6444 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z300,Z3845,(R Z7277 u104 104),Z300⟩,⟨(R u24 Z1136 24),(R Z4999 u76 76),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u44 Z2147 44),Z5829,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2961,(R Z6624 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z512,(R Z4266 u22 22),(R Z7698 u104 104),Z512⟩,⟨(R u92 Z1370 92),Z5141,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2340,Z6018,Z2340,Z2340⟩,⟨Z3182,Z6760,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),(R Z4744 u76 76),(R Z7849 u118 118),(R u79 Z743 79)⟩,⟨(R u92 Z1644 92),Z5297,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2526 113),Z6196,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R Z6894 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3670,(R Z7157 u104 104),(R u36 Z161 36)⟩,⟨(R u24 Z983 24),Z4897,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2025 u104 104),Z5605,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2774 u38 38),Z6530,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z356 24),Z3880,(R Z7377 u104 104),(R u24 Z356 24)⟩,⟨(R u24 Z1192 24),(R Z5036 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2180,Z5849,Z2180,Z2180⟩,⟨(R u90 Z3004 90),Z6662,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4338,(R Z7732 u118 118),(R u15 Z621 15)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨Z2367,Z6070,Z2367,Z2367⟩,⟨Z3226,Z6810,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z760 15),(R Z4768 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5323 u22 22),Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6230,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3415,(R Z6990 u118 118),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R Z7002 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4776,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,(R Z5352 u22 22),Z1809,Z1809⟩,⟨(R u49 Z2547 49),Z6244,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3692,(R Z7168 u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z999,Z4902,Z999,Z999⟩,⟨(R u36 Z2037 36),Z5659,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6536,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3886,Z7422,(R u24 Z372 24)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5041 u76 76),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R Z2185 u108 108),Z5856,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3010 90),Z6671,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4358,Z7740,(R u79 Z647 79)⟩,⟨Z1481,Z5192,Z1481,Z1481⟩,⟨Z2375,Z6092,Z2375,Z2375⟩,⟨(R u63 Z3235 63),Z6817,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7036 u118 118),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4798 u22 22),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1828 36),(R Z5402 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2610 49),Z6280,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3746,(R Z7220 u104 104),(R u65 Z232 65)⟩,⟨Z1052,(R Z4930 u76 76),Z1052,Z1052⟩,⟨Z2107,Z5730,Z2107,Z2107⟩,⟨(R u127 Z2852 127),(R Z6563 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4042,Z7585,(R u1 Z426 1)⟩,⟨Z1287,(R Z5057 u22 22),Z1287,Z1287⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5939,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3062 127),Z6713,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z692,Z4638,(R Z7776 u104 104),Z692⟩,⟨Z1528,Z5215,Z1528,Z1528⟩,⟨Z2401,Z6132,Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z6846 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7099,(R u65 Z65 65)⟩,⟨Z913,Z4848,Z913,Z913⟩,⟨(R Z1896 u38 38),Z5447,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2666 36),(R Z6344 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z284,Z3797,(R Z7255 u118 118),Z284⟩,⟨(R Z1123 u88 88),(R Z4955 u76 76),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R Z6596 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z481,(R Z4116 u76 76),Z7629,Z481⟩,⟨(R u90 Z1331 90),Z5095,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2295,Z5995,Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z6741 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z720,Z4714,(R Z7819 u104 104),Z720⟩,⟨Z1553,Z5264,Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u108 108),Z6167,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3293 127),(R Z6872 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R Z7135 u118 118),(R u65 Z118 65)⟩,⟨Z965,Z4884,Z965,Z965⟩,⟨(R (R u102 Z1975 102) u118 118),Z5493,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2705 49),Z6500,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3858,(R Z7300 u104 104),(R u15 Z320 15)⟩,⟨Z1174,(R Z5006 u76 76),Z1174,Z1174⟩,⟨(R u44 Z2152 44),Z5834,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,(R Z6638 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z551 79),(R Z4303 u22 22),(R Z7712 u104 104),(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5167,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2347,Z6027,Z2347,Z2347⟩,⟨Z3196,Z6769,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),(R Z4749 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5304,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6206 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R Z6910 u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R Z7016 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4781,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5368 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2551 49),Z6255,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3701,(R Z7172 u118 118),(R (R Z193 u76 76) u100 100)⟩,⟨Z1006,(R Z4909 u76 76),Z1006,Z1006⟩,⟨(R u36 Z2047 36),Z5692,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z2815 63),(R Z6542 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z3976 u76 76),(R Z7446 u104 104),(R Z400 u88 88)⟩,⟨Z1235,(R Z5045 u76 76),Z1235,Z1235⟩,⟨Z2215,Z5860,Z2215,Z2215⟩,⟨(R u63 Z3024 63),Z6698,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R Z7750 u104 104),(R u79 Z658 79)⟩,⟨Z1495,(R Z5197 u22 22),Z1495,Z1495⟩,⟨Z2381,Z6102,Z2381,Z2381⟩,⟨(R u63 Z3247 63),(R Z6832 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3509,(R Z7051 u118 118),(R u1 Z37 1)⟩,⟨Z864,Z4806,Z864,Z864⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5406 u22 22),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2624 113),(R Z6288 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3758,Z7239,Z247⟩,⟨Z1059,(R Z4935 u76 76),Z1059,Z1059⟩,⟨Z2112,Z5737,Z2112,Z2112⟩,⟨(R u24 Z2872 24),Z6568,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4060 u22 22) u76 76),(R Z7595 u118 118),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5066,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5962,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R Z3093 u28 28),Z6722,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z702,Z4660,Z7791,Z702⟩,⟨Z1534,Z5220,Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z6853,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7106,(R u65 Z69 65)⟩,⟨Z926,Z4854,Z926,Z926⟩,⟨(R u102 Z1905 102),Z5456,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2680,Z6410,Z2680,Z2680⟩⟩,⟨⟨(R u102 Z288 102),Z3816,(R Z7263 u118 118),(R u102 Z288 102)⟩,⟨(R Z1127 u118 118),(R Z4963 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z2140 44),Z5822,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u49 Z2932 49),(R Z6603 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z492,(R Z4190 u22 22),Z7688,Z492⟩,⟨Z1341,Z5116,Z1341,Z1341⟩,⟨Z2318,Z6000,Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6747,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4734 u76 76),(R Z7827 u104 104),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5286,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2512 49),Z6174,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3297 127),Z6880,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z7145 u104 104),(R u65 Z129 65)⟩,⟨Z970,Z4889,Z970,Z970⟩,⟨Z1998,Z5499,Z1998,Z1998⟩,⟨(R u113 Z2738 113),Z6512,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,Z7352,(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z5011 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2156,Z5840,Z2156,Z2156⟩,⟨(R Z2990 u26 26),(R Z6643 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4309 u22 22),(R Z7717 u104 104),(R Z562 u76 76)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5174,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2352,Z6040,Z2352,Z2352⟩,⟨Z3201,Z6776,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),Z4753,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5310,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6212,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R Z7021 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),(R Z4786 u22 22),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5372 u22 22),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2575 113),Z6262,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,Z7185,(R u1 Z201 1)⟩,⟨(R u92 Z1016 92),(R Z4917 u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2054 u38 38),Z5701,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2834 127),Z6547,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3990,(R Z7454 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1259 u26 26),(R Z5049 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2237 u108 108),Z5866,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6703 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z671,Z4538,Z7755,Z671⟩,⟨Z1500,(R Z5203 u22 22),Z1500,Z1500⟩,⟨Z2386,Z6110,Z2386,Z2386⟩,⟨(R u127 Z3251 127),(R Z6837 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7069,(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z4810,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5412 u22 22),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2635 113),Z6310,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3763,Z7245,(R (R Z272 u22 22) u38 38)⟩,⟨Z1071,(R (R Z4941 u22 22) u76 76),Z1071,Z1071⟩,⟨Z2119,Z5743,Z2119,Z2119⟩,⟨Z2880,(R Z6575 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z450 65),(R Z4080 u76 76),Z7609,(R u65 Z450 65)⟩,⟨(R u90 Z1323 90),Z5072,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u44 Z2255 44),Z5968,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u92 Z3110 92),(R Z6729 u118 118),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z708,Z4680,(R Z7797 u104 104),Z708⟩,⟨(R u90 Z1539 90),Z5246,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6155,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),Z6859,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7126 u118 118),Z88⟩,⟨Z938,Z4858,Z938,Z938⟩,⟨(R u102 Z1955 102),Z5461,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2691,(R Z6424 u104 104),Z2691,Z2691⟩⟩,⟨⟨(R u102 Z292 102),Z3830,(R Z7274 u104 104),(R u102 Z292 102)⟩,⟨(R u24 Z1132 24),(R Z4989 u76 76),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2144,Z5826,Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z6619,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4241,Z7694,(R u90 Z504 90)⟩,⟨(R Z1364 u28 28),Z5136,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6754,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4739 u76 76),(R Z7831 u104 104),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5294,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2519 49),Z6193,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3316,Z6884,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z158,Z3665,(R Z7154 u104 104),Z158⟩,⟨(R u24 Z976 24),Z4894,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2016,Z5507,Z2016,Z2016⟩,⟨(R u113 Z2745 113),Z6524,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R Z7360 u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1189 24),(R Z5032 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2170,Z5846,Z2170,Z2170⟩,⟨(R u90 Z3001 90),(R (R Z6648 u104 104) u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z586 u28 28),Z4322,(R Z7728 u118 118),(R Z586 u28 28)⟩,⟨Z1452,Z5183,Z1452,Z1452⟩,⟨Z2360,Z6062,Z2360,Z2360⟩,⟨Z3222,(R Z6791 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z757 79),Z4765,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1755 102),(R Z5319 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2539 113),Z6224,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3392,Z6983,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7032 u118 118),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4792 u22 22),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1824 36),(R Z5398 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2594,(R Z6268 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7199,(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),(R (R Z4921 u22 22) u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2095,Z5725,Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6558,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R (R Z7472 u104 104) u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1268 90),(R Z5053 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2243 44),Z5870,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3050 127),Z6708,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,Z4550,Z7765,Z688⟩,⟨Z1516,(R Z5207 u22 22),Z1516,Z1516⟩,⟨(R u102 Z2391 102),Z6126,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3255 127),(R Z6841 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,Z7078,(R u1 Z45 1)⟩,⟨(R u90 Z905 90),Z4836,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1885,(R Z5416 u22 22),Z1885,Z1885⟩,⟨Z2652,(R Z6322 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z277 102),Z3771,(R Z7250 u104 104),(R u102 Z277 102)⟩,⟨Z1107,(R (R Z4948 u22 22) u76 76),Z1107,Z1107⟩,⟨Z2131,Z5750,Z2131,Z2131⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6590,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z463,(R Z4106 u76 76),(R Z7615 u104 104),Z463⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5085 u22 22),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5989,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3124,Z6735,Z3124,Z3124⟩⟩,⟨⟨Z715,Z4694,(R Z7802 u104 104),Z715⟩,⟨(R u90 Z1544 90),Z5257,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2496,Z6160,Z2496,Z2496⟩,⟨(R u63 Z3273 63),(R Z6866 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R Z7130 u104 104),(R u1 Z104 1)⟩,⟨Z949,Z4879,Z949,Z949⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5486,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z2697 u100 100),Z6447,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3847,Z7282,(R u15 Z308 15)⟩,⟨Z1141,(R Z5000 u76 76),Z1141,Z1141⟩,⟨(R u44 Z2148 44),Z5830,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2965,Z6627,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),(R Z4270 u22 22),Z7702,(R u15 Z518 15)⟩,⟨(R u92 Z1375 92),Z5144,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2342,Z6019,Z2342,Z2342⟩,⟨Z3188,Z6761,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z744 79),(R Z4745 u76 76),Z7850,(R u79 Z744 79)⟩,⟨(R u92 Z1645 92),Z5299,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2527 113),Z6198,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z6897,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z162,Z3680,Z7159,Z162⟩,⟨Z986,Z4898,Z986,Z986⟩,⟨(R Z2027 u104 104),Z5606,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2775 u22 22),Z6531,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u24 Z359 24),Z3881,(R Z7379 u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1199 24),(R Z5037 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2181,Z5850,Z2181,Z2181⟩,⟨(R u90 Z3006 90),Z6663,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4342,Z7733,(R u15 Z622 15)⟩,⟨Z1469,Z5187,Z1469,Z1469⟩,⟨(R Z2369 u38 38),(R Z6075 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3227 u118 118),(R Z6811 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),Z4769,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1770 36),(R Z5324 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2543 49),Z6231,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6994 u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,Z7005,(R u1 Z7 1)⟩,⟨(R u15 Z766 15),Z4777,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1810,(R Z5360 u22 22),Z1810,Z1810⟩,⟨(R u49 Z2548 49),Z6250,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3694,Z7169,(R Z190 u100 100)⟩,⟨Z1000,Z4903,Z1000,Z1000⟩,⟨Z2038,Z5660,Z2038,Z2038⟩,⟨Z2806,Z6538,Z2806,Z2806⟩⟩,⟨⟨Z375,Z3915,(R Z7437 u104 104),Z375⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5042 u76 76),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R Z2186 u108 108),Z5857,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3011 90),Z6672,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4362,(R Z7741 u104 104),(R u79 Z648 79)⟩,⟨Z1482,(R Z5193 u22 22),Z1482,Z1482⟩,⟨(R u102 Z2376 102),(R Z6094 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3236 63),Z6829,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7043,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4801,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5403 u22 22),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2621 113),Z6282,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3747,(R Z7225 u118 118),(R u65 Z237 65)⟩,⟨Z1053,(R Z4931 u76 76),Z1053,Z1053⟩,⟨Z2108,Z5734,Z2108,Z2108⟩,⟨Z2855,(R Z6564 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z4044,Z7588,(R u65 Z434 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5058,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u44 Z2248 44),Z5942,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3063 127),Z6714,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,Z4652,(R Z7779 u104 104),Z694⟩,⟨(R u90 Z1531 90),Z5216,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6136,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z6847,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R Z7100 u104 104),(R u65 Z66 65)⟩,⟨Z917,Z4851,Z917,Z917⟩,⟨(R u102 Z1899 102),Z5451,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2667 36),Z6346,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z285,Z3810,Z7256,Z285⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4959 u76 76),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u44 Z2137 44),Z5819,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u49 Z2921 49),Z6599,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4130,(R Z7630 u118 118),(R Z483 u26 26)⟩,⟨(R u90 Z1333 90),Z5099,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2300,Z5996,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6744,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,Z4716,(R Z7820 u104 104),Z721⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5265,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z6168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),Z6873,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,Z7136,(R u65 Z126 65)⟩,⟨Z966,Z4885,Z966,Z966⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5495,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u49 Z2706 49),Z6504,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3859,Z7331,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z5008 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2153,Z5835,Z2153,Z2153⟩,⟨(R Z2987 u26 26),(R Z6639 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4304 u22 22),(R Z7714 u104 104),(R u79 Z555 79)⟩,⟨(R u92 Z1429 92),Z5168,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨Z3197,Z6770,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),(R Z4750 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5307,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6207 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z6915 u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z7018 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),Z4782,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z5369 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2569 113),Z6256,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z194,Z3703,Z7178,Z194⟩,⟨(R u92 Z1010 92),(R Z4910 u76 76),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R u36 Z2048 36),Z5694,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z2823 63),(R Z6543 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3978,Z7450,(R Z401 u104 104)⟩,⟨Z1247,(R Z5046 u76 76),Z1247,Z1247⟩,⟨Z2229,Z5863,Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z6699,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R Z7751 u104 104),(R u79 Z659 79)⟩,⟨Z1496,(R Z5200 u22 22),Z1496,Z1496⟩,⟨(R u102 Z2382 102),Z6104,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),Z6833,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3510,Z7055,(R u1 Z38 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4807,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5408 u22 22),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2632 113),Z6290,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3759,Z7240,(R Z269 u38 38)⟩,⟨Z1063,(R Z4936 u76 76),Z1063,Z1063⟩,⟨Z2113,Z5739,Z2113,Z2113⟩,⟨(R u24 Z2874 24),Z6570,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4062 u76 76),Z7596,(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),Z5068,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2252 44),Z5963,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3099,(R Z6724 u104 104),Z3099,Z3099⟩⟩,⟨⟨Z704,Z4661,(R Z7792 u118 118),Z704⟩,⟨Z1535,Z5221,Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6146,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6854 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z7118,(R u65 Z70 65)⟩,⟨Z934,Z4855,Z934,Z934⟩,⟨(R u102 Z1906 102),Z5457,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2684,Z6411,Z2684,Z2684⟩⟩,⟨⟨(R u102 Z289 102),Z3817,Z7264,(R u102 Z289 102)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4964 u76 76),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2141,Z5823,Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6604 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4194,(R Z7690 u104 104),(R u90 Z495 90)⟩,⟨Z1355,Z5131,Z1355,Z1355⟩,⟨Z2319,(R Z6002 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6748,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4735 u22 22) u76 76),(R (R Z7828 u104 104) u118 118),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5288,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6176,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R Z6881 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,Z7148,(R u65 Z130 65)⟩,⟨(R u24 Z971 24),Z4890,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2001,Z5503,Z2001,Z2001⟩,⟨(R u113 Z2739 113),Z6521,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,Z7354,(R u79 Z340 79)⟩,⟨Z1181,(R Z5029 u76 76),Z1181,Z1181⟩,⟨Z2167,Z5841,Z2167,Z2167⟩,⟨(R Z2991 u26 26),(R Z6644 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4310 u22 22),(R Z7721 u118 118),(R u44 Z569 44)⟩,⟨(R u92 Z1438 92),Z5175,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2354,Z6042,Z2354,Z2354⟩,⟨Z3209,Z6783,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z753 79),Z4756,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5311,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6220,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3376,(R Z6964 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7024,(R u65 Z23 65)⟩,⟨(R u79 Z794 79),(R Z4787 u22 22),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1821 36),(R Z5393 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2576 113),Z6264,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R Z7186 u118 118),(R u1 Z206 1)⟩,⟨(R Z1019 u88 88),(R Z4918 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u127 Z2837 127),Z6548,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3991,(R Z7461 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1260 u26 26),(R Z5050 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2238 u108 108),Z5867,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6704 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z676,Z4542,Z7758,Z676⟩,⟨Z1503,(R Z5204 u22 22),Z1503,Z1503⟩,⟨(R u102 Z2388 102),Z6112,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3252 127),Z6838,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,Z7072,(R u1 Z42 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4811,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z1837 36),(R Z5413 u22 22),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2636 113),Z6311,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3764,(R Z7246 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨Z1072,(R (R Z4944 u22 22) u76 76),Z1072,Z1072⟩,⟨Z2121,Z5747,Z2121,Z2121⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6576 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4096 u76 76),Z7611,(R u65 Z452 65)⟩,⟨(R u90 Z1324 90),(R Z5073 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5970,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u92 Z3112 92),Z6730,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z710,Z4681,(R Z7799 u104 104),Z710⟩,⟨Z1540,Z5247,Z1540,Z1540⟩,⟨Z2454,Z6156,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z6862,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,Z7127,(R u1 Z91 1)⟩,⟨Z939,Z4876,Z939,Z939⟩,⟨(R u102 Z1957 102),Z5462,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2694 u100 100),Z6428,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u102 Z293 102),Z3842,(R Z7275 u104 104),(R u102 Z293 102)⟩,⟨(R u24 Z1133 24),(R Z4991 u76 76),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2145,Z5827,Z2145,Z2145⟩,⟨(R u113 Z2955 113),Z6620,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4242,(R Z7695 u118 118),(R u90 Z505 90)⟩,⟨(R Z1366 u28 28),Z5137,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2338,Z6008,Z2338,Z2338⟩,⟨Z3175,Z6755,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),(R Z4740 u76 76),(R (R Z7832 u104 104) u118 118),(R u15 Z741 15)⟩,⟨Z1606,Z5295,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z6888,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3666,(R Z7155 u104 104),(R u36 Z159 36)⟩,⟨(R u24 Z977 24),Z4895,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2022,Z5508,Z2022,Z2022⟩,⟨(R Z2750 u118 118),(R Z6526 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R Z7363 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1190 24),(R Z5033 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2171,Z5847,Z2171,Z2171⟩,⟨Z3002,(R Z6651 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z618,Z4326,(R Z7730 u118 118),Z618⟩,⟨Z1454,Z5184,Z1454,Z1454⟩,⟨Z2361,Z6063,Z2361,Z2361⟩,⟨(R Z3224 u118 118),Z6807,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z758,Z4766,Z758,Z758⟩,⟨(R u102 Z1756 102),(R Z5320 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2540 113),(R Z6226 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R Z6985 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7033,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4795 u22 22),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1825 36),(R Z5399 u22 22),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2595 49),Z6270,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R Z7200 u118 118),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),(R Z4922 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2096,Z5727,Z2096,Z2096⟩,⟨(R u127 Z2847 127),Z6559,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R Z7486 u118 118),(R u1 Z415 1)⟩,⟨(R u90 Z1271 90),(R Z5054 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5871,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3051 127),(R Z6710 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z4551,(R Z7766 u118 118),Z689⟩,⟨(R (R Z1522 u22 22) u26 26),Z5210,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u102 Z2392 102),Z6128,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3256 127),Z6842,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,Z7079,(R u65 Z62 65)⟩,⟨(R u90 Z907 90),Z4838,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1892 u38 38),(R Z5417 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2655 36),(R Z6324 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z281,Z3773,Z7251,Z281⟩,⟨Z1108,(R (R Z4949 u22 22) u76 76),Z1108,Z1108⟩,⟨Z2133,Z5751,Z2133,Z2133⟩,⟨(R (R Z2910 u88 88) u104 104),Z6591,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z470,(R Z4108 u76 76),(R (R Z7616 u104 104) u118 118),Z470⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5086 u22 22),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5990,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3127 63),Z6737,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z716,Z4696,Z7812,Z716⟩,⟨(R u90 Z1545 90),Z5260,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6162 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),(R (R Z6867 u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z7131,(R u65 Z115 65)⟩,⟨Z950,Z4880,Z950,Z950⟩,⟨(R (R u102 Z1972 102) u104 104),Z5490,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2698 u100 100),Z6448,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R Z7290 u118 118),(R u15 Z309 15)⟩,⟨Z1142,(R Z5001 u76 76),Z1142,Z1142⟩,⟨(R u44 Z2149 44),Z5831,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2966,Z6628,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),(R Z4298 u22 22),(R Z7705 u104 104),(R u15 Z519 15)⟩,⟨Z1393,Z5145,Z1393,Z1393⟩,⟨Z2343,Z6020,Z2343,Z2343⟩,⟨Z3190,(R Z6762 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z745 79),(R Z4746 u76 76),(R Z7851 u118 118),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),Z5300,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6200,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3686,(R Z7161 u118 118),Z173⟩,⟨(R u24 Z989 24),Z4899,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z2028 u104 104),Z5607,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6532,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u24 Z365 24),Z3882,(R Z7380 u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1200 24),(R Z5038 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2182,Z5853,Z2182,Z2182⟩,⟨(R u90 Z3007 90),Z6664,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4346,(R Z7734 u104 104),(R u15 Z634 15)⟩,⟨Z1470,Z5188,Z1470,Z1470⟩,⟨(R Z2370 u38 38),(R Z6076 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3228 u118 118),Z6814,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),Z4771,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,(R Z5325 u22 22),Z1783,Z1783⟩,⟨(R u49 Z2544 49),Z6232,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z6998,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33406 ok33406)
