import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s27780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 9002947954557074407474) (lf 90117)) (node (lf 12953329809) (lf 864791188308672556) (lf 12953329809) (lf 12953329809)) (node (lf 127007486173319) (lf 972882534818578482) (lf 127007486173319) (lf 127007486173319)) (node (lf 1958097) (lf 7231970430594467725324) (lf 1958097) (lf 1958097))) (node (node (lf 11342585993) (lf 963877534318641198) (lf 9002902928456405270596) (lf 11342585993)) (node (lf 1044928033423917192) (lf 8265105217603160948794) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 1044943972181205062) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1121531563521933528) (lf 7969759133148945661972) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7674566190327676371080) (lf 819734300642869264) (lf 9003056061838852423768) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 882782499154460684) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587159) (lf 7453115184498247565320) (lf 48934106587159) (lf 48934106587159)) (node (lf 3457297) (lf 7305676355290286866468) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 8265069172313467502620) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 1004406082002976804) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537184) (lf 8117477194329896861704) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293515) (lf 8560280132286187012132) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 927848735286345744) (lf 909835981346619448) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 113258019799084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973352517) (lf 118760074313784) (lf 5973352517) (lf 5973352517)) (node (lf 16577880275) (lf 7674737324360576057356) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 9003002007648207601732) (lf 7453250302387237781643)) (node (lf 4094009387) (lf 1008926171620704346) (lf 4094009387) (lf 4094009387)) (node (lf 15101206673) (lf 1044946171204460618) (lf 15101206673) (lf 15101206673)) (node (lf 14020102025499227422780) (lf 7674692292762348781588) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12013723795) (lf 783705508321542160) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1004423672578670604) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120967257) (lf 8559955857719852957704) (lf 8120967257) (lf 8120967257)) (node (lf 3309861) (lf 846766893926121508) (lf 3309861) (lf 3309861))) (node (node (lf 51131384569877) (lf 963862685005742120) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 1044925280483532836) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 666609714423037964) (lf 1990887) (lf 1990887)) (node (lf 3490135) (lf 7748569350945473429542) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 107213658357800) (lf 972892974139195448) (lf 9463472261)) (node (lf 127005875314855) (lf 7084369475098456277038) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519691862294538) (lf 1004411581708681284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2023543) (lf 7969939272735994298380) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 107215269625920) (lf 9002983994349209714758) (lf 1171471)) (node (lf 855780147877691534) (lf 1004411577682149384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361377491) (lf 1044957723055947856) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023615) (lf 8560181044298291658772) (lf 2023615) (lf 2023615))) (node (node (lf 1286293) (lf 8043708236831480463376) (lf 1286293) (lf 1286293)) (node (lf 9076653868811560468630) (lf 122605479067668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 6936723444023752441864) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424565) (lf 8117414159328276348964) (lf 3424565) (lf 3424565))) (node (node (lf 270363) (lf 1008898681950601256) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 1004417077253636134) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 7305649320498383061004) (lf 6912794663) (lf 6912794663)) (node (lf 3473761) (lf 7674728333653995716650) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 113260637044780) (lf 8560181066288524214332) (lf 9597689991)) (node (lf 3825541157) (lf 1116998268757737524) (lf 3825541157) (lf 3825541157)) (node (lf 1810641) (lf 1044942878508122180) (lf 1810641) (lf 1810641)) (node (lf 70926621122617) (lf 7305649324896429572116) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 7600842263877932630150) (lf 136352529088632) (lf 9003056054142271029322) (lf 7600842263877932630150)) (node (lf 92487031319406406334308386) (lf 1004384090159480844) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443449541) (lf 1098997069152944216) (lf 16443449541) (lf 16443449541)) (node (lf 17248821441) (lf 9002983966861419020308) (lf 17248821441) (lf 17248821441))) (node (node (lf 14563860617) (lf 1116978477548273692) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 972858889748545556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 7305757404690416893960) (lf 14832853149) (lf 14832853149)) (node (lf 3522881) (lf 7674755351953225105444) (lf 3522881) (lf 3522881))) (node (node (lf 1564815) (lf 819750793317302316) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 936853737262678058) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 7969759128750899150860) (lf 15638257833) (lf 15638257833)) (node (lf 3252619) (lf 882803388063350834) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3539327) (lf 891816085010481208) (lf 286739)) (node (lf 319523) (lf 864793387331960876) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 1044957721042681906) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2105553) (lf 7748479264659274694668) (lf 2105553) (lf 2105553))) (node (node (lf 5033271307) (lf 1116988376039227438) (lf 8117477227315245695044) (lf 5033271307)) (node (lf 32438747504683) (lf 8043744299713359953998) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712209) (lf 1099000917913403462) (lf 1712209) (lf 1712209)) (node (lf 8389615707) (lf 7674647256766074994708) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155217544) (lf 981863889644126224) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 29140480991253) (lf 909804096918732812) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 8117197971152999383048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293461) (lf 7969759141945038684196) (lf 3293461) (lf 3293461))) (node (node (lf 12550627467) (lf 9150548916650155622428) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 891802890870972452) (lf 33539064504365) (lf 33539064504365)) (node (lf 9445746397716005191888) (lf 8117504215927661133832) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440975) (lf 882796790993584166) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7158066364012550996100) (lf 89620667007004) (lf 990900775847247928) (lf 7158066364012550996100)) (node (lf 92370051022980) (lf 117656066375724) (lf 92370051022980) (lf 92370051022980)) (node (lf 5973254153) (lf 127558314950712) (lf 5973254153) (lf 5973254153)) (node (lf 16309182643) (lf 8560181039900245147660) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652990688889487364) (lf 864793393975787578) (lf 8117477228414757322822) (lf 9887652990688889487364)) (node (lf 4094009381) (lf 1004384089891045384) (lf 4094009381) (lf 4094009381)) (node (lf 63228026216531) (lf 945870276460675135) (lf 63228026216531) (lf 63228026216531)) (node (lf 1007735) (lf 7305793440084505690132) (lf 1007735) (lf 1007735))) (node (node (lf 14161436819) (lf 1116971880478572560) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796951) (lf 1098983321835044876) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777879) (lf 738665109437841416) (lf 1777879) (lf 1777879)) (node (lf 3309863) (lf 936838887815708708) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 92367298592808) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187741) (lf 1099000915631702052) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 7674512144379207122956) (lf 1990819) (lf 1990819)) (node (lf 3391835) (lf 8117540261217354580006) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 878301994170105896) (lf 1044953867785797688) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 8265006131814288850990) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14698504331) (lf 936856487451033668) (lf 14698504331) (lf 14698504331)) (node (lf 16712130803) (lf 8117540246923703418892) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154239495) (lf 113262784905294) (lf 7748569370736682729546) (lf 3154239495)) (node (lf 3154485289) (lf 1004417075240370184) (lf 3154485289) (lf 3154485289)) (node (lf 14564352197) (lf 972892974609006674) (lf 14564352197) (lf 14564352197)) (node (lf 2105473) (lf 7969903248337021779988) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 756690502258327580) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558569) (lf 882786897200971796) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 7453250292487068925960) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178809) (lf 7674728330355460833316) (lf 3178809) (lf 3178809))) (node (node (lf 1319067) (lf 9150404808059149271080) (lf 1319067) (lf 1319067)) (node (lf 4362575929) (lf 972868785353195558) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 7969732107153134878732) (lf 15638257831) (lf 15638257831)) (node (lf 3162467) (lf 8560172049193664806954) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 123158389325868) (lf 8560226102284798001212) (lf 11208351879)) (node (lf 57728185999397) (lf 1008919572671742004) (lf 57728185999397) (lf 57728185999397)) (node (lf 14832672909) (lf 1098986069003329604) (lf 14832672909) (lf 14832672909)) (node (lf 66527500640313) (lf 7969732111551181389844) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 44531361882121) (lf 702640715028725776) (lf 9002956978249003581520) (lf 44531361882121)) (node (lf 102816619585683) (lf 860278797688422412) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832672917) (lf 1044957723861254236) (lf 14832672917) (lf 14832672917)) (node (lf 3260675) (lf 747687701855387684) (lf 3260675) (lf 3260675))) (node (node (lf 14563942537) (lf 837755296490618908) (lf 14563942537) (lf 14563942537)) (node (lf 103916399583387) (lf 1044916484390510612) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810589) (lf 7674728314962298044424) (lf 1810589) (lf 1810589)) (node (lf 3260741) (lf 7748569349845961801764) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 963865983540641836) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 1004423674591936554) (lf 1613893) (lf 1613893)) (node (lf 8255266891) (lf 7231925394598193938444) (lf 8255266891) (lf 8255266891)) (node (lf 3506553) (lf 972875381952938034) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 89619861700624) (lf 1044938474622779448) (lf 1204357)) (node (lf 1368227) (lf 981890277923356716) (lf 1368227) (lf 1368227)) (node (lf 7047012421) (lf 107758515421240) (lf 7047012421) (lf 7047012421)) (node (lf 7852679251) (lf 7305793435686459179020) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403029131) (lf 107214866432052) (lf 9002947964452679057476) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 9150593980134220103758) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223377) (lf 945866978798223434) (lf 6510223377) (lf 6510223377)) (node (lf 16846119099) (lf 846758097833099284) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 783705503489703952) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 1004417075508805644) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 6272559592575707807752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3522845) (lf 6936777502612443775012) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 1008892086760243228) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 936853736860024868) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397715736690848) (lf 8560235080896750436360) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162451) (lf 972868784883171366) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483101701) (lf 864780749122306076) (lf 972888576092618808) (lf 2483101701)) (node (lf 30239724216359) (lf 1117015860944044076) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094281) (lf 1004411581171810364) (lf 7047094281) (lf 7047094281)) (node (lf 68727597867061) (lf 7969903243938975268876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86321394720907) (lf 927848738507571264) (lf 8117504250012521594950) (lf 86321394720907)) (node (lf 1433647) (lf 860278797419986952) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 972891874627551295) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105583) (lf 7969876226739257507860) (lf 2105583) (lf 2105583))) (node (node (lf 1243022086335799314) (lf 7084387473004291375120) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 65424633258023) (lf 1004392886789505044) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843417) (lf 7453223270889304653832) (lf 1843417) (lf 1843417)) (node (lf 3244331) (lf 1044925280483213348) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 7895990182247599030312) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565801365660) (lf 122606687027238) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047258181) (lf 8559955859918876213260) (lf 7047258181) (lf 7047258181)) (node (lf 3244381) (lf 1098971775351849002) (lf 3244381) (lf 3244381)))) (node (node (node (lf 7231862348606289805445) (lf 981891932425502760) (lf 7305793462074738245692) (lf 7231862348606289805445)) (node (lf 1384489) (lf 837769590141796404) (lf 1384489) (lf 1384489)) (node (lf 14027415693) (lf 945863680263340100) (lf 14027415693) (lf 14027415693)) (node (lf 16577880279) (lf 9003001976861882023948) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1117010368419266646) (lf 7969939306820854759498) (lf 9731956871)) (node (lf 3154452497) (lf 1004423672310235144) (lf 3154452497) (lf 3154452497)) (node (lf 16443482323) (lf 1044957723190165586) (lf 16443482323) (lf 16443482323)) (node (lf 8658034785) (lf 7748569341049868779540) (lf 8658034785) (lf 8658034785))) (node (node (lf 1761431) (lf 7600815248872875294748) (lf 1761431) (lf 1761431)) (node (lf 66524816023605) (lf 909808494965243924) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 882780298319167496) (lf 53332555816989) (lf 53332555816989)) (node (lf 3391803) (lf 8560172045895129923620) (lf 3391803) (lf 3391803))) (node (node (lf 1826977) (lf 8043645199630836695080) (lf 1826977) (lf 1826977)) (node (lf 106115624304800) (lf 1044940128051331110) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781927) (lf 747674507715854348) (lf 16577781927) (lf 16577781927)) (node (lf 3211625) (lf 9002902914162754109482) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13356032135) (lf 107214061076526) (lf 9002983988851651575868) (lf 13356032135)) (node (lf 7046766601) (lf 1117015860944044084) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 936857580520210502) (lf 1695823) (lf 1695823)) (node (lf 113643749955257345633878072) (lf 7453232284685629177876) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907356971112272592904) (lf 6715371526736136437776) (lf 8560280156475442823248) (lf 82209907356971112272592904)) (node (lf 837769598262853778) (lf 860285394758287372) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 990910679371776148) (lf 1099005867393450088) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 3326211) (lf 7748380198661611896868) (lf 3326211) (lf 3326211))) (node (node (lf 118757323341960) (lf 1116978477548339228) (lf 118757323341960) (lf 118757323341960)) (node (lf 138001260109995) (lf 860278799299035172) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 7674737322161552801800) (lf 778319) (lf 778319)) (node (lf 3211591) (lf 9002947946860493013028) (lf 3211591) (lf 3211591))) (node (node (lf 6510092321) (lf 100059182432300) (lf 6510092321) (lf 6510092321)) (node (lf 5839118407) (lf 860290894866645042) (lf 5839118407) (lf 5839118407)) (node (lf 7449731119) (lf 882782497342423052) (lf 7449731119) (lf 7449731119)) (node (lf 3375485) (lf 9002857882564526833714) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 107212047810576) (lf 945863679390810168) (lf 1204359)) (node (lf 29140078338053) (lf 963883575726948396) (lf 29140078338053) (lf 29140078338053)) (node (lf 5436399625) (lf 122609103093816) (lf 5436399625) (lf 5436399625)) (node (lf 16577896691) (lf 7969876222341210996748) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 119859854393396) (lf 8117540277710028996676) (lf 13624270987)) (node (lf 95668988559498) (lf 981902374833176662) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027448465) (lf 1004421477716131914) (lf 14027448465) (lf 14027448465)) (node (lf 68727329235005) (lf 936830091722686484) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10134659219) (lf 7895990169053459496976) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 972882532268441612) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 7453151213295266594824) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 7748434241857140441124) (lf 3178789) (lf 3178789))) (node (node (lf 18143888187405) (lf 819747494782402600) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221912093) (lf 972882533879054372) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 9003001974662858768392) (lf 876647) (lf 876647)) (node (lf 3293523) (lf 7969840207837843128358) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630618117) (lf 981891931620196380) (lf 972891874627551288) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 837765192095268910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1044940129527726140) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781798452) (lf 7969930265536739541004) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731940485) (lf 1008911880586788928) (lf 8560235114981610897478) (lf 9731940485)) (node (lf 61026049810471) (lf 882810539452432392) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 990906273606893648) (lf 14430134419) (lf 14430134419)) (node (lf 2056431) (lf 7674737328758622568468) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 8265006115321614434320) (lf 10537312403) (lf 10537312403)) (node (lf 855784546461073558) (lf 860280997248581652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278219) (lf 8117306057544056471560) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162419) (lf 7453331372673524531236) (lf 3162419) (lf 3162419))) (node (node (lf 8117414157133615939732) (lf 819747494782468136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 1004410480183771174) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 6567779557548658819084) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 8117414162626811232298) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 107214061027372) (lf 7453376421863937851452) (lf 4764852231)) (node (lf 3825541159) (lf 102262903357492) (lf 3825541159) (lf 3825541159)) (node (lf 1663117) (lf 1004421477313478724) (lf 1663117) (lf 1663117)) (node (lf 16577650871) (lf 6567779561946705330196) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 1117012567442522202) (lf 8117540281008563880010) (lf 13892706443)) (node (lf 4362444817) (lf 1098953083654496264) (lf 4362444817) (lf 4362444817)) (node (lf 16443400341) (lf 990910671653404760) (lf 16443400341) (lf 16443400341)) (node (lf 17249018081) (lf 9002947938064399990804) (lf 17249018081) (lf 17249018081))) (node (node (lf 14429642887) (lf 864776894657429532) (lf 14429642887) (lf 14429642887)) (node (lf 11511308765289750364200) (lf 1004417076045676564) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1567305453124927516) (lf 990866690986672136) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 8043708250025619996712) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 122606955462698) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 6936741460621285212172) (lf 8121032807) (lf 8121032807)) (node (lf 3178869) (lf 9002956957358282653738) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9731907719) (lf 864786796906020910) (lf 7674737355146901635140) (lf 9731907719)) (node (lf 128104447402121) (lf 8265069186607118663734) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 972886377539240006) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303956185305) (lf 7231889370199221420052) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88520417976457) (lf 9150341744470226436112) (lf 8560280157574954451026) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 122604942196748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269854576788) (lf 630578718380752904) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 3244301) (lf 6567806592340562624548) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 8265006121918684200988) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 1004400584444756004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 8560181037701221892104) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 9002956954059747770404) (lf 3162443) (lf 3162443))) (node (node (lf 15100813469) (lf 119852807651372) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 1004411580500721714) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 945832893065134092) (lf 16040911055) (lf 16040911055)) (node (lf 3506557) (lf 8117450195821876772914) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 9002956961756329164850) (lf 155653)) (node (lf 15100813457) (lf 927841584031383596) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 1004421476105519154) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927441) (lf 7305757406889440149516) (lf 16040927441) (lf 16040927441))) (node (node (lf 756683911430455428) (lf 981880387217866798) (lf 7674755369545411149892) (lf 756683911430455428)) (node (lf 127554691580040) (lf 8265069192104676802624) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 1044957722384859206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153058410315186392) (lf 6936777493816350752788) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 936828446616682632) (lf 864770297587662864) (lf 9003056064037875679324) (lf 936828446616682632)) (node (lf 33538661834789) (lf 1004410478438940684) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 7674476113383164837896) (lf 65426781003847) (lf 65426781003847)) (node (lf 3178773) (lf 7453250307880231714852) (lf 3178773) (lf 3178773))) (node (node (lf 14698127515) (lf 9150512887853136592924) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 882810541331480612) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095471648) (lf 9002920909869565952008) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3342667) (lf 9003001990056021557284) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 963877532305375248) (lf 936857579513495608) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 981902372551442476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094341) (lf 122610042732600) (lf 7047094341) (lf 7047094341)) (node (lf 16577880243) (lf 7748524300655548481548) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 963877534855512118) (lf 7674755370644922777670) (lf 1155085)) (node (lf 3020251149) (lf 860264503768612872) (lf 3020251149) (lf 3020251149)) (node (lf 1712273) (lf 1044957722653294666) (lf 1712273) (lf 1712273)) (node (lf 14020088513050675216444) (lf 7969840197942238478356) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14161207443) (lf 819734300642934800) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1044940126306500620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248956297302) (lf 9002677715489687502856) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3326245) (lf 882795691481956388) (lf 3326245) (lf 3326245))) (node (node (lf 51131384569869) (lf 981877083783659560) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 1044957720103157796) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547)) (node (lf 3539287) (lf 7969930279830390702118) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000343173) (lf 783718705078321192) (lf 990907372917112888) (lf 10000343173)) (node (lf 100617059360903) (lf 7084387489496965791790) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385788735498) (lf 909834889686761540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 8117513225325939146764) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 8560280150977884684358) (lf 3154255887)) (node (lf 1071961176664260774) (lf 1004413776705437704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 1098992666073096272) (lf 133605092909203) (lf 133605092909203)) (node (lf 1958111) (lf 9002902902068126203924) (lf 1958111) (lf 1958111))) (node (node (lf 1220741) (lf 927820696397660176) (lf 1220741) (lf 1220741)) (node (lf 35737953558581) (lf 860290892853379092) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 6936741458422261956616) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359031) (lf 8560136017098110894116) (lf 3359031) (lf 3359031))) (node (node (lf 270359) (lf 1116985074618105896) (lf 270359) (lf 270359)) (node (lf 1564855) (lf 945860936248999974) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 7453223273088327909388) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 7748515309948968140842) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 117660831105068) (lf 7748542341442337062972) (lf 10134560903)) (node (lf 2751766537) (lf 105561438289972) (lf 2751766537) (lf 2751766537)) (node (lf 14832771213) (lf 1044942872669577284) (lf 14832771213) (lf 14832771213)) (node (lf 66528306077785) (lf 7453223277486374420500) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 702640709660016656) (lf 7969939310119389642832) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 860277698176778252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564237461) (lf 1098997064119607384) (lf 14564237461) (lf 14564237461)) (node (lf 3162371) (lf 8560280123490093989908) (lf 3162371) (lf 3162371))) (node (node (lf 10805747849) (lf 85770228826140) (lf 10805747849) (lf 10805747849)) (node (lf 94905178124558541550600218) (lf 1004421474092253204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 7674692286165279014920) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 7748542328248197529636) (lf 3547567) (lf 3547567))) (node (node (lf 1826959) (lf 837765192095219756) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 936842187357421610) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 8560054939110678544396) (lf 16712016041) (lf 16712016041)) (node (lf 3375481) (lf 891810587452309554) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086654499) (lf 936852081955274808) (lf 77978150488493595035746308)) (node (lf 352291) (lf 102262903357484) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 1099000916571226162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753462165712) (lf 7969840193544191967244) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 5033287691) (lf 1116999921649516590) (lf 7748569367438147846212) (lf 5033287691)) (node (lf 25841543503883) (lf 8265105228598277226574) (lf 25841543503883) (lf 25841543503883)) (node (lf 6510223439) (lf 936859785985917002) (lf 6510223439) (lf 6510223439)) (node (lf 8389615675) (lf 7748434233061047418900) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 1008885487811002384) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 1004413776973873164) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 8559919828922833928200) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326229) (lf 8560054952304818077732) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 963856090486456348) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504349) (lf 891817740586237988) (lf 33539064504349) (lf 33539064504349)) (node (lf 8302034753247350751392) (lf 8560226073697495678984) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457359) (lf 891803990382542886) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 107212853051420) (lf 1044943972181000248) (lf 1089541)) (node (lf 92370051022980) (lf 1008926169741606956) (lf 92370051022980) (lf 92370051022980)) (node (lf 7046995977) (lf 134153237332024) (lf 7046995977) (lf 7046995977)) (node (lf 9224480056519836713138) (lf 9002902897670079692812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997286160605194) (lf 878307492936286266) (lf 9002920943954426413126) (lf 9887652997286160605194)) (node (lf 3020201997) (lf 860277697908342792) (lf 3020201997) (lf 3020201997)) (node (lf 50033618214931) (lf 945870283775557712) (lf 50033618214931) (lf 50033618214931)) (node (lf 115457138689183988937637950) (lf 7453367392674450538516) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 7748434236364146507923) (lf 79173159125008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 1098955282677751820) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101272279) (lf 6936714436824497684488) (lf 15101272279) (lf 15101272279)) (node (lf 3326247) (lf 945846087204667428) (lf 3326247) (lf 3326247))) (node (node (lf 103914386186381) (lf 783718697629237288) (lf 103914386186381) (lf 103914386186381)) (node (lf 105565801365660) (lf 860285396503117862) (lf 105565801365660) (lf 105565801365660)) (node (lf 1597603) (lf 7748299120674179547148) (lf 1597603) (lf 1597603)) (node (lf 3490139) (lf 8560262118987189125158) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 864783498371137576) (lf 1098997064119550008) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 9150449847353957941294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982089117834) (lf 936856481008582724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 8560262104693537964044) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 981902379597906006) (lf 7969930299621600002122) (lf 5301723143)) (node (lf 4362461229) (lf 1004418174752014344) (lf 4362461229) (lf 4362461229)) (node (lf 16443449555) (lf 1004421478253002834) (lf 16443449555) (lf 16443449555)) (node (lf 8658067577) (lf 8117477200926966628372) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237139) (lf 6420223628153316507676) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 1004410478975811604) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 7748398197666958622728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211577) (lf 7748515306650433257508) (lf 3211577) (lf 3211577))) (node (node (lf 1319063) (lf 7084387486198430908456) (lf 1319063) (lf 1319063)) (node (lf 4362543137) (lf 1004421475300212774) (lf 4362543137) (lf 4362543137)) (node (lf 16040911047) (lf 8117306059743079727116) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 7674737340853250474026) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355835527) (lf 136350381572140) (lf 9002947960054632546364) (lf 13355835527)) (node (lf 57727112224777) (lf 1008923970718318644) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613965) (lf 1099000917779185732) (lf 1613965) (lf 1613965)) (node (lf 113643749955258445950812216) (lf 8117306064141126238228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 2214731789) (lf 756683905188560912) (lf 8117540284307098763344) (lf 2214731789)) (node (lf 133603213631667) (lf 1004393985764278284) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443482261) (lf 1098999263142862940) (lf 16443482261) (lf 16443482261)) (node (lf 3285391) (lf 7305658340891777351716) (lf 3285391) (lf 3285391))) (node (node (lf 87970997764232) (lf 864776894657495068) (lf 87970997764232) (lf 87970997764232)) (node (lf 138001394393259) (lf 1044957719029415956) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 7969876220142187741192) (lf 794719) (lf 794719)) (node (lf 3293509) (lf 7969930278730879074340) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 1008901980485435436) (lf 6509830173) (lf 6509830173)) (node (lf 1459221259480481796) (lf 1044940128319766570) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 7305712370893166362636) (lf 7181262891) (lf 7181262891)) (node (lf 3539321) (lf 1098976173398360114) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 107212047745040) (lf 1098981670956531768) (lf 1335429)) (node (lf 1400995) (lf 1008911876090232876) (lf 1400995) (lf 1400995)) (node (lf 4765294601) (lf 122608700391480) (lf 4765294601) (lf 4765294601)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476770955) (lf 107215269134388) (lf 7969939303522319876164) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 1008919574550937678) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513262256791076880) (lf 1004418179181199434) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 138004951417018) (lf 882786895388934164) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 5570224147) (lf 6715398548333900709904) (lf 5570224147) (lf 5570224147)) (node (lf 64325524332597) (lf 945860934504169484) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 666607515399782408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3359007) (lf 7231925407792333471780) (lf 3359007) (lf 3359007))) (node (node (lf 15944730714125) (lf 1116978477817331740) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221977645) (lf 936838888822538276) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 8560262102494514708488) (lf 843877) (lf 843877)) (node (lf 3195219) (lf 1044926379994841126) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 990902974870536248) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 123153624596524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159817) (lf 936853738470637628) (lf 7047159817) (lf 7047159817)) (node (lf 13724936103172250681444) (lf 8117477196528920117260) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731940491) (lf 963877535526600768) (lf 8560226107782356140102) (lf 9731940491)) (node (lf 3154468903) (lf 1004393985495842824) (lf 3154468903) (lf 3154468903)) (node (lf 12470512453668770955282) (lf 972891875097378896) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105567) (lf 8560172037099036901396) (lf 2105567) (lf 2105567))) (node (node (lf 1243022085866012676) (lf 7600923328666862616592) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 93696104730989123407855638) (lf 860278798225293332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040025) (lf 7674584199774221926408) (lf 2040025) (lf 2040025)) (node (lf 3260715) (lf 1098968476816965668) (lf 3260715) (lf 3260715))) (node (node (lf 121508719730837) (lf 8264925063722461151272) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685099164) (lf 860290894061338662) (lf 12685099164) (lf 12685099164)) (node (lf 7047258149) (lf 9002677717688710758412) (lf 7047258149) (lf 7047258149)) (node (lf 3277149) (lf 7231970447087142141994) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 1008913530189774888) (lf 7674728343549600366652) (lf 1105927)) (node (lf 2751782949) (lf 864791188308672564) (lf 2751782949) (lf 2751782949)) (node (lf 1663173) (lf 1004418178778546244) (lf 1663173) (lf 1663173)) (node (lf 16577880247) (lf 9003056020057410568204) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745239183) (lf 117660831416406) (lf 8117513259410799607882) (lf 11745239183)) (node (lf 4362461201) (lf 1044940126038065160) (lf 4362461201) (lf 4362461201)) (node (lf 14832787605) (lf 1098993765584724050) (lf 14832787605) (lf 14832787605)) (node (lf 8658034753) (lf 7969930269934786052116) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159251) (lf 783712100156801052) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 1004413777510744084) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 891787497708126216) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440955) (lf 7453376408669798318116) (lf 3440955) (lf 3440955))) (node (node (lf 1269911) (lf 8265006128515753967656) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 1098983323579875366) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 6936723446222775697420) (lf 15503777959) (lf 15503777959)) (node (lf 3457387) (lf 7969930282029413957674) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7305658333200028598407) (lf 819750800632234030) (lf 9003002003250161090620) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 123153624596532) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 1004417079401119814) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905775456473) (lf 7674593213570546450452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 79724190736521) (lf 7084306408210998558736) (lf 9003002014245277368400) (lf 79724190736521)) (node (lf 1089973376620322978) (lf 801717705861644300) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269854691476) (lf 5460866824533992112136) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 118757994446984) (lf 85770228891676) (lf 118757994446984) (lf 118757994446984)) (node (lf 138001260044443) (lf 1004393987374891044) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 7748524298456525225992) (lf 1843423) (lf 1843423)) (node (lf 3227975) (lf 7969939285930133831716) (lf 3227975) (lf 3227975))) (node (node (lf 1319069) (lf 102258474123308) (lf 1319069) (lf 1319069)) (node (lf 5302181895) (lf 882810542271004722) (lf 5302181895) (lf 5302181895)) (node (lf 1958119) (lf 891789696731381772) (lf 1958119) (lf 1958119)) (node (lf 3391869) (lf 7305793456577180106802) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 878301992559493136) (lf 972885277557686328) (lf 1335431)) (node (lf 55528894341157) (lf 981897974504865836) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159879) (lf 114355585286200) (lf 7047159879) (lf 7047159879)) (node (lf 16846332147) (lf 8117450174931155845132) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 123158389325876) (lf 8560262135479863541828) (lf 11476885643)) (node (lf 102266058326154) (lf 1008923972597448790) (lf 102266058326154) (lf 102266058326154)) (node (lf 15101206735) (lf 990902975072010314) (lf 15101206735) (lf 15101206735)) (node (lf 14020102025499227619420) (lf 972858889278521364) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403094675) (lf 8043564121643404345360) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 972854491702034444) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288983) (lf 7674512142180183867400) (lf 6510288983) (lf 6510288983)) (node (lf 3195173) (lf 7969795170742057713700) (lf 3195173) (lf 3195173))) (node (node (lf 51129505521677) (lf 837761893560320040) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311917) (lf 1004421475165995044) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 9003056017858387312648) (lf 942183) (lf 942183)) (node (lf 3342675) (lf 8117414160427787976742) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 1008913529384468508) (lf 990906273405468728) (lf 2483200005)) (node (lf 100617059377319) (lf 864786790262145070) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063694914) (lf 1044957721713770556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936103172250566708) (lf 8117504218126684389388) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537279629) (lf 1008913531800387648) (lf 9002956972751445442630) (lf 10537279629)) (node (lf 96218744414351) (lf 882780300131205128) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309248211) (lf 1004423677142073424) (lf 16309248211) (lf 16309248211)) (node (lf 2056383) (lf 7748524305053594992660) (lf 2056383) (lf 2056383))) (node (node (lf 1220755) (lf 9150449830861283524624) (lf 1220755) (lf 1220755)) (node (lf 1107989974220161190) (lf 1004396185324437524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626072694859) (lf 8560027915313891016712) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195187) (lf 7674692301558441803812) (lf 3195187) (lf 3195187))) (node (node (lf 8117414157133615939724) (lf 864783491727261736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516151) (lf 1004411579695415334) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 738667308461096972) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 8560136020396645777450) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 13086654508) (lf 7674737350748855124028) (lf 4764917767)) (node (lf 2751782921) (lf 927847081589604404) (lf 2751782921) (lf 2751782921)) (node (lf 14832771269) (lf 990899682979577924) (lf 14832771269) (lf 14832771269)) (node (lf 9150697582724241866934) (lf 738671706507608084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 119859854671962) (lf 9002983996548232970314) (lf 11745222791)) (node (lf 4362412049) (lf 1099000913752653832) (lf 4362412049) (lf 4362412049)) (node (lf 14832836805) (lf 1004423677678944344) (lf 14832836805) (lf 14832836805)) (node (lf 17249018049) (lf 8560235087493820203028) (lf 17249018049) (lf 17249018049))) (node (node (lf 14429905047) (lf 927827290380140572) (lf 14429905047) (lf 14429905047)) (node (lf 11511308769138242388008) (lf 945837291984273428) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1567320846287716380) (lf 1044909887320424456) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3408193) (lf 8117459195324550135844) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 8265069178910537269288) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 860290894329774122) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 7231889365801174908940) (lf 8121032745) (lf 8121032745)) (node (lf 3277173) (lf 8117540263416377835562) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11342520455) (lf 878307492130979886) (lf 7969885260326791331908) (lf 11342520455)) (node (lf 128104447385737) (lf 8265123229802647207990) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 1004421477447696454) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445854497302812360920) (lf 7305676346494193844244) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114908697043081) (lf 756683910557270032) (lf 9003002015344788996178) (lf 114908697043081)) (node (lf 33538930286643) (lf 860290892316508172) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 6936606350433440595976) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 765702100364902436) (lf 3260685) (lf 3260685))) (node (node (lf 6107144219) (lf 9150449837458353291292) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 105014366765092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 9002902895471056437256) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 8117540260117842952228) (lf 3195211) (lf 3195211))) (node (node (lf 1319057) (lf 123151745187884) (lf 1319057) (lf 1319057)) (node (lf 47834057990151) (lf 1004413779524010034) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911023) (lf 972854491232010252) (lf 16040911023) (lf 16040911023)) (node (lf 3539325) (lf 7748524321546269409330) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 8117540267814424346674) (lf 155655)) (node (lf 15101075617) (lf 963870381587218476) (lf 15101075617) (lf 15101075617)) (node (lf 963883583311200390) (lf 1004423675128807474) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105577) (lf 7453331359479384997900) (lf 2105577) (lf 2105577))) (node (node (lf 1138699) (lf 1008901984982138926) (lf 7748542345840383574084) (lf 1138699)) (node (lf 127554691563656) (lf 1008911877969543232) (lf 127554691563656) (lf 127554691563656)) (node (lf 8781650092566125265038) (lf 1098987173548294214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410180968664) (lf 7231925398996240449556) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 936836693155233932) (lf 927820693310373904) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538661834773) (lf 891817738975625228) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 7748263089678137262088) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227925) (lf 7674611236765148987428) (lf 3227925) (lf 3227925))) (node (node (lf 12550627475) (lf 8043744272225569259548) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 882795693293994020) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 7748569334452799012872) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3359055) (lf 765703199876530214) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1335443) (lf 1008913528579162128) (lf 945864778902454328) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1008923970718318636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436383241) (lf 127556167467064) (lf 5436383241) (lf 5436383241)) (node (lf 16846315731) (lf 7969885229540465754124) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 1008913531129298998) (lf 7748542346939895201862) (lf 24740957921293)) (node (lf 33538124898341) (lf 1004379691844468744) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101206673) (lf 1098989367538212938) (lf 15101206673) (lf 15101206673)) (node (lf 14020102025498824769596) (lf 8117414150532183326740) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12013756563) (lf 864770297587728400) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1044912086343999500) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 6125057697579801018376) (lf 15101272279) (lf 15101272279)) (node (lf 3162407) (lf 891802890870915108) (lf 3162407) (lf 3162407))) (node (node (lf 85837127663781805736280084) (lf 1008898681950535720) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 1098983323445657636) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 7305577262904345001996) (lf 1892515) (lf 1892515)) (node (lf 3211609) (lf 8560226090190170095654) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074084997) (lf 878297596123529256) (lf 1098993765584617528) (lf 11074084997)) (node (lf 127005875364007) (lf 7600923345159537033262) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 909834883244310596) (lf 14698537163) (lf 14698537163)) (node (lf 8121147447) (lf 8560235083095773691916) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 1008919577168183374) (lf 9003002008747719229510) (lf 5301739535)) (node (lf 1071961176664260750) (lf 936853734980976648) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 1099000918584492112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1958079) (lf 7674755343157132083220) (lf 1958079) (lf 1958079))) (node (node (lf 10537312389) (lf 8265105194513416765456) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 1004406080929234964) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 7231889363602151653384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424567) (lf 9002857874867945439268) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 92367298658344) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 1004418176765280294) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 7674584201973245181964) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 7969876238833885413418) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 123151745122339) (lf 8117477222917199183932) (lf 11208302727)) (node (lf 7046766629) (lf 963883575726948404) (lf 7046766629) (lf 7046766629)) (node (lf 1712269) (lf 1044957722250641476) (lf 1712269) (lf 1712269)) (node (lf 66528306077753) (lf 7674584206371291693076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973581) (lf 702640710196887568) (lf 8117513262709334491216) (lf 1140973581)) (node (lf 92487031319405306755432466) (lf 738667311078342668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443449493) (lf 1099000919121363032) (lf 16443449493) (lf 16443449493)) (node (lf 3187075) (lf 9003001981259928535060) (lf 3187075) (lf 3187075))) (node (node (lf 14563942549) (lf 7084333436405832597532) (lf 14563942549) (lf 14563942549)) (node (lf 103916399648939) (lf 1004423673115541524) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 8560136001704948105224) (lf 1843421) (lf 1843421)) (node (lf 3178821) (lf 7969903257133114802212) (lf 3178821) (lf 3178821))) (node (node (lf 8191210140627507527822) (lf 864786790262095916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 972882534281707562) (lf 1663171) (lf 1663171)) (node (lf 136355080093864) (lf 9002776796880513089548) (lf 136355080093864) (lf 136355080093864)) (node (lf 3424633) (lf 936846584397103154) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 123158389325859) (lf 972880879511109688) (lf 1106053)) (node (lf 417827) (lf 927847081589604396) (lf 417827) (lf 417827)) (node (lf 5436399685) (lf 122608163455032) (lf 5436399685) (lf 5436399685)) (node (lf 1990771) (lf 8117414146134136815628) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 95668451377198) (lf 7969930296323065118788) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 8265123242996786741326) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5436465169) (lf 936859779543466058) (lf 5436465169) (lf 5436465169)) (node (lf 16846315739) (lf 7969795161945964691476) (lf 16846315739) (lf 16846315739))) (node (node (lf 1812111379) (lf 1116971880478507024) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 936853735249412108) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441649815) (lf 9002641686692668473352) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 9002776810074652622884) (lf 3391773) (lf 3391773))) (node (node (lf 14698373275) (lf 9150566931048665137180) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1004411579561197604) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005191840) (lf 9002947931467330224136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490127) (lf 909818389160460326) (lf 3490127) (lf 3490127)))) (node (node (node (lf 872488965) (lf 783715955829489692) (lf 1098987168514752568) (lf 872488965)) (node (lf 11074289796) (lf 1117012562409111596) (lf 11074289796) (lf 11074289796)) (node (lf 7047159889) (lf 134155384815672) (lf 7047159889) (lf 7047159889)) (node (lf 2007157) (lf 7674755338759085572108) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997285959254020) (lf 963877535123947578) (lf 7748569368537659473990) (lf 9887652997285959254020)) (node (lf 4094009357) (lf 738665112055087112) (lf 4094009357) (lf 4094009357)) (node (lf 12470512453668972421186) (lf 945870277333106768) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105595) (lf 7674728321559367811092) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1099000914021089292) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 7231862342004387381256) (lf 16711885015) (lf 16711885015)) (node (lf 3162411) (lf 972867685371543588) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 7084333443002902364200) (lf 88521223348365) (lf 88521223348365)) (node (lf 12886450362) (lf 1004400584578973734) (lf 12886450362) (lf 12886450362)) (node (lf 133056343589026) (lf 7969660049559096819724) (lf 133056343589026) (lf 133056343589026)) (node (lf 3539291) (lf 846770192461004842) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074183301) (lf 927848736896958504) (lf 1044956066809086008) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 864786794288775214) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027415749) (lf 1004417079266902084) (lf 14027415749) (lf 14027415749)) (node (lf 16712130775) (lf 9002983962463372509196) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 1008923975214694486) (lf 8560226109981379395658) (lf 5301985295)) (node (lf 3154485265) (lf 972852292678778888) (lf 3154485265) (lf 3154485265)) (node (lf 14564352149) (lf 990907373118521426) (lf 14564352149) (lf 14564352149)) (node (lf 8658067553) (lf 8560199058696801173524) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237127) (lf 756690502795198492) (lf 1237127) (lf 1237127)) (node (lf 66524279136297) (lf 1004411578487455764) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 8117333079141820743688) (lf 1810525) (lf 1810525)) (node (lf 3277113) (lf 7969876235535350530084) (lf 3277113) (lf 3277113))) (node (node (lf 1319055) (lf 7600923341861002149928) (lf 1319055) (lf 1319055)) (node (lf 8657575993) (lf 990896932522786854) (lf 8657575993) (lf 8657575993)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015)) (node (lf 3342691) (lf 7969885246033140170794) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208417415) (lf 136352529055788) (lf 8117540273311982485564) (lf 11208417415)) (node (lf 3825541129) (lf 1008926169741606964) (lf 3825541129) (lf 3825541129)) (node (lf 1810573) (lf 1004413780866187334) (lf 1810573) (lf 1810573)) (node (lf 113643491687329514818043960) (lf 8560027921910960783380) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5435957261) (lf 6420223621556246741008) (lf 8560262142076933308496) (lf 5435957261)) (node (lf 133602945163411) (lf 860280996711710732) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443285653) (lf 1099000919389798492) (lf 16443285653) (lf 16443285653)) (node (lf 3293443) (lf 7453232293481722200100) (lf 3293443) (lf 3293443))) (node (node (lf 972865490509791368) (lf 981870486713958428) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 138001394393243) (lf 1098959680724262932) (lf 138001394393243) (lf 138001394393243)) (node (lf 778331) (lf 8117450172732132589576) (lf 778331) (lf 778331)) (node (lf 3342661) (lf 8117504231320823922724) (lf 3342661) (lf 3342661))) (node (node (lf 4362346513) (lf 1116988373152940076) (lf 4362346513) (lf 4362346513)) (node (lf 1613957) (lf 1044928579018416170) (lf 1613957) (lf 1613957)) (node (lf 13355992209000575352874) (lf 7969795157547918180364) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3187075) (lf 7674692309255023198258) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 783715955024183312) (lf 891820483057057848) (lf 1597573)) (node (lf 1466531) (lf 1116998268757737516) (lf 1466531) (lf 1466531)) (node (lf 5973352519) (lf 108864469516344) (lf 5973352519) (lf 5973352519)) (node (lf 8255332435) (lf 7674728317161321299980) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624254603) (lf 113262784528436) (lf 8117513256112264724548) (lf 13624254603)) (node (lf 102816082649227) (lf 8265123247394833252438) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206735) (lf 972888576092618815) (lf 15101206735) (lf 15101206735)) (node (lf 68727732084829) (lf 891794094777892884) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5570256915) (lf 7084333429808762830864) (lf 5570256915) (lf 5570256915)) (node (lf 31339638464533) (lf 945832893937762316) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 7231790284410349322248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490079) (lf 7305712384087305895972) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069837) (lf 783718697226567720) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 1004417077119418404) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 9002983960264349253640) (lf 876645) (lf 876645)) (node (lf 3227987) (lf 7231970444888118886438) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1409392645) (lf 963877533110681628) (lf 1098989367538040888) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 136347764326444) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532535098593296392) (lf 1004417078730031164) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 13724936103172250681396) (lf 9002920912068589207564) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537246859) (lf 981890282822516800) (lf 9002947965552190685254) (lf 10537246859)) (node (lf 3154436111) (lf 105012487716872) (lf 3154436111) (lf 3154436111)) (node (lf 14698602707) (lf 1004421478118785104) (lf 14698602707) (lf 14698602707)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535))) (node (node (lf 10182836931262867980292) (lf 7896071233846752313360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 747678908379611156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 7748371176069194350600) (lf 16711950553) (lf 16711950553)) (node (lf 3309867) (lf 7231970443788607258660) (lf 3309867) (lf 3309867))) (node (node (lf 6936696433977169445004) (lf 9150368779262130241576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12886450332) (lf 882810541465698342) (lf 12886450332) (lf 12886450332)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549)) (node (lf 3293533) (lf 7305757423382114566186) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2617319431) (lf 1116999921246863400) (lf 7969876248729490063420) (lf 2617319431)) (node (lf 31338833174565) (lf 963870381587218484) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624713357) (lf 972885284470063172) (lf 13624713357) (lf 13624713357)) (node (lf 16577781975) (lf 6125057704176870785044) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 1008926174237950042) (lf 8560235117180634153034) (lf 13892722831)) (node (lf 4362444841) (lf 1044909887320743944) (lf 4362444841) (lf 4362444841)) (node (lf 16443400389) (lf 1099000918718709842) (lf 16443400389) (lf 16443400389)) (node (lf 8657838145) (lf 8117504222524730900500) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 85765396987932) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023593) (lf 936830091722743828) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 936823494652919816) (lf 68725987057693) (lf 68725987057693)) (node (lf 3506491) (lf 7674737337554715590692) (lf 3506491) (lf 3506491))) (node (node (lf 1269903) (lf 9150449844055423057960) (lf 1269903) (lf 1269903)) (node (lf 140750441922720) (lf 1099000915765919782) (lf 140750441922720) (lf 140750441922720)) (node (lf 9076870068535266164902) (lf 7969741114352389636108) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3285391) (lf 8560226092389193351210) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 878301994572759086) (lf 9003056046445689634876) (lf 1122313)) (node (lf 92919941079177) (lf 136347764326452) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806795) (lf 1004418178912763974) (lf 61028331806795) (lf 61028331806795)) (node (lf 141303956283625) (lf 7969741118750436147220) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 114908697059469) (lf 7600815242275805528080) (lf 9003056057440805912656) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 1004400582834143244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098997070428668052) (lf 6051162634893771505672) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3490055) (lf 8117315080136474017828) (lf 3490055) (lf 3490055))) (node (node (lf 118757994430600) (lf 7084387479601361141788) (lf 118757994430600) (lf 118757994430600)) (node (lf 7010609527555859234970) (lf 860280998322323492) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 7969885227341442498568) (lf 1827035) (lf 1827035)) (node (lf 3424585) (lf 8117513238520078680100) (lf 3424585) (lf 3424585))) (node (node (lf 10805813393) (lf 105557411659820) (lf 10805813393) (lf 10805813393)) (node (lf 6912925767) (lf 1004410480989077554) (lf 6912925767) (lf 6912925767)) (node (lf 1958095) (lf 909804095509299212) (lf 1958095) (lf 1958095)) (node (lf 3416479) (lf 7748515314347014651954) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 864780748316999696) (lf 990899676335603768) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1008919572671741996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973270537) (lf 122609505796152) (lf 5973270537) (lf 5973270537)) (node (lf 16443662547) (lf 8560172032700990390284) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 13087244340) (lf 9002983993249698086980) (lf 13624369291)) (node (lf 837765199679471754) (lf 1117010363654537302) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448465) (lf 1004423676739420234) (lf 14027448465) (lf 14027448465)) (node (lf 14020102025499227619388) (lf 1044916484390191124) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12013707411) (lf 8264925050528321617936) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299813) (lf 1004421473555382284) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769431) (lf 7748299118475156291592) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 8117369123332002562084) (lf 3227941) (lf 3227941))) (node (node (lf 33537050976269) (lf 864783491727196200) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311901) (lf 1004423674189283364) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 6051198665889813790732) (lf 942187) (lf 942187)) (node (lf 3359063) (lf 7969876236634862157862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630683653) (lf 107212853706780) (lf 1044949469739221048) (lf 4630683653)) (node (lf 96218610196615) (lf 1116988373152989230) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500754599946) (lf 891820491177246788) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712114419) (lf 8560226075896518934540) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246853) (lf 1116999922857476160) (lf 8117540278809540624454) (lf 10537246853)) (node (lf 131403384971431) (lf 1004410478170505224) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698569875) (lf 1044949475577888848) (lf 14698569875) (lf 14698569875)) (node (lf 2023663) (lf 7969885233938512265236) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 864770301614358544) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220161174) (lf 860285395295158292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 9002749773083725561864) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227955) (lf 7748479277853414228004) (lf 3227955) (lf 3227955))) (node (node (lf 8117414155484147122316) (lf 927833887449972776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 1004413778718703654) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 6936714439023520940044) (lf 7047274567) (lf 7047274567)) (node (lf 3408225) (lf 9002857878166480322602) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 105564055535660) (lf 7969885255928744820796) (lf 4765048839)) (node (lf 7046766631) (lf 963875879145439284) (lf 7046766631) (lf 7046766631)) (node (lf 1712325) (lf 990899676537126980) (lf 1712325) (lf 1712325)) (node (lf 2039929) (lf 6936714443421567451156) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 1117015865977405536) (lf 8560280153176907939914) (lf 13892706439)) (node (lf 1466419) (lf 860268902083624972) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1044953867785855064) (lf 16443482329) (lf 16443482329)) (node (lf 2105569) (lf 9002956945263654748180) (lf 2105569) (lf 2105569))) (node (node (lf 10134659209) (lf 981870486713892892) (lf 10134659209) (lf 10134659209)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1098953083654176776) (lf 15101305051) (lf 15101305051)) (node (lf 3440961) (lf 8560181053094384680996) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 8265123222106065813544) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 882810541734133802) (lf 614467) (lf 614467)) (node (lf 13282196222757368004648) (lf 7305676342096147333132) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309941) (lf 8560262121186212380714) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9731907717) (lf 927837191689322542) (lf 8117459212916736180292) (lf 9731907717)) (node (lf 92919873962120) (lf 9150566945342316298294) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644900102929432590) (lf 1004423676470984774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153058410315284712) (lf 7674611227969055965204) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 114909770817673) (lf 783705503087034384) (lf 9003056058540317540434) (lf 114909770817673)) (node (lf 31339638579237) (lf 846753702135431180) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 7231754255613330292744) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293453) (lf 6936741473815424745508) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 864776898684125212) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 122606552809508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 7674755336560062316552) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244363) (lf 8560262117887677497380) (lf 3244363) (lf 3244363))) (node (node (lf 1581217) (lf 136347495333932) (lf 1581217) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 936846585403932722) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 990868890009927692) (lf 16040714415) (lf 16040714415)) (node (lf 3359103) (lf 9002902918560800620594) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 882808885621522488) (lf 155659)) (node (lf 303139) (lf 1116992771199516716) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 1044940128856637490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908945) (lf 7674692288364302270476) (lf 1908945) (lf 1908945))) (node (node (lf 2885787659) (lf 1008913530592428078) (lf 7969903274725300846660) (lf 2885787659)) (node (lf 1400875) (lf 1116998269026631744) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1098987168514957382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 7305712375291212873748) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233928) (lf 963849490866208784) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299827) (lf 1004411577950584844) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 7969624018563054534664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277077) (lf 7748398213060121411620) (lf 3277077) (lf 3277077))) (node (node (lf 14698111123) (lf 8265105201110486532124) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 1004410480049553444) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890896033) (lf 7969930263337716285448) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408207) (lf 7969759143044550311974) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 972886377069330488) (lf 1597587)) (node (lf 11275640994) (lf 1117010363385823276) (lf 11275640994) (lf 11275640994)) (node (lf 7047159877) (lf 127550328922168) (lf 7047159877) (lf 7047159877)) (node (lf 16846315699) (lf 8117459182130410602508) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887580933094851559428) (lf 1116999922186387510) (lf 7969903275824812474438) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 666607518017028104) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1099000918181838922) (lf 1728595) (lf 1728595)) (node (lf 1056887) (lf 9002857866071852417044) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 927820693310439440) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1044957718492545036) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 6272631650169745866760) (lf 16711885015) (lf 16711885015)) (node (lf 3211559) (lf 909817289648832548) (lf 3211559) (lf 3211559))) (node (node (lf 85837127663781805736280076) (lf 1116985074618040360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 95509714830349899516968988) (lf 1098968476817285156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990851) (lf 7453151215494289850380) (lf 1990851) (lf 1990851)) (node (lf 3359067) (lf 7969939287029645459494) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 107213658423336) (lf 990910671452045368) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 7896071250339426730030) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 1004413780731969604) (lf 13893197963) (lf 13893197963)) (node (lf 7986667575) (lf 9002956940865608237068) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723147) (lf 1008919579315667022) (lf 9003056051943247773766) (lf 5301723147)) (node (lf 1071961176664227982) (lf 936823495659749384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832836819) (lf 972892981051457618) (lf 14832836819) (lf 14832836819)) (node (lf 9445859000902036996286) (lf 7748542319452104507412) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237015) (lf 8265123208911926280208) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 882810540257738772) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 7305676339897124077576) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 7305793448880598712356) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572614215221262) (lf 7084369471799921393704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 972882534013272102) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 7748371178268217606156) (lf 15638257863) (lf 15638257863)) (node (lf 3539297) (lf 8117450191423830261802) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 123156241842220) (lf 8117504244514963456060) (lf 13355786375)) (node (lf 31338833158153) (lf 981897974504865844) (lf 31338833158153) (lf 31338833158153)) (node (lf 1810629) (lf 1098986074036666436) (lf 1810629) (lf 1810629)) (node (lf 66528305946681) (lf 7748371182666264117268) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140957193) (lf 7084252365015470014480) (lf 8560235120479169036368) (lf 1140957193)) (node (lf 92487031319406406267060242) (lf 1004392886252634124) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482309) (lf 1044956066809110620) (lf 16443482309) (lf 16443482309)) (node (lf 3219847) (lf 9003056024455457079316) (lf 3219847) (lf 3219847))) (node (node (lf 14563844233) (lf 9150368772665060474908) (lf 14563844233) (lf 14563844233)) (node (lf 103916399648923) (lf 1044940126843371540) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (node (lf 3227973) (lf 8560199067492894195748) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 927837185984806956) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 1004421475568648234) (lf 1728707) (lf 1728707)) (node (lf 7449960523) (lf 6936777489418304241676) (lf 7449960523) (lf 7449960523)) (node (lf 3449251) (lf 945853783786061874) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 878294295977984016) (lf 990895278289027128) (lf 1138821)) (node (lf 1351843) (lf 963875879145439276) (lf 1351843) (lf 1351843)) (node (lf 5973270597) (lf 107764957872184) (lf 5973270597) (lf 5973270597)) (node (lf 8255348851) (lf 8560136003903971360780) (lf 8255348851) (lf 8255348851))) (node (node (lf 9597722763) (lf 107214597963828) (lf 8560226106682844512324) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 9150566958536455831630) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 1004417079669555274) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315707) (lf 9002812830075578630164) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422724115) (lf 79173159059472) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 936825694683004940) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 6051198663690790535176) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490077) (lf 801730897383931940) (lf 3490077) (lf 3490077))) (node (node (lf 8043618171440365453450) (lf 9150593952646429409308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 1004413778584485924) (lf 68723570860077) (lf 68723570860077)) (node (lf 9445746397716005126304) (lf 8117513223126915891208) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211601) (lf 936839987327336486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 107212853116956) (lf 936859778536783928) (lf 1409359877)) (node (lf 1368103) (lf 119855089664044) (lf 1368103) (lf 1368103)) (node (lf 5973352457) (lf 882810542942093372) (lf 5973352457) (lf 5973352457)) (node (lf 68727597867123) (lf 7748542315054057996300) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887652997286160605188) (lf 1008913531397734458) (lf 7969930297422576746566) (lf 9887652997286160605188)) (node (lf 33538124849165) (lf 1004392885984198664) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470404365078690807826) (lf 1004418179583852624) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591))) (node (node (lf 1243008891726479364) (lf 9150404794865009737744) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424767508519) (lf 860277698713649172) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711950553) (lf 7305649318299359805448) (lf 16711950553) (lf 16711950553)) (node (lf 3195179) (lf 990882084149461028) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638221) (lf 7600842277067709333544) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565801365660) (lf 105014500982822) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852597349) (lf 8117234002149041668108) (lf 7852597349) (lf 7852597349)) (node (lf 3178845) (lf 891806189405798442) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221798021) (lf 963877533915988008) (lf 1098999263142838328) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8265105211006091182126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712331) (lf 945863686705791044) (lf 1712331) (lf 1712331)) (node (lf 16712130743) (lf 8560280119092047478796) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956875) (lf 1008923977362178134) (lf 9002947967751213940810) (lf 9731956875)) (node (lf 4362461225) (lf 990866690986729480) (lf 4362461225) (lf 4362461225)) (node (lf 14832787653) (lf 1004423677276291154) (lf 14832787653) (lf 14832787653)) (node (lf 8658067521) (lf 9002920916466635718676) (lf 8658067521) (lf 8658067521))) (node (node (lf 1499287) (lf 7084306414808068325404) (lf 1499287) (lf 1499287)) (node (lf 35737953542185) (lf 909808493555867668) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057755) (lf 8560054936911655288840) (lf 68725987057755) (lf 68725987057755)) (node (lf 3359035) (lf 8117450188125295378468) (lf 3359035) (lf 3359035))) (node (node (lf 1564833) (lf 7896071247040891846696) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 1004423674323501094) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 9002749775282748817420) (lf 16577781959) (lf 16577781959)) (node (lf 3178857) (lf 8560181056392919564330) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355901063) (lf 95668450787374) (lf 8560262131081817030716) (lf 13355901063)) (node (lf 7046897705) (lf 119855089664052) (lf 7046897705) (lf 7046897705)) (node (lf 990906280788394124) (lf 936857586962661446) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 113643749955258445145505848) (lf 9002749779680795328532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5435957257) (lf 756683905725431824) (lf 9002983999846767853648) (lf 5435957257)) (node (lf 133603213598867) (lf 765688908842614796) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269854691524) (lf 1099005860212703327) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 3318163) (lf 7674593222366639472676) (lf 3318163) (lf 3318163))) (node (node (lf 118757994446996) (lf 1008892084880834588) (lf 118757994446996) (lf 118757994446996)) (node (lf 102816351084699) (lf 1099000914557960212) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 8560172030501967134728) (lf 778327) (lf 778327)) (node (lf 3162439) (lf 8560226089090658467876) (lf 3162439) (lf 3162439))) (node (node (lf 6509830161) (lf 95665833492524) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 122607492333618) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 846753699786588172) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 8117414167024857743410) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 878297594512916496) (lf 936856480001851448) (lf 1138823)) (node (lf 1351717) (lf 105561438289964) (lf 1351717) (lf 1351717)) (node (lf 7047094343) (lf 122608834625592) (lf 7047094343) (lf 7047094343)) (node (lf 7718199347) (lf 7748515293456293724172) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 117660831105076) (lf 9002956971651933814852) (lf 11476787339)) (node (lf 102266259726498) (lf 9150566962934502342742) (lf 102266259726498) (lf 102266259726498)) (node (lf 1712335) (lf 972888576562495562) (lf 1712335) (lf 1712335)) (node (lf 70926889558109) (lf 909808493555810324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5570453523) (lf 7600842263873569800208) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864357) (lf 1004418175020449804) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 7305577260705321746440) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522847) (lf 7674647265562168016932) (lf 3522847) (lf 3522847))) (node (node (lf 51131384569883) (lf 92362466754600) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 1004418176631062564) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 8560280116893024223240) (lf 942181) (lf 942181)) (node (lf 3277139) (lf 7305757421183091310630) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2483134469) (lf 981870486713819164) (lf 945870276460675128) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 819750793317351470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098593280008) (lf 972882535489667132) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 13724918087124272316468) (lf 7748569336651822268428) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 86321394720901) (lf 981891934036115520) (lf 7969939304621831503942) (lf 86321394720901)) (node (lf 7449468967) (lf 122604673761288) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 990906280049344592) (lf 16309215443) (lf 16309215443)) (node (lf 2056439) (lf 7453376399873705295892) (lf 2056439) (lf 2056439))) (node (node (lf 1243022086335799300) (lf 8043645186436697161744) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 100617327796375) (lf 1004393986301149204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 7969732104954111623176) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 7305757420083579682852) (lf 3326251) (lf 3326251))) (node (node (lf 8117288054694580748428) (lf 783718702461075496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 532543) (lf 882796792805621798) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517)) (node (lf 3342685) (lf 7674692304856976687146) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4764803079) (lf 95668450738220) (lf 8560172059089269456956) (lf 4764803079)) (node (lf 57727112241189) (lf 864793387331960884) (lf 57727112241189) (lf 57727112241189)) (node (lf 1810635) (lf 972885278027612228) (lf 1810635) (lf 1810635)) (node (lf 16577781943) (lf 6272631656766815633428) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 9002956974950468698186) (lf 11745222795)) (node (lf 3020234769) (lf 1044957718224109576) (lf 3020234769) (lf 3020234769)) (node (lf 14161584277) (lf 990910678095855704) (lf 14161584277) (lf 14161584277)) (node (lf 2105593) (lf 8560226080294565445652) (lf 2105593) (lf 2105593))) (node (node (lf 12282159239) (lf 819740897712635932) (lf 12282159239) (lf 12282159239)) (node (lf 94300641436780481776877608) (lf 936830092729516052) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1567320846489067610) (lf 972852292208754696) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3277117) (lf 7748524313849688014884) (lf 3277117) (lf 3277117))) (node (node (lf 1564827) (lf 864783495753891880) (lf 1564827) (lf 1564827)) (node (lf 1597507) (lf 105014769418282) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 765688906225369100) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 7969939289228668715050) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2751602697) (lf 837765199141748782) (lf 7453376426261984362564) (lf 2751602697)) (node (lf 128104447402149) (lf 9150449851752004452406) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139599) (lf 972886383981690950) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905641238745) (lf 9002758786880050085908) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 114908697059465) (lf 8264898028930557345808) (lf 8560262143176444936274) (lf 114908697059465)) (node (lf 1089973376418857106) (lf 105012756152332) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269451923604) (lf 6272523563778688778248) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3178765) (lf 8560036937906308562980) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 837755300919853084) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 860285396368900132) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 8117459179931387346952) (lf 1827031) (lf 1827031)) (node (lf 3457353) (lf 8560235096289913225252) (lf 3457353) (lf 3457353))) (node (node (lf 12953329821) (lf 113254932578348) (lf 12953329821) (lf 12953329821)) (node (lf 5839052807) (lf 891817741525762098) (lf 5839052807) (lf 5839052807)) (node (lf 1958063) (lf 936825693676175372) (lf 1958063) (lf 1958063)) (node (lf 3441021) (lf 7969876243231931924530) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204363) (lf 878307490117713936) (lf 1044942872669356088) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 1117005965339246636) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7047012361) (lf 122609640030264) (lf 7047012361) (lf 7047012361)) (node (lf 16443662515) (lf 7453376395475658784780) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 864791194952532022) (lf 8560280149878373056580) (lf 13624500363)) (node (lf 3020251173) (lf 9150593986731289870426) (lf 3020251173) (lf 3020251173)) (node (lf 1843409) (lf 1044946177043005514) (lf 1843409) (lf 1843409)) (node (lf 114852675792889672658288700) (lf 1098959680723943444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161191059) (lf 9150368766067990708240) (lf 14161191059) (lf 14161191059)) (node (lf 64325524299797) (lf 990868890211549196) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120901719) (lf 8117233999950018412552) (lf 8120901719) (lf 8120901719)) (node (lf 3260709) (lf 9002812838871671652388) (lf 3260709) (lf 3260709))) (node (node (lf 51129237020685) (lf 927833887449907240) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 1044940127917113380) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 6272559594774731063308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424599) (lf 7969903258232626429990) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 92369915838504) (lf 1098992666072973368) (lf 4630814725)) (node (lf 127005338443943) (lf 95665833541678) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 891820484734795844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16645005554) (lf 9002947933666353479692) (lf 16645005554) (lf 16645005554))) (node (node (lf 702640716170477700) (lf 105564056027200) (lf 8560262136579375169606) (lf 702640716170477700)) (node (lf 131403384971407) (lf 891817738707189768) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 1044949469739343952) (lf 16309182611) (lf 16309182611)) (node (lf 2023647) (lf 8117459186528457113620) (lf 2023647) (lf 2023647))) (node (node (lf 10537312389) (lf 7896134284241535614992) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220062870) (lf 1004400583371014164) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 747672308692598792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326259) (lf 7969840206738331500580) (lf 3326259) (lf 3326259))) (node (node (lf 8117414157133615890572) (lf 963862685005807656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581247) (lf 936839988334166054) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535)) (node (lf 3440993) (lf 7305793452179133595690) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79187223900077411688054791) (lf 107215269134380) (lf 8117459208518689669180) (lf 79187223900077411688054791)) (node (lf 57728185999399) (lf 1008911876090232884) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027366541) (lf 1004423676336767044) (lf 14027366541) (lf 14027366541)) (node (lf 66528440393785) (lf 7231862348601457147924) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892968591) (lf 123158389555296) (lf 9003002010946742485066) (lf 13892968591)) (node (lf 32439284441139) (lf 666609717040283660) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832836757) (lf 1044957723592818776) (lf 14832836757) (lf 14832836757)) (node (lf 2105537) (lf 8117540251321749930004) (lf 2105537) (lf 2105537))) (node (node (lf 14563860629) (lf 1008892084880769052) (lf 14563860629) (lf 14563860629)) (node (lf 33539064487979) (lf 972882532805312532) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810651) (lf 7231970428395444469768) (lf 1810651) (lf 1810651)) (node (lf 3506497) (lf 9002902910864219226148) (lf 3506497) (lf 3506497))) (node (node (lf 1826967) (lf 95661001654316) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 1004410480452206634) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 7674611223571009454092) (lf 16712016103) (lf 16712016103)) (node (lf 3342709) (lf 846774590507515954) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11342520453) (lf 963865988708352046) (lf 8560181070686570725444) (lf 11342520453)) (node (lf 127554691580068) (lf 864793391358541882) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125297862) (lf 1044943978019749958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153058410315284696) (lf 7748398204264028389396) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 720655664502898824) (lf 79168327221264) (lf 8560280160873489334360) (lf 720655664502898824)) (node (lf 31339638579221) (lf 882810539720867852) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254355) (lf 7305541231908302716936) (lf 65426915254355) (lf 65426915254355)) (node (lf 3326221) (lf 7231889378995314442276) (lf 3326221) (lf 3326221))) (node (node (lf 10537361547) (lf 8043708243428550230044) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 860290893927120932) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537232) (lf 7748542312855034740744) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3260747) (lf 9002983975657512042532) (lf 3260747) (lf 3260747))) (node (node (lf 1843361) (lf 8321925164) (lf 1843361) (lf 1843361)) (node (lf 127008023109831) (lf 1004418177570586674) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958121) (lf 1098955282677432332) (lf 1958121) (lf 1958121)) (node (lf 3383707) (lf 7969930286427460468786) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p27780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f543ab474d8faa1d323d8c7e10f611df63f0877c8df31f8437c47a58fde1e923c7c7ef0f1d1d2e3f7874a8b3f1fb42cf46e38fda1b8a3c8c7ed0f211aae40286aa8fa7202435547cd90021aaa3e5c8070d551f2640186aa8e2f1ff435545ed8fa617b22cfc7c90b3d1c563e6859e8deb1f2c2cf41c78e2a071a378c717038d017e37a805e80171bc400546ed8dda002a374c6e900151b8e371800a8e1b07ac2b585830f7a1fd43868179034a1fcc345869f0f761ffc3a7830d06c30ee41b0436387720d8a29ec56d0a79141e2b785068a1315bc284447d8ae211f221ec3dd087911061ee844088770f7421d44b387be12ca2c0c56b0b0115fe2b5857ea34f07c48d343d584ea468a102c20507a9462e108918aa2df15dc8b7516b8bd645aa8b0c20122c14576314915ca25f0f64897512b842a44aa8a5c575229544761e2911c85870f141614227841e089a243c579090d0a661098298852f084c14b45438aea150a225c3e5089512062bc848088ff15e423f44858af2121219dc3c306750cfe1e1833e86830f0c1a0437d87820df21bbc3c106ed0dd61e08374849b0844126424984220922127c211049d0a6e109829a85e3085417842f5842a0bd2262c3e70989091e108824688130f8c20445178aee145a28ac5770a29144e2bb8512867b0f0c19e42f9842a0be2179c21505e50bde10a82f6853b084c14e440b87c6102a203c3e3080d100e1f18402880b0f8c202450f8aee143a288c5770a210f461df83d08b1b15cc2c6454b8aea152a2a3c5750a8d15162ba85448a9315d42a4458b8ae6162a2c4c5730b11163e2b9858ea3230f8c8d7517d842645f22d5c5ab232144962bb9124837f08540df5133878644ca8e0c2c9147a46fe2fb860aa37b041c034824aa3771f6431b519382a2464c0b647a18f8a1e823a2c7e70e8946de8db8636a37307ec08351b78ed61f728dac1f707a546ce0fe83d2a36308b43ee51af80e2174c20551ad81b6035c01451ab8b46007412551a98786193c0a7833ca34f15ac36a8580a34b0f14069911ca347011411451a18316033c0f2519f83d61f1c0d287118ec61c428cec1fb02d516162b58584a33717242f251998be616b219cc3c3029e0ce28cbc7bf0fcb1f9c3f2519587ce0f8427a51938aee29dc8c586550a2946462d1801d04990de61e08378a31f07240e9816a8e6f1d6439b518d83a2077c0b5518b80ca09328c4c5d10b9a1b1a171c20d05c5461e0f9816aa30b07ec0b95183829e0cfa8c0c3e30b8e101a8bfc2110b9209221bdc3c106f545f604f829aa2f71b2c318869e858f0f141635179877e07dc1e85177858645d62fd85aca2e7082c04382908dc31b8484d841f20f51b862158413217d0f5637083d499f303b40778cf8a2e31adc3568682a2df0544289511987ba17ac88c916aa2db0f0430d861f06ed45ae105808d0521012e107804a8ed71ee43b551698392074c0b95167822200ec19091270e134484099422d8f721c22025c04b0459450e1ec819f225e450c8b2c76d0e171d643855163809e08a2349c5a10d2529de2e98a76a2c3034c082515f8d9e0f3a39cc1090e0508ae1f185790aee102a084c7ed0e71040e08481cd020505d6107804d045505c60b881cb02e9457609484c486670eec199515b8052055c176833ca2b3012c11451578f7a45563fa870ca2a705440b94229841e08a2125c211049529de1088a76a2a30efc36d83d4a29f0efc1ea514d82f614fa241c57901be120a8a5c68d0976151a8a4c75f0f871f143e14119809204640145147829e07f40b951458aea0f0434886c6837f18a409482f4837b06f40e481bea2870c340878134a28316cc111513f813616942d1829d030a00a289ec0fb01051a16215901a8d031a143578680a277099414f8220a27307cc0b741ad81f640e20d4c0bf035206b40f246ef8ed61bbc390913784ca088289ac4631bf544ce32c815b067944c621190488ef31de43f68764a25f16d401e83eaa25b18142ff86c6a257189c34882f6a253044409a51278b6e0c8411251258cb2056c289471383d6071c2c087130ffe1eea891c13522431c7c383c7d50e0d447e3bc87ed0ded44762fb82c68b2315cc2c8411b8ce619e43634119823604640f244838bfa120a162c3c50589443e10a910e8e5715e424146f38de61caa3e8c7d90edf1fb43bc46e58dca1dba396c7ed0e591e5e0a881e48dd71bac3cb46e78dce1f423b8c6e70ee1446e3be87e10f291c9e39387ef0e75446621f87810e69445e3f7872685830f1416047818dde1e02397c7270fde1cba392c7ed0e491cc63f08730a22b083c11647018f821f5c380511382aa0564014415782ae054c0145111829a052c01443d3877e0f4a53bc0710499272653b835106860d3c4e44a77a22229dc1a289d4a2230d1c1a989c6a21f047430f82f49fdb084400e85a3049d3f7e208842b084e35d2110c20704413c7e10885a105d6093a788cf1f1e223f7a7f2cfe51fda0bec1878f169fdb3fb417e8f3a9e233c447a282fd1fe13c7e887831305f60c3c78f4f1186020c5c7884fdf9fbe443e8878307063a3c3a887cf3306063faa7efcf211fbe0c2c8094fe59fca3ca4181900aa21b1ad4359910b80d201b40f25109829e05c2883d107221200b40188d9ca213441c687803719e5441e0178035007633d2882c1f1079d) (q (ReplayFast.packedGroup 6 0x88294cc5a1080e4a624a2c21304220b0a49fc9450922122c49f4945928a123454552998986145a90ec62724394a5e74c903f06423ca294ac03b04394a4e10184a50dba1642948c70302654a3e0a8816ca497153c34486cd03d6484c1d1924aa51b06343488546a49b1b34926528b8db219fa944c0cf01a200a20bec17f02fa489603e9224a50f05e43458360a50b1b342a78582a5071b64940c5650b1949fe36a927ea21b1ac488682c6a4ff07bc2488584a4fb191c0a48334a2a308048a84363874a0a241b1527b8aaa069a352d13d0d4949e693c827104c63cc293ccd5b04ca34a293bc4cb0a2d046604982130231455e0f5817b0aa2455c2c0527592ba28bc2a8896292bb153c2aa895c953b148428d8a970a9e2a72939c15b0a2d49c63449140a4df190c335526d82fa06d2093c12702460792935c3c1030207921bdc18106f549a634785aca4cf05040b652239e3e488a932c5fd01be1212922c1492489498e0498298a4c30a6404b8093020924be1a1892ea4bf04ec0a18028a4bb010405f525b896a144a404c5fd1011496634486a0a4af0c6418683328eab1d540d2512b8d6e44ac19e478b8f161f0209ec56902fa04f41d681b8a4ab05f409e81b6a4a70474178525182b61452927c1510a2949362c0924ba27a1a7a8a0c6cd228149268d682c6a487490c25a86b70a8d491e1f383e50a89202606f82c6829715a40e9814d0296472c0a28808a48b191c1995243896a15142898449222545f6241917d125148ee222923aa3f347e43c452418292191c88c523f830e079291ec5290a2948ee35686b10a9248e60ea872aa46f476c0d347558e1e1d528c9c55d232548ce2b29192a43f012405f470d8aaa1c32908c1d50a9147fe11d82c72343076c19f4a61845a1cd24e1c4b5224925c62e98071081124a606f91a09007200c13e4805900a47fc0fd8928900b47fc4948805244e29844b88489138548361e0921ea403010c0318028a3b344f42c04a3d83aa041a4fec75902f61a240e385010a7925c6906920112e207d49088a61138747644e189fd059628f40698081020d4846900897103ea484253ac14f02dd29c6067810492e325c453a4803820e0a1406885e1049e16b4329880292e325c4900920d100a48cc4fe83a520ce155453892358dba1282919c971241a480440289fd074a11b40818e0705563cec918c045222948be36f91b2a45b1e743dd8584a45705f40bf8028a45306140f2522784020f42912c0790051488e19b82f4a4431944363521f8d1e0de490ec6230d8d486e0269114a4331b9c38d52178ebe1f0c2c252158dc61c6411252138aaa1b342c1436382f21a2c1b1521187a2201690691ed2402201405d91e6a41f0aac6ef520d894648023cbc5770f2d482e36e81f8a4131b7c30552078fb61d6a902c7770f81480e13c816aa40324a48ffd1eb14c20b644fe413f827e04e401451fd84760cfc0ed911ca3f712f401451f98f3e14220a2c0bd028a06da8fbc29b058147d6391876ca3c702040fd91e323e7076c0b551f183fe16328f7c0cd08f947b61da91eb8dbe449a8f4c6910a95479e0408102a3cb146c1f88647029214228f1c08123c307ec07f51df829e0cf2177c68f05dd4776068810685df0614177837ca3b71c443fd4805900a29844e191d985aa27f28e9c1fb020920168e986df1009475e032824aa3ab17d406a810508b21caa8a0d1410b05474e4e184a312520b5c4fe51c18b92092a2b3c1ff0b1d07e60fc8566900b27f44e18805233647028e8c1830a91473e0bd85530a7f1a2429f51cd8eb21fe28e5c1f3028206da8e4c18d0d221522143c363050e0b128abd157034d471e06991aea38b45242c144a1840612842c751c387e210d28ddc063010546be2fb82c4a34317f416251938a6216328c1c5c9231545de2e385e4a2cf1a2c350515f8dd61da28adc79123754536344853ca287076c0b951418d4244f63ed87bc840b0efc10245678ace163a38ac7370e29018e030806303c944ee37686f4a24f07f48a75119838e1f2a882c5f50909202605a80288fc31a243f048078bee0b0a402c2c905ae28f48d28928835301240d448038786456a389c56b0e25200610891928fff0f0c8c147fd878a45da3fac57523411fce04691188fdf0edc8af47ed840e459a3f3c03d22851f862b6914c8faf00ec89347c5840e45023dcc04122791eae2d9913a843b081c10e428d84160a32148c20b05210a4e1058292851f082c147444387ba110a2c1c56b0b050cd61dd83348473082411c4235841208d211bc209046d08ce1048232887f0f7421f4223840e088a10fc207043d0896103822485cf083417342e5841a0b92170c20d05c11d8e1db9104879f0edc1e743eb87b20faa258c3df09610ff61ed83fc895b0f7c25644af87be12ba29fc56d0a7d1bc63b186f08ec31d8c3b047478ec61d1a0e3c7c5038d017e3e2805e8e1f1f14387478d8f8a1e323acc7c50f55002e3ac800a8e471d6439146ff8eb21bfa39fc7590e7d1bb63dc86ec8f6b1ee43da46fd8f721bf23ccc7b90f3117b63eb85ec8f171f5c3c547778fae1dda3a0c7e70e811e7e3f3879e8eeb1f9c3ba47db8fea1fca3d4c7f50f511d463fa87508e2f1ffc38b47a78ffe1e9a3cec7ff0f391e163ff87848e9f1ffc3a747438ffe1d0a3eac7d50fb51ece3ea87b28eaf) (ReplayFast.packedGroup 6 0xfc01b8c6108d62c8a124cad30652092494f8251157e4b0c63f8aa3043a2d9c591846b08ca31842068cbc96cf2afc5d98beb010e2a8c01b8ad3042e1c8437e876b015203b465e845d25ba0fac6304ad3957e2a8c14f92e484932afc19492c315a60924235846525f23182124cabf15a62d9c55f8b2317062b4c1248c0717d617ac64f845316663182603cb83154600c41e083c5053a02141318b9f81ce4aa41104b8395462afc15392e496cf2afc19492c318fe2a8c10b92dd08ba106465e4249957e2c8c5518ad300620ca45c18221044a09441248c0706060c245b34b83957e0ca49618c7f0e321dbc5998c6108ba114c65e8c9f08e6022421f4aa398ee2afc19492c315462e7c5c592cd08222e0a966cc7715462afc36286b515c600e49664aa386524b7c96892a5154600cc0168afe95472ae401c8aa2a54b2afc36286b525494b46235832925be2afc968803325ce2b4a968c32925be2afc9618ab9187a107c6304c77957e0ca463b92d1170611ac9708c60970711ac5c152d198ee4b4455f86c50d6a2ecc9528bdca5a331dc55f832925864b4496f92ed18c231fc5698b2308ba114c07382a3010e32f464f92cf08e617ac979c6f70ede10fa976cabf0d8a1ad495292e106514b4663b8abf0d8a1ad4966cb83254b11743054c77957e0ca49618c7725be4b4263bcabf06524b0c9528b33957e0ca4961842b082631fa562c11102652afe1e18329078a45fc13c81dd039e05ac1e18329078a45fc128827904ee2afc56285b7166631dc55c8ab525ea0c5c959c223190b4acc3904c77957e2b142db83c306520f148bf8251006231dc1118221062e4bb263bcac500622ccc55f85b70e421dac1f587210dfa00c419492c3187a4b3420c8c4908ca2bfc0738c430151319e13c817296670ca41e183c509c6073c8bf827903ba05ca562c32907860f148bf827904ee4b0c0ee81cf17164bdc5998b82957f0f0c19483c522fe07740e7827916662afc19483c3078a45fc13c92f318cd2afe19483c3078a45fc13c92c318ee2b1455f4c7786524b0c209842918ee139464252f98826109463752f788262aaa97ac03f00662aaa979c1dd039e4bc62728172958b10343038ac4a59b0a7c5d98bdc9887021c0448bdd259a310a977c31704454bb614f8bb317ad1c562f5871522d54b869618c3d25be4b82975c72d05214ba647f89df05a627d2973d2df258610442158abea5ab4b5460352e597662faa971cc3d25c3107c55c52df84ea4a7a96ed2dd0b6616c45c152dd98c216e45cf52db932a0b4c4ce52d98cfa4b5e3328804981f13943414bf7a5aa2fdc5c18bf305fa303a5fbd2c317ee4b465cf841117152fde9618bf725a20bf4612841118294a965698411157d2d9e1e083bf04ca30e49528b66a5a34b5496192d725a12fde96a92c306162fdc96bc411180d0be690c85dc84930f041e183c5048e092400c82f8a5ab0f041e183c505e60bc42d08019049d4b4e1e083c318ce4a8c5f952d187820f0c5fb92a319094b3e04380a8a59b0f041e292cb813e0a72964c5eb087d0be62d082f8a58f16dc1858222a58b0aac110435b821e0c241ad52c387860f14960c5d300e2093a95fc03b062a0d6a95ec08925614aee28592b980ce102295bc08d0bd6110295ac08901594ace3b583eaa5631c8437e80aca55f0f041e181290c520be2955c21d25531c7405452a7893a041a5e9c4650c152f3649d82cd14952ebe1e083c5175d2ece1e083c5052d2eae251810496e306c41d54b3389c605ca194cbcd06512ba60ee81cf02d50ca61e083bf075a0ca45b8804b15d22ccc1e081cf03ae0efc5d981b5033a2ed41e083c3063e0c145e98bab2547187c1794bcd8652486c5b84bc3810e02b238ec6f90e390ca65e68bab254e0ca25dac96b12d20e1c4b94baf81260a724a6c03b06b704cc89087c486530ca4128835b176a25344028baf099213842718bc317a62ccc558c11115612f1e01d8a36975f2ebc0ee81cf178e05bc33384ed17a525360ee86b5039e1b04299816f09da19fa1adc32904a216e401f82230e4208b41ad8b33129a04ca1adc32904a200fc2dc82230e3e1d3438c8791179a2eac10b835b2543059c13e435b975e1ad43608bc706b62f4c33f922d8cce20121adcbc706b6201426c8bc30a3e2f4630b811709610d6e1948baf04a20f041df865d06b60f249528bb2979b0ca412883c107860bcc17892530c3e042c5998bd306422ac601d85b7146f1c2411149c5844a18dc4e0c7d50e3d0ca64e28b7125420f0c19483bf14a626e41e289c0938b0ca41e183c5077e4a8c52989b913830b3c51b49bf8b4217924a6c3c10786042c08782f117550ca695586b50d820ca4195c5330cfd0ca65d792ad16e209845d783c307824abc9298bab06560ca495486b5039e26fc4a689c109d616324a6d2a9028213ac4a689c50aaa2f324dfc3bf255226ec95585190cee059c296853517a22ac44df89c103e21b5420f8431245a1422957d2ab03ba073c299816ea55b05d40ee81cf045201140b552aba5520efc4028baf06960d344dd52a9a5424a8c5b852a1a5422eac953c2fd175d4a960a083aea5474a845d5817516660bfc5d752a187820f0c17982f124a6187c0088b3304522f4c1908b70a53f0f0c1e28065048d441624e9104a53b0e5c3f743b987721a2c38b529ba3ea))) (q (q (ReplayFast.packedGroup 6 0x44bc1f3915d0eda3024385810f061a04ca112c46d19d104062358c64819708943f38c650072140c65187d719d202241ee81010aee15d40658cd107ce457426c84cb18122dac66f820d021e067c09787030dc62b5c1fb8c8281971f5c3f38c650202032c2728cc0819733a42818ca30a72028c0ec91cb18ca00e404483dd020215dc2ba857916d6067c088883712fe04bc38183f10dc6032c64147e78202077c2bb81d10af2135427084ed19a2337c0b684fd193e320a3ebc7d70202134426e92e0844b08943f38ce8a5a730a418b92d28fcf1f9c08084e909a6137c63292e199a2330666f84fd15ae320a3f3ccf10aee15d45b580350fce0f9c8ae84cf25c23024632810f14a244ba3f3ccf116d600d42338c6509ea44bc3b6870b098e33446148111063204ca3ebc46718c9089667885031946022497a87e7044a2dac0cf80ad0df61bfc37e87070eda1c8409780090fad089697a87e719e2330463285b507d61db4391921b1746089418b8c28a5eb00d401c8b6b198231923f3ccf10fce486c97a52f783be15dc35f85792322100c19f85a105e933062818ca30202135c66885390d6615cc35f857509c6337c33d8cc10a3e2a7a660c57d08ba33023f3cb6b0fce319497692f585562e8a3f3c19f0fce44bc604876d25be1c2c6688111025d1f5e89787d718ca2e8c976c04f22294b9e2078c8294a329443b652e38aea15e496ec09f0895141630f82f68a07113c2298cc118ca103496e44798a0a140c23d847922314b862bb857522ba134c604830d16d52b5e2bb8579085210140338ad68197014c20240c7818e032c37152df8aee15d493952dd990615dc2ba8579080a005c22551b1807e2e0a54dd1b10c712a660258ba29317077c0e884e909b605ba080c98b08ce319454c8461198224fc66081e30aee07442bc810100f210142068c82953311b44c5c5730aee15d4674898b152a2a6c0ec8a98931707644c58a99a39602ec49f8a989317262c67452d5a4e613da4c5d2d10aee15d44c54a9b930e154c54d52d3a4362e8a54cc4651981262e54c855113154b462bb85750a9e15544c2493f8ae615e42bb893ea59b128c30552c383861612903c1f10daa1a242a78397253a481c34f52b383be07440b94aa5954a2c9a954c11f09894a962bb8575021604440878b1715ea18a426252a38eda06843858134a4e70f9c8ae520b8642088a65ecb0723222baa552c5770af210ac2088aa5160e327e033840498ff336c674842718bd31de24f920a98df465c3354c618dae1a0a39cc10f0c260c34099873905c9316e1ae829a98ab017411b4c4f81da02a2624c59d09652fc61578bf0985704440cf8539178612cc3c886f697e7029c21e848f0ab12fc618d819d224608925f5d21904412d1e04480a8968719649394b3d807e0892589c11706060b9456e82248e7b2bc439e82fd15ed2afe8af83ea9547094c110473d8b7200fc12484d91626185c08b8af7064e095461547318e421dac146c03f0b720faa118c2fb15a608c45978731051a0c0c1848b428e6316e401f8b3d17e20c6c55f428d8b7200fc55f423185f62b4c57f8b2f17e609245a38aa3021e0c2401d8c2f18922fac2ca8597175e2f74152835f252a0b94118873d0e620a32624cbf3168e043c1848c4380761c22551c24904a600ec184810f04922a8c3934c3d8b6e184c615c22305c62b7608487188e4f2b7438c82230b2e164c171872704692b76392810915b92a8e5d78aa2984b2f741598248957f09246428abe97ef045c30b84b297d72afc1244ba5990a08925bbc38713e92d9e3b087ea94730d7c1598a3885f72b4c17d8b7a965f0f041df83ac964716d401e8b230eda0faa591c10f14a31c2c09942fb96ee09241938ae305f62942582c53909650bee17f82fb165d29465d78b7507820efc528835f075a2dfa528c3c10786294217dc3c1077e0bec5b88b7e95bb08d42cd82e295a72c1456983c107860efc178925305e6007c30f83ad07820f1414e8b75174a2cbc1248b7f063e0acc1e083c5077e28e451d8387147d2b4e5998b0516462b4c0258add15ed2ce6392823695bb0f041df83ad15ba0c645d98aed04920f141df8afb05660f2451d4b23974a012c5944b0585ba2c142dc85b725a52c165698b0516722fdc5828ad316722b749578b13007e301c5914b39967200fc6038beb180e00fc95983c107860c545b34c0784a6092259ccbaf167200fc1248253053e2e0a5fbcb3316512fae19082230e421dac8974b83990a08825b3d2a318552c8e1908b2304452cce1e083c325452c165698aff160a2d1a591c1110e112c1616e92af189e2ebc5ee829f0fda4b4a569c3c10786494a55fc25304452ae6332863695470acc5ee4329811214e42204249a54a2a8c582824917660ca414f8aec86530aac551424984920ca49618ab900ea2ccc9714ab995a62afc5828ad3154609242d987210ed60fac39086fd065209249618c3d15fe2ae462180a9015a03b4624846118b6067c5a3816708363152582c24906524b0c5918b0518792c8e12483292586108c208846518dd2afe55182490b66085c55f832917ee0892569c32904922a8c01b803f25862b4c61e8aff160b119420b8c4895a70ca41248aa3006e4b0c235845d160a105c586424996462b4c1244b23957e0ca46128aa305fa4b52569caa3157e) (ReplayFast.packedGroup 6 0x313c215843118ca2b5a559c5770af22b048c88ab298cb117c6394c4f8aee15e42014c3b8aee15e460b9191176130a62bb857919792a3e2bb8579151d302635986bf181e18fa552cac9154a2c8254bc4fd152d2fee13280ca8deb2b240658ae10dea11ac5a54be78aea15e404a844a9797106c2088c58954b2a942338b02962306c41da422b959208ac0258aa516061174588422b891208aa59ec04b16052b26065802b167a113c2298bcb08a6113c0658ac315912f2e5ac842316952ef607692ce97471c443e94b7384a2458a5b1c6110c6d1bd637a841116992cf601b80cb005615d42bc82ab15961c8437e844f08a6112c5618085189e3132565c0370b660aac89b4ac9a4362e1a561c42b0822108c639810115912a3e2df85bd0ddf2dcc8c88b8c805700ac230822b8d861acc305402b819600ac1158b4b0dde2d3437ac10108562aa2377c411169519ee2bb85790b7e16f459b9191169908ae065845d16b2105c5a6810108622aa2015c02b0dde08ac37a8ac309c6135c06586b30d7e19ec54784d7167a14e4219841b1596040463a4b3d8ae615dc2ba8a9f0a362a5a547c5730aea15e46658539153e2a3c2458b6295871bbc015822b0dea135c06584e31586198c59e4b6388ba32d259ec0cb2566040463d845d082e32d2561c5730aee15d46728cd50a72148428f8a9491b32cf4672866918591bd606586f509c6326237ac43308362b0c0808c6c84571bbc01580cb11b2133437a83d90b6200e45b1822b1926329c30883eb0eca2dac2cf820724362e3a5b5c5770af216fc2de8bbd232231b2115c0cb0b622dac215822a96d700e4194877907d508ae266822a96c71bbc01588d90dea032c5b1842b02ce2b6a5b1c59d00561bbc46c86f50072032c2d883eb0ed21f545b18167174618dc18b8b6b01952e8e3328b6b88562ada5b1c8d902ce00ac37788d90dea032c2158a7da4362aba37ac0cb188e31ac53e86651825002629c83dd06521dfc3c086eb0dea00242594ad78aee15e42df85bd15372ee48c88c4094fb31ac2668c530a721acc35f867d14f92a661ee87ab022e140a53ec5770aea15e45478a9707e204ec620880518264bdc1808bf491b31bbc01580cb0d6615dc35f85790cf62a646238c6b18b2198c56b88d90a72314c20d8a9b1882168420148d99772077c2bb86bf0aea2364277915d17ea0d0453e832718252b5e62c85770af2464420d8c40953300ac0658ad715322cf6332866318452cee2bb85791796464463d4ad795ae032a593c5770af22f548c88c8895332a6456bc42719c92a6e2bb857525512a6601c85b107d61da43ea84ef0b6215dc2ba83e722ba047c262860d0c6e486c54c830b084e300a54cc42717351bbe0658a9918be1bbc66784cd084e336a377c02b1532129c27780cb0dde317a54cc0cb09c6336c219841b14472b444bfc10118f925762bb85790b7e16f439bcbcf232231f2377c16708562b42115c167159500ae05180cb03a207641158b6516a606dc044802b0dde13545a585b100720fac3b2876d0dfe02b40d1873716891bbe5b280a303a207640db8b5d0a7215cc2ba8a2b12ba28ba015c22b16a6032c511876516ca028c0e881d9036e032c54c83b30dde2d740158b3f06ca0a8c59d402b8a722fdc3ca877d065216544bf91150056013c1f58b4a9447288c54cc2ad1689288e05181d103b206dc5a9873716c925fe1558b308f5714e45fb47378f221dbc1d986ef16ba14e41948bf70bd62cfc1b28b3a8ddf13542658b4b084e2d8a115c0cb09da136427286ef12fe021c105873719b6333c64e8c5f07be17ac2d8803907d61d943b6872d0f221eac4c28c05022e185c258800b0b3e13f402985bb045631f23d5c35d22e6486c1538b9c8e6f032c27684d909ca1bbc4bf808704161acc35f87371926326462385b100720fac3b2876d0f221eac2ce8a2317f6187c341863e9447136464983df09ca32642bb8579022e12c400584fd00a6101463647ab8f221cb41ef808704161eac4c28bfb022e185c258800b0b3e13f402985bb045631b23d5c35d22e6486c1538b8e8e6f17ac3d58c530a720ca43c1877f0e6e1bac5fb8bf5130a0d748b9921b054e2e1a3d5c5eb0b6200e41f587650eda1dbc391832924361eac5cb49858c3e047417b497f97be109c5f346ef89b213b405180cb03a207642ba86ef24362e1c5ce8b97171e16c401c83eb0a7202243b2876d0ed21e4437f87b317ee2de430f811d05ee0d940dd8b81034602b42ad83a112d91bbe27284d909da032c2d98037055631fc4bf86ef07d525fe2b985770aea31646298c470a7228ac28d8a22906f16e459e47e78c222a6c89447d78a7225fc1f889848dd315d42bc84730a7225fa281c6eb0dd10b868cb866e80b30164371422580ce08aa080c5770af2327a065c0cb164e040411280cb164e1f5c66f84e516d600f417083eb0b722a62170c2250fae337c2658cd10a06328c26e8ce90a7213945b581110a661d943c884b30c1a18fa112c0cb164e0b8411247d795ae4b9a170c54d19e2032c593846b18ca16d43eb804b174600fc1f587650eda1da408487230faa4b4c0658b2700962e8c0a08503194615cc2ba822305c2302496f8cd10c2214e431c896d0aaa29b2170c6130c6e18e434c8c3b07660d74170834d18511f5e6328cf10aee15d45b584f7007a)) (q (ReplayFast.packedGroup 6 0x267a3a1d2050b090cd63f187eb0e861d8419a81c3079d4c561f889a0a6270d1c1a88a00a62307ac170530f81260b02284c3f10a114c360ed80fea293469c8a48762a42f1b5490b8762a61708048a742e18a4202be1708584815719143374001815e0004055530980ce46028cbd1970b094c1e06982c0a60b3cec07d8d2aa60718c41a89012941728ec1d08a4c941328241cb838114152826504838d142d4c060338406a5ff184c08782e4a5fb275c1d2894ea5f704d400380ac9533083454c4b138c2e2c4a941c52f25051c561ee8714957316bc55c473d95a61cf293dc03d07d530f61858c3c97e300dc5f852718a9e49c21adc03b06b5488e0369222a3ab07ac93d414b8396052a668c4a323a91c361c6870c997b334465e4b6b80762daa97cc03907d5443606d910c828b15a40a2517384f245ca97bc6df229d4a1e1c89286a42707ac90947638daa1d8a62dc49518b54bd6096822aa20b035488252e785520a7c7dd52e18392075408252d385520a7c7db52bf882e108c7a352a9885a105c7ac486190c2122c433484b90960b2c167883e9097212c164885ca533085410983ad24f30ed40c0837ca4cf004c00a9198974b16e45d25251a4f209841378d3aa47f196492851738cee466a2e1c5c30b8a1b1a8abc56122ad4576049808f0589455e25a81830a8d251e4a38491091a2a324a3c9470916250285cc1f324cd34f618a83191a79364635e86b90c5646626b9cd910862105c6b94d91a17210646c8513780de1012891d123084a106483d51239aea10346b5500183a6072c0db41558032055494c4d798b96101a6b7c06b03c9359e1369278950712345414a79891a29e2683cd6701de03b46834d679b0e039c71c4cc19ace35bc668841f198135be6b38cbd1ad2105c6b74d679ace33446bc8cc09acf32f46b34d7999a210c483c4cc19982423a668c42519a133c620884231ea933a6674830906424002674ced906163a2266fccdf06160c247614cdf9d0e0c847fe4cd18856104c8594cc18862106483f4cbd997a362c2088d70997b108c2068d7895ff09ec8d1473d8e7a2bfa651d18922160932642d21d05ed320e2bc80d503c928de28e8a3698ff0b7c1914c6d8be6093a632ced51eda0c848794c5b8aba111491d858f039207342a486b90e552e9601f8ba4989f024c14d4c4d83f61fd49128575247d312636d91268407080c2528104850f05dc0ea8286987707ac0d24c2983c607445d54a378da249ba3f3c03b06421f9a3ebc61305c51bbe190830d16f100ae01581d103b2175c3778c2909aa30ec51b8b1d19962b240968467036e175c5648cdb033e15dc2ba8579189211343eb8c98989332d43748453193130ee2358c28960b04445824c298dde2f2c0154b738222043c5ff4b278aee15d454dc61d09891bbe01585d704d6138437786f5083e059c55e46ef89c209ac3778b870b66132c6298b2702222a6c5818b7317820c546094c098c3e18fa5e0c03b2246088a5b9c19f09ba317a54dc26b09c200ac232841718991bbe270826b153600ac1ea86ee964f09ac54d8b2716e60f541388abc964f09ac593826909c22e1a5d6cae7033e2e725b5c31504452cee3689156964f2a6c1388265156e0f545be4ab384ea020a54dc02b15662a6a56bc53918920ca2559c45d0056105c5e04a9b88222ee251bc41b00551bbe20f8abc84d71044015c02b0bae09ac3778c6504551bbe2bb85790ddd09ae5b58b2700562acc018826b0b66175c219842b16762a6c27186f515ae0c8451b4b6b80562acc2eb8b6b0dea13942198b3a96d700ac559826b15ae4afc61d4a9b8aee15e454d4ad78222043c5b58c4f0c522eb2015c10115ae2e342d98c0918e6175c232845d089e30a4620802b006a32145654ad782022b5a604c6b30912175c361860a96d715dc2ba810b0222131462741b18362487a56bc3d517752a3e18c92d692bb04242eccc5b05c908962df85bd044a2eb44ae8c3a844b175c2dd85bf0b7a2b5c55982250bb21bd461d8b6b164e187c60445d98b7e16f456b8ab30bb22eec63683d5151d31b618a8c3a92bb17642eb82fd05fe257256bc43315ad2eb62bb857917592b5e2de85bf167631b42158ad698db16f42df8c3b16d613845934b6b8bb2175c18b831912b927064e0822292bb08ac547467b807604ca2ecc5bf0b7a31fc6278c3b0bae19ec1158a8f04d21bd45648c290bb22cec2c9859b084e2b5c22a8b6b09da2c9c63687d90fbe1e443918223000612cc29c846912b931fe2eb867b0dea16fc2de85d91676135c2138ad6975b2fe48c88bac8cf7077c0e885d9025a05ba2ecc67b18ca1762627c5770af22f148c88c748bb331fc2df85bd187619ec5598273189e164c2eb822b0dea2a3c8878031064a088c38f874d0bb20d6263fc5bf0b7a30ec35986bf0bae4b645934c65825a463233dcc4f25be16f40808c7502ce19ec63281110b7e30ec2c981330e0e08b43b487dd18da2c9c2708c7e98db164c2cd8ab898cb319401d8a8e98cb16fc2de81011776175c1158275007a458c56b4c4f8b7e16f42dd81df0d7e0cf4632867b189e2eec636803b005e2a3c56082752315313e2dd8c4e98db31946364c7f87d62b5a636c67b03be1afc19e85bd0b7e16ec8c6810117762fe48c5825104ea0d6c5474c658b7e16f42dd85d7025a2b2461481671566) (ReplayFast.packedGroup 6 0x27a62fb89e10bea17bc4f493c09fbf124435441658bea217c50693192332122c1f8861f1eaa0c5c85a404f8be61af42bd91df272217dc99192e926ca17d48848403260e4f1414281f302ca44549d59267009e187c66084f7091215342af934526ce3f7c50851098be617d435e867102a214a49c985152332006e00d840693d349449d093ba93c3283c48382d313d118ae9e191088af717cc2fa93230bee1af494788ed0bca4c1c2bd936d080627849e693cf00fa475c114862b240a1804857536d8be617dc35e86710a524e4c420885d233115ee2bd936c93c317dc9e485f30bea17bc9df8841274227829e7c5290d7a17dc2f993cd23ae1ffa9e6c5f7264617d42f988ed080617949e5c60127794f2650789a1059e27a29e3c0cd091647e29e2c14f02d64f0e90d8284a71702049c553078a424c1c3388646a6332834507890307e2123481144d383fe17cc2fa86b10d7a14ac98c84d30b194f065068903091a4efe4f28a0d141e4de450053bd820611ac66051e38102478a4f0c9e1059e266242cc211041e09f2420c8410b5a212c42b484190b20b3c42053bb93c20b4c48053b983de123c2c2534586a24d12928c5f30bee49449dc82d310ad4eae9d588e2a77317cc2fb925123324ede1698858a6cf4d9c48751db834a476c8bd486387ce0f8c5a18862a76b4564114804502054ece0ed8106a4ab02ec2b48103020a4b8492a81b700864a229d8c1db02094ebe2518102a7134e2450a53ada6b2243a9d5c95905a6254a8f1c2850096486c8f153a9849e09f29d3c4bb088a150a9d2c211042a0cea3aad28903c905e6943839102f21d529d1c5f90b594e860f893a0865718f419553a18daa0d2c28e85850a0e1efa338c5290ce14e7e9c985aca73b1174749539b87462562250c56509411f960a485088a0f1f94283862d24dd4e6611e8072a72f18f433f539590ba217c2d641598a26143c0ac8406a7270f9c1f1850ea72308549c7c3e70c5216b29c6d11504f91d16435886d0b59191e43388690b5902ae1a580aa8a0f191c0a486b90d7a1e7c3a28506a717053c8c2537185d60de2989d3071462146c51353078a42147c512527d9eba104c7a85245818a47e27d5c21304224c1a315d31304ca3eaa283c507248a129c16e862a9f57094c7d546a78a3a16143df87450fca49f412e80aa8ce312dc8b7466d8ce21a9c3365251902620442d64d679ace4942947d3711349134e35e9301080645bc269928ea713243416989eca6cb4d944855387a6d60b3452453858a3e47e29c1c48b148948f625191bc93cf48f4507457b8af6279c24582cf14194e0624589cca6ff03840f2466b8c621b44335537d8a42476291ec1512479280e2458a02a6231b44988466b8cd615fa4adc48b12b51aa624589048cd71efc3de87e50fb619ac354917a9fab025c14c4fc19f824d6c14f8fd4936f4df44db82cb0592275a4dbca4d05aa26da9bec9ef13520b3c50b537ba1da423420890ae93cf279c24589eaa6f303348fcc14923f14dde344817b0d3e4dd68ed81a4a3b30e6c90b49b393660b249ba49b394920b544d95167a3b2459a34ec7e50fb618c434e53758596274a8fcc3f10c8e47e24dac9b505aa0b2452549b5936a0b2c4ea5373934e285416789eca6e327ac1678a12a6df40f48118411202d455e0888bc09f4b455c7d2536d8916267a7d2cf6f04a63e928ded1d72379455e132825d1ddd24de2aa854f11ce455c49b536b92724da6165891ca6cf27bc1698a16a6cb284c16989eaa5b70d9414b48eda5b623b49b282d5059224529b2c903059e23f2476d2db11d623b416588f2a5b74b6c16b82db05a2279296dd2db05b20b344d646a58da218c42aa921307461a928cfd19f0b053c3678682a31b9d33a66748f711cca0c3478b469d8d3a1aa43354dd7a6ca36ec14f8dd6a6cb0aac1518efaa6c70a8c6df5361881a3d429afc55d0b1147e68fc847ca6bb0aa41568dc8a6b733c47b753598aaa0e748a453578aca16229aac63120d54d4e101846d09413f06678829f1f9610447e04cf199e23d22994c1d3068147161c992169ad71b548e2876299bf337c99446e18dc235aa9a8c42b083e3d1a9a7cd331e9210ac7b7534d8a42122c90b534b807e0faa9a4c36f03c94d1e09281e4a68b0e548a453438b820ff29a0c15b067d4cfe67b8ddd083e378a59cc03f04451c0659c871881e3124436881ef0a42161438080f098ab170462a533d883a42ca1b3c12506cd4cee0f4839d0fdd1ea63d4875aa67315a48e552cf806e4cd49675337806e000499ac71d04414cce0bd923724b147566248960974715ac5d191d48e1b1b343865331925a0d1c4924ef784de096477b532f80da0932996d32d1ab6097469f532d84e2096c7c94d2584da09646924e578566395a995c30d1cad4aa67b592a91ef94ca67af8e61061a3c520d5c09103554c9e20f8dc0a64b01c4125530f81ae4c3a991c6b1224d4c8699083cea62b34cc98a8f48a6432d9c3374c6f8c6231bc2c24fdf8c62492a6b5cd931fbe35aa98fc18d03060eca286c06f0a1a10221b3c36705ed4c7636586310cd54c6e0768dc8a6273df412e8ef28e5f4c4c5038343142906ae0d580be846f1cbc11b5317a62e4c6c696840f1a5d4c6e20e84291e8d485e0f89216a63314ac92753179a6e3d342098f58a62b104c7aa5205a62a)))) (q (q (q (ReplayFast.packedGroup 6 0xd541a68a008497173412546398c2218e24d7c2cb135d29363c4878b020e320c0e24a4ba02e3554215903c949329246b28d5f0846358a524ca49086210ac8294a49a0ae10948344a47857a0a62521c087054e4aaa520d36f0846105c80a4a3f82f6154461d4a3d882638a251bcfb31a8610947db4a27854e4b3a50fd3750d4128663388529273d282e3688c6e940b1b4428e9197146d19b65b3866c94072d9c98e49ed99f237dc0738d54927b24f41d18924871b017411c438b87160e344be49e986363b624f0d03d0cc640fa4e3d03921de199487649b183e21612497c28504fe01ec12740af8da2190c28e80ae9247248c998893a924724bc1a8834b124524be497880492270e74322834b122525de02e934291d307bc368849105c123964748397073a2392474c8e9072a24aa49bc1e9126d256e1ce89129287122c4a14939950624e249bc395122524d669b84191eb124c66ea82b31bc124b673480371b59248681390490822406a48fc4111d2524762aa91668e871d0c21a491b807e00ec75849198b96102a48bc61f05e9245606a848092271b4c990486781a201ca420c84110ce10c420b8d7490cf364c20c90be9083361c857841f21d91fae7ed82b31f511f968918d87211a104c85747e38b96100a0e5c1cb26191e8e44988bd0c6223023cec381072a0e5c4bb478983964eca3c3c7850f0e23723c2c5210f091e1e28d88d08f0b147c4674755872e4c0a335d0a12206104486245f3a186104c84f447d87e211f43c487850f3e1eec96185088a0f010404144d38122023c0f240c58bee03120aac00d001e0382062c0c50d62055489388ec894323dc24588f4838b01ac20341558bee0314269807d045201e402781c505960b541e381fb0d6217d42f989af1af21794300926102aa03cc2358fc109164d4c4d94155a4c217d44d78843108a013c35892e1020a033c0aa89b107e2141c24584a11365141e7e582a31c41134e0fd80c50946041c06885f30bea17946bc93bc838b21b40e2433388da48d20e2c0c50be617942fb804f0d62071498589b4838b089c358930b0be617dc2fa804f0bde1af44d985210666442420181c52796475c3008fa50eaa26b44e68161278e0cfc4e3436181360792199c9b327020b2448e41c5939e0b2452340c58d62449c02786bd0bea17dc2f9866b123e18ac26984030666053c9d2833d018a0b641658867122e24642d683f105d624441c98351075a4022062c5f30d7a053c19e82dd274a17dc02785f50bde141c4338915148a291c2d6848d018a190c28f83f105d611f451d8a430f121e1c1c4879f0ea214240e283610d162932283c6bd029e0cf49d288408667134c2fb86b1224e17cc2fa85ef125a0edc16c82cb0fd61b4c4898867122e205448c86450b5a15c428f81490fca141c3d1879d0f921d1c3f1833324de0b743168d9112421a2425d891a925b17dc2fa85ef125a24545208a45148e12340629384925b07fc2fa86b10bde0b34499892d126a033428f91f9091214c42c8491f8cd621b629892928cd717dc3589127009e21b431586010be617dc2fa86b1224e013c35e866b23be4e9442088670b5a187c17583ad123e0b64490891107364c0a48fca4d141628ec48e9354908317cc2fb804f059a0b2c49e881f124a16b41d086310c3e0bac14b83ad12620a247de466b8bee1ac4893804f0cd621043f5886994760d1c520466b8bee17d43589127009e0b34165936b127a24cc492892d07420d1c33548418bee21042fa85ef2212148443482d9123e122c48b466b8d7217bc290848b278e19ac49b893490d324545228a41123a21a2436c6c50d721b0c35e886c923f47148ec8a3e923b4e0c524486da25a478a435c48b116121a69228a4690cf21ec16c88169083247416c93868fd70b641a589128f17072451e4025804e009417791988eab3dac155829f1c72498c7e94713a5a63cec1508f0482ab17d436286c30d7a466488981550ea91a0e2af85428cdf072c9d8462b8c56247c16c8a4a8c570b34165893a8af71a242a9817b23b5071e2a8817b0e25013e02781c70bc61af4358832b8a661a0a0e3c5f3009e17dc35886bd18920cac0e342ed8a6a4a4a0e3c8412729065e24583f10f161612027c5f70bde1af402789ed10d621b42fa9199143e19c4513932327124dcc0cb8a07038e4a4c518851b278d071e28c8531278e28c20cbc08103f6466435e814f278a477c0b5860305da050c94491b8809f1ac4027816583fe48ca027d3230bee1af42f9857b260e4424027816503f602049c5928f0bae180c08191b90182076c06880cf032e05b4433886924bd05962f985f5080617dc2f786bd26ca27843688fdf13d2499c3ff925123be4e94974861f02ca0d44315904b242e09d418e8f2c809f44242bd804f0bfe4a3a0cbd1090d7a17cc98385f50bde15ac3689319076e07c4502864314320b843378a030fd21fac0a480bb0f86071c3b0895b234e065c3b14a1986a20d2c4f84a0583e21b4450c8a05091619141a582e0a51f02049475319941a122c9df528f8be617d420193ca809f17cc2fa910908061af4983857b264617dc2f7936513c21b447ef89e90ffe477c9d292e902ca013c0b3827524ce49441a8861f0c024a5a933c9e5141a240c1f893b90f171e2c8f741658c861b442eb860304ee05940f8835105c1) (ReplayFast.packedGroup 6 0x1a0e25a84b680d72a8425b84b500d510062008c57081a31e2200c415084230fa035c4b70a4a1114341806b0a2a171c95c8b6080d712dc22286830a4a2d6c244840119ba171c035468389122a4a200c4b7088a2a84244842f0802133c2404401896e11142b7856b119a2a845ad8489080201ae204806b0d0510061f385f90b8e10043958ad501b2011c8fd4aa1896e11145504b6196c2315c2128acc96c310bc2108aba8d071a0c3954aa1891212dc2af8a80944b1114395478f8a22143c0ed86bd090912de3c78b610ada15ac5508a250ad62d842b6856f152a12dc292935296c312242928a9f8aca162a28ac52516b633742108c62896f12dc292848926ae1b7425bc5710ada15ac546856f152a14541ff88d507ce12dc2d645158ad615b42b88a8d0ade2a541f385250912145424286bd249d14562b5856d11aa15bc54a852503b64c645b08514952717d423f448188fe120435c92109503150c2a286b92471293e0c691e88a4b14a42924a25a6de2a7a292c56f0ad614c424485250ae22a2c2418a4f0ada2a545ad86830e5611fc06c80dd0812171c2af91c915020a745f6828914491a0e2b7856b119a15c4545856d152a233c35c93a309761a0a346c68d0b592a462fa872a8a4b15c42b78525199a11142b58531151514962928a93199a11142b8856b0a4e2a42549cccd0ad615c4222852b0f1e2a4c2b584450ae218c45344ccd88ae33342958cd8a6e716d497c4cd999b21e3c2b5856d153e2a849b7c63114d94d1606a848499b3115c2968ccd8ada15bc2b58489152a332636e8566982317145b0c6510b592d6e5ad878f0ada15bc2b5848916c2332422c8423082e10c461f8abb07c601040338c1118a2142c95d8c9f0b4a172c395808f005214c425e8a94982310c46088aba999312245ad8cc908de2d843c784231602311456c877f0dd6334c2638c509993108c3c78b5b16c22c0420b8c3f199210c455d4cc988ae31742b6856b19923144669879b0f2a1c8c3d88559033e2d2490d8acb170933262b6856f0ad6142c64f84450a622a525b0cb5b085a108c62b4b5b8f1e15b42b5842d08d6119c2298b5b1636336464b8ad90efe1bac3d9855919a6067c66484d716c12d6e3c784890ada15ac27184c9268a1e546698b15199a32445ad8ad926db067c3bf936b8f6615629a2c5710ada15bc2b5877d268a2c2421e9341010a2bbc14c829b09064724546852515114d163d8877d0ada15ac56c8c9b26aa2d422c4c6d90b111e663cc87dca68315c42b6808d0bd6110a608c61119a61e443ec816716923044977c319157133be13492ee95b315c42b68ad899c7059c5b44cd38ada15bc30884ac990f023c04a872a96db09a45b54ad9811210f23c7d34116da4d14634803d084a108c210840d15b233bc6718c870b8e4ae42858cd326a21bac3b483eb0b722e9c13d852d0bc9124e3c78492a68b4d049a28b6ca6ab067c2ac53518ada15bc08884aea68b15c42b6856b08d62cac233845319d632940cf80890ab24d0e21e876f0f5d4d069a28c6926a232949b586f7268233bc2718ce3268610542358ad9190e2cac26b9355011209ec5d382ab01da00dc054536b8ae215b43b7843d011211ac5955341a68a31a42169340a6cf047c01453558b8e4ae42f293538c9a45ba9a8d34508a631a29a2d34315b210840b38ce2a68710942178c692683138c67142e38c2e0b8a551c5b915454cc657f932ba43605c2928c52d24a135ae0f88d6a956701140328ab2a64b0f0c32786c6a64717dc884532180e24c8a2c5c1ff0b15442e2ef85ac9e1b3c34155829f1bc93f26885824e9a8b3efc7e4841f1a89386670c8e250822392a93ed32126a249f2991c5d3080d4c8669d8d2d082234ba98cc6550a294c361b5829aa60f17dc981d11d25a74b4c16149c58b6e2712310c6250c421b1a28bc6510d8e189428b52d381ae0a6a0e2d1810b8e0714038911ca59f1724126461b893e182a30cc61b0c321b1a964c1e7074a02940d34c238d1a4e9a610cc2318420792961c64b0c9216b2947c64f23f949be24d85f524cf1b743054db99b3a0c346dc4ef9a6563be2930c1b7014608c2928c64d0a29156e3b3855a8fc7100c3f192458b9e1b1a921c141200205ba2c6c971058e17f43f145358db214d42c65233928a00a48d68065058d3e4e12982611f252f0e03d9398953713e454d84f08e3b1c745e15223a1c2440c29c90fca3f3053c0b550c3a1863b5a00dc5a5003547be321851f0a11476e2d081c4a3b3020c030806709094716204806b0e552dde50489f316ee27fa8cbc0670105459e0f383a5014a4cca891c02b0195444e0ff85350db21642884c5e322031b5c30550ed8b7204445e341378b92019402384e12316020c0a781fb02dd04c609b800302614306880841f2181439e088810f1fe9430e75684111d7129069b78a41203e103481547e78b6e1f9a859c121244542862f891ee8ce319443384fdb8cb24d027e5c5d3264911e62b8847893fb15b44fe4fbda48e490a6c9cf9d04aa3d326c8cd8520f2106c8474d85884e103c8594d7580ce35e26b9c40f084e10848594d37881a108c830424b80ca092a3b3c7b10ecd342e0cf8135000e029a67fc2a7174933e66b990e7215a107c6c24c83933a269c1a5899898df40e46ab8431209130ee67f84111a152d9e04692c89507)) (q (ReplayFast.packedGroup 6 0x28e606982c692eb03542fa849d0e551e760a8864d0a5a144a23cc3bd08f2428238ec34d14a511a60a7932e871709348bf806905890e0e13c9183235217921afc22d02610c1e185831d06423a0a181c30306120c6c7f843039d4e0c0c747430584760b1a178c55326650a9636d91b2837706ec5978c36837706ec5af837f054a1cdc1e081cf03ae0efc1828469163206d40ce82f0860b06ec5af837f0782073c0eb83bf19ae06e40d082f1976a1e741c5897483770a9439b84e907820f0c9298c0105e23384183837f039e075c1df8cd70d322964531835f070a2f944b98baf03750bc615284ed0e6d0abe52c8a63070627fa152c2a507d20abc6008b33255e13d2157cb2f186e2ecc5f2835f054a2d7c15780a30782073c0eb8c37036a0c12152d21b05490abe152804b16310a961f482a5055e2c645b28230855f0a945d98be5173200fc12483c1077e0a9c1d781910e3a2a8a152cc37055e2e641788c01186e28e401f85b907d20f1458c823124c62f941af82a51626136466342af97320bc46008303055e2e9251ccce117320bc4600830b04920f041e28b5b16c22c649318be516ca28e461b4b6587820efc5b84b6185e230041858bb319fe2f925adcb9905e2300418585b907d209241e083bf16be08c40878bf1186e0ebc0c8825317810bc69578cc7166633841f48ad307820f0c1e2925305e22d7c00f829d17ca0a9c3f64b21807a2942568c577244112f6069833383ea02ec5d5420381a60ccc1014187830e12f42a24ac38b724be2555c04326cd2a86124825b15552a0636f930a86c30a7404b836085c7045c1714a238b66087a4efd05720a6105c828473d8e7a2b8a4e0c44b08dd0c8e1a883970c620c8a4bfc5e318c1054e1e18153268e25a6327833c927f193c3ff4305860a06744b448d5806a0674056473787820f141df873717662f7461282a10fdf27944f183818702277a393c7270e32001439282328e6f2cbc61746ed8cee179209bc5f126f1015609b8055173a1bb406580e918fa106457f8ad08ddb04dc20b8431144504de65d845d18be04dc0658a810dda2b4209bc45d026d03a62bb8579080101560748c5f08d60152074c0e915022b42074c0e901961bb6208897e81d3181c4e0405580aa03a45fd81378c0e270462f40558af2015456888d501d22fec9848c7d08a61cdc5908c9d03c60744244847301da04142bc890481d303a462f813708a6327209bc05515a203a462f810118fa04dc2db8ced08ba138465d841519b504de590808900aa2b440748c5f006e235410382210e421bf43f781370dda33b23f7c089020231f45b284e309ae336c66784fd0152038c49f873788ba32ea376c7ef06422f1a09bc721020231f41ed8737025a1fbc376805d22462f3c13c813681d32c8401b88d50b722e0a02acb2100aa33b42db8aa1193a098c5ad92e317d2113451380e919752a8602a8ced0b6e2c841318089006e23545cf4055964200dc46a820704c6039c5618c7d07b62d8464e80891502317c054805515412d869718be9144e16e42298c5e9587098c02a803711aa15dc2bc9191179e2b0c64e92e317d20acc0434ac395862d6e5408c5e958702241ee80e700aa00dc46a820701522a8637b86e30fde1cde2768b6480ab15dc2bc805500ae1cda540c5770af210ac20980cb080231f24e0c57919762b0c2068425019631f49848ad091ab235414f8be891ab1b0c0f185770af20aac5909263058e11ac232919118be32ec2068c7c919b16dc4e086388fdf04440878c0525be333a34ec6cf06a21fbc3ae869d0eb5164e088828f8c2212ca11bc03f007a3962043c087119a16542c98237051d233611087010e321664396828e8e031c0411048c58e0604ba31ecfcb01be4c822fdc55503d6493228ac63d0b5913061e285fb0d8d12068cc860a80d701ac29884808803171c201406b80d6100427384890b16120225bc18b0a2912062b7856b0ae2120454584b70a52100225bc56b090215c446388c50ade2a2c2b68a8d00d6138427383ed09823ef432a81d324b510062408b61096e4c24200476782a207cc0b646838ece156225ad2370d3d12062448481096a157c91d44b58d0612d23c7c53109122a7a25ac56b0ada120425a88d50ade2a54357924f07fe286225ac56b09691a0e36e8480896b15b42b785291529120625a8671090112d6341855f09691a0e25a84810d0601ac2b6856b0912235c46a84d109ba1e3c1ff85ac896b1204341856d0ad612d446b88d5119a0ffc33885ac919b12043388683090212d42b6856b11aa235c0358489274612140ed85ad0caa49dc98c44b58902122422284b51501120655086830ad615bc46688cf0ada2a542408c230b5912062b6856b0ade2a54222856d0ad615bc54a806b09122a0424084cb09aa171c25b4709a52a00ec087870895431a0c2b7856b0ada157c54a46838aca12242b3452583c2121225bc4b718ae10b463144b78846108466e406b8912149425b806b26be1b740354515830e00a2035c4b70a4a15c42b7856b00d62a2c46288c70a2a1954260c4c10b591456292856b0ae201ac28a856f249e2a2a260c4c116b514562b5857100d623142b78a8b0a4a14543418aa116b719440ac4515896e14945ad86550b8e337428a842f15aa011c2af925b03a63ef2550c56b0ae201ac46388c50b59) (ReplayFast.packedGroup 6 0x30c41985ef060e21ec1de80c10772102c0c188b70a9e11e42a588bd0a4e22cc29f869b0ff21f0c3ac85830afe070427f853c8a7f102c061883307c20f9c316814109ed11e6366856b07c20f9c3e587170f861fc42bf869b0a3218b4277440b818615a441943b9838e22ec244886b06c70f8c1f28a92838f030c63b8832818717bc183887b077a071c45e854b0d9603041dc88bb0186102c3e6875106c6217a205c56d0ae222dc62d88b081870ee445d80c31166054447c40c38186070c20581c7117a1b2c060830710f60ef42f7854b07ce0f944558a4f116e15b43e4879f23dd030e20585ef07ce0f944558a4f116e154c0bd81c7117a1b2c2a5830710f60ef4060856d0f961d6429e853f0f1a1f4c1dc88bb01861bc431e88b30f1e11e231ec14711f1102e1dc88bb081622c22f7c3e507ce1a2c31e43b98182071c45e86cb0a960c1c43d83bd07ca0f9c2b581eb0aaa1a4c2c087bb0f861f2c1dc863c81830c1c43d83e307ca17bc2f880c11161071e06185fd11761b3438688b70d26149c459830710f60ef40e38149114214cc32787ff12fe46aa061c30710f60f8c1f280c3019a207c45887a389322452386c5fd11760f8c1f283e7149e157c2a192470d72075424388b111560e442aa819107c60f9444983af0e1a417c239906488170f8c1f285f5093611fa183d1eb112647ac1c388b1081622ec245830723d620cc1f383e5128a293c45b817b1182102c45d86cd074607ac2a9919f249604b431687a30a664652205c2030815251620580230536471a40bc813102e20f2183c4bd08150c0e183830291f707f40a78b99067923e61f183e70a56144247bc8a51686233a293c5270ab923ce0fb92f6881747ac2054817902e237a478c6ad0a8520e61f283e7248e150c0ea86b905890f4e0e486ad07a5205e2a888da9027204c2a9855511ad204e41d854f1071158e0a885108abb19349c9454b87c60f9c322864311422d0c459440b903e0e1c458855d1176123c2b181ef10be2304366840b0f7a1f6c2a58833030622dc2a788128a9715542a5440ba4264a142054563870e22c440f855d1176123c0f7854d10be230436685830f7a1f6c2a588330ac622dc409d2590742224a2a5c1ef0d9a160c3de915507ca0f9c1d292c922ce2d7c0bb88b70d0e152a349c3e70a42146c45e879d1165157640f86931182157445b8c771066153424f885f22ce1b2c88988bc8d2731dc24f802307c200541f280bf08dd17f60ff9282870f17f41c3463d91561a2452788b6881722dc0c18832870f0f8c1f280df090d060e0c1924682b7107c83e40f181e2204c165881681e30b649db40c1892e11fa00dc10100360f145f48c2501e2030436b86c702b620249848c788183006c0788be916c230944a2806707c6030406991a5155629da060c01b01e22fa461283e302a203040e68169223a144c2e98a77226618a44a285ac850f4d7479f40f18b9e19649808a771011030661b801b018223ac0808be900ce020c97b8043008230944d480f1199a2692078c99d134e2d84290927f01e2075431e80df133e331c2058c8281e31eec3a78151078a44743cb8a77050e03c44cd4287870e0a1a060c01b17d22d840338083001e030440480df0d260a6a143c68b050d1a4e1e28c2514ee05445f48b61020203c619b833c818330dc00d806701064bdc47c80430082309403a93210d2603040ea8ccd11e203c416c88f511ee23ec245937c81e3274c47989d703de03c424882ad014a49c44a789d10ac606da478cc3711f2019c00d840b139226ec16c88f091f3275447c4ccd8dba14ac9404cc78a424d349ac837f036a252265dc99d193b269c1a8899698fb07cc935415b94ee19645f48b61184a25140ad4b61900e18f4162415b8c7a29dc0ad8b6105360dc419e4c798a5a318261bd1a3186e171c2e98b5a98bf256416d88e2986f006c9808929101229dc32c8c2501be2fa44a28b6105360f8c89982eb0b5930be24b9320984b25c44048c9e96c3019c1f1800f232e2aae1e281fb00fa1e5c04d8b6123bd1a4e4048d79058d0db619b896882ab2aac0b7401b8036055462488ec82ab019c00d8083018a23b436f8c2303fa1b7c8d983bf0202019c24b8c9f080e05542e787970d8e4c7c1b68692984745dc3054c0586a24522600c33f0cb3173c32c92b897bb14a464f44b9894a499a00dc01b17ba2fa496641278a42176c3a1401b83f6049c25c801b01aa127408244b9824e1abc03e81fb07c6182408280d52512327c25c8bf097f715a40db412781e61ad4357807d03f6040403383e308b225d400d8c9f02a2134c014812717e314a48b74bdd97ba45da5afc55503d645025adcb5b1dee2d7a5eec4a317b92fb62ce84ac97bb1b5c5f4860b261203544ba81fb17b92fa62fa8d7497cb07ec6684bdd88b204125e7c4d326fd2ed64dd88ef05a626aa5b0c125005124665b083d2881720247ed891908160b1c2e791a0975727d447f82db132d2e7e15d922905352e7698d8f6a97331abc8a749d585ae0b644ea493b927623e416a890c866f0cdc9a44b839da603b46d64b719e7e0aac7054b65a4322b2a240c6d709012d860e682c696bf2d6c774825d1e612d6e1328f9291e30d2c4784b338d5e1af43054b1985360a5c04b82c6962711b40dc4a5981da0aac01b80892555294e6e6819f1cd9))) (q (q (ReplayFast.packedGroup 6 0x3f8401b90e7158a1c0c3c884b10b2e09845e3435785ce103c11bc3e107c63fcc78a8e87046e16e493d916515890b9e1f083e307ce3fd42078ffa84370a7c1558de08433076436341ad807e16e41ab41178bde0f8408b81ad1e5a406c2dc803f0a7d06b610d8219022e17bc1f083e71e5a406c820904b0b72185c31b87dd0fbe1dac39192f907ee09440d6421b89d60f9c1f081171d3641042f78f2d20360f8c813821921da103412886932071086608b82dd05ce0c2410c871709d63a6a10cc2e705ca086c10c81170a7f0f841f283e720364104818904706af2afc3d542e7822e17bc79641178bde008c1f283e70dc20d5c17f82fd1cd23d947b98f7f022e185c2758f7b0c7a1eac3cd87950e7e1df495b8f0905320a6c183835d06860b9a1abc5ef06ae14fc2dec26104b23bca29fc35704a21e3417243f78b722ce21abc5ef05ca008c1f3853f07ee0c1c1ab82990e9204241718f73053e3f5a1fbc53f0b7a0b74172847905960fdc37887270bb209e438a47278a7e17bc1f38f7305c61cec3a5835887ef17bc1f183e70e4e3dcc1fb8f588e4f16e401f872716711bc62f783e71de63e9c2dc82e315ba2ce229fc2e5003a168c19283270de20c1c16c853f101e09348d246f18bde0b940118fed05323bcc14f8f868a7f0c9c2de85ef05ca11e41f383c7079214fc13c8ef31f4e3e6415590ed1baa2c4473a453f8bde0f8c29f85d985ca008c1f385b9053e2ce438c871b02121b9c37890f71fba045c30b85d88de3008c1f183e70822177485b8fcd0b36045c2ec45bd8bde0b9423c802307c20f8c1f3907b21263d3408b86170de21f0c19283271f3a16ac13c909b053e16f42d98fc50bba25743e747c387c21bc42f78f4d07ce424c1f1907b05ba11e4171873b222e1b9c0e08f9d0e2a09e484d85bd0b66177238ac85523522122378c3e10bde09847a646e185ca1b8437887150f1b46ac16a83068e2b1bc418086130bde0f841f38d930b6a1c5419382551ee60b8c39f87df0c6d1c562f782611de51bc63708301108d0cee327833a8dc31b84180847907c20f8c1f382510de241ec849909b04f23e7419383f787ee0b8a378c2510dc20c0430985ef08f216d437886370fb21f7c084872305c60c9c59c8ef304f23df2378c2510bde11e41f183e7216e3dcc87b803f04f2088c7d38719064e1c940e046e1860218b42eb868110090fde39d911703810b962f782e487eb0d2443a438d83020dd21b3d05d082241ba172c36705ca0fdc1c683f5226a40e21fac3e3081a409a0d6c479003a00541f18083204e37ec20681ac871b0fdc79683f707ca40c417285b9007211e400e801501120e34128808301c602a437f876d25f10e3604482e50dc200e41c687190e421c9437e80a9002a007423c80e301060fdc1f083e3124209e47c883f518a91b861fb83e3204d1a6e9bd840d084642fa349c479003a005425180828a7f3d642088f7c87ef0b943e182e506ce0f8c7ac840d0d250fd6169808ba3d6030202cc08b00b10b961f08f4d07ea0b9417e901a85cb0f8429f909d07ea3d341b384eb07ce0f848498117040e246c758929107ce0f8484981170c2e0f9484383e320f6008c1eb81090f220b94258835d07ee1b8c046829b1f8914fe1f083f505ba3d3423c85a30b6e0c2c80d853f043e09a46c98383213514fe1f383e12126185c16e84790b461c6438f81090faa0b8c55c832721360e0c7ce4511840e1a6a1fac3e11e9a144484e83f5062e1bc21fac3e107c641ec1f2908707ce424c7a68ff70a22427430885b7040e169c01382f505ee2d0c1ae889707ea1c5429f8fc48d3700dc04492148a7f0f842d38ff7004e0bdc1b290550dc21bc2288c3e106ce13ac7588f4d10b60c5480d436788f2169c1f083e307ca0f9c3c6853f20f6421c8498f4d0a7213bc278815d0a22406c34d830f05fa41547fb8367130a491c1ae836511963f141f887f28d370f8c1f283e71132225c923854307e2075435c8487112914fe00a801d08f214fc04182510d361f262dc91b08d370f8c7ac840d08223dac3038f7c8a7f11e41f083e307ca0f9c071853f1e9a3d947b98f59081a3dac07d8dc90072022405486f70dfe1dbc3b6869b25f11e3e3b783288a7f1e3423c80750b460f8c040878f0f92175c2f286d725264414985855d01821f343f28853109a14fc24581f10daa1d0a3f2c34f17491f361f1910507c241ec130853e8f9311e4040878f0b4e0f841f283e70f86421c849909b0a7209a442884ef0a8645c431f47c38b7200fc1f5826125351e3e1f083e32036409c490840d0c0e40e23c6c47907c20f8c1f28f7b213242f486c85b9007e103420890eb21fe1e3407180fb1c92022405486fd0e42088413090468f1b0f8484c803f0b720f8c85e8479003a008c00a808304a209e411090471f521c6402e85c10e021c9415887eb04720a74193900506ca1b8483647519892030238bcfe90616412a386c14109e11bc61f0901a8dc30f2436cd22f01811a6e2ca8089087e0ca42398f7b0d2711847b54087806e021a31ec3e507ce3d9429c8f728bdf005488a457f86fe0f242a5c2a5018114fe42783f1109911e61f183e10dc2181c3f2440b8c9e25fa1dcc6d923e10e362dc8220838f1adc356867e838317041c6418386960d0c40240c181822302061c49706c503060e388bb0d9a) (ReplayFast.packedGroup 6 0xb9e02f85a70b46191c42d8c050e890b7601183e107ca0f9c2a684f70282204c527829b107108de02f8237100a226c40c88472292034c182834b111d08de02f823722920d441a18855104e229c0698304846f1b3c02f88dd104a214c11b835101a628e4182931d045e0cd445242a587c20f9c298856509dd0a4e244848b06c623220cbc5f1032d0a461aa9358819314a4064423787c60f9c321864511ed06961f183e50f4505e62b484f680bf1464064805f0a320f841f3823702f20a4c1dc883b09de13c4316812d1136237c1d18291102e235c0d2870f0ff20d5c3a841a582f61b5c2b081a50182079c9858824852305e428c805f05260ee446f82371076226c1d183e707c213c409684ef0c5a169c01383e5149e150c45782f72352229416f92870ea61d0463f834522e2178c42941798a3608dc02f851907c20f941f3883509de13c4316812d112e0a4446781eb0526234c2aa86cd07464ddc4658a4f115a26140bc91a905be228a149c78705230f9c28c805f07c213bc2d381ff0a6a18fa11bc05f0a320f841f3870c80bf11b402f40c783e606d4061c1d302dd017e2f7805f0a36159402f83e107c6030c2308363118e0fc40638421034f10b483f40c787c20f8c6c29078818713ec3c385e310a6169c2d18c490c8e0b54060405f846e031c02f85fd119d017e28c805f0186312406081f111a60dfc16e83e107ce225c14988cb034e18b4180830d09ea4a740d9875f106a1c3c51f41a79196234c90391a90686228a061c0c3018f15943c340c38ad220d402f854d0186030446982dd112e031c8d488a2818f1b3c1ce83e507ce0b7c1a188ad2676293c3af875b11961c3c3ed86890ac20c3434f40c3878e19740d3405f846e017c06185691069030e02f85650ad2146c41d405f80be08dc2b2878480bf159411b854d0a320f941f3805f0186233c46581eb149e22b4469868b250e1b341c881790e9e04b43f891950c5a1a7a061c05f0a36157c46b405f818e017c06188c680bf031c11b805f0522146c46183e5054a25d441142a5870e0b4c440429181820a943c341a785220302063c23700be153406381a70db10a4615288d0834f146428d88d309160e7436a81eb02f6467c2c1812d0f7a46543ed862d06ad031e0bd83d707c20f8c46e88cf101a237c344854b076e07a41ce829105ce1c3c3ac89fd034a069c29e847b006a044479b9051018e0c8e3b28ac285cf0e7436787f90d410a461f183e507ce416427e9062846f1464064405f8a32032428c85a7046e197402f863f2329017e11b81b300be20d428e82e680bf017c275823706460a442d3802705ea0f841f183cf0cce0d621e7c5a7004e0bd47f5855d068e228a148c02709d604b41bf85190b4e0f941f3914711f60bdc148836510c6234c31883cf149e232c2bd835303ce213c0408822879f3ccc7d882a71bfd0c8e096837f0a9a03041a886d303d20f3c3ae875f0e821c3c19185610526236a2b0c1e902f606921abc6890d9e1a7a149c3e507ce293c2b083ae846f017c1bf85190b4e009c1f283e70ad208dc17a82f7149e0a44468864f052629d40fe83b48527232c4698689106a05ec2a6812d09d619fc94586c9119e07ac50f42918b4e009c17b836506ba0bd41f1835709d618fc14982910ac6161c2ec853f1be60c546d245d987c60f9475b83152041161e7d783151cf5158e1f083e3202a0c5475442918a3200741f0801507c60f947308f471ea63c046e0803d011217ac15182910e6a1bf4054842701c64c5c7ae808304f224fa149c3e107ce13f41498563081e3d2a2b1c3e107ca0f9c18a8dab1d5e3b1c29f8e7e86af169c01382f706ca0d741f083e507ce0d5c2b184fd21ae391c7bc8fd90a7e425a2b1c3e107c60f948558e2b21023d7c7e8853f811200dc2dc82a70bd6158c1f5435787c20f8c1f283570a7e16dc18b90211be63ebc80a808925f20a9c2f58563a5d61d9229fc3e107c60f947a38f531e0237042da92f90eca1cb4151916a86af0f841f283e709fa0a4c18b8f4b1ec6371c78385b525f21d943b78b6708e611847b4429387c20f9c2079018846f017c1f183e70a7e08dc14984eb0aba0c5c1ab455d87c60f9c80184fd1ff914fe02f88d12352228c1f083e3189203041a183599fc2103c7f1423787c60f9c11b8293062a0d5e7f184fd1fcd0a4e1f183e71e3213f478a423787c60f9c74584fd1d0d017e28c805f046e0a4a173c56510750a4e0648896846f14642d38027046e0bd428f851b100a226c327928a846f08dc1f183e70a3e103c78a8ffb1bd63ff42dc8611236e4be211bc3e107c60f9c7fa84fd1fe503261f183e70ac5017e2d380270c5a13ac31f823705ea0bdc1b2889d07ce0f9452788990d120d7428c855d112e202c1bf854d07ae0f8c17384fd0a0212ac1ab83591b8239847a98f01007202242f58ac50d461c0c0b8893f0ff21cb43718075045e017c064829286b314642ae889709fa007400a83e306b23694876817114ea09440fd808286b3146453a81fb03e6206441780a517490d5e1f083e307ca38447a38fbf20ee3aa401b82a7026629848b542e787ce0f941ae83250cba0f8417390851f86385c80c8f4b054e45ac399874d04c20d62173c5190aba225c1f183e70a36103c210889b215a161c53a423787c20f9c173823709fa0d5c7898de91d0a)) (q (ReplayFast.packedGroup 6 0x1b540f880aa8bb31af4358867c8b97172410886750c3212aa2d6c5cb248912061a88a032539005600a84808b57005492445a9802a1a322d3c015182112de00a84b68b4700549194587802a48aa2c1c015258515fe00a910a8af700549d14563802a49522b0c0151899157600a922482fb00540be4551802a4a2209fc015027d152e00a925e8233005408c4541802a45d229ac01524d1052e00a814a8a4f0054900451b802a200a28ac015233113c600a87fc82af00540ab44b5802a4442014c015005112ae00a85ac88fb11f414f920e88fb3c141518dc488f7367c1908de488f336e46e743f98c4a150426243f5802a145208bc613022d0f9e2b28cc885131ae4305421983ae08620f5c1eb051104de322813687cb16cc67743e3807e2a8a1f0c0db17850f5e94c801285cf061417343d38daa26c21e7cc0715410c162fb8304879b16cc5b643cb81264c321dec06b16ad0eee0358c4a877301ac56343b780d632fa1d4c06b19710e360358bbe870f01ac5fe437b80d6306a1bac06b17c50dbe0358b9286db01ac587436380d632321abc06b19590d360358cc2867701ac638433580d632ca198c015056202948d642dd806a342a15cc48b08f90a26366891c841f00dc521419786a224da055c51b032d022e95f8cf080431b4c05540138042004c10782dd05120cec045854d246a0a240458363245e0ae4418855511710ae610782cb01490a2616e820f069a083c9178177814a0b2c166881c8117022c107922f014a05dc16588a882ef0b7410780a504260a247dc846d0669022e10780a505960db410a821306ea0604051922f10620d8c04588b50aa60d5c44f81c902ee0ddc356868705ba02941de821108da11942c78fef1f723e6c45c833105721b345d1436d85ba0cd410742dd86c6083c917821504260e6c1d282dd071a20c21b1c20f014a48bc16588be841f0d8c108820f04fa0db4052808105a620421b6d22f10b90d8e9178359909602921abc2150422084c1bb83750d6e4ca21a6c0bb06690cee05f833485bf054492842dd90ba22fc1c788a8814b0294060c2110426201a052c0c110ae029443c82d905aa205442184a323cd030605180c105be029443c888d0d9e0b7441683b103d2022c178888281830b7c42b80c1066b083c10982f7060f36f41518efc85ef0a7c1558dd88183030416fc857014a21e41c9886e8183030441682dd90ae029443c80bb05b22052060c857041e00841098013032202fc2369235111a22142aa8f41053e3ee2052c2150422029419c8872814b312406080a510ee16a410a888910de0b7c1a3863f1fd503064468c49111218c443740a5842a084c052837507a60dda052c86f014a081444240a5911a0dfc10a8213018220b40458883014a18b431888890a660bdc16e40a5911a1b3410a8213018220b40f5808b11061a242a9885706fe05ec2fd8521096a2224052915110290bde3a38711042a084410986db038e0cec33f837710e61904326837f10fe21bc51f814924ad0b7604588830d121b342a881eb0f8e1fec3d6858305ba1a7c3f085190c5a0bdc444917b10dd0bde21c84890116220c2b682150422084c36d81c7067619fc1be88730c821af40ea83bb0fa61cac23a887c8117063404542e785d20df2172c5c904f2462a06ac0d5254d080e1c9838913950696023808282ab0054347910a822f0c2c4e240f19c0e419c0cf8ea081170854109869106f9017e00a81db01b203740aa8172804f35047cb84131f29008e0118d5f083e415a011c4130822359200ac203002900762519108802b00542d3802705ea022c32e805f022e03c47f44015811603c402f801d004600548d4893f029e080c23c840b010646ac0fd91c701a60a6c1b78c2081e3022c3a8805f002a069400e80f1010611e4101c533011503c6078808b0406127c991420381e2069404585a70b464c8c2448203104a0b64323420381e20e1c0d283cd0796022c02f85850f7e1e7c293820305b22084411928f23ca206a101c08b00be14cc17240f181e206961e683cb0116017c1f382e7034a080c3ce82ed05ee213c4268853032e211217bc2e7040646ac045893f059e0fd2101c20301160b9c2d191a50b5611a48e381fb01a60f141f283e705ee1224082833308da313c527836d102e015217bc08b05ce168c8d285ab235211a48e381fb01a60f142bf84a3020a313c1b6836518690b9e0458015010244542f1828485c310ac7e742dd8d9a1602152c6cd0736469c89e9258852735b46bb84111b2d08de1fc84ab227504de2ed834d11d103263c887d90c7103061d4838c811704dc2d3863f11c203041e3808a8183227402f83e107ce03041a880c905ca13d41c98141076a4032064c3510da60324469864300be0f841f1853111be07c41499217140a0b841ca831f107a050448f8e9482f30e5c1a88762826f169c31f83e107ce04dc11b83a3074205e44154237804608dc183829901820dfc42d838f074a2244417837b0d5a46d211bc3970736216a0bcc14102f104de04585a70c7e0a940648015222a017c01383e107c60f941f383c7018a08dc07882dd0a9a13bc27b816702be050440983b5149e150c92382f7225607543c58f11111e121c2448897112a04dc43842dd80be0b9c165888710e230144454237818a169c31f82a505ba0b9c16a82d9046d) (ReplayFast.packedGroup 6 0x77c0e892f0819300bc35986bf181e19f2019c1d103be01d4096816a805f077c0e885bd005e138c0b585bd005e132401980c915fe2e5a019c5bd005e184c26484e309c203a40198c1719122d3463a8bbb063200ec1068255119900ce019803b042e16f401786130992138c270854d0ae607440ec857908d6114c22e80c9036e307c3878cd5178a2c5c6498caf0b6e09540cf808908e6088c4c0872109221bf405340338b7a00bc26484e300662d72309c2790a66466a064c20d005e114c0648613041a032431c802f08ba2bfc5ca46398a7200bc0e8846b08ba078c2b985750af204144a34033841a032401785bd09c600ca064c02f08ba114c23585bd09c6138407480c916822d345b78ae116b22d4c18b85b708e614e404486390fa210f2064c54d03b216f401784e303a211ac0db845d08a6138407480c9033e1f9c6448ca70dd23312064cb2d161618442db832101922c12106c02f08d608342de802f09c603a42a681d103b206dc33d861308ba2bfc5c687350dd22e5233dc453005d184e57f8b8e841b16f401784e309c215340e881d90cf606dc10685b70c2630b4596811100760c540cf8453026a329c01887028cf711ac017420d8b7a00bc27184e10a6608346168b6f062a04445e3825104aa466c5ea420d8a9a07642de802f09c607440db861302220c841068bc715f2094412a919b15d5184e2de802f09c603a42b985750af22d34229845d16a62d6429c84730cf61ba2106c2ab0fd900c63b7879115ad00be2de802f02ce083455e85bd005e139463584cd18a6304c2b985750282184c5c38031062e099c46686d98db215542a7896c841b00bc2de81670419184e90d802e841b184c017820d14f9184e30985bd005e139438a85b90dde0fdc18b816708262b6a377c2610c2716f4017820d02ce2ada106c4130e2900be38a854d005e13dc96f820d231a184c39c8aff0ddd1ce6309803d25be1ce4605873b07d616e457f8ba88e77043c5284739a5be15dc2ba85b5225e1da43ea8b230e8a042c26285a10c1a18dc32e85e515fe09441fb8b788c27077c35f92df067a0b945a08b6f167e2cdc2da8301064e184c9a580328c27184c2bb85750eca1da439281090faa07043eb863704a2042c32e89bf098919ee2aa8a8c841b077c35f854d005e13dc96f833d0e2a0f6c2ba857918262d2c6358bf506320834087875f0cf62af402b873902660d7438186e3010a112c6238089011a2c0c6278bde8cf7043c60983190e2a0b945dc85c100ba0c9c3eb873b222e096411c402f8cf600bc3c2875f969600ec3af4785807a00fc019caff166100be017803d00662aa2017cb4b005e2af233dc7850cf61d7e3af8b868cf71e145a585bd0996314c0888c130e2a0f6c1038315231a19ec8b987030e0e2ee4392871f00ba095462a92950dc60ac4145808505322f7a3c2c7150ebe1e8c3c285b926960fdc3b6870b04a216f433b84cb03be1afc8cd89bf067e1e1c3d4c67b02160bd45b947858b7a132c5cb8b31022204cc3838769081a1e123d1c75f0b7a19dc3d18b7d16620bfc6048b788f4716f433b87a3062a0c246048bee8f4716f433b8b4105fa302459f478d8f1a1e8c5a0830f16891e8e18a831b18191e365be8b3106222e023c3cb4104aa2cda3c2c3eb0b72181c5ca474f95fe05aa38ac5bd01d21c545c6874f09ca1d7e57f918c8e9f03a438a8b8d1882305c2a68c89243613dc5a692df06322c8c5fc47158b7a03a46208c170b7200fc1f5876d0e461c545b583f7169a0c5c2728c888e2b16f40748c170a9a077c2bb86bf0aea09541338bbb158245cc172833d02ce4b52171c32705c516f635f81df0ebe0cfc074857303a215d42bc92b302de2bfc3c6878518f62e6c2de878719ca0c5c2db83f718b2135c229860708d61c543a78c29128d1e163c692b303a2077c0b78aff02821acc8a786bf0ebe0cfc07485730aee15d430383b50f4610543c28b95186a19fc66282a9153a199c51847a38ae62e346398c310afa0c3c15489fa8f0b103c26c84ed221e1e145c3478d83a2077c0f181d9184203a460b8607082a30723c3c4ed221e1d8a3c2c577081e2ee45fa8c53064e0bf427e8a548ec731643b18c028ed716e418a83f68ec716e417e83f68ebf077c0e88c670b9208448cd84ab0d661afc9cb475b881e2e323a9c03713891d3e2b985770aea33145ca8cb5195e323c2db861109fa14e43a78a95095a1e4429087d90c651d46003828e8e9f15cc2bb8575152a0504968474b8c22184c3a58b9687ef4d2c8fa83f68e9b0c849528bc68e974b7c5bc4749885631aa3a3c5b124f51d16590912e8e831cc41fb4735975a2cc2399c76f256d1cb69398c1e8e4f059c33f4717963a0aac5cd448183e2147432184808e2b326429c8cca8e23005c041455b8a72156a387ccd506422e5a377c6ef18160c245d4470d8aee15d429c8a968de34b7c5fa41c38a3a190c98e87e90f42142424581c314151b861df86df0c411b6e180915b17a112c608884b08db325bc2a98a6c8d6307cc921463d8aa618f20bbc0a523d605dc35882d310b91ac60bb88108d47103c714469f83ae073c930406f80de35ba349c1f5017615a4348c587036d1a3604f82988d17466c88e464781ba00a231ec17b229a1ea499d461789064c822fec067034917ee08884b28bdf263c4b389831312))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0648c6b00ea00ac35981d10af2304c11285d704160fc411584370eee1f041e9914f14b508ae0ec81011882082c1f880c918d6304c1128aff170e06cc01585790922249c04082611379082e0648c6b182608940ec81e30202310410581b2844b00ac35986bf25b2032a105c5790aee00ac532848b03b201d435981d10bae10dc3bb87c107a6453c52e41e38192076401586b30aee1afc2bc8519193e31040d985210cfe20120efc02f08c601520ecc02f00aa077c0e8822b231906ce01585730aee15e453483f114d503a6017846100a900ce2b483b4805700cc0648c2d0056303418e831f16fa486c5a0402b8d6607448a7803300562f640178055019230b40748b7d06422d040d9845708ce04cc1d78c1918262be41ae853e805700cc0648c2d01d22df41908b4100562fbc1b2802f00aa06cc35981d1229e0eaa074c0e9006600ac5f786c303c607641b28227222a09dc00782c70539076601980e900962f640198af915fe2adc36181e303a2089c13b8bb1058e03fc15982a301ce23f2074c0330aea15dc0158bef24e6307c0648c2d0c220f7c0178055019608942d780e916fa012c57c81d917b2082c22b8c1925da17ac609859f0eca4be20ecc6b303a20d948a783ac81d300cc0648c2d06422b240998af880570954184830d0066078c0ef81d103b230b45be802b0196097c610803315fe2adc074841d182d097e01784dd00a900ae019830d185a0c245be802b246208bc2eb8033156e10ac609828322c509560198b410066095490d8b7c84ab0c2c017805509d600cc6164133805e11b402a403383be00cc0998aff03a2486c0b5422b89be05ca099c03325ea48c48c64033805e015406480330265083601784df00a90326017805509ba077c0e880c902dd04ce0998ba906322cc2099c315062e2dba019c4df019200cc064802f00aa04cc106822b09d22e1a115c1df03a215e40b993090eb5083618b802f00aa13a4635840f01d23222099c0c9005e01540658133062e262c2138c6a8267032c01780551316109c5c340c9805e13ac02a403399ca0c5c5cd402f83be0744099822b025a0bfc064820d005e032c099912304ae08ac1ad8bef025a085c2d985750aee49cc60f8111178e1e3435f81df045e0cfc30f82f306ca2f641ef803b00662adc1038c13269604043b2876d182e1c94391805d18aa0884145800a8457032435f81df005e04cc891822f067e083437a8ac909da13648878af91826307c5f781ad17ce3062064c6bf03be00bc0999123045e0cfc065820d04ae08ac37a80c909da139488787630cd2201417e842717e908ae35f81df005e04cc891822f067e032c10682570b662dac18a8bc70e42042c1168b2716e6187c3d44133805e032c10685b30a9a08ac099826904aa04b418a835b09ee0fdc3784255826608ac1068033005e15342bb85750dea097c18b82fd15b60954605425f805e032c106813304d208ac35f86b30cfa16cc1fb92d718d504ce115802f019608342d9803318262adc616803f26961db439181330dea097c5f78265258d097e2a685770aea0956939816709dd04ce01780cb041a16cc1158c1326961db4385803f0a9a04b409984f725be2fba115c22b020219ec01782550dea032c10685b304d20c541e68721045a04c40cf863908d61d3212ac22b020200bc35f86b30cfa083406584e311b2201401786bf0d6619f427184d7025a2b2406588d904aa0c5c31c425583c6077c0e881d9182e2be460f8c2108aa1c3460c422b805e1afc359867d041a00cc0658ab715b60c5c96b420d805e077c0e8835f25ea05ac01785bd2246032c135835f25ea08ac309819f0dd2304c12f86bf03be08bc19f803504aa1c0c392810105ea31041068bf48dd3077c0e882fe8c2716f4017835f25ea077c0e882ff06be09ac59e45bd805e0d7c115826b01961acc35f867d0b7a304c5478c6a8b7b184c374802f0d7e1acc33e85bd0c7311ac59645bd805e16f2309c6e90c26040401786bf0d6619f411592f5019615342b981d103b215d4051819f036e117431c85af0cca0c644c6898f0a9e18ea31ccc890c723312374c1010cf7305c31c845d183918e601784170195184e080802f0456032c3ee822d0c72184c60b867b15f2117c20b8c1c8cf715dc2ba819f006a04bc09981110e5a2fba31cc7dd045a00bc11585770aea18e4596819f006a04bc0998111181649cc66a46398202322401780cb08be105c6624613805e1afc359867d0b7b08ac54780ca86bf09ac01780cb16fa2e1c2de8ba908d61d2c5738ac9033e4bbc18c835f0fb916f60ef81d109da0bfe270816e84d700cc01780cb04d600f411582fe84d700bc065803304d60bfe557810108222e32135c02f019609ac017822b25ea032c2d883eb0eda1c2c1f4854d045e16f427b92df231a0404099841117f104ce087813305fe0c3461645bd8d7e077c19f802f0456032c2d883eb0eda1c2c0198255033e0bd42de810f0266104417f8ab70202305a2dec04b15e90bd635f81df067e187c17a801122290956097810b021e0444593891717fd083619381c0806700bc01986f501960954271820d0856304a106c02f00661bd4064825509c608ac10680cb0b7a184c18b842b170d184e01780330dea0954271820d0e92032a2dec02f01962014332874884ab01d4959420d80ea) (q (ReplayFast.packedGroup 6 0x4b2a08bc46b0b5a09ec08b84151cc9045e08b82ab082a36a208bc4cf09aa129c2d6827904a2105473985631daa36a402e85c10b6e0c5c333803704421c0408b871f05620acc74487d51cfa18ec34c92db1d4118e601b84e109b6132476c8ed51da216dc18b88cd266e08842a987190e421e4437e8055051d18be04085ac8c4336b45138e808c3f11cc3c0843d082a14e473484c91ccd186601b8b468c27165411041839272248c0c18a788bdf1ffc2e5c6530955170e16a82c9148916b600080790002018403285ac86173dac877830b1ffd16f679482531f1d16b688e8573a3d623b22b1d0e909ae3b62262c25904c23bba24cd1f7053a11ac23e44879c9a1054715444986423a821b9c9fb091627da179c7ff127e17142f241c38922250a0dfc373053904a601a8c2a82470f040aa810c81c704440cf803500621c0c09a400188ba119c02381c309ae048c57f844d0b4a06940fd80e308d6114c08280cf01a6154408581291eda37140008e6482532bfc2b9812308ce06fc0e184d70992011c66481a5089a16940fd846b020a1544094810b01a6033c22985c52612493c07184870bbe20142248dc905e63dea243c47905e63e0c735830d1e390bce000812f882a39a2000c19f006a04bc38286f90002029c151808905323c0a0e1c45d05e62bfc0918f69089a172477884671eea06fc02381a50b4a070c0fd846b08a604146e38f63019e11cc2a58e67033e3cac12c895085e706fc233812315fe11342e285c9034a0bcc77a845d1eda126429987ff090e3cba24cc4151ef50bce22e82f3089a129c0df846702462bfc2e481a508d6114c6da8dc51b864b8423985390a8a276412c8dba85e7119c0238cc9094e048c0d2844d0b4a070c2b98aff0b8a17240fd80a308a6041497080cf01a615442a2854b021613cc29987ff15020bcc01883b5053214e404486f70932272436c8a6e8933028c72d8f211bae2352179ceed05e63c9a0dfc467024611342d2857315fe17142e49309037e071e2298f52837f2bfc7758f5b008e06940e1845d08d633247aa8dc1037e3d5c29c81c70a661ffc792848795020bce12c83d2838f3d6c5c581fb09e63d642a5815d0afa1ffc79287f513ba29ec1a28a6c837f3d5426b84c91cc2493c7ac819f0afa25bc4c384990a3e06fc49f898e8247119c0d284a303f6158c0d2844d0b92469402381fb038e0584091913f1faa03a2091c1a5008e071c22685c90a32048c2ef88050b4a070c23582f285230a444ff42f3950248d48d283b5136e0a4415482f6852325544fa89fb0522265a0e3c1a5089a071c17944498a42147c53542f3894607ec0b781db090d071e25185a5038d048e2338047034a11342d281c308ba332409141c382821a4a091c573089a17142e485a50b42011c0d293090ffe070c0918a811391070e2b98aff089a17142e485a50b42069402381fb26121ffc09191a51502071c22484b5005205bc28c8529076a0c0c1798125078203a407982991bae26dc2628a15141e28340e18a12898b1d542f793591461071e0fd84c4824707ec16f8533038e048c262c54b089302cc538412389e605bc09184c503a612d422485488ae715cc22645799eda067c6e245779b763cbc0cf8e5a8aeb11242a245738b42177c31f418983120614014456383c2121a226c5e5034a128c0fd844d090d15862a584f28933337c20a8ce8890f11ac082444da2a214cc02381d5019e03cc99c8467076a004c2a8854b09560fd425f84f2886f17d40238437089a126424380dd01051286250848d0922276a29fc59b0c5e1772293cd9126f5145e22c897489a707348f944c18786053c074446385b227fa1bbd27906ed11560fd80d301d110de9a291d8866f14a491f4301a4b247348a642e38a52270a0c7c30105c501b6036806901d1054e2fa84970e56120c7ea40fd8b920b9430285350956194c08640f781fa03dc0a791a901d215840a9833702fa026c0c7436986d2026c14d43f7813603a21e9c9c9137220141a589ba805700ac370406f805601ba1d7c02b0b950eae01585ac86c300ac5cf435f80562f3a1adc02b18f90cde0158336823700ac08d42ff80560d8217ec02b0981054e015815285eb00ac28b428b80563212135c02b09a5097e015862084ab00ac30c422b80561f8a112c02b1f91083601591ba841700ac99241e58056328a0f1c02b0b85077e015921c823300ac08c41d98056149a0e8c02b2419018e0158062835300ac0d4419380564622099c02b2259043601586c681d300ac0f240cb83ea158a064cf1b064e3bca02ac007000602a2017c10d032604d2015c57903b200ac0178ac92612032402a80cb081a2d32065c20d0af20764015802f15924c2402a80c9081a108463d402f826600ac02a80c903b200bc2bc8aa526121034583402b819200f402a81d9005615dc2ba8579081a108464f8c7b04be32248978b230eda2fe43859273158a31d202ac0e903a22d6401780550196131c657811104be3314064802b0e89074610680cb8af215dc0ec8c9f03a203241f48cb518f6077c5e580cb03c6076457f871683c703241f485790aee076464f81d118f62f2c065802b174a2bfc5cd41d18192103c0e880cb084e03220e8c1d9005e01542bc930908c231ca0d9c06504f24702080c39d1ad50326017805508ce07640f181011882) (ReplayFast.packedGroup 6 0x40fa035c467261201ac81a902109c21054818406b80124c2423580c909c213540358f25204a40a46f9803b0556044404480ed015200c437b406b88e601ac08b8112819340b4799819b1bfd00269848009019211740c781951d3e1384075419b88e6045a0cac4e309da412c20a902c831f3a64276903e819300242d6827b04a24c240648453022a117474c90231e52138c27484d70b6e40e481d903709fa184429c84ad0f3611ac3918df7030f00dc962411588ba40ba064c0092612032408a812f88a63a5a08ac4e3022a10542299020822b114c81840c9801216b413d930901923c9472d84e30227105479640eb9d36105474a40c98b5a09442db829d0012032427180e588d63682064c5ad04a216dc14e8009261211ac6f9806b882a37ea004c06b0012044c26b84ed09d2138c2d6827904f60944984845d08d60324097831701ca42bc85681151c41039618b85b701ca38e471b8e3b0cce13f430885390c6e1e6425640e5862e16dc01b82ab0112088c38c87210e3e1c943b786fd0faa2b6430c80ad01ca03ac0c390e521c632a47d081950cce31540e087530c760adc197832d0c1e1a5c88c4187862e16dc01b82230e321e4439282ab0c2223344e286cb0cce3e8c65890eb18aa070429c81950d2a0adc92084ac825f158c87990ef1c7e42d429c84fd006e0aac33d40c98192121c155829d01da045c2ca861908e61bdc85d878f2189045e1558612819316dc18b829d0192199c7128e491c8211cc29c81170f061e6c09741179baa0c5c2db86f30e7e1c8c62a818f043e0ac44988ded05524b6c5b840c98192388c20a8e40819316dc30886370fb21f7c3c887230446000c14785391c921054713406b8012044c26b84e30b5a094498480c90b6e0c5c08b806b08a6429c85286670c2218dc3ef8723044600dc2358e1e822f0024064811309ae138c229831708ba11ac71690cb022a4322035c3db0012032418b85b7040e044c26b84e909c616b413c825100d6114c235841521b2434464a8f9f1c62184402e85c1006e0aac076859e822b184433382ab0ea5032608984ed2612032422990aa8193044c27684e30192114c86d40c9822613b420a845d08a6433a004d3090b5a09ec00481c70b5a09ec08984e3001203242298f64819316b413d8009082a015622e84531ec10026235811309c616b413d9309001237246e0845d082a3712004c113022e135c27484e30b5a09e413d8251261211740048f6d1ef610547ad400986de00247ac8eeb1eaa3d5c076857d0a72032423b8475022a0ac41598f01030e1eac1478f1525b63cdc18982ad0792068c34c8055074e1d5c37d41878f361e5439f87b1031e155c78a869925b63cda08ac5390cce2e2408a879b0f261e5437987a50efa1ec419485570ab216642f486970336065411a92410a450456308853917121eac256828f1e2a140427f8115030e1e0c3db83290aae15642f48697033644620c3c0050de61bfc1198055064a0ab41518f371e020d9492940c98a7215f40768089087a124c3bd4009830e002477784151de5002629c805d0b8200242ca862d065213f43c1877f173a1bcc37f86eb0472315414780c905620acc02a82b51e11061e7b484151ee500262e0805d011214e430880090bd6061c7b58b9d1e1211cc21e87830efe1bcc37f86eb0472315414780c90562015415ad2db050d061e308866709fa1b6c256879b0f221bcc3ec8c550c660ac420a86991e0a3c5c96d8f3a822f13b427185ad04f64c247af8f7f08ba10547b8411388ba16b413d8251022e1384264811308a6061c76e8e671d8e16dc14e846b1b550a7615586b2830f4c242d6825104f609e408b84db0992044c317845302ee011c15a8e6b1cc2395473184730a7211ac2ff8d9d01da02244a0861f030e15148e487290b56062c14e8e5718a90ad698485ad04a209e408b84e109b613240898453077a11ac2ff82b505560a7c6d98da51b5e369c6cf831708e614e458c928d14cd0ad610383df0a220ad475b8ecf1ce22d3c6d385b7062e184402e85c101da00dc2cfc753043e083c38088cd0cc2197c38c82b70d2a1aac2f6859e856b14e415a8ec31b6611cc309c6b30b2a188215ac5b7062e1acc10f8da50e3211cc15a45119dca36bc76585b70d650ad63b78791025f1d4421e4113822e16b413c827b04a24c2475c8e731cca0f6c02e85c10226114c762411389923b442708ed90c220c5c2db84db1daa2d541de846b1b5200dc1558511001227143808639022a044c2f385e90cc2197c15a80eb2231045e2d6827b04a2045c309812f1cca3b4c76884fd08ce3b5423584531b523b1401b82ab0a7219ee31682210e321dbc3c88bed065118b629c85950b2e0ca488d84ac825f184c2d6827b04a211ac229812f0cf60aac316467b8d2619ec2ca862d0d6703b401b93350c311a4e20a8ec88cf711cc310862d882a36b2310c0ed01124bcc30c4613822e16b413d825126123ae475d8e610c423b0c2738ebf08d6114c6d28eb701da00dc15586190dee1bf43b787210c260ca2310c1170c5a133e23384f2822f16b413d930909aa045c75e8ec31cc2178c18b922c822f133c26a85ad04f209ec12881171dc239a476f8e750b6e01742e0846b170636b449686210556088438093370e321c8415881a30e4a1bf475181c10c320c9c7648e8d06ca))) (q (q (ReplayFast.packedGroup 6 0x498c917801504de2dfc065801d01620a6404b809b052e0c94062862b02fa08cc7a1426f803a498c00a801d055648bc06580b115f60a6404b809b052e0c94062862b02fa383c334822b016d080e7028e0308e6381a066c9af139901ce18c8f44803b005400e80731dfa0a8c6de80cd04060a1413e8d2b0c0e3cec13784191e6d09be28b932084070334040801c819b01cc00a8efd054636f42358f35003a0334142826f1a55033603980151dfa0a8c6de80cd08d63cd42ff86071e760b242068f36819b01cc00a8efd054636f42358f351e86108c2328f3a80e7005414f82f700e611ac7d982b90406005414f82f708d63ecc03980fb0e2610340668fb48407005414f82f708d63ecc03982030573350c137c607084a1c4a101c073002a0a7c17b846b1f6617fc3038713059210347da4073802a0a7c7dd829f05ee11ac7d9842308ca3eda00ec015003a3bf41518dbd00e6181c79d846b1e6a10942068d2b00363cda039c015054636f40658f4308d63cd4211842b2609007600a829f05ee0074303871308d63ecc212840d1a86006c7da401d802a0a7c17b80cb1f7611ac7d9842308563edc07d8d42802b005415c82a1055200741568db700e6181c782846b1dfe020416540cd8a2e4c22039c015019a0ae200ac2ad05420aa400e8db7002a181c782846b1dfe10942068d2700363c0200ac0730572489c15682a1055200746db80b107923c2c137801501f6349c235842b1dfd005636b8013002a182c2ec916d040626ea039c2ad05420aa400e8db706663c2c3038f0500e6006c2358f01081a3bfa039c2a90542007415c922701620f24693826d00e50cce15c922701620f24137807380e64bf215cc2a1055200745ba82ad1b6e032c15c85e31e160a1413f8065065e11ac77f84110a5a25c4780432f8bc61b5c8b8840b065b064c12742b9855a0a84154801d1b6e031415c86071e0a11ac77f840d1e020b24165c4251a4d0b26009804108b24c240338c870e5602fc09f81d5039a2c4a15cc0b10792032c9178bcd05420aa400e8b75055a36dc0098f0b050a09fc334804100ca3c240b4816702c209ac05f828f8b0e2c4a00ec0b107920a6400b809701360a5c15c922705920a3c2f1827f05960072164c68d057225d491382970532026c04b82a9055a498c05880c5059205f413f8dcd2642370420b84a31b890b261e4828f936e0e94199896505920a3a15cc2990136025c5d980cb05720c9600985e3050a08ac168c58318c10b2e00986b90a2a4dc463642b9819648bc14b82990136025c5d99263055a02c41e482a9018a2f340be82851b9a08ce3348287045705a40b080e882fb004c2f0860503a212aa07acdcd0cca373a066c0810509032e91788ec816308cc15482a1055a3bec9318dba80e707d4913801307a60f0c0658fdb0ffe1abc35b80cd093a08ac03980b103aa033c068813f036902de9ae8b7081630f0c0a781f501fe004c0be80e880e70f0c0fa80b7016203ec07a815700e60ade2c380e8819b1ffc32b86af018a179430540cb8026032c91389b5019a26b41a889aa819b489c25289b31f9644141e989b5059627342f880cd056e0cdc4e742b78da2148432182b8856b04fc269428f929e0b2c4a54235894615fc00a42339e420a7c1558fad24c637ba096c177025a02fa10fc26b005104b625a913882531cbc4f889f506962012087cc43252902a6481890106962432050c10f0151015625b85468013493c9894001801200042d6862f23d605dc229846b08ba094403580470c0a17fc2f185e104120f9c03d85ef030604a400f85ab00aa075c0f08bb301410156233846b08ba2bfc096825504be13cc0b4816100aa11f47ea83f682531834229846708d6117457f812d008e00a425a84bf025209540ef84f3025601540ea8185093104a60f083c11766322c5868cab17c232dc24c8128843b073c0f081048413178425541838306124449141c78b52150a0e0c31504c24a520cdc035045a1bf497d405588ce11ac22e84e1099204d40cd80550af2067c87987ed21c9066e6e28e3f0fda38da09ac31506323dc202ac03508ba04d497d80ad0e0e022438f821d00a904d637d86fd0e0e1c8409a821d02223da20cad2b10439063e3998718822b24ac2318a6282270b4416d8a3a821f3f7c2468a1c81531aa4485400b8d761522000c46b2612002c128800100d6018488e801708ba002422980a915fe032414c81131b763ca47938efb006a11cc0878bbc8227094c7c68dd11f1e3e1423985eb0c41043e88f8b6681933c941298f8a81532bfc14c8dd68017114c57f84670016002405480c908ba3ca2064c03b01d61c8437e811508ba11ac81d8df70112067c15580ac8153119c005806b00124c2405480c91e4e40cc19080eb0e4208b437e846b1bea03b416e40c988d60322075c5b70076482a064c47307b604b40648ee91b7615dc104805d0b8200d404480ed014e1bdc372876f0dc60ff421e8111021e13ec29b8f2b24e63c3a064c5b700760c84111871914b21e446fe84151bf613246fc8611160902a68108f25064229642358df280172bfc0358453001501ae03285c904f21132005c009261201ac05480c909c2135422e8f8f20463ca4817903b207240dc104805d07b600ec29c84fd022212bc3cd800b011211ac6fb40c988ba40fa054c4e708b6) (ReplayFast.packedGroup 6 0xa0c11f80231492125c2034287802a4454007828704df09dc403911d053607541374287802a445402282ad054208cc141828712524c8499f4287a22a01142fb8283047e003c90d8013053612ac1438609231e0742143d115008a0a0c15d92ed0bee08fc0098cc10c1616343578a188467012c00a41c581f2060c51b84250546381a0c6c09701c10486090818d20ea199c837418d8cca19a483841839c020a8c7d9417d9c1e0a8c7dd415782ae415c20d905082af103c2139060827b277c69b90690822416a09ccd4502720b846a341398822104c6a7402380460c1c8284121a0264044331900c8197032c70340f99a860a8c67d40cb81da039c6b1406b845e09240ef84aa803b00642d1401580d6005406591a501f2119400e40f9a61e04f409c80610581007600a80cb101201ac235801d01f217dc3028807234a44740e28919189e07540e6817d262a11b42c784a105aa0b5c49c848b126503e6035846b003a0632065c06b08ca01ac00a812100ca17dc8ae813d238e03e4065413d8082004c05f81f3027e0a3a090c06b002a060c2e486050242181400a85f7078a172400984ab04aa097c035846d22ba11ac119917902ae02f40ea81cd00d200a40e8813c846701ac00a85f722ba487c27b418da69e063469684311ea1063621184251a75060e035846b002a116424193211981055e2fb8013235e12ac627818103a1048600984ab0bee471c3c581d1189d032e2fb915d0082168c1e28013189e0d840c2815702420b941bc86ad0c1502c609a8e6480d7032c30380cb01620ab400e80151b8a060c6df806b19ea10640c68dc080d7000403588088307007405882ad1b8a060c2128cf48307007405882ad1b8a032c00a83c5002617dc1828809261210346e040cb81620ab400e8dcd0306032c0c1801d01620ab46e6801508ba36fc2138411050e37042278c251b86059c2858d9d1b8e044423082330e8e372c1cf83a10ab508ce01e84610e8e4a8c6e54183803a02c41568dcd002a371420b8431085a370467a82870a523092058c0b10c0e007405880150306202479d8233057234aa119d30900023cdc2068f348163007405882a9016200747a1845d1e6a104479b8067002a060c4048405003a02c42278f391e8636f42d88427050e059c2858e5d1e7a044493d8765006211847a040b1803a3d0c00a818310123cec0588417085a3cdc5ee8286830700741198015078a004c15e8183060a34ac30382b9803a005479d842508323cd479b818d88a6120c0e24183803a3d0c0c1818d1e6e104415c418d803a3d0c0c185d312e213ec0c682a985920ae20c6c01d0572007400984ab0c1a109c14381672576397479e874722be12c20c1c01d1e76105c2168f37050e04562948970816f0c545e340278002006c21b401d8552005400982f70bee00746278093016e18143038115234a4474404846b03aa073406d81d102fa12ac16585c708da163c0138253094206e208ac6070c0a024c62785f7078a004c15d85c901fa14d4255813304aa077c0e886530b0607240e9878b030206341e881a908b20c0c2368483022a163c36c90670306403a05bc01d08ca02da183d0610856358205bc0150bee182c35682f7003a313c05b911d03aa0de40e68093234a11ac154846d1492004c020925d060e16aa101c1f30f2d06b680983211d2102de00a85f70c161ab417b801d055211ac52482bb0126313c1e2801300820194014818506f204841b080f906b602fa00ec0150bee0bdc15582a9002600748d29307223a20246e9829503aa073412983d1016e1814303817d03a212ac2e285c7228a112c10188f505b2273205bc2f7002a0074983911d03aa17dc1a5860903a20aa41558e0f078a004c22e8461089e12ac7008e0d1c0a10ac208842719f6380c05b8c250756142c1b88e09035a379a1a5c2a90556383c00a85f70c16381c36e82a90556007400a8809260e46942118e0108ce114c70691c91c0a10b44a380b70a721324704401d802a007415482ab0c0e381c2fb83c500260c1467d84250832380470184530c2d0c1630285c90956077c1c1401d803a128c00a801d05ee0aec8e9401d85520aac707801d05520aac22e8e01082230bc701401d85520aac70780150bee182c90486d70dba005415482ab04ca007417b82bb060a37bc703834b08a6120c0c1401d9c0e0074703801b24ca12821a5c4231c010cce224906a8373416c6b1841320a504e60498c4f24ba0604236911d00820734198813903710c9625a835a860f04740dc42f785520a7c17b846b1f66005449484650e26108c9738425081a350c9848fb48597004c92e813f162508ce18382a1055a36da066c5c30199032e67a842b08ba36fa058cf3b086234aa00ec43119f5005600e92630466032c05880150206117479a86070196005411982c99a5610ac7a14233803a498c00e80b10532025c11980cb002a02c47a18081003a032c14c80970162005400d8f3703f6104408282b988ba3cd2065c01d24c6032c05881030c0e005415580cb0162040c22e8e0119f610ac70740cb803a498c065426f8bfe05f2065c0b1003a0a6404b80cb0467181c8e940cb803a00541558299012e02c470780810036380c0fd8411020a117470040b1803a032c058828504fa17240098299002e026c14b84ab1e3e1a3c1bc40b1803a)) (q (ReplayFast.packedGroup 6 0xeb2096c069003a005493188ed023606ac025827c823717842ff860502ee07240d780bb09560ec40ef837c81af0f2c4034095a3d600742ff8069002a0254476915d0362033406b40fd83be0aea06bc16d0d15025600e85ff00d20054112801d0bc2178c3038069002a11b42c585ff02ee498c05c80fd01ae06c4024804b0129035e00e85e30c0e01a4236858b01fa02e493185e10bfe05dc0969331001e025600b8095190e046c14781c2819b17dc1e2915d036208cc066820d01ae46ba119c5f7044b45740d8812c82db07340ed80db0a0e05b2106c0db0a0e134a096c12d008205c2066c3c5019a0b0a0d5d18f23f206aa0fec5290cb607d612a82c8830306041d64183a31e4ce20bec0690c56248c16c82cd10d103f6034817c8177178435b80b3076101a605d801d002a01a41e280d31f5646942fb860722c2040c08280fd03ea0ec2034c0bb003a181c0818183003644142d693b50cde00540fd8069004902ee54080ba838b15742a891b8830747ac0c141ab8b9208920c1c081275e02ee00a80bb076904e612a825f09e9046e7e9829f1ed5035e1e58093148e046a066c3cb023502d62e3931881670f0429a810c804b035c137840d08f9007600a801d0166009405a8041019a23b40d583bf03fa0832066c0b3016a03ec012801b220a04e40668c49018a482209cc6dd05da031430540cd804a02cc8d180b508d60074931801b019a26cc2458fc0816b009400e8573016a07ec01280b32346006c00e8015038a0a2422e866f00d102d60fd80250166468c00d801d002a0584144806985320da45d980cf01d1009605a80b30272010400a801d004a031414a84650372482430586b500f601a413f4063a02e19948484025808206ac0bb86d708ca182c8f586c500820eb41da81af00c600920bec62b0a4202e209cd1eb030603140be813883070a5409c85190166007413f8065057105f605a801d0c56148416580b88273060c0dd80b502ee007400a829502fa1a3409c8299012e0b44062828704661cac17b4287803a02cc304845d021a071432c83ab125d060e05a80b3003a005414a82ab0606442430586b505ce4824315847d0306108c13784e1050d0c0e059801d002a1b145f482e705110aae0598295002a007422e82ab05ce0a2424b82f7a64209fa173c3691faa08aa155cbb305550ae613f8c610d820cba155c2a5053e0a8c17d42a596ea0aac57642898306035c144841708ba11f214ad23101650a260c1826f0822035a07ccf0d01f211e41518ef881af035c14f82ab1bb9022e045935b26c23d7205ac0810165009693180b5004a00a2034c177076a161c1d6926308b206bc0348377258242cc23f835e80d3498c05a806881a3095431f40b3803a02cc0688572850f3c340c186651bad03468f580d084df09bc14f82ab1bb504e61b5829681a3034400e8015050a4454007829925da02cc09c83ad02ee0a0c2e992c10a6a0a520c1c183053e0aac6f141c3838612444a3848b0a9e0a94499420186fa0ec2083c4470e550346025828481734e1c16c936881674ebc05d93af050e007493180150766080425180b301721e2c0dc9209020e0df401280d1042a00a2143c3b5002903fe0e781e101fd06e63568288828b01bc204406985ce00a200ed1eb002a00740348145100e471c55985f7001a020c0208043034a46bc0e681d500360a1c15c83b480d30514494880726420074034916322b204e609c82a303c901a60a2880712524c840dc846b00d20aac151818301ae107c69342b599ea0a8c69342b18542043214ac4ab075a0bac1bb400d802e00320f2c2b5187610ac51e4145a3d600541d6836b003a0da41da8295097a17dc15880a5078a07cc17b810d054207940a280db22390bde0f982b1014a44340a2c13f03e6052c0a2808302d50bbe2fb82b1014a0f1436b858302190ad67088e1d083e33f2137d3631dfd035e6e082a31e0100768f5801d075a0052034d33f053e060c9938cf4803b0074403823f235e035c2fb82b1014a01a403f82bd0b4501a600e8807235e01a406b82b1014a005415a83b4803b47ac137400d801a007216bcad10caa12aa137c2d7246209ba170c645068e282a137c2d7002a0ed41d6807f04de09fa0e2c1c505c20aac172c2e51c22106c70e42e5884e1a8a170c2e11e8e106c7a842e1884e103c7ae42d7a3d600541428369076a012c99c42d586d60eb2165c6dd0c350b2612f84f6857b0bbc25542bb84be04aa15cc461036d0ab61568eb31a42104c76042ad855a10ac2088d16855b345420f8ea88553355481e841f20450a8632b85ca851f16a425b8548850f11f4143829f0556378c2118dda850f022c0c1426f8562029415d8295064908ce95482ab1c96389420b8e388437388470a84111c79071670c82ab1efa3d342088f58837324a4990927d053e04e20c1cf0b054637320bec21b1b920a8c78440f9853e0aac23d40238372008c6b0840d1abd008e20c842520a1005600a8227004608cc00a92ed222a003c022829901f205f430381c482fb08cc0118015222a003c14c80f9008a4bb415082ad19ee376c21286071bbd03e60118015222a003c14c804504664bb4137818301f210ac0be426f8046005488a800f0532011411992ed05420ab467b8ddb0856378a011c015222a003c1378015222a0114006828725da) (ReplayFast.packedGroup 6 0x35e25180d7010221640fd91b90206033c06984d30092012c28d40d780f2005406b886d1349035e00a80791352035c4d38a81133a03cc2eb80f9132d03ce8f184a300f2005406b89a7150226744d482a50dba03ca06bc4a3002a01e406b85e305da26940fd8be5133e04d424582df240a408a0aad1bf0c1601b463640d78946035a09ad18126124772092c27f24620a0a082c2d7021903ce4cb80f3134901b6117824900ca1e2c03640ff845e09248de91c10372064a07cc6310a4219b40bc40f383e2148403e40d7802a1b5c15140cd93fe0a3c4fa40c984de4e6c50b40a5872207aa03ec3970d3901e61288079019201f42e48469019901f603c8251019201f454080a5002a0354179823281ab02c4694825b1dd10336251822f049207ec3c580f8814b07ec12880a50192177c06685f70c0646f2066c07904a2029406485df08d2461406a91c701a603348f040d58192177c052825103f648f2064c07904a201f46b340a580f2094405283cf22b203fa052c015009e128c052407da2b201f2058c25304c6098469f40a5802a312405281550bbe0bb436b81fb00f2035412881030f124ed40af8a4d04d646748c28867055604fc33b81df076a087203ec1cb0269002698980090d6e0b5a03cc07d00f207ec12880c901ae06cc96791c701a602c426040d784a2032494f821100fa01e4082814f048e035c8e380d308aa026c100829a81af128c08280c904220944012824702ce14640a7817d097207ec03c807d253e08d406b8a81002a03cc26091d3024a087a079c25123ae08a42d08211019e03cc2a8820d075a18fc936824b1412093414fc353052a2852126d2972022105c804424784a203240fd807900fa4a7c082814f02de0844012811d0aa200a4260826b09464b82082c251019205f425c81fb00f208d406b8a81002a093411981050ba20584004829e81af0944064817d253e01f415a85df036611a406b423599a24c82082c251253e01f403c824701af471c05884548193055403c8105046a46045408aff002a0ae411980c901ae128c0af42b984a20bcc0aa40d784a2035c20682979e46094c7c4423584a2006c882415589460a5a082c015009e128c08240a5814a0b3c42e4105856a2bfc08280a308d60554124825305f5055600a82ed0dae07ec66882b515fe0554009823504aa077c0af821d9e220dca0afc4c50b79041636b82b50bbe07ec10e866f25c204140678155002608d40af858304aa1c9a0aacc490dae05541d683d702d90ad636b92cc82ab09441d6835902a90aae43084aa854b0054151c04f0c150a5e1288296853f09448cd904904e209946ab83d51e590a5e9da8b5a852b0d3c1aa8804852325841ce8a34851f0e744aa42898da61b3c51a4287882e35ea137c397072a258a125c2911009002628c800884672a0c50a8349140d08061e08200844b08944ce411b8b0e046a112c9a513524d644a4420d848e0ba40144201831208aa005c1d70015070e04a896b073625ca0d8c73d0461069e29381a70d3641ec20b909a834f35cc20a81a6835f0bd498c84aa835700f46ce4185884244c20c1c6550ba905f62fb824a82db160c091415f8b0612ac2ae810d0c4e189409540bb939202ea0acca4b025b04b42188425203d04d60ba919c825b35442118d5a823706241d840db81b63d547b5841d1a6503e622a91bc81af035c00040db926a10bc20a8d2e81af45dc21b40cd8ce61b5c1098123189d02ee1e9880506aa1c7205cc3f909e902c604d829b053206142fb85a2812b0e4c1cf83a112f901a60588135062e3b62019c15903b61caa00ec2a10679005600a801d0c0a449a012c2a123bd005600a80b9004a00742ff860500d205dc00a8033017646bc40381db01b617248cd92cf00d625a2019c025003a00cc8d78807039a076c9014033802a00cc2338369012a472c1da4033803a01a40bb80250bc212ac30283c50bfe005401981f481770b541e2860505de078c2f24025802a009405cc1410769009604a801d004a2ecc05c82a5053e0a8c57140b995fe2ba2012c01d0c0a181c01284670ace025405d801d0c0e005403486050bfe23b42f0811b004a033407c847d04be119c28c81770172114c0e381c308fe1cac0ea81cd028a06dc06b40f982ee0b9c14c8297002e02cc32993a881774bb4012c11b003a01a447685e10bc6094404a85ff0c0a181c0bb8015025a03340ef8255017611f4012826f01f21434212815f00d200744768279180205f46eb415f84de1d0415a40bb8c0a17fc0ef8aff231e17fc3028183017504b608d801d00d223b42f085ff0c0a05dc00a82e705320a5c255800f002e02cc329824f2719046e00e806911da17842ff860502ee046c255825504be133a08dc01d00d223b42f085ff0c0a05dc09c84aa817702ec10040d781762b42066c06911da046c00e4095803a181400a8095019a17142e480d6819b0054034801d012a04b406685e481af035c17e412d802a01a400e85ff012a45740d8846b08da18140bb85e1078a07d4255411b82ee082204ad1eb012900ae1df802b04aa13da04ac095014601a400e88ed08d6046c124822f025a012c950412d83ba073c3a78230823701a44769263012a007400a811b025a06c40af826a825b005400e806924c623b408d85e1012a05dc096804100f605841358029057a)))) (q (q (q (ReplayFast.packedGroup 6 0xb4e00e88e3009e47ac4ac82d712c2193c16182d323fe254a16bd1eb12b2007447181ef12c60ac43e3876102f305e44aa42d585c22552167c95f059b124400e88e285931b443668a34835707ac0d540ff861603fa0d9c1b31ed5020e00e8082858f013c0cb88ec84ef09dc13d8020844300dc11040e18bd214ec2fd911b0885006618692fe8023004400c808280c3018407042c3802a0b0a0d6c1d503590b161ff81468587317c4a442c18582106c2198d7a8583431c20e8d9a85230a4454383a512f50a1e1608431050d0b0686384191b350afe6c690f5083e42d210cc41f1c4106fe51585531465026e04d81bf043103361a783451401025604a80cc838714a40a8816e819b070c0664173993e4c0432a8bf082d705cc271816a85230a441cd839913250af6946829a857749d414a42b98222253215ac015262506b60ed812b01b1044e08981ac85631b342c242ab9422285c8e78958841300549c441c38412070a11bc177005208dc05f42a5802a4ba2052c9ff13f6255405289f2840727bc4a989e3014a27aa058c56b0ade15c45454025804a02c2089c113176906b64778925059e2442035c1ad040500960358024854742c46c4841f21e108de2c3812a828f051c50c41c5818207120fdc1fb141107f635781fc842b0f7c11b416d8dae05b2015c6df005501ae10a806a852b28cc515855312bd065601b819483f70e4c1c483a114fd03c607881fa835b03bc0768d0882330afc7ea407382320a540d680731cb906b618983111cdd04660d681191e660c7c72d41478d5e051a14fc9c713c2199c33490f4852b0c5418783171d4d018e031908e851f0784362872a80f33a947a0832120e5002e2d0800b00f10a062d9819f22ad087e10f80350076371210fce65006e36a2078c21f01e109be8608d9482af055c1b39054841f108c1074229822e3b3a07fc0ff1ed5041e01480d9020d034e06992c0844b422486e84112151087e0d081a31b51080e71d80e71b1107b64b891252581034e494932101a6476c160405780ae2a620cbc3310589036606c8646830715ec1ff818282970f641ef908a820b1abc35b86bd0209051e35b86bd0d8204120a2c21f04523dc418f8e6481ab035465d402180420514299804926560a020a2d1eb0bfe00842ef85e30dae00740bb80490ce602cc98388ec8043052c010407d802e0a6a010c07d093e008414191eb003a05dc0a280b10175051614180490a324cb400a822480fb008414191eb166605643ff80ba8043181c0f6807d23d60074998921b0a320054062828f04de27b4481890d11fe240457484d3231e175c3228021032e1fa447187a103e6461c1018147028a241c2848904851f00740bb80b0829707cc00e81770295032e06580ed01de33ea0f6c04b00f902c615087fe80fb09f48f580b1003a012428c8015133a269c4758997135207b403e4145a31e134c0a2426fa3d604a212dc0f70922096a135c09707ed052e0a0814b02d5098606e840884b7239449e88e684b327b447540f38dba127c9ab40b5816a12ac2d380f2849b35741908d128467466c1794213a38a10020d4c23319050126024849f153e012205cd32104b1012602491eb017245c41eb82d0817306a48f680b8835305040b840b9802a02e44d391eb133a26944a48997072a0d44290900c828b05142424049809200740bb8260809301248f5824d003a46bc476404982e2093405c801d0092179430385c50b8e493c00a825a8093084c0248093175e12d40d4425b934a269c4d088eb0a3a341a126c1cd228502e60b8824d02e205d405880b904b6013c36b8211075e160c33f42618dae177c2c183f50cfd05162e3814484b705c412d81751acd096e0b88175233602c206ac295053e27d2058c0d50162349212ccfdb080644dc2e7833e84a717241c5424da436359a125c17b143d091e31d85970c69090e3258242848b193463042438c9205520d6c1ad1e4108d60cf819a84530c744f4421f86663cea10ed11d11d9083e2068ec0841b0acc0434209874a0e6453141eb807e07aa100c3c3056107ee8338e3b033a3b520d5c039035507ae01b803b1b45072e87f9099082242f20e2c541058d06ce7e9820f1c7106be00e804f241223b2091c5af0a7d032636b812280bf073402f405987b60162043c2a7010d025604a80c88327049c104402f806a00ba069c0c109e102e605c80d2831710dc000415f831615d20aac1270955053600a83e2826b05341f04127803a05da08ec6d1024d013e00a804e82330c6c18e8e9e82070a4450a406980d24a5a07fc741211903e6007871081ef03dc07c8397073a25ba07cca5f074625e207bc991150a0e5453940f384be144a06bd02908224132069c24904b62ad2067d0072016103480440b984b20922055c6d70cf902060a8924f0d8206ba03cc25f038d01b605c84f8803b01e425181fb00da02048fc814f10b246e408180cf0092071408e801c80f3128c036808101ae07ec540801502521b5c2f18155050501b606b8a8100f200544ce80ab00f20054540899d01ae1b5403640ab934a0bb464e406d81e632740a783c3002a2a0403c899d03e220fc0fd86d7127e46a4036849d133e4c8416f89a1015626548e380d30486115407b91e10232463a036c06d01fe17dc122806a81e701e400a8a81133a035c4cc8343132d) (ReplayFast.packedGroup 6 0x2e009846d0015004e016800b09be003e005803308ce01440c9800b08ae17fc3038605003a05dc007872b051e07540ed80fd01b1003e00585650326002c019802d08ce178c2ff86070c0a094400e800f00a6004c1248bb3046200540508b91041a2f82009c01d005a181430385ff0bc6002c0198193001e115c12a81df00ae178400e8177224e01ec00986510166025c1d68015019623fa009c213026a0a92007c51902ee003c01484bf096a13742b4802b03be015c0958189002a0292007c4670abe15a40dd821f002a131c0a584dd0a9a14642eb80f3001e0dfc00981450149003e042800f146a28cc4878a2f059207bc59d80e70e8605e43288bf0801f18340078a2b145a1a944fc400f82f61a245af8a3110ca242c50e86cb03ce1a8418080b505e21fdc08880e70eea470c21a84b107e6140a005c5ff0c0e181400e817701a2008c0078017003e064c083802508d6114c0058055002a0284079810d019101560bf91ca804b00b40118017003a05dc303801f001e17fc083819301a21784302827700aa097c0af8079032e009495081f480f34b74049846e80ab00740bb8607003e005c00785ff020e0074303802b87820efc04b83ad037630ca012c025049d008e0c9811301a200b428c85ff0c0a0154011802b03ea0ed404a83c5078209245d9801504062f6a011c5e10226015413b86070c0a00b403c912702ce4a841da809512e2008a03cc01d02ee051a02ac11301a217842ff8607005a00740bb84c908a6071c03c811b019200540508a930e56143406e80548237005493a40798bc2114c00e8177005a13240e3811301a201e400a829480f30fb488a8453005a1384271811301a217842ff86070c0a00740bb80c9224e14a425a83b50426015409a825b00f20a92089c5ff0c0a064c0a0811308d606f48e591270301015e0dd8ce880ab00740bb85e1095617fc3028055014611ac13b8057243e08c40fa405788d600740bb84ab027e1a7c12f81df00ad044e13b869f03e9015602a801d02ee04fc2f084ab0bfe18140f991cb0d22075c1f681f480ab00740bb85e1095600b402a8113099a12fc264802904ee014603f8050822700740bb85e10956178c2ff8605005a449c2a581130d82194c31181fd07da00a408d812a822718142f085ff003a05dc05983b280ab044c302801d02ee17fc2f085a9040212ac01684bb22960af402a81d503ae0fb48d781f5065a09dc95041138bc20344302801d02ee12ac2ff8607005a044c27184c907da114c00a80f301e20284147872b03be06b2089c01d02ee12ac4e0854b0a5207d4204852481a3181c3028566819317fc302801d02ee032406885df004903460688233019103460648cb70bfe181400e80d1022604cc19c81df032504ce11d82a48193181489380c8822732dc0b781330d0e005430291b3040a453c1bf81f701a203cc4fd8b5f13fd03260b7903b002a17fc016801d02ee04a433b85e3019205d403e9303022505be81d80150c0a00b43399127025200740bb82a081a332dc2ff8605005a034487981750366138c13b816e836743cc76a83192075034633b80d082eb43cc0ba822718c905d60ba816f9eda0c5c81d410da4ea06fa082c6d70cfd03fe36286b517a603e60168249045e059c05ec4e3004102d6519824b1455026e36e91be812f07ec1578b77071e0e6c52b406d812e043202bc0bd046d004e009818903a100b63038a9f005900ce2338276805b01b401692ed04ed00b604d806d016a181c30285ff003a05dc0c9825f005a0414019850e805b17fc30280b500da064c12a81df013617842f182510c0e00741098a93005a119c00a81770012028407f402d8136181c03685e10bfe084c5498605016a064c12a81df04be178c128801d005a0ad4277846b0002005468380a1061606ca016c06d032617fc04d86050c0e17841098a93016a077c12f85e301f20214049846f00020ad454981391c7242bc8658d8721c63ffc875802d00ad04e600e81ba81f3026c03685ff0c0a02d40c9825504be0a6407c846b09dd03e6303806d0bc217fc1098a930c0a02d40c9825504be0074237800104fa08f40bb8560813701b405a85ff0c0a00740bb85e10956097c12a845308ae13ba040c1cd03b605ba036c049016a078c35b86050bfe026c00e8049002202d40f182e90c0a17fc0bb813902aa15fc2e3808101a201b204dc01d01f200440bb804302c607648f585a301360b1a0f1c605003a05dc09981e30b06179203ed2cf00fa094a174c01d031601220ddc015014102d61e283bf059e181c30281cf0b2206ec1e283bf003a178c00a82090a424d92019c5c7042600cc05a42e7803a465a170c27905bf019416cc04101050b560cf80f2831717f40c542d3a24204c204ec09d04550b3e00e88ec859b013c5e94119806e4af4110410da61a046408642c3808605ba158cdfd1ca20c5c6e542038566080a090c0950241011600e804504f6465a121c52f0b1105e651083f1145103ce121896102f203cc1584243803a090c16181791052178c1684243a3aa090c102895e84870b341214179803a238c28c853112be12440bc42b192be0b3c121c52102f30b4c4ab8963003a238c0f7817912b2312416a896082f3007447181ef12c60ac43e3876112c6090c0bc8960848700741e382c30486178c16bc6d70655)) (q (ReplayFast.packedGroup 6 0x2b7c0af84ed1601057e0b58b1b003200f42728ade807b0db400c85710ada057c580803d089e2c240b78b1b09962c549a887950dd61df43b4843b0b2a0faa0b7c15f160205ae0b58427164905ae303836c82bf11741b6415188a23112022c429081e0ee4022833a829b15c42b78976815b02242b8856d2686021201cc44f15b2311200cc15102d600e40a6815f015a2c0400c8b4915b21dfc37584cd19a631420b5c14d007216d40a5815f003202b401c8adf02d61d943c88cd3099a2c520b5c28d24362b920afc14d00320544056803902be05ac2da814b1636109c0bc416b82be2c045a48ad90f061c8c90d8b850c0e2b2c631415f82d60db20a6c01902a205340568039161231145a893730eca1e446698c9106c6133464b84270213181c650401982a2053405680390ada15ac0b7801902e200e4056814d02a2057c2d78019029605d40b740858ada15ac9aa401982de15c42b6856b16022c24230912f163e1d943b481090ede1ecc9a0843d0ab22bbc04281a105362bf41ae836500322bca0afc16f02be05e63038b2482bf15b42b5815f02e33114230912f193605c43b4415f82be05d62b6856b08c22b649b68c5c82e3067c9b5416f86da0d8c0b5c3bb02bf16d40a54151829a02b401c845d06da0d8c0a88467075105462b6856b15b21dfc37587b302a24d541de415189ae334c1ab414d815a00e4227836d029a114c1dd414d82a20edc0a6856d0ad64dcc3b687690e461ecc2ac819f077a486c565836e82a315b42b58457005a0ea49b987650ed21e443d98cd30ab20d5c0cf84cd0779053622b83a882972b643bc92f8828f051c55682731741051e134826715a902b601c80ad08ca1164235837506c60eec9a0876f0eca44bc14683bd24360dba056c01508ca498c2b8856d08b2120c50d8c4f08da472201cc34d08ba31a401c8ba7015a32942328b2b15b21dbc19140ad889e0d3201cc34d08ba31a400a834d08c211942278ceb16563294044803915b21e0c37f80ad033e486c00940998f5e1562007c099001d051633282f907c9021e00e817700fe01ec043406f80de101209fc15103e6021c1619152818b031403c413586121c22099cf271e5614e4797412b9b9e067c7c1411b81e607a40f38902813b00cc95c8a92801f003c04e4113801e09aa086c00f03c500260078008820b003c0fa4101801e08aa037c00f00dd03fe00782fe81fb003c3cb40e9801e03a207cc4332679014e02982a881df019c16c40dd862e004a06cd2d3038902ae49f91a9003a0364055898501ba19dc33a80ef02e1037632782d68157193c05580dd003a46a433c81770afe003c02781de81df003c13c801102fa0a2a06ec64f020903668d482eb127e00740bb80d90b9a12aa06cc0d901ba1b5c10540dd8a6645c206cd1a905d624fc00e81770b9212aa065c2db003a243a05dcbeb0bb9028e36f8078810f003c0f982b680bb15540804047808e0b9a01fc471022d009638f87d516c500860cf8130803f16cc1538220801f008400781dd039e05ac012801f004d009601f8021a55a003c36286b508ba01e200fc00f049208bc36286b504fa009403c400f8042003c2eb8465003d00865d98020807f092411783c5077e09fc1674021807e028c007824904ba175c117827f00422f5c57b8b7b00360acc02e403f8146003c124825d0bae1cdc117803f04fe008400d841101762d945c5405d810e017460a40a3a4620086124822f0041003e00780d925c9003e12483c1078a0efc00a82b30fde003c59780ca801f037459782490782073c0eb83c5077e08c400a80a3036a03cc15982cf13c627941c2800f18710376597801504920f041e283bf0566278c4f2838101f230e2065c0cb187103661e283bf00160b3a068c07b00fe00a2065c3c5077e09dc167403f846203fc06882fb007e0c5c59440bb849216fc39b85b107860efc2ee865d017500fe12485bf0e6e2b4c06882fb046200fc3e280ff0e322ca45788725064e032a068c1b101fe08c2065cc3d000a08e2064c27b004d02d601682d080db078403640b3803a0872052c3e90355025e1fd82148127308c03cc00b0c15015e0ff919280ab0a1c15f405380a640ac20c8d5a80a7105c2188d5280a301447b785b11e9101462d985b9211d00ce2fc847f0b8e174c24181af04fe48c414181ae805720242e992648027004c0158d2304da3a7a009c02b1a4600740098db3002a00cc47580ef1db2181c30482cc8067002c773802b1a4600cc2188ed88067004c2328db2802700ac69180131dce00cc73792ed08563ad2019c02b1a46004c10b801d002a039c14288ea8027028c00e80130c0e3b6400a80ed11d500ae01592311dce39bc028806700ca3b0c73b805304ae00ca028c0511d86014c023808304a200ce02a8079006501560288ec308ba014a028c05500ae01446d98eb508ba01e60158ee7246239bc2d98ed9053a114c767405780a211ac75a405180ae014476c4057803630bc015923104fd01560158ee72462099473740539d6a00ac2088ee680a310942118d2300563b9a019c46b1b6500ae015805100663ad43038ed900361034761405184f200cc75a8e770e620532019c6071db20074000818b08e2094413d8e6f08d6114c1148db280572bfc7374025892e0002011cd03043238f200fc6b50d8a182a00bca531f01) (ReplayFast.packedGroup 6 0x181c74c40018002094401340459d3a011474a841708224e7474c404580360944000802ba462396c00a802a807f181c74e402b8f923a4a000c45d08d6114c74c8da11d2e00ac0648001007e396a015c01d02ee3a7474c801508a6013c20b82cb1d2a02841628134801b47ac00e802b001a049c05a402b8a66003600a8045001a01dc0158489002a015c4d389a900ba0254079405d802a26a402e809b134101760a780150a520b8c892923f00ba268a02bc00d029e01dc00a806d00fa0b6c02b89070a520b8c892923f12120176253801b0c7a42e40794057802a024c321801518ee03cc08d85db0a3e256a006c01500ee0a240158489035202ac006805d00da01f416d8907015e015c63b80f30236176c28f8912815f07c4353405d801a01dc05580150352269c4d489a102920174079809b98ee024e02b8481175501760158489002a017499d80570eba126c3cf91ef133d003600a81a900ee00ac244809b01e6003404a89a8801b00ac00a800d012502ae00a899905b6240204dc14103e6070a006c52900561224476804f002a01f402e80f3028207cc3b38801001a02cc3dc81d517f501de00a8a15013600544818c77142607bc4ce802b091201dc2ed811d026e0fbc5008337141e0114057409b802a00ac04d849f1425026e00a8903133a01dc0158489002a03cc08d8a15133a176c08e83ef008a4c44057864113cd025602e8093893e015a03ec0150196285a036c01512760b6c50a402b91da01f4015806d002a028436e809280fb01f403688ed002a179404d80a10212120c22980450259024e027860b00fa01b44768015137e466c2f28093021a03640598809100e17141b581cd03b6028419f858f03f206a42338095019d01f64768127009e01f4880406d80da23b400a8045009e02ac00d800d034a2902055d03d002a35540ac827108d60962036c127009e0074476806d00fb05b498180ab00f901b600e88ed0c0a013c00a85e5021a466c2e280b3100e4c0c0ed806d06e20d040d4802d002a02f48d1802702ce3f940588f28817b02f42694147828e033412641479a5234f4687413595222a4c01982608187072406141098912005400d88ed24ca028206acd0101da35f201dc03b01a903ee3cc8b0481bb00c437b92b481ab03ac390822d0e321e4419088cd0b26154c89440cd862a037205bc6dd00f102c65d282971fc204d474940ad81162f048614005800a4462048c0050f9502160f981b720020754043918e810717dc03c404581aa011405580cd133a0d0c4cc405792160b6c4d2404593ea265c06a8349015627c201ec04f005a482200cc01501e5001e5e88ff8800b015c0488007000a00642e3803980161bb2002c005008a0cea003c00700ae011419a83b7010610ac1dd40078072001c232837a800f001c05685b1007a021455681470e62015c566801916d613945534085810a015c048c09100710216056803d003201141b78167077a0f3438c879126a20212056c007007a015c002803919ba32041db8ad51742019c07d80410b72465c0b38177011e09445b48029184e042c05b409188ca0cd202bc057008a0edc213800680af1464016400780ae001a01ec04b00710016002803d007211941dd840f066900160228004811f023c0488100800b0064002808589960d5a01ec005003200e422f84d506ad001601c8005007a021422f8334810b00f4041c4e1003100f601e8007808a0eea002c03d000a1e4c3b8800680af11ac01c4007807211ac0a68bb70072107420d8abb05c2318a002c03d007200642b8856d0ade4d4425784ad000e00142ce859b07fa1dcc3be844300ae13b40a883ba80af00e45a4845f077900f620780570eca1b943c88413029a10449a8803c80af15b42b78057095e12b4001859707d500f601e8411029a00640418ce322e6059c59a40838826020a02bc7930ee205342098411007a015c041c0450771015e20887930ee2053400c8045071a45cc1db404588ca00e201ec039159a2f241708cdc8073020c0568057008a00f401c856d0ad6021464d8b51033e15643d987690e8e0422042c0ad008a00f456c877f0f66181c01c803d029616c402b8ce7010a2da2056c4610089015e05680570106011400c84eb09b213942a185450d6e074c92d84970161057e338863e815b015c2b6856b0ae22a3424b804480af00642b8856d0ade02b402b84d9151214ac8b786af02c9015e00c808309d613644788056815b12540224083889e011600c8045077a13ac02283bd007200642b6856f0ad6486c26c836f06ae0a343b28791095a12bc5fb860d02160e1c31f910f0a0a090c2729125251a2a52022c01901060d5c26880ad076e00640418357007a00e42b6856b0752067c2ac87b30ed20a341b7804509960cd2056c08306ae00e401e856d0ad616c405683a9033e1a0c97c40ad89a20062041c03d26a21e543be87b10ada15ac56c836308ae4d541d440398072114c01c803d010611741b14083803213b4041845d0779020e22e801909ce02b41d440398072318c30383ba8073057c01e80830efe00e2041c6eb02d6315c2198083157505ae00c84e509962d249a88c50810731741dd80190ade106c61f8067089e311456c80ad0f062d2439184d90086314404191150c5a09440c38b84807300e41dd415f88c20eea01ec019007a))) (q (q (ReplayFast.packedGroup 6 0x94760402b8b6e088c38d86e70e3e1f540184021800a00bc00984e3099200a4006800b0006119c07583210e421c7c38d822d0faa1b9c01580210b6e43e48218031957219942cd85dc80570c84558401389c61324014845d001a002c0018467002600ac03490f301c643a2015c4e3099200a4229800d0016000c01784670056488c2d9829c8057138c00980370112003400584c908ce00ac87d904521fa067c1e687190e421dbc37e87b517e500ae27180130112003400584670056440c82783cd0e321dbc3c884410b3a17ea015c4e30056004a017c02909c61324006800b0006119c235802f1f06004c7bc812b006a044401888c4805f1174229800d00161324271802f1cca39b401284171cc100be22e8453001a002c2648467005e3e047b68417004a3d6a017c03501121324233845308ba067c0178f291e5604cc04c81110b2600c43ca86f70efa029c247843c805f0c6407184c908ba114c006800b1eee3da420b80251ead000e233846b000637346dd8d9d01ea372c6e78dc70b5e0c645b1861101f5000e2358003002637fc7238e53019a0ae2001c46708d616dc0178db1000236bc6d58665019a184429c8b630fb21f7c3c887230966000c3e2402f8b6e119c235807d005e393c33280c8805f03ac38d86e70e3e1f54190846b007639143328ab90246091a014c4c909c6119c229846b005238d47198dc31c5e00ec6d340298992138c006846708a61174014800b005e00cc02c8eb71d8a105c76640598b6e03ac190871f0faa0164869903321ba19945b14059807601fc8528417219100ce009903521be438486b80cd050100be7b08f53082e3d9a014c4c908a61174012c06702e614a4019400588ce114c235845d00f6138c0a39107010600942db82230e4200140178d49054e00a2017d1070b6e088c39086fd0e321dbc02c802f054e353407184c91a95016668f8d110bd60ca42648d1c805f046430c806b033e023a014cd81046a3462002c00500524c8413e800c8053114c0a9402588ce114c6cc80131b06067c0448086800b020c03d845308ba01dc23584e3220e051c04185b704461c643b7807b08ce114c22e808b012202240028d1f1a3a346c68b85390051001604483dd0b6e088c390822d0e321dbc103802f014235645678d771b12363c23981112252009405e843f0dc601640cc865f0cc2179c02d80048143067c00a819a8123360468c803b1afd022e23584e3220e051c04185b704461c8437e822d00f6119c229845d0116360468c80d505b9022e2db808b053a35c2045c089094e441c0a385b704461c7c3ea8721045a1c643b7808b1ab22b3c68f8d89005e11cc21f843d0b3a179c2f4853d0c6e1d6432f86610121022e2db808b011f0a7468d408b8112051c0cf8087802a0652041c4e3028e01ec23384531a62343c69c80e3099234d203bcd8d00ee045c6c1407b89c611ac2338d09099201ea03fd0e11d9a00ec86a402b802a0444015407b99e63414686803b19e901be36e84670acd01862d08241016101460f980fd00de2a44074845708b24002014c4730879003e0d38cc11482003400e800f24ca17d40b38a930872023c014851924de4404305801501760824364844508ae021408d82bb0b021eec3d382ab06a20a92007c00d011e003c04193230d5e005452091fd025101060bb816102d201fc03d80ff03120634080400f801a094400e81a7198200540278041016e06440508161010e02b403080d9001e022c0288119017d010666081a7003a059c0208015011e0f9c05080ad01e606741da813c817f43348518411210502b6014821a811f003462486df0189010606790c2805333040d3801d02ce023c02080bf032205dc02580e101ba0034520827f00ca00a408580ac819f083c06740e1834e0074660808f008202fc63b801508b22a4c05040dd84a20b7c7d240d9a4623302067d0c31d52105c75940cb944620dc94a8eb2815b022c02890c3062a02b204cc1110a7200c404c40c99b9639446d78e43056209a401240b18b4a060a052c0a50161030600a81c0817b185407040bb802a4d92059c2c104dd025e254809680e701cc75c409b85ca3862026c00d0086013404d403380661022058c1eb1b7e00d472f40af803a240a01fc0c10286152c09d803e81574bb41424019837a03c400c4025804a03aa036c06d0a4203da04dc00b050901e6674880480af015c22e901b00f2015c0169049082230bc8134079801a01e404ac02d04fd01e604a92311aad015e02b809b2035015e02b903901da11ac6fd40578136406c00e802d002a0034027920900f206e436e890b08a6015c48780f308ce411c8e8854f1211026e81c802d0309025604a802d2091025604a85d700ea31ba04ac45d0d09024e2e4804480fb37f46fc8dff007636ea03bcd8308e635ea039c41f08323b5a036c2910205017603981211009015e9d68902808b002c2f2403f8226065a01cc2650b6602ea015c035033e0372000c03900563a6474980011a2610ac01f40398056117474c402b80563a4c07280450072396c2188e9d00563a4c0059162807310c474e802b1d26098c02b85b70026114c74b811708e63a542e380390059015e131802b1d260a7409740458002344a015c001084a344a013c00b001900060228001004e0944015402780023a4c00d8e95081a) (ReplayFast.packedGroup 5 0x37c46d18ddb0006030415d87190a6e1cca014c0150052397c015c00305a900a612880290322067c15d8e791d6614dc0c7801e8053000c0794017802a005a012c6090c0204140aa401788c200342328167004a09443038005000603cc00b87c9082237040cf8e60802f03cc3e48016804b181c002825101ae00942088ee30ed63e02012c0050c0e035c7ad876b1d7d008e918801a80430104006401b800a0034005801b050a012c22e81e5002a118400180f30042067c90d82ac80430a4c2f9842b02b5006e006800b000a33042338005001a002c0108841198211ac011845300a60a8c270805500360c640cf80211082330409884c9045a33e43ee861101c64bbc866402181f235c420d8d8a803732f400980731a3500460108005802204540024001801a094403a80008023006c016801d004a01248d1919701de48bc02180c7002209140af805c802300740128049232e010c040801117d2011c64f8497013a289422b8a9a804b00944b88028804b009405c802d003a05dc0309125271e44ca012c01b0052174c4b893212582034c06f8497152245f404f8497005a2ccc0dc916f003a05dc0aa939109860de406891688037003400d802d005625c40128b3322dd00ae04a801b00562fa4051921b0102030c02883b4805700b499582848037006c61780288037006c0244029805a0492012c01d02ee01c499085f5092e028c02f813f0769000627080008027004c01284ed09c6135c015846b005243bc871861100ae38e400a921b1ed60c5c3a9402b8cba00aa014c0290cba1464276802b81260a7a014c02901260034017802b09da146426b921b03da201402980db062e02ca017c02b047e01149e1402b8a3201940ae81630056013c01f402b803a00f4104402989da14640168680804b004c012921b04fe0032012c00b09c60ba2010c027001d004e0068005004209d46b48013004e405c02780152412012c70a80e7005202ba010c02b0042009c00682850026013c90480b702ce4234036802480570084013800d050a0014007804d00ca084402785d312e24c04083811f0f3900a61e48025876a414a010c027001a405c7a48ead062a094402780152212008431f80631009008680b8f491d5a0c54010908b0222043a010c61d0c52018c03c4013800a003402788f3221205040f98013003a405c006801504ea012c6b491f91c2a039c0544013801a009c80b81411d5a064412880151e920c5416980ca800b003400581250019000e0a080848003119c229845d000a003427184c90052002c0018089005e00dc00985b70042000406682230e321dbc0158edb1dae3b8c29c843d08e6)) (q (ReplayFast.packedGroup 3 0x458c6b384a08007000c24b800500062a4c22980108007006c0028003000e0034005800f00034bb400040078006001401681a707d2119c2358013000e47b400c4007805a001400181a708ce11ac3584003800e118422e80050c0e003400a86090c0200740bb844f093e11948f580b50012026c00181cb01e60aec0d191c90762055a003c01b0046005c22e8465003a059c0528607001a09fc230844f04a2001424f80250b7608fc010801500523d3c112907d1f8e427c70d901d040e17ac046801f0b6600e438c81450cba1dbc3c8866b09964adc5b38c09212a025c0034029802a00a4755802b1c2500a600a80291b7e) (ReplayFast.packedGroup 1 0x401680030912001c0028a9308a6003a003c0010006122454f8139000500060138003091200140078003091200142298a930002009c00e80ab00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27780 : (runProg 6 (evenMask 217) (s27780,get4 s27780 0) p27780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h106 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u102 Z2782 102) 118) 120)
  have u114 := (R u120 (R u118 (R u102 Z2791 102) 118) 120)
  have u126 := (R u120 (R u118 (R u102 Z2793 102) 118) 120)
  have u86 := (R u120 (R u118 (R u102 Z2795 102) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z7617,(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R Z5341 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1810,Z6430,Z1810,Z1810⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6982,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u76 Z184 76),Z4348,Z7740,(R u76 Z184 76)⟩,⟨(R Z1020 u92 92),Z5694,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2025,Z6591,Z2025,Z2025⟩,⟨(R Z3121 u92 92),Z7077,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z401,(R Z4786 u86 86),Z7847,Z401⟩,⟨Z1292,Z6063,Z1292,Z1292⟩,⟨Z2193,Z6723,Z2193,Z2193⟩,⟨Z3395,Z7193,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),Z5168,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,Z6192,Z1501,Z1501⟩,⟨Z2477,Z6859,Z2477,Z2477⟩,⟨Z3668,Z7287,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4020,(R Z7652 u92 92),(R u65 Z29 65)⟩,⟨Z887,(R (R Z5396 u86 86) u126 126),Z887,Z887⟩,⟨(R u36 Z1829 36),(R Z6474 u92 92),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2952 113),Z7002,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z4428,Z7765,Z244⟩,⟨(R u24 Z1078 24),(R Z5865 u126 126),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2071 102),Z6619,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z3201 u54 54),Z7121,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4812 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1308,Z6088,Z1308,Z1308⟩,⟨(R u36 Z2259 36),Z6745,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3495,(R Z7227 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z690,(R Z5202 u86 86),Z690,Z690⟩,⟨Z1518,Z6223,Z1518,Z1518⟩,⟨(R u113 Z2531 113),(R Z6889 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3722,Z7377,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4192 u86 86),(R Z7673 u92 92),(R u65 Z62 65)⟩,⟨Z952,Z5432,Z952,Z952⟩,⟨(R Z1896 u38 38),Z6536,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨Z300,(R Z4552 u126 126),Z7790,Z300⟩,⟨(R Z1176 u88 88),Z5996,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2121,Z6644,Z2121,Z2121⟩,⟨(R u127 Z3259 127),Z7142,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4878,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1393,(R Z6124 u92 92),Z1393,Z1393⟩,⟨Z2327,Z6768,Z2327,Z2327⟩,⟨Z3566,Z7244,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z726 15),(R Z5231 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6268,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z6908,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3761,Z7446,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4282 u86 86),Z7702,(R u65 Z115 65)⟩,⟨(R u24 Z981 24),(R Z5540 u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6558,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z3084,Z7044,Z3084,Z3084⟩⟩,⟨⟨Z349,(R Z4732 u126 126),Z7816,Z349⟩,⟨Z1257,Z6032,Z1257,Z1257⟩,⟨(R u106 Z2176 106),Z6686,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3300 127),Z7166,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z5086 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1470,Z6151,Z1470,Z1470⟩,⟨(R u106 Z2381 106),Z6830,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3619,Z7265,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z754 79),(R Z5314 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2680 120),Z6941,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3854,(R Z7568 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R Z7634 u92 92),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5352 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),Z6440,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6986,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4362,Z7744,(R u1 Z201 1)⟩,⟨Z1025,Z5823,Z1025,Z1025⟩,⟨Z2030,Z6600,Z2030,Z2030⟩,⟨(R u63 Z3127 63),Z7100,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4794 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1296,Z6071,Z1296,Z1296⟩,⟨Z2214,Z6727,Z2214,Z2214⟩,⟨Z3418,Z7197,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z658 79),Z5181,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1505,Z6197,Z1505,Z1505⟩,⟨Z2501,Z6865,Z2501,Z2501⟩,⟨Z3683,(R Z7333 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u86 86),(R Z7656 u92 92),(R u65 Z34 65)⟩,⟨(R (R Z913 u86 86) u114 114),(R (R Z5407 u86 86) u126 126),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u36 Z1833 36),(R Z6484 u92 92),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2958 113),Z7006,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4470,Z7772,(R Z270 u38 38)⟩,⟨(R u24 Z1087 24),Z5960,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2095,Z6629,Z2095,Z2095⟩,⟨(R u63 Z3237 63),Z7128,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4824 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1344,Z6098,Z1344,Z1344⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6752 u92 92),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3505,(R Z7231 u92 92),Z3505,Z3505⟩⟩,⟨⟨Z702,(R (R Z5207 u86 86) u126 126),Z702,Z702⟩,⟨Z1529,Z6232,Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z6894,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3735,Z7388,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4204,(R Z7679 u92 92),(R u65 Z66 65)⟩,⟨Z965,Z5460,Z965,Z965⟩,⟨(R u102 Z1906 102),Z6542,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3045 127),Z7027,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4648 u126 126),Z7797,(R u15 Z317 15)⟩,⟨(R u24 Z1183 24),Z6004,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u106 Z2164 106),Z6655,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3264,Z7147,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),(R Z5057 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1399,Z6131,Z1399,Z1399⟩,⟨Z2345,Z6785,Z2345,Z2345⟩,⟨Z3581,Z7250,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z742 79),Z5245,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1617 24),Z6275,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2624 113),Z6912,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3765,Z7450,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4300 u86 86),Z7715,(R u65 Z126 65)⟩,⟨Z985,(R Z5562 u90 90),Z985,Z985⟩,⟨(R u102 Z1968 102),Z6567,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3091,Z7048,Z3091,Z3091⟩⟩,⟨⟨Z366,(R Z4767 u126 126),Z7822,Z366⟩,⟨Z1273,Z6038,Z1273,Z1273⟩,⟨(R u106 Z2180 106),Z6692,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3323,(R Z7176 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z609 76),(R Z5103 u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1481,Z6159,Z1481,Z1481⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6841,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3637,Z7272,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R Z5321 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,Z6336,Z1712,Z1712⟩,⟨(R u49 Z2717 49),Z6961,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3863,(R Z7573 u92 92),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u86 86),(R Z7640 u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5368 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1821 36),(R Z6455 u92 92),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2920 49),Z6992,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4376 u90 90),Z7753,(R u65 Z225 65)⟩,⟨Z1048,Z5833,Z1048,Z1048⟩,⟨(R u36 Z2048 36),Z6607,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3166 127),(R Z7107 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4799 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1300,Z6076,Z1300,Z1300⟩,⟨Z2237,Z6733,Z2237,Z2237⟩,⟨Z3458,Z7216,Z3458,Z3458⟩⟩,⟨⟨Z671,(R Z5189 u126 126),Z671,Z671⟩,⟨Z1510,Z6206,Z1510,Z1510⟩,⟨Z2505,Z6871,Z2505,Z2505⟩,⟨Z3697,(R Z7338 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,(R Z7662 u92 92),(R u1 Z38 1)⟩,⟨Z922,(R Z5413 u86 86),Z922,Z922⟩,⟨(R u36 Z1837 36),Z6500,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2978,Z7011,Z2978,Z2978⟩⟩,⟨⟨Z275,Z4524,Z7778,Z275⟩,⟨Z1129,Z5966,Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z6633,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3250 127),Z7132,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4838,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1356,Z6104,Z1356,Z1356⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6756,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3521,(R Z7235 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z714,Z5216,Z714,Z714⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z6248 u92 92),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2544 49),Z6898,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3745,(R Z7433 u92 92),Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z87,Z4236,Z7688,Z87⟩,⟨Z970,(R Z5509 u90 90),Z970,Z970⟩,⟨(R u102 Z1954 102),Z6547,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3056 127),Z7033,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4688,Z7803,(R u79 Z331 79)⟩,⟨(R u24 Z1188 24),Z6016,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2168 106),Z6664,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3270 63),Z7152,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5065,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,Z6139,Z1407,Z1407⟩,⟨Z2352,(R Z6819 u92 92),Z2352,Z2352⟩,⟨Z3591,Z7254,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z746 79),Z5263,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6282,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),(R Z6920 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3794,Z7460,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4316 u90 90),Z7726,(R u65 Z130 65)⟩,⟨(R u24 Z989 24),(R Z5582 u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1977,Z6575,Z1977,Z1977⟩,⟨Z3097,Z7060,Z3097,Z3097⟩⟩,⟨⟨Z375,Z4771,Z7827,Z375⟩,⟨(R Z1282 u90 90),Z6050,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2184 106),Z6708,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3327,Z7182,Z3327,Z3327⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z5113 u90 90),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1491,Z6170,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6849,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3644,Z7277,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5327 u86 86) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1770 36),Z6406,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2826 63),(R Z6972 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3873,Z7587,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u90 90),(R Z7646 u92 92),(R u65 Z25 65)⟩,⟨Z881,(R Z5391 u86 86),Z881,Z881⟩,⟨(R u36 Z1825 36),(R Z6464 u92 92),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2940 113),Z6996,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4404 u90 90),Z7759,(R u65 Z233 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5856 u126 126),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u102 Z2060 102),Z6612,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3196,(R Z7111 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z434 65),Z4807,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z6082,Z1304,Z1304⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,⟨Z3488,Z7221,Z3488,Z3488⟩⟩,⟨⟨Z682,(R Z5195 u86 86),Z682,Z682⟩,⟨Z1514,Z6214,Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z6880,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3704,Z7348,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R Z7668 u92 92),(R u1 Z42 1)⟩,⟨Z941,(R Z5419 u90 90),Z941,Z941⟩,⟨Z1871,Z6522,Z1871,Z1871⟩,⟨(R Z2990 u42 42),Z7017,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u102 Z286 102),Z4538,Z7784,(R u102 Z286 102)⟩,⟨Z1142,Z5990,Z1142,Z1142⟩,⟨(R u106 Z2113 106),Z6639,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3254 127),Z7138,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4855,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1388 u92 92),Z6110,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2300,Z6760,Z2300,Z2300⟩,⟨Z3553,Z7240,Z3553,Z3553⟩⟩,⟨⟨Z720,(R Z5222 u90 90),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6256,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),Z6904,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3756,Z7440,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4256 u86 86),Z7697,(R u1 Z101 1)⟩,⟨(R u24 Z975 24),(R (R Z5531 u90 90) u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6552,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u127 Z3063 127),Z7040,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4704,Z7808,(R u79 Z341 79)⟩,⟨(R u24 Z1196 24),Z6027,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2172 106),Z6675,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3296 127),Z7157,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5077 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1418 u12 12),Z6144,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6825 u92 92),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3613,Z7260,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),Z5287,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6304 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),Z6935,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3842,Z7478,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4326,Z7734,(R u76 Z172 76)⟩,⟨Z1006,Z5628,Z1006,Z1006⟩,⟨Z1989,Z6583,Z1989,Z1989⟩,⟨Z3114,Z7072,Z3114,Z3114⟩⟩,⟨⟨Z390,Z4782,Z7837,Z390⟩,⟨Z1287,(R Z6056 u92 92),Z1287,Z1287⟩,⟨(R u106 Z2188 106),(R Z6719 u92 92),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3375,Z7189,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),Z5144,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,Z6184,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6853,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3661,Z7282,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5335 u86 86) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1782,Z6416,Z1782,Z1782⟩,⟨(R u127 Z2849 127),(R Z6976 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3878,Z7593,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,Z7622,(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R Z5344 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),Z6432,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u120 Z2891 120),Z6983,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z190 u100 100),Z4350,Z7741,(R Z190 u100 100)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5728,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2027,Z6592,Z2027,Z2027⟩,⟨(R Z3122 u92 92),Z7096,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4788 u86 86),Z7850,(R Z402 u88 88)⟩,⟨Z1293,Z6064,Z1293,Z1293⟩,⟨Z2203,Z6724,Z2203,Z2203⟩,⟨Z3412,Z7194,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z648 79),Z5170,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,Z6194,Z1502,Z1502⟩,⟨Z2478,Z6862,Z2478,Z2478⟩,⟨Z3670,Z7289,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4028,(R Z7653 u92 92),(R u65 Z30 65)⟩,⟨Z888,(R Z5403 u86 86),Z888,Z888⟩,⟨(R u36 Z1830 36),(R Z6476 u92 92),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2953 113),Z7003,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z4448,Z7769,Z247⟩,⟨(R u24 Z1079 24),Z5954,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6620,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R Z3202 u54 54),Z7123,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4813 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1311,Z6090,Z1311,Z1311⟩,⟨(R (R Z2265 u12 12) u42 42),Z6747,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3496,(R Z7228 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z691,(R Z5203 u86 86),Z691,Z691⟩,⟨Z1519,Z6224,Z1519,Z1519⟩,⟨(R u113 Z2532 113),Z6891,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3724,Z7378,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R Z7674 u92 92),(R u65 Z63 65)⟩,⟨Z960,Z5443,Z960,Z960⟩,⟨Z1897,Z6538,Z1897,Z1897⟩,⟨(R u63 Z3024 63),Z7023,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4628,Z7791,(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z6000,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,Z6651,Z2125,Z2125⟩,⟨(R u127 Z3260 127),Z7144,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4882 u126 126),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1395,Z6126,Z1395,Z1395⟩,⟨Z2342,Z6782,Z2342,Z2342⟩,⟨Z3572,Z7245,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z727 15),(R Z5233 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6270,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6909,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3762,Z7447,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4292 u86 86),Z7706,(R u65 Z116 65)⟩,⟨(R u24 Z982 24),(R (R Z5541 u90 90) u126 126),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1965 102),Z6559,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3085,Z7045,Z3085,Z3085⟩⟩,⟨⟨Z353,(R Z4752 u86 86),Z7818,Z353⟩,⟨Z1259,Z6034,Z1259,Z1259⟩,⟨(R u106 Z2177 106),Z6687,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3317,Z7167,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5087 u86 86) u126 126),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1471,Z6152,Z1471,Z1471⟩,⟨(R u102 Z2383 102),Z6832,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z755 79),(R Z5315 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6323,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2691 120),Z6943,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3858,(R Z7569 u92 92),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3918 u90 90),(R Z7636 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5362 u86 86) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z6448,Z1817,Z1817⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6987,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4364,Z7748,(R u1 Z207 1)⟩,⟨Z1026,Z5824,Z1026,Z1026⟩,⟨(R u36 Z2035 36),Z6602,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3128 63),Z7101,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R Z4795 u86 86),Z406,Z406⟩,⟨Z1297,Z6072,Z1297,Z1297⟩,⟨Z2217,Z6728,Z2217,Z2217⟩,⟨Z3420,Z7199,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z659 79),(R Z5182 u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1506,Z6198,Z1506,Z1506⟩,⟨Z2502,Z6866,Z2502,Z2502⟩,⟨Z3684,(R Z7334 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R Z4128 u86 86),(R Z7657 u92 92),Z35⟩,⟨(R (R Z914 u90 90) u114 114),(R Z5408 u86 86),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u36 Z1834 36),(R Z6490 u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2961,Z7008,Z2961,Z2961⟩⟩,⟨⟨(R Z271 u38 38),Z4472,Z7775,(R Z271 u38 38)⟩,⟨(R u24 Z1088 24),Z5962,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2096,Z6630,Z2096,Z2096⟩,⟨(R u63 Z3247 63),Z7129,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z455,(R (R Z4825 u90 90) u126 126),Z455,Z455⟩,⟨Z1345,Z6099,Z1345,Z1345⟩,⟨(R u76 Z2275 76),Z6753,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3506,(R Z7232 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z705,(R Z5208 u90 90),Z705,Z705⟩,⟨(R (R Z1547 u86 86) u90 90),Z6242,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2539 113),Z6895,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3739,Z7389,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4210,(R Z7681 u92 92),(R u65 Z67 65)⟩,⟨Z966,Z5462,Z966,Z966⟩,⟨(R Z1923 u117 117),Z6543,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 Z3049 127),Z7028,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4676,Z7798,(R u15 Z318 15)⟩,⟨(R u24 Z1184 24),Z6008,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2165 106),Z6656,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3265 63),Z7148,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5058,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z6132,Z1401,Z1401⟩,⟨Z2347,Z6787,Z2347,Z2347⟩,⟨Z3582,Z7251,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z743 79),Z5247,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u24 Z1623 24),Z6276,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2632 113),Z6913,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3773,Z7454,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4306 u86 86),Z7717,(R u65 Z127 65)⟩,⟨Z986,(R Z5573 u90 90),Z986,Z986⟩,⟨(R u118 (R u102 Z1969 102) 118),Z6568,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨Z3094,Z7049,Z3094,Z3094⟩⟩,⟨⟨(R u24 Z367 24),(R Z4768 u86 86),Z7823,(R u24 Z367 24)⟩,⟨Z1274,Z6040,Z1274,Z1274⟩,⟨(R u106 Z2181 106),Z6699,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3324,Z7179,Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z5104 u90 90),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1482,Z6160,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6843,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3639,Z7273,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R Z5323 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6338,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2719 49),Z6962,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3864,(R Z7577 u92 92),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3988 u86 86),(R Z7642 u92 92),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5369 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1822 36),(R Z6456 u92 92),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4380 u90 90),Z7754,(R u65 Z226 65)⟩,⟨Z1049,(R Z5834 u126 126),Z1049,Z1049⟩,⟨(R (R Z2054 u38 38) u56 56),Z6608,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R Z3175 u117 117) u126 126),(R Z7108 u92 92),(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z4800,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1301,Z6078,Z1301,Z1301⟩,⟨Z2238,(R Z6736 u92 92),Z2238,Z2238⟩,⟨Z3460,Z7217,Z3460,Z3460⟩⟩,⟨⟨Z676,(R Z5192 u126 126),Z676,Z676⟩,⟨Z1511,Z6207,Z1511,Z1511⟩,⟨(R u49 Z2509 49),Z6875,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3699,(R Z7340 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R Z7663 u92 92),(R u1 Z39 1)⟩,⟨Z938,(R (R Z5414 u86 86) u126 126),Z938,Z938⟩,⟨(R u36 Z1838 36),Z6506,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2986 u42 42),Z7012,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u102 Z277 102),Z4532,Z7779,(R u102 Z277 102)⟩,⟨(R u24 Z1130 24),Z5968,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2108 u42 42),Z6635,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3251 127),Z7134,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4851,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1364,Z6106,Z1364,Z1364⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6757,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3522,(R Z7237 u92 92),Z3522,Z3522⟩⟩,⟨⟨Z716,Z5218,Z716,Z716⟩,⟨(R (R (R Z1551 u86 86) u90 90) u126 126),Z6250,(R (R (R Z1551 u86 86) u90 90) u126 126),(R (R (R Z1551 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2545 49),Z6900,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3746,Z7434,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,Z4240,Z7690,Z88⟩,⟨(R u24 Z971 24),(R Z5510 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z6548,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u127 Z3057 127),Z7035,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4692 u126 126),Z7804,(R u79 Z334 79)⟩,⟨(R u24 Z1190 24),Z6018,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2169 106),Z6671,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3271 63),Z7153,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5073 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,Z6140,Z1409,Z1409⟩,⟨Z2358,(R Z6820 u92 92),Z2358,Z2358⟩,⟨Z3593,Z7257,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z747 79),Z5264,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),Z6290,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),Z6921,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3806,Z7469,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z139,Z4318,Z7729,Z139⟩,⟨Z990,(R (R Z5583 u90 90) u126 126),Z990,Z990⟩,⟨Z1978,Z6576,Z1978,Z1978⟩,⟨Z3105,Z7061,Z3105,Z3105⟩⟩,⟨⟨Z380,Z4773,Z7829,Z380⟩,⟨(R Z1283 u90 90),Z6051,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2185 106),Z6713,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3328,Z7183,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R Z5114 u90 90) u126 126),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1493,Z6172,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6850,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3645,Z7278,Z3645,Z3645⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5328 u86 86) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1772 36),Z6410,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6973 u92 92),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3874,Z7588,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R Z7647 u92 92),(R u65 Z26 65)⟩,⟨Z882,(R Z5392 u86 86),Z882,Z882⟩,⟨(R u36 Z1826 36),(R Z6467 u92 92),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2943 113),Z6997,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4408 u90 90),Z7760,(R u65 Z237 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5859 u126 126),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u120 Z2064 120),Z6615,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R Z3198 u54 54),(R Z7113 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z4808,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,Z6083,Z1305,Z1305⟩,⟨(R u36 Z2247 36),Z6741,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3489,Z7222,Z3489,Z3489⟩⟩,⟨⟨Z686,(R Z5196 u86 86),Z686,Z686⟩,⟨Z1515,Z6216,Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z6882,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3706,Z7349,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4176,(R Z7669 u92 92),(R u1 Z43 1)⟩,⟨Z948,(R Z5420 u90 90),Z948,Z948⟩,⟨(R Z1892 u38 38),Z6524,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2991 u42 42),Z7018,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u102 Z288 102),Z4540,Z7786,(R u102 Z288 102)⟩,⟨Z1167,Z5991,Z1167,Z1167⟩,⟨(R u106 Z2115 106),Z6640,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3256 127),Z7139,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4857,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R Z1389 u92 92),Z6112,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2312,Z6761,Z2312,Z2312⟩,⟨Z3555,Z7241,Z3555,Z3555⟩⟩,⟨⟨Z721,(R Z5224 u90 90),Z721,Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6260,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6905 u92 92),Z2594,Z2594⟩,⟨Z3758,Z7441,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4260 u86 86) u90 90),Z7698,(R u1 Z103 1)⟩,⟨(R u24 Z976 24),(R Z5534 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1961 102),Z6554,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3068,(R Z7041 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4708 u126 126),Z7811,(R u79 Z343 79)⟩,⟨(R u24 Z1199 24),Z6028,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 Z2173 106),Z6676,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u127 Z3297 127),Z7160,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5080 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1420 u12 12),Z6147,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6826 u92 92),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3615,Z7261,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),Z5288,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6306,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),Z6936,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3847,Z7479,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4328,Z7736,(R u76 Z175 76)⟩,⟨Z1012,Z5643,Z1012,Z1012⟩,⟨Z1990,Z6584,Z1990,Z1990⟩,⟨Z3118,Z7073,Z3118,Z3118⟩⟩,⟨⟨Z392,(R Z4783 u126 126),Z7839,Z392⟩,⟨Z1289,Z6058,Z1289,Z1289⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨Z3376,(R Z7190 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z622 15),Z5146,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R Z6186 u92 92),Z1497,Z1497⟩,⟨Z2454,Z6855,Z2454,Z2454⟩,⟨Z3663,Z7283,Z3663,Z3663⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5336 u86 86) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1783,Z6420,Z1783,Z1783⟩,⟨(R u127 Z2850 127),(R Z6977 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3879,Z7599,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,Z7623,(R u1 Z9 1)⟩,⟨(R u79 Z794 79),(R Z5346 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1813 u100 100),Z6436,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6984,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨Z194,Z4354,Z7742,Z194⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5749 u126 126),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2028,Z6598,Z2028,Z2028⟩,⟨(R Z3123 u92 92),Z7097,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4791 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1294,Z6066,Z1294,Z1294⟩,⟨Z2204,Z6725,Z2204,Z2204⟩,⟨Z3415,Z7195,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z656 79),Z5178,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,Z6195,Z1503,Z1503⟩,⟨Z2479,Z6863,Z2479,Z2479⟩,⟨Z3680,(R Z7295 u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,(R Z7654 u92 92),(R u65 Z31 65)⟩,⟨Z889,(R Z5404 u86 86),Z889,Z889⟩,⟨(R u36 Z1831 36),(R Z6482 u92 92),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2955 113),Z7004,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z4456,Z7770,Z261⟩,⟨Z1081,Z5956,Z1081,Z1081⟩,⟨(R u120 Z2076 120),Z6627,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3203 u54 54),Z7124,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4815 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z6091,Z1341,Z1341⟩,⟨(R u106 Z2269 106),Z6748,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3498,(R Z7229 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z694,(R Z5204 u86 86),Z694,Z694⟩,⟨Z1520,Z6230,Z1520,Z1520⟩,⟨(R u113 Z2533 113),Z6892,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3726,Z7380,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R Z7677 u92 92),(R u65 Z64 65)⟩,⟨Z961,Z5456,Z961,Z961⟩,⟨(R u102 Z1899 102),Z6539,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3025 63),Z7024,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4634,Z7793,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z6002,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,Z6652,Z2135,Z2135⟩,⟨(R u127 Z3261 127),Z7145,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4890,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1396,Z6128,Z1396,Z1396⟩,⟨Z2343,Z6783,Z2343,Z2343⟩,⟨Z3575,Z7247,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5234 u90 90) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6272,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6910,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3763,Z7448,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4297 u86 86),Z7708,(R u65 Z117 65)⟩,⟨(R u24 Z983 24),(R Z5560 u90 90),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6560,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z3086,Z7046,Z3086,Z3086⟩⟩,⟨⟨(R u24 Z356 24),(R Z4754 u90 90),Z7819,(R u24 Z356 24)⟩,⟨Z1260,Z6035,Z1260,Z1260⟩,⟨(R u106 Z2178 106),Z6688,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3318,Z7169,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z604 76),Z5091,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1478,Z6156,Z1478,Z1478⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6836,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z757 79),(R Z5316 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6330,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6945,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩,⟨Z3860,(R Z7571 u92 92),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3958,(R Z7638 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5365 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1819 36),(R Z6452 u92 92),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2912,Z6988,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R Z4366 u126 126),Z7749,(R u1 Z213 1)⟩,⟨Z1045,Z5828,Z1045,Z1045⟩,⟨(R u36 Z2037 36),Z6603,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z3162 127),Z7102,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4797 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1298,Z6074,Z1298,Z1298⟩,⟨Z2224,Z6730,Z2224,Z2224⟩,⟨Z3452,Z7201,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z660 79),Z5185,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1507,Z6200,Z1507,Z1507⟩,⟨Z2503,Z6868,Z2503,Z2503⟩,⟨Z3686,(R Z7335 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R Z7659 u92 92),(R u1 Z36 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5410 u86 86),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u36 Z1835 36),(R Z6492 u92 92),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2965,Z7009,Z2965,Z2965⟩⟩,⟨⟨(R Z272 u38 38),Z4492,Z7776,(R Z272 u38 38)⟩,⟨(R u24 Z1090 24),Z5963,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2104 u42 42),Z6631,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3248 127),Z7130,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨Z1349,Z6100,Z1349,Z1349⟩,⟨(R u76 Z2278 76),Z6754,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3517,(R Z7233 u92 92),Z3517,Z3517⟩⟩,⟨⟨Z708,Z5211,Z708,Z708⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),Z6244,(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6896,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3741,(R Z7423 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4224,(R Z7682 u92 92),(R u65 Z69 65)⟩,⟨Z967,(R Z5463 u126 126),Z967,Z967⟩,⟨(R u102 Z1951 102),Z6544,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z3050 127),Z7030,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4678,Z7800,(R u15 Z320 15)⟩,⟨(R u24 Z1185 24),Z6011,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2166 106),Z6659,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3267 63),Z7149,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5059 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z6136,Z1403,Z1403⟩,⟨Z2348,Z6789,Z2348,Z2348⟩,⟨Z3585,Z7252,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z744 79),Z5260,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u24 Z1624 24),Z6278,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2633 113),Z6914,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3774,Z7456,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4308 u86 86),Z7723,(R u65 Z128 65)⟩,⟨(R u24 Z987 24),(R Z5577 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6572,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z3095,Z7050,Z3095,Z3095⟩⟩,⟨⟨(R u24 Z369 24),Z4769,Z7824,(R u24 Z369 24)⟩,⟨Z1277,Z6042,Z1277,Z1277⟩,⟨(R u106 Z2182 106),Z6700,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3325,Z7180,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z613 76),(R Z5110 u90 90),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1483,Z6167,Z1483,Z1483⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6844,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3641,Z7274,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z766 15),(R Z5325 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6339,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2724 u54 54),Z6966,(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3866,Z7581,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R Z7643 u92 92),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5371 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1823 36),(R Z6458 u92 92),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2929 49),Z6994,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4392 u90 90),Z7755,(R u65 Z227 65)⟩,⟨Z1063,Z5853,Z1063,Z1063⟩,⟨(R u102 Z2058 102),Z6609,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3183,(R Z7109 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z424 1),Z4802,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1302,Z6079,Z1302,Z1302⟩,⟨Z2240,Z6738,Z2240,Z2240⟩,⟨Z3465,Z7218,Z3465,Z3465⟩⟩,⟨⟨Z680,(R Z5193 u86 86),Z680,Z680⟩,⟨Z1512,Z6208,Z1512,Z1512⟩,⟨(R u49 Z2510 49),Z6877,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3701,Z7343,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,(R Z7666 u92 92),(R u1 Z40 1)⟩,⟨Z939,(R (R Z5417 u86 86) u126 126),Z939,Z939⟩,⟨(R u36 Z1843 36),Z6508,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2988 u42 42),Z7015,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u102 Z282 102),Z4534,Z7781,(R u102 Z282 102)⟩,⟨(R u24 Z1135 24),(R Z5982 u92 92),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 Z2110 106),Z6636,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4853,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1366,Z6107,Z1366,Z1366⟩,⟨(R u76 Z2287 76),Z6758,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3524,Z7238,Z3524,Z3524⟩⟩,⟨⟨Z718,Z5220,Z718,Z718⟩,⟨(R (R (R Z1552 u86 86) u90 90) u126 126),Z6254,(R (R (R Z1552 u86 86) u90 90) u126 126),(R (R (R Z1552 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2549 49),Z6901,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3747,Z7435,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4248,Z7692,(R u1 Z91 1)⟩,⟨Z972,(R Z5515 u90 90),Z972,Z972⟩,⟨(R u102 Z1957 102),Z6550,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3061 127),Z7037,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4694,Z7805,(R u79 Z335 79)⟩,⟨(R u24 Z1193 24),Z6019,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 Z2170 106),Z6672,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3274 63),Z7154,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5074 u86 86) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1412,Z6141,Z1412,Z1412⟩,⟨Z2364,(R Z6822 u92 92),Z2364,Z2364⟩,⟨Z3595,Z7258,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z748 79),Z5266,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6292,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2645,Z6927,Z2645,Z2645⟩,⟨Z3823,Z7471,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4320,Z7731,Z141⟩,⟨Z999,(R (R Z5586 u90 90) u126 126),Z999,Z999⟩,⟨Z1980,Z6580,Z1980,Z1980⟩,⟨Z3108,Z7063,Z3108,Z3108⟩⟩,⟨⟨Z383,Z4776,Z7831,Z383⟩,⟨(R Z1285 u90 90),Z6052,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2186 106),Z6714,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3347,Z7184,Z3347,Z3347⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z5127,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1494,Z6174,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6851,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3654,Z7279,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5329 u86 86) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1773 36),Z6412,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6974 u92 92),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3875,Z7591,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R Z7648 u92 92),(R u65 Z27 65)⟩,⟨Z885,(R Z5393 u86 86),Z885,Z885⟩,⟨(R u36 Z1827 36),(R Z6468 u92 92),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2946 113),Z6998,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4420 u90 90) u126 126),Z7762,(R u65 Z238 65)⟩,⟨(R Z1075 u117 117),(R Z5862 u126 126),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 Z2066 120),Z6616,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3199 u54 54),(R Z7115 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),Z4809,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z6084,Z1306,Z1306⟩,⟨Z2248,Z6742,Z2248,Z2248⟩,⟨Z3491,Z7223,Z3491,Z3491⟩⟩,⟨⟨Z688,(R Z5197 u86 86),Z688,Z688⟩,⟨Z1516,Z6220,Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6884,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3716,Z7357,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u126 126),(R Z7670 u92 92),(R u1 Z44 1)⟩,⟨Z949,(R Z5429 u90 90),Z949,Z949⟩,⟨(R Z1893 u38 38),Z6534,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u106 Z2994 106),Z7019,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4548,Z7787,(R u102 Z291 102)⟩,⟨Z1168,Z5992,Z1168,Z1168⟩,⟨(R u106 Z2116 106),Z6642,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3257 127),Z7140,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4858 u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1390 u92 92),Z6118,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,Z6763,Z2318,Z2318⟩,⟨Z3557,Z7242,Z3557,Z3557⟩⟩,⟨⟨Z722,(R Z5227 u90 90),Z722,Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6264,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6906,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3759,Z7443,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4270 u86 86),Z7700,(R u1 Z104 1)⟩,⟨(R u24 Z977 24),(R Z5536 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z6555,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z3071,Z7042,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4716,Z7812,(R u79 Z344 79)⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨(R u106 Z2174 106),Z6679,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7162,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5083 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u102 Z2376 102),(R Z6828 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3616,Z7262,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),Z5303,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6310,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2669 u56 56),Z6937,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3848,Z7480,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4338,Z7737,(R u76 Z178 76)⟩,⟨(R (R Z1017 u88 88) u92 92),Z5645,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2002,Z6588,Z2002,Z2002⟩,⟨(R Z3119 u92 92),Z7075,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z397,(R Z4784 u86 86),Z7841,Z397⟩,⟨Z1290,Z6059,Z1290,Z1290⟩,⟨Z2191,Z6721,Z2191,Z2191⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z645 79),(R Z5147 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R Z6188 u92 92),Z1499,Z1499⟩,⟨Z2465,Z6856,Z2465,Z2465⟩,⟨Z3665,Z7284,Z3665,Z3665⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5338 u86 86) u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,Z6423,Z1791,Z1791⟩,⟨(R u127 Z2852 127),(R Z6978 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3880,Z7604,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7633 u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),Z6438,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6985,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4356,Z7743,(R u1 Z200 1)⟩,⟨Z1023,(R Z5752 u126 126),Z1023,Z1023⟩,⟨Z2029,Z6599,Z2029,Z2029⟩,⟨Z3124,Z7098,Z3124,Z3124⟩⟩,⟨⟨(R Z404 u88 88),(R Z4793 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1295,Z6068,Z1295,Z1295⟩,⟨Z2212,Z6726,Z2212,Z2212⟩,⟨Z3417,Z7196,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z657 79),Z5179,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,Z6196,Z1504,Z1504⟩,⟨Z2495,Z6864,Z2495,Z2495⟩,⟨Z3682,Z7302,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R Z7655 u92 92),(R u65 Z32 65)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R Z5406 u86 86),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨(R u36 Z1832 36),(R Z6483 u92 92),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2956 113),Z7005,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4464,Z7771,(R Z269 u38 38)⟩,⟨Z1082,Z5959,Z1082,Z1082⟩,⟨Z2083,Z6628,Z2083,Z2083⟩,⟨(R u63 Z3233 63),Z7127,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4818 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z6092,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6749,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3500,(R Z7230 u92 92),Z3500,Z3500⟩⟩,⟨⟨Z695,(R Z5206 u86 86),Z695,Z695⟩,⟨Z1526,Z6231,Z1526,Z1526⟩,⟨(R u113 Z2537 113),Z6893,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3733,Z7383,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4200 u90 90),(R Z7678 u92 92),(R u65 Z65 65)⟩,⟨Z964,Z5458,Z964,Z964⟩,⟨(R u102 Z1901 102),Z6540,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z3037 63),Z7026,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4636,Z7795,(R u15 Z315 15)⟩,⟨(R Z1180 u88 88),Z6003,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2163 106),Z6654,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u127 Z3263 127),Z7146,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z512,Z4894,Z512,Z512⟩,⟨Z1398,Z6130,Z1398,Z1398⟩,⟨Z2344,Z6784,Z2344,Z2344⟩,⟨Z3579,Z7248,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z741 15),Z5236,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z6274,Z1606,Z1606⟩,⟨(R u113 Z2623 113),Z6911,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3764,Z7449,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4298 u86 86),Z7714,(R u65 Z118 65)⟩,⟨Z984,(R Z5561 u90 90),Z984,Z984⟩,⟨(R u118 (R u102 Z1967 102) 118),Z6566,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z3087,Z7047,Z3087,Z3087⟩⟩,⟨⟨(R u24 Z365 24),Z4757,Z7820,(R u24 Z365 24)⟩,⟨Z1261,Z6036,Z1261,Z1261⟩,⟨(R u106 Z2179 106),Z6691,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3320,Z7171,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z606 76),Z5100,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1479,Z6158,Z1479,Z1479⟩,⟨(R u102 Z2389 102),Z6839,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3635,Z7269,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),(R Z5319 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6332,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2712 49),Z6960,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3861,(R Z7572 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R Z7639 u92 92),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5367 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1820 36),(R Z6454 u92 92),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2917 49),Z6989,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4372 u90 90),Z7751,(R u65 Z221 65)⟩,⟨Z1046,Z5830,Z1046,Z1046⟩,⟨Z2039,Z6604,Z2039,Z2039⟩,⟨(R u127 Z3163 127),Z7106,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4798 u86 86) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,Z6075,Z1299,Z1299⟩,⟨Z2236,Z6731,Z2236,Z2236⟩,⟨Z3456,(R Z7215 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z669,Z5188,Z669,Z669⟩,⟨Z1509,Z6204,Z1509,Z1509⟩,⟨Z2504,Z6870,Z2504,Z2504⟩,⟨Z3690,(R Z7336 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4136 u90 90),(R Z7660 u92 92),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5411 u86 86) u126 126),Z917,Z917⟩,⟨(R u36 Z1836 36),Z6494,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2966,Z7010,Z2966,Z2966⟩⟩,⟨⟨(R Z273 u38 38),Z4500,Z7777,(R Z273 u38 38)⟩,⟨Z1093,Z5964,Z1093,Z1093⟩,⟨(R Z2105 u42 42),Z6632,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4836,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1350,Z6102,Z1350,Z1350⟩,⟨(R u106 Z2280 106),Z6755,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3519,(R Z7234 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z711,Z5214,Z711,Z711⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6246 u92 92),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2543 49),Z6897,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3742,(R Z7425 u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R Z7684 u92 92),(R u65 Z71 65)⟩,⟨Z969,Z5495,Z969,Z969⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6546,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u127 Z3051 127),Z7031,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4680,Z7802,(R u79 Z328 79)⟩,⟨(R u24 Z1187 24),Z6013,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u106 Z2167 106),Z6660,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3268 63),Z7151,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5062,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1405,Z6137,Z1405,Z1405⟩,⟨Z2351,Z6790,Z2351,Z2351⟩,⟨Z3589,Z7253,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z745 79),Z5262,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z6280,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6916,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3793,Z7458,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4314 u90 90),Z7724,(R u65 Z129 65)⟩,⟨(R u24 Z988 24),(R (R Z5580 u90 90) u126 126),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1972 102),Z6574,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3096,Z7052,Z3096,Z3096⟩⟩,⟨⟨(R u24 Z372 24),(R Z4770 u90 90),Z7826,(R u24 Z372 24)⟩,⟨Z1280,Z6043,Z1280,Z1280⟩,⟨(R u106 Z2183 106),Z6707,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3326,Z7181,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5111 u90 90),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6845,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3642,Z7275,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5326 u86 86) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z6404 u92 92),Z1765,Z1765⟩,⟨Z2806,(R Z6971 u92 92),Z2806,Z2806⟩,⟨Z3868,Z7584,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R Z7645 u92 92),(R u65 Z24 65)⟩,⟨Z864,(R (R Z5372 u86 86) u126 126),Z864,Z864⟩,⟨(R u36 Z1824 36),(R Z6460 u92 92),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2932 49),Z6995,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4400 u90 90),Z7758,(R u65 Z232 65)⟩,⟨(R (R Z1071 u86 86) u117 117),Z5855,(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6611,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3189,(R Z7110 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u1 Z426 1),Z4805,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1303,Z6080,Z1303,Z1303⟩,⟨Z2241,Z6739,Z2241,Z2241⟩,⟨Z3467,Z7220,Z3467,Z3467⟩⟩,⟨⟨Z681,(R (R Z5194 u86 86) u90 90),Z681,Z681⟩,⟨Z1513,Z6212,Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z6878,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3703,Z7344,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4169,(R Z7667 u92 92),(R u1 Z41 1)⟩,⟨Z940,(R Z5418 u90 90),Z940,Z940⟩,⟨(R u36 Z1844 36),Z6514,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2989 u42 42),Z7016,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z284,Z4536,Z7782,Z284⟩,⟨(R u24 Z1136 24),(R Z5984 u92 92),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u106 Z2112 106),Z6638,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3253 127),Z7137,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4854,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1381,Z6108,Z1381,Z1381⟩,⟨Z2295,Z6759,Z2295,Z2295⟩,⟨Z3525,Z7239,Z3525,Z3525⟩⟩,⟨⟨Z719,(R Z5221 u126 126),Z719,Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6255,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),Z6902,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3749,Z7437,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4254 u86 86),Z7694,(R u1 Z92 1)⟩,⟨Z974,(R Z5521 u90 90),Z974,Z974⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6551,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u127 Z3062 127),Z7038,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4696,Z7807,(R u79 Z340 79)⟩,⟨(R u24 Z1194 24),Z6020,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2171 106),Z6674,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7155,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5075 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1416,Z6143,Z1416,Z1416⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6824 u92 92),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3602,Z7259,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z749 79),(R Z5267 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1659,(R Z6302 u92 92),Z1659,Z1659⟩,⟨Z2647,(R Z6934 u92 92),Z2647,Z2647⟩,⟨Z3830,Z7474,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4322,Z7733,(R u36 Z160 36)⟩,⟨Z1000,Z5606,Z1000,Z1000⟩,⟨Z1981,Z6582,Z1981,Z1981⟩,⟨Z3111,Z7067,Z3111,Z3111⟩⟩,⟨⟨Z386,Z4780,Z7834,Z386⟩,⟨(R Z1286 u90 90),(R Z6054 u92 92),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2187 106),Z6716,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3372,Z7185,Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z5137 u126 126),Z618,Z618⟩,⟨Z1495,Z6182,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6852,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3656,Z7280,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5332 u86 86) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1774 36),Z6414,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6975 u92 92),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3876,Z7592,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R Z7649 u92 92),(R u65 Z28 65)⟩,⟨Z886,(R Z5395 u86 86),Z886,Z886⟩,⟨(R u36 Z1828 36),(R Z6472 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2947 113),Z7001,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4426,Z7763,(R u65 Z239 65)⟩,⟨(R u24 Z1077 24),Z5864,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6618,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3200,(R Z7117 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z441 65),Z4811,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,Z6087,Z1307,Z1307⟩,⟨(R u36 Z2250 36),Z6744,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3493,Z7226,Z3493,Z3493⟩⟩,⟨⟨Z689,(R Z5200 u86 86),Z689,Z689⟩,⟨Z1517,Z6222,Z1517,Z1517⟩,⟨(R u49 Z2524 49),Z6886,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3719,Z7372,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4190 u86 86),(R Z7672 u92 92),(R u1 Z45 1)⟩,⟨Z950,(R (R Z5430 u90 90) u126 126),Z950,Z950⟩,⟨(R Z1894 u38 38),Z6535,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z7021,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4550 u126 126),Z7788,(R Z294 u86 86)⟩,⟨Z1171,Z5994,Z1171,Z1171⟩,⟨(R u106 Z2119 106),Z6643,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3258 127),Z7141,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4877,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1392 u92 92),Z6120,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2319,(R Z6767 u92 92),Z2319,Z2319⟩,⟨Z3561,Z7243,Z3561,Z3561⟩⟩,⟨⟨Z723,(R Z5229 u90 90),Z723,Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6267,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z6907,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3760,Z7444,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z113,(R Z4272 u86 86),Z7701,Z113⟩,⟨Z979,(R Z5538 u90 90),Z979,Z979⟩,⟨(R u102 Z1963 102),Z6556,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3075,Z7043,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z346 79),(R Z4720 u126 126),Z7814,(R u79 Z346 79)⟩,⟨Z1236,Z6031,Z1236,Z1236⟩,⟨(R u106 Z2175 106),Z6680,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7163,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5084 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1452,Z6150,Z1452,Z1452⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6829,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3618,Z7264,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5313 u86 86) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6312,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2678 120),Z6939,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3849,(R Z7567 u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4346,Z7738,(R u76 Z181 76)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5662 u126 126),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2024,Z6590,Z2024,Z2024⟩,⟨(R Z3120 u92 92),Z7076,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4785 u86 86) u90 90),Z7843,(R Z400 u88 88)⟩,⟨Z1291,Z6062,Z1291,Z1291⟩,⟨Z2192,Z6722,Z2192,Z2192⟩,⟨Z3380,Z7192,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z646 79),Z5167,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,Z6190,Z1500,Z1500⟩,⟨Z2475,Z6857,Z2475,Z2475⟩,⟨Z3666,Z7286,Z3666,Z3666⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z5339 u86 86) u90 90) u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1808,Z6428,Z1808,Z1808⟩,⟨(R u120 (R u118 Z2886 118) 120),(R Z6981 u92 92),(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩,⟨Z3881,Z7613,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27780 ok27780)
