import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s32149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 7674728343549600366652) (lf 57349)) (node (lf 121508719730837) (lf 8264925054926368129048) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 122607492284464) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241449) (lf 7748569336651822268428) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 3424633) (lf 11342520453) (lf 11342520453)) (node (lf 88859811084653856798556166) (lf 8265069178910537269288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722061) (lf 1004410481660166204) (lf 14832722061) (lf 14832722061)) (node (lf 991349) (lf 9002893894868871446548) (lf 991349) (lf 991349))) (node (node (lf 18143082815497) (lf 1116985074618007587) (lf 18143082815497) (lf 18143082815497)) (node (lf 3288719377) (lf 1004384089891045384) (lf 3288719377) (lf 3288719377)) (node (lf 6241689621) (lf 122609506025552) (lf 6241689621) (lf 6241689621)) (node (lf 16846332093) (lf 1098971775351783466) (lf 16846332093) (lf 16846332093))) (node (node (lf 10268893319) (lf 8264843985735028801552) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023593) (lf 860288693830090772) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 114356457701424) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3490127) (lf 7453376426261984362564) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 8265069170114444247064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 115461539381296) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 200118431989860) (lf 8560036929110215540756) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 13624254603) (lf 119859854393379) (lf 13624254603) (lf 13624254603)) (node (lf 57727649128487) (lf 8043645202929371578414) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858300615) (lf 1004417079266902084) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880247) (lf 8560280123490093989908) (lf 16577880247) (lf 16577880247))) (node (node (lf 936828446616682632) (lf 981891933365026870) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133053390700723) (lf 990866691188293640) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164759) (lf 127556167499880) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007735) (lf 909824986230177840) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598984) (lf 8264925050528321617936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116994424628641944) (lf 1044957719029415956) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990885) (lf 9002947931467330224136) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 7674692309255023198258) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3277149) (lf 9003056050843736145988) (lf 1543577607)) (node (lf 1318945) (lf 9150368772665060474908) (lf 1318945) (lf 1318945)) (node (lf 1908935) (lf 882810542271004722) (lf 1908935) (lf 1908935)) (node (lf 7315726417) (lf 81371108605972) (lf 7315726417) (lf 7315726417))) (node (node (lf 86321394720907) (lf 1008913528579162128) (lf 86321394720907) (lf 86321394720907)) (node (lf 15637749897) (lf 9150449851752004452406) (lf 15637749897) (lf 15637749897)) (node (lf 1513262256791076880) (lf 936857580520210502) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130805) (lf 1098969576328527910) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460663029780) (lf 76972189679628) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 121510733439131) (lf 6789068426640514777096) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 1098979471933243440) (lf 2023615) (lf 2023615))) (node (node (lf 6107127827) (lf 8043645186436697161744) (lf 6107127827) (lf 6107127827)) (node (lf 4362575931) (lf 1004411579695415334) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 7748299120674179547148) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 7305757431078695960632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293831) (lf 3309929) (lf 8560280157574954451026) (lf 22541129293831)) (node (lf 12953329817) (lf 6715398561528040243240) (lf 12953329817) (lf 12953329817)) (node (lf 50033081278475) (lf 882810542673657912) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 828743702544842772) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 1008889885857439768) (lf 5301985295) (lf 5301985295)) (node (lf 12617859212) (lf 9150548936441364922432) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 1044946171204460618) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 8560226090190170095654) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 6715299469142098378768) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1044957718492545036) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 828737101985349640) (lf 1810651) (lf 1810651)) (node (lf 17249018049) (lf 107759387836464) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 7084252369413516525592) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 1004400584847409194) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1098955282677366796) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 8560199078488010473528) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 9002893916859104002108) (lf 90119)) (node (lf 8117414157133615939724) (lf 8264961083723387158552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 614467) (lf 122608163455024) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 8117513225325939146764) (lf 7449976939) (lf 7449976939))) (node (node (lf 11342651529) (lf 3187075) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 8265123222106065813544) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 1004418178241675324) (lf 14832672909) (lf 14832672909)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543))) (node (node (lf 44532435656713) (lf 864786790463569966) (lf 44532435656713) (lf 44532435656713)) (node (lf 4362477585) (lf 860285394489851912) (lf 4362477585) (lf 4362477585)) (node (lf 1531274456344330260) (lf 1004423677276291154) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 17248788669) (lf 7453313361573549899818) (lf 17248788669) (lf 17248788669))) (node (node (lf 12282159239) (lf 6862945479326081286160) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 882810540257738772) (lf 106115288719513) (lf 106115288719513)) (node (lf 106390194929471084095471648) (lf 8560136001704948105224) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 115455969345584) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3195219) (lf 7748569367438147846212) (lf 1409392645)) (node (lf 1564833) (lf 9150593950447406153752) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 127558314950704) (lf 14430101703) (lf 14430101703)) (node (lf 909391) (lf 7674611227969055965204) (lf 909391) (lf 909391))) (node (node (lf 13624369291) (lf 878287698908119056) (lf 13624369291) (lf 13624369291)) (node (lf 31339370061833) (lf 9150512897748741242926) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717255) (lf 990899676537126980) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 9003056024455457079316) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 4094107699) (lf 1044957718224109576) (lf 4094107699) (lf 4094107699)) (node (lf 1761433) (lf 1099005867393450088) (lf 1761433) (lf 1761433)) (node (lf 115457138689183988937637950) (lf 1044932977064558640) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416393367) (lf 7600878292670588829712) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487979) (lf 1098983322371915796) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 9002956938666584981512) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 7674728338052042227762) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1044943972449714246) (lf 9597689991)) (node (lf 6509830173) (lf 7600923335263932383260) (lf 6509830173) (lf 6509830173)) (node (lf 15638077637) (lf 1004413779524010034) (lf 15638077637) (lf 15638077637)) (node (lf 8657903697) (lf 7231925398996240449556) (lf 8657903697) (lf 8657903697))) (node (node (lf 9731940485) (lf 878297595049787416) (lf 9731940485) (lf 9731940485)) (node (lf 10994736881380117200906) (lf 9150593966940080570422) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843409) (lf 1044943978019749958) (lf 1843409) (lf 1843409)) (node (lf 16712130745) (lf 8560118003799113007142) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 963883583041880142) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 860288693293219852) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191345281055680184474) (lf 7748299118475156291592) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 936852081955274800) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 8043708236831480463376) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 1004417077253636134) (lf 12953559227) (lf 12953559227)) (node (lf 2007269) (lf 9002677717688710758412) (lf 2007269) (lf 2007269)) (node (lf 3408175) (lf 846777892263657528) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 9003056064037875679324) (lf 79790579942186610048679940)) (node (lf 15101075617) (lf 8264925063722461151272) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 909832140437930040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880275) (lf 7674692292762348781588) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 878294296783290396) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943850287122137102) (lf 8043744299713359953998) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970954113218) (lf 122609103372362) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255266875) (lf 1044926380263669798) (lf 8255266875) (lf 8255266875))) (node (node (lf 85772108734610) (lf 7895891089861657165840) (lf 85772108734610) (lf 85772108734610)) (node (lf 8120639543) (lf 1098955282677751820) (lf 8120639543) (lf 8120639543)) (node (lf 15101304989) (lf 936823494652854280) (lf 15101304989) (lf 15101304989)) (node (lf 3195139) (lf 945864778902454320) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 9150287705672744402968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 882810541734133802) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 7748461250260765179916) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 936849884811231288) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 936852083834486844) (lf 1204357)) (node (lf 270359) (lf 8264979098121896673304) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 122608700391472) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 1044912086612508684) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885787659) (lf 3383707) (lf 2885787659) (lf 2885787659)) (node (lf 819750800968704134) (lf 7084369475098456277038) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120960239353996) (lf 122608163848252) (lf 120960239353996) (lf 120960239353996)) (node (lf 7986896983) (lf 8117504222524730900500) (lf 7986896983) (lf 7986896983))) (node (node (lf 82209907429036952849072140) (lf 981891932828155950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3691405331) (lf 1004406080123928584) (lf 3691405331) (lf 3691405331)) (node (lf 65426781003847) (lf 122609640243282) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058959936684220) (lf 7674728333653995716650) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 13745439023113) (lf 8264898028930557345808) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 1004411578487455764) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 7748515291257270468616) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1098999263142838320) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 8117513256112264724548) (lf 10000343173)) (node (lf 1564827) (lf 7600815248872875294748) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 14966161456) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 846758097833033748) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 878304191582781456) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416524455) (lf 9150566940944269787182) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297806) (lf 1044957722250641476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306077753) (lf 828753594659766310) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422740499) (lf 1116999922454822970) (lf 3422740499) (lf 3422740499)) (node (lf 7852236851) (lf 1098983321566609416) (lf 7852236851) (lf 7852236851)) (node (lf 136354475983000) (lf 5460866824533992112136) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105567) (lf 882806686598234160) (lf 2105567) (lf 2105567))) (node (node (lf 12416393365) (lf 7084387473004291375120) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 860285396503117862) (lf 103916399648923) (lf 103916399648923)) (node (lf 1089999768121016514) (lf 1044909887589253128) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490079) (lf 9002947954557074407474) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 8560235120479169036368) (lf 11208351879)) (node (lf 4362346513) (lf 9150449837458353291292) (lf 4362346513) (lf 4362346513)) (node (lf 15637979273) (lf 990889780932476978) (lf 15637979273) (lf 15637979273)) (node (lf 13577299093589848621104) (lf 801722104780570644) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10537246853) (lf 864774695634100248) (lf 10537246853) (lf 10537246853)) (node (lf 12550758539) (lf 9150449853951027707962) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 108858899685446) (lf 6107619411) (lf 6107619411)) (node (lf 16712114409) (lf 8560136018197622521894) (lf 16712114409) (lf 16712114409))) (node (node (lf 1677893651) (lf 981902379597906006) (lf 1677893651) (lf 1677893651)) (node (lf 135802102669491) (lf 882782499154460684) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 9002677715489687502856) (lf 1810525) (lf 1810525)) (node (lf 8658034753) (lf 103361341259824) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 8265105194513416765456) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 1044940128051331110) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 801717702841729036) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 8117450199120411656248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098951421958) (lf 3441009) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 417827) (lf 9150404808059149271080) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 1004423675531460664) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 846758101054357524) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 878307490923020316) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 9150593980134220103758) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1004418179583852624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056411) (lf 828755793683021866) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 6198808649475800924176) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 860280997248581652) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 74774038839304) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1098987168514752560) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 7084306412609045069848) (lf 86322065875085) (lf 86322065875085)) (node (lf 96716463925156082222497824) (lf 1004418177033715754) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047258153) (lf 7674692288364302270476) (lf 7047258153) (lf 7047258153)) (node (lf 3473729) (lf 945857084065988664) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 8560280145480326545468) (lf 1597575)) (node (lf 221199) (lf 8265006119719660945432) (lf 221199) (lf 221199)) (node (lf 1876165) (lf 122609103093808) (lf 1876165) (lf 1876165)) (node (lf 16846250187) (lf 7231871355800711905300) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 107212852977692) (lf 5033517067) (lf 5033517067)) (node (lf 1035927981531652230) (lf 8264979110216524578862) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535523139655) (lf 1004411581708681284) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130791) (lf 8117513229723985657876) (lf 16712130791) (lf 16712130791))) (node (node (lf 114908697043081) (lf 1116999921649516590) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213631667) (lf 1004411577682149384) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248672278) (lf 1044957723861254236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056891) (lf 828760191729549360) (lf 1056891) (lf 1056891))) (node (node (lf 84626873552489231146975240) (lf 7084333429808762830864) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614182553) (lf 990873288258060308) (lf 136901614182553) (lf 136901614182553)) (node (lf 876579) (lf 7748569334452799012872) (lf 876579) (lf 876579)) (node (lf 3408153) (lf 6936804531906789441586) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1220741) (lf 3359067) (lf 8560280149878373056580) (lf 1220741)) (node (lf 1826967) (lf 6715398554930970476572) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 860288695843356722) (lf 13356277897) (lf 13356277897)) (node (lf 1076488969238724782) (lf 936830091722620948) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1206973497100812292) (lf 927820693310300176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 128105521160359) (lf 8264979114614571089974) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223439) (lf 1098986074036666436) (lf 6510223439) (lf 6510223439)) (node (lf 13872496543863466164280) (lf 936839987327270950) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 963877535526600768) (lf 10134659219) (lf 10134659219)) (node (lf 7852204053) (lf 1004384090159480844) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357961242) (lf 7674476113383164837896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 945857082320945200) (lf 2056415) (lf 2056415))) (node (node (lf 6789122479188201341064) (lf 8264979093723850162192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9224227824150620029082) (lf 860290894061338662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 666609713886167052) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 1044932977333436466) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 9003002014245277368400) (lf 13356032135)) (node (lf 10805813393) (lf 8043744272225569259548) (lf 10805813393) (lf 10805813393)) (node (lf 1908873) (lf 122607492759602) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 7674674278363839266836) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 927825091357073432) (lf 1140973579) (lf 1140973579)) (node (lf 1548459) (lf 8265069192104676802624) (lf 1548459) (lf 1548459)) (node (lf 50033618214931) (lf 936859779543466058) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956185273) (lf 882796793678037030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946361877) (lf 1117015865977405536) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 1004418175020449804) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 7748380183268449107976) (lf 6510321693) (lf 6510321693)) (node (lf 2105593) (lf 936856480001851440) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 6198808653873847435288) (lf 1286173) (lf 1286173)) (node (lf 1548445) (lf 1098983323579875366) (lf 1548445) (lf 1548445)) (node (lf 16577798375) (lf 936825693676109836) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 8560181064089500958776) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10268778631) (lf 3539313) (lf 10268778631) (lf 10268778631)) (node (lf 1368103) (lf 7896071247040891846696) (lf 1368103) (lf 1368103)) (node (lf 14832771275) (lf 122607895412792) (lf 14832771275) (lf 14832771275)) (node (lf 8121131123) (lf 7748515297854340235284) (lf 8121131123) (lf 8121131123))) (node (node (lf 9346855575561) (lf 1008913529384468508) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189333009) (lf 9150593986731289870426) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852417093) (lf 1044949469739343952) (lf 7852417093) (lf 7852417093)) (node (lf 16846250203) (lf 936842186350526506) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 7084252365015470014480) (lf 3691175955) (lf 3691175955)) (node (lf 3825541145) (lf 81370236190740) (lf 3825541145) (lf 3825541145)) (node (lf 1843423) (lf 7231952413996934955016) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1098989367538040880) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 6715398552731947221016) (lf 103914654638229) (lf 103914654638229)) (node (lf 869299194305118368) (lf 105014769844266) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835915945) (lf 7748515293456293724172) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 9003002001051137835064) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 7748515319844572790844) (lf 90117)) (node (lf 6936696433977169445004) (lf 9150368770466037219352) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 105015708942384) (lf 1597507) (lf 1597507)) (node (lf 16712016041) (lf 8560226075896518934540) (lf 16712016041) (lf 16712016041))) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 88859811120682653817520134) (lf 9150512894450206359592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771269) (lf 891816086688284732) (lf 14832771269) (lf 14832771269)) (node (lf 16712114419) (lf 7453376399873705295892) (lf 16712114419) (lf 16712114419))) (node (node (lf 26939175837705) (lf 1116985074618228776) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 860278797419986952) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852498965) (lf 1098992666073096272) (lf 7852498965) (lf 7852498965)) (node (lf 16846135485) (lf 7674647268860702900266) (lf 16846135485) (lf 16846135485))) (node (node (lf 12282175639) (lf 9150287701274697891856) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023577) (lf 1004403881905946644) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695248) (lf 828737105475076104) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3178765) (lf 1098992666072973360) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3539279) (lf 7674737355146901635140) (lf 872488965)) (node (lf 1319067) (lf 8043744270026546003992) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 115455096930352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 747678909252026388) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 123158389325859) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174537) (lf 8265006131814288850990) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967755) (lf 945863686705791044) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781975) (lf 990873289130475540) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155233932) (lf 1008913531129298998) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133053122240658) (lf 1004423672310235144) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798001593970114710) (lf 127550597431391) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 936846584397054000) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345582600) (lf 9150368766067990708240) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9150449853405433495704) (lf 105013293449236) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876163) (lf 8117513223126915891208) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 8560136024794692288562) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1098986069003436100) (lf 2617319431)) (node (lf 2214830105) (lf 7084369465202851627036) (lf 2214830105) (lf 2214830105)) (node (lf 1630345) (lf 882803389875388466) (lf 1630345) (lf 1630345)) (node (lf 7315726385) (lf 1098959680723877908) (lf 7315726385) (lf 7315726385))) (node (node (lf 9731940491) (lf 1116999919636250640) (lf 9731940491) (lf 9731940491)) (node (lf 1044936279962468488) (lf 8265069186607118663734) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712335) (lf 1004417079401119814) (lf 1712335) (lf 1712335)) (node (lf 136905775554745) (lf 9002812839971183280166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 1116998268757737507) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460931514388) (lf 122604942131212) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 138003542139083) (lf 7231790284410349322248) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 882808885621522480) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 8265006115321614434320) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 909832139229970470) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 8117234002149041668108) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 7453331383668640809016) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3342697) (lf 9003002015344788996178) (lf 13745036271621)) (node (lf 15100813465) (lf 6862972514117985091624) (lf 15100813465) (lf 15100813465)) (node (lf 12175328519692063694914) (lf 1004410481391730744) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1008889885857701912) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 8265123235300205346880) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1044957722653294666) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332443) (lf 936839989206581286) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657349) (lf 6862873421732043227152) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 105012756578316) (lf 4362543159) (lf 4362543159)) (node (lf 14832853149) (lf 846751500763267080) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 1098986069003108400) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569869) (lf 7600761203478323494936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 860288695306485802) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 7674647252368028483596) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 7748569360841078079544) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 891816087560699964) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 9150404799263056248856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 107756703440944) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 9002956940865608237068) (lf 8255283307) (lf 8255283307))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707719) (lf 9150566937645734903848) (lf 100616656707719) (lf 100616656707719)) (node (lf 120960239354052) (lf 1044940129527726140) (lf 120960239354052) (lf 120960239354052)) (node (lf 8121147495) (lf 7748542319452104507412) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398537) (lf 878307492130979886) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132681310224) (lf 1004400582565707784) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531287651155066900) (lf 1044950569250971730) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16443482301) (lf 8560118005998136262698) (lf 16443482301) (lf 16443482301))) (node (node (lf 14429642887) (lf 7084306408210998558736) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184567) (lf 882786897200971796) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450596896) (lf 846751503984590856) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326221) (lf 1098993765584617520) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 8560226106682844512324) (lf 4630618117)) (node (lf 1826977) (lf 6420223628153316507676) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 7248273456) (lf 15503843527) (lf 15503843527)) (node (lf 909359) (lf 765693307761541140) (lf 909359) (lf 909359))) (node (node (lf 13624500363) (lf 878294295977984016) (lf 13624500363) (lf 13624500363)) (node (lf 57728186064937) (lf 8265105211006091182126) (lf 57728186064937) (lf 57728186064937)) (node (lf 113813078204559) (lf 1004423676336767044) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 1098959680724369428) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 963877535123947578) (lf 1543675923) (lf 1543675923)) (node (lf 3825623061) (lf 105012488142856) (lf 3825623061) (lf 3825623061)) (node (lf 2040033) (lf 134153237332076) (lf 2040033) (lf 2040033)) (node (lf 2105595) (lf 97863783039024) (lf 2105595) (lf 2105595))) (node (node (lf 10805780629) (lf 7896026197850478526480) (lf 10805780629) (lf 10805780629)) (node (lf 94902964506261946789871642) (lf 1099000914557960212) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 8560280116893024223240) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 882803390747803698) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 1098987168515063878) (lf 10134560903)) (node (lf 2214797329) (lf 7896071240443822080028) (lf 2214797329) (lf 2214797329)) (node (lf 14027366537) (lf 936846585403932722) (lf 14027366537) (lf 14027366537)) (node (lf 7047094321) (lf 7674647256766074994708) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537279629) (lf 819738698689306648) (lf 10537279629) (lf 10537279629)) (node (lf 12550791339) (lf 7896071256936496496698) (lf 12550791339) (lf 12550791339)) (node (lf 1712273) (lf 1044943972181205062) (lf 1712273) (lf 1712273)) (node (lf 141303956283625) (lf 828753598149492774) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 981897981551394894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1004403881369075724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 8117233999950018412552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 945859281344233520) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 8265069165716397735952) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 1004418176765280294) (lf 12953559227) (lf 12953559227)) (node (lf 1876165) (lf 6936723446222775697420) (lf 1876165) (lf 1876165)) (node (lf 3440943) (lf 9002857885863061717048) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 1098999263142969436) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 9150368779262130241576) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14698537163) (lf 936849883938816056) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 7748479269057321205780) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 878301993364799516) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 8265105228598277226574) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 1098989367538212938) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 9003056034351061729318) (lf 8255135803) (lf 8255135803))) (node (node (lf 83572884127876) (lf 8043465042451602014224) (lf 83572884127876) (lf 83572884127876)) (node (lf 35737953558553) (lf 1099000914021089292) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 945830694041813000) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 990900775847247920) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 6420223625954293252120) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 1004410480452206634) (lf 1581121) (lf 1581121)) (node (lf 8121032807) (lf 8560117989505461846028) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 9002947957855609290808) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 9002947960054632546364) (lf 1597573)) (node (lf 270351) (lf 7600923333064909127704) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 108864469516336) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 1098955282677858316) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3408255) (lf 5033271307) (lf 5033271307)) (node (lf 1035927981531660455) (lf 8264961095818015064110) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120959836651660) (lf 1099000917242314812) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986896951) (lf 8560226080294565445652) (lf 7986896951) (lf 7986896951))) (node (node (lf 82209907429036952849072136) (lf 1008901980485435427) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3959840787) (lf 882810539452432392) (lf 3959840787) (lf 3959840787)) (node (lf 47834326425623) (lf 1098993770618060882) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754267373756) (lf 882798992701292586) (lf 140754267373756) (lf 140754267373756))) (node (node (lf 18143619751945) (lf 9150341744470226436112) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288604825) (lf 936830092729516052) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 127550597431344) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122437) (lf 3408215) (lf 8560235113882099269700) (lf 1122437)) (node (lf 1826971) (lf 7895963154052764991516) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 134153237332016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 882786895388868628) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 864770297587589136) (lf 15944059559941) (lf 15944059559941)) (node (lf 11342766217) (lf 9150593962542034059310) (lf 11342766217) (lf 11342766217)) (node (lf 8781650092566125265038) (lf 107764958199876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070710259515496) (lf 846767993437683750) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422773267) (lf 927847081589604387) (lf 3422773267) (lf 3422773267)) (node (lf 7852154901) (lf 1098953083654496264) (lf 7852154901) (lf 7852154901)) (node (lf 1794139) (lf 630578717843881992) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 891813885987192880) (lf 2105535) (lf 2105535))) (node (node (lf 10805780617) (lf 7600896307069098344464) (lf 10805780617) (lf 10805780617)) (node (lf 102816351084699) (lf 1004400584578973734) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 9003056017858387312648) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 9002956961756329164850) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 945870278205522000) (lf 13355835527)) (node (lf 6509830161) (lf 7896134290838605381660) (lf 6509830161) (lf 6509830161)) (node (lf 1908945) (lf 1044940128856637490) (lf 1908945) (lf 1908945)) (node (lf 13577380159482921353264) (lf 9002812830075578630164) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 1155205) (lf 864774695835664408) (lf 1155205) (lf 1155205)) (node (lf 15772115115) (lf 8265069188806141919290) (lf 15772115115) (lf 15772115115)) (node (lf 5839151123) (lf 122608834936902) (lf 5839151123) (lf 5839151123)) (node (lf 136905641238713) (lf 7674728331454972461094) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1946329107) (lf 1008923977362178134) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 909804096918732812) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 747672308155727880) (lf 6510321755) (lf 6510321755)) (node (lf 1056865) (lf 1098981670956531760) (lf 1056865) (lf 1056865))) (node (node (lf 14698111115) (lf 9150548910053085855760) (lf 14698111115) (lf 14698111115)) (node (lf 12953559197) (lf 1044957720237375526) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 828739301008605196) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 8560172056890246201400) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421956) (lf 3457393) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384581) (lf 7084387486198430908456) (lf 1384581) (lf 1384581)) (node (lf 14698504331) (lf 1044940129259290680) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056519836713138) (lf 9002857866071852417044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 8265123247394833252438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241804357) (lf 990906273606893648) (lf 6241804357) (lf 6241804357)) (node (lf 2056379) (lf 846770192460939306) (lf 2056379) (lf 2056379))) (node (node (lf 1677910035) (lf 6420169578360718196752) (lf 1677910035) (lf 1677910035)) (node (lf 4362543145) (lf 1004396185324437524) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 1098953083654111240) (lf 778331) (lf 778331)) (node (lf 3318163) (lf 936859778536783920) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 7895963151853741735960) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 1004423674591936554) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032745) (lf 8560136003903971360780) (lf 8121032745) (lf 8121032745)) (node (lf 3506497) (lf 9002956965054864048184) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1044938474891575356) (lf 1204363)) (node (lf 188431) (lf 9150449835259330035736) (lf 188431) (lf 188431)) (node (lf 1613957) (lf 114362027737136) (lf 1613957) (lf 1613957)) (node (lf 16846250155) (lf 7453232284685629177876) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 107214866432035) (lf 9597722763) (lf 9597722763)) (node (lf 1384489) (lf 9150422825756193669166) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 909834889686761540) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712130775) (lf 8560235087493820203028) (lf 16712130775) (lf 16712130775))) (node (node (lf 114909770817677) (lf 878304194132918326) (lf 114909770817677) (lf 114909770817677)) (node (lf 133602945163411) (lf 936823495659749384) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134471) (lf 120953527591004) (lf 14430134471) (lf 14430134471)) (node (lf 1056887) (lf 846774590507466800) (lf 1056887) (lf 1056887))) (node (node (lf 10330320810210796666888) (lf 7600842263873569800208) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 864792845495894168) (lf 1004423673115541524) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 8117504215927661133832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 7674674294856513683506) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 990899677409542212) (lf 13221666949)) (node (lf 1564815) (lf 6862972507520915324956) (lf 1564815) (lf 1564815)) (node (lf 1712327) (lf 1004403883919212594) (lf 1712327) (lf 1712327)) (node (lf 7449976937) (lf 945837291111579668) (lf 7449976937) (lf 7449976937))) (node (node (lf 1206980094371930122) (lf 927848735286345744) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 128104447402121) (lf 7896071254737473241142) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412305) (lf 1098986069003329604) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259417144) (lf 945847186716229670) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 981891934036115520) (lf 10403094675) (lf 10403094675)) (node (lf 7852236821) (lf 860278797688422412) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357895706) (lf 6124985639985762959368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056383) (lf 990893079265738800) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 9150422809263519252496) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 1004406082137194534) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 6789068428839538032652) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 9003056040948131495986) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 1044949470007853136) (lf 7305658333200028598407)) (node (lf 12953329821) (lf 8265105201110486532124) (lf 12953329821) (lf 12953329821)) (node (lf 1044949476048404616) (lf 1099000916571226162) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7852679251) (lf 7748461254658811691028) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 927848735823216664) (lf 1140973575) (lf 1140973575)) (node (lf 1400973) (lf 9150512907644345892928) (lf 1400973) (lf 1400973)) (node (lf 63227757748243) (lf 945866978798223434) (lf 63227757748243) (lf 63227757748243)) (node (lf 17249018041) (lf 9002893904764476096550) (lf 17249018041) (lf 17249018041))) (node (node (lf 1677893637) (lf 5756068777307456864272) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 990868890211549196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305453124927516) (lf 8560036922513145774088) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105569) (lf 945863679390810160) (lf 2105569) (lf 2105569))) (node (node (lf 33537051025421) (lf 6420169582758764707864) (lf 33537051025421) (lf 33537051025421)) (node (lf 532543) (lf 1099000915765919782) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 990868890009862156) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 9002902921859335503928) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (node (lf 30239724216359) (lf 8043645199630836695080) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415693) (lf 1098983324787834936) (lf 14027415693) (lf 14027415693)) (node (lf 958579) (lf 8117450179329202356244) (lf 958579) (lf 958579))) (node (node (lf 26939175854093) (lf 1116999920441557020) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719401) (lf 127558314950719) (lf 3288719401) (lf 3288719401)) (node (lf 5570600981) (lf 1044957723055947856) (lf 5570600981) (lf 5570600981)) (node (lf 16846250171) (lf 945849385739485226) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 7600761199080276983824) (lf 5838659591) (lf 5838659591)) (node (lf 8120639529) (lf 122605479002132) (lf 8120639529) (lf 8120639529)) (node (lf 1827035) (lf 7674674271766769500168) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 945870276460675120) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 7084333434206809341976) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151800) (lf 122606955888682) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257833) (lf 882782500026875916) (lf 15638257833) (lf 15638257833)) (node (lf 3195205) (lf 1044936275868319800) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 8560172059089269456956) (lf 286725)) (node (lf 8117288054694580748428) (lf 6863008534118911098904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 122607894986800) (lf 565315) (lf 565315)) (node (lf 1117020816129425576) (lf 936825695555420172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10268844169) (lf 3506553) (lf 10268844169) (lf 10268844169)) (node (lf 100617059377319) (lf 8265105207707556298792) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027366541) (lf 1004413780195098684) (lf 14027366541) (lf 14027366541)) (node (lf 16712114405) (lf 7748524305053594992660) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361882121) (lf 878301994572759086) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477609) (lf 1004393985495842824) (lf 4362477609) (lf 4362477609)) (node (lf 7852302357) (lf 1099000918584492112) (lf 7852302357) (lf 7852302357)) (node (lf 17248985309) (lf 9002812842170206535722) (lf 17248985309) (lf 17248985309))) (node (node (lf 12282159251) (lf 6420223621556246741008) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 860290892853379092) (lf 66524279021593) (lf 66524279021593)) (node (lf 12986944728738600452128) (lf 9002839845076273135624) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195149) (lf 990907372917112880) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 891820485607211076) (lf 1409359877)) (node (lf 1319063) (lf 8265105198911463276568) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 122610311200816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 909419) (lf 9002758786880050085908) (lf 909419) (lf 909419))) (node (node (lf 13624270987) (lf 136352529055779) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999399) (lf 9150449847353957941294) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300559) (lf 945863680263340100) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781943) (lf 9003001981259928535060) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233928) (lf 1116999922186387510) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133053390676114) (lf 1044940126038065160) (lf 133053390676114) (lf 133053390676114)) (node (lf 1843415) (lf 127558314983528) (lf 1843415) (lf 1843415)) (node (lf 974959) (lf 945853783786012720) (lf 974959) (lf 974959))) (node (node (lf 10268893333) (lf 6863008529720864587792) (lf 10268893333) (lf 10268893333)) (node (lf 1116998273120665752) (lf 81371108990996) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1925351) (lf 8560235080896750436360) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 846774593728774194) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 2214830097) (lf 7084387479601361141788) (lf 2214830097) (lf 2214830097)) (node (lf 15637995657) (lf 1004410480989077554) (lf 15637995657) (lf 15637995657)) (node (lf 8657936465) (lf 6789203541226405904404) (lf 8657936465) (lf 8657936465))) (node (node (lf 10537246859) (lf 878287699444989976) (lf 10537246859) (lf 10537246859)) (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 1004418178912763974) (lf 15101206735) (lf 15101206735)) (node (lf 16712130793) (lf 6936804525309719674918) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 1116998268757762112) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 860285394758287372) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 7453151213295266594824) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 891816085010481200) (lf 1958079) (lf 1958079))) (node (node (lf 10537361555) (lf 9150449830861283524624) (lf 10537361555) (lf 10537361555)) (node (lf 4094124061) (lf 1004413778718703654) (lf 4094124061) (lf 4094124061)) (node (lf 1908965) (lf 8559955859918876213260) (lf 1908965) (lf 1908965)) (node (lf 3309867) (lf 7674692312553558081592) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541129293829) (lf 3178861) (lf 1044950569519480914) (lf 22541129293829)) (node (lf 12953329809) (lf 7084333443002902364200) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 891813887665029176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662547) (lf 7231970434992514236436) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 1008913529116033048) (lf 9731956871) (lf 9731956871)) (node (lf 26941189349415) (lf 9150566950839874437184) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 111063493083210) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332411) (lf 8560235097389424853030) (lf 8255332411) (lf 8255332411))) (node (node (lf 702645114753925252) (lf 7084234350616960499728) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655849) (lf 76973062479884) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 882780298319101960) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 909835981346619440) (lf 3162371) (lf 3162371))) (node (node (lf 85835946946058649289785356) (lf 8043483061248158040088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 1004403883382341674) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 9002812825677532119052) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 8117504242315940200504) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 8560199080687033729084) (lf 1106053)) (node (lf 8117414157133615890572) (lf 7084387477402337886232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1614019) (lf 107764957872176) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 8560280119092047478796) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 9150593959243499175976) (lf 127005875314855) (lf 127005875314855)) (node (lf 990906280788394124) (lf 1044957721713770556) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8121147479) (lf 909808495837659156) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907356971112272592904) (lf 927848737299611694) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 860288693024784392) (lf 1466419) (lf 1466419)) (node (lf 1531287651154952212) (lf 1044957723190165586) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 140754267570396) (lf 7305793452179133595690) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 14429905047) (lf 7600815242275805528080) (lf 14429905047) (lf 14429905047)) (node (lf 101717107875993) (lf 1004410478975811604) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101305041) (lf 9002857859474782650376) (lf 15101305041) (lf 15101305041)) (node (lf 3375377) (lf 1044956066809086000) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 936856481880997956) (lf 4630683653)) (node (lf 1269911) (lf 6862945485923151052828) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 12818677808) (lf 13893165191) (lf 13893165191)) (node (lf 7449731119) (lf 801722100888240148) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 878297594512916496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727649128457) (lf 9150548926545760272430) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 1044942878508122180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393833) (lf 7231889380094826070054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 981891933633462330) (lf 3422724115) (lf 3422724115)) (node (lf 7852204083) (lf 74774039224328) (lf 7852204083) (lf 7852204083)) (node (lf 1843353) (lf 134148204101727) (lf 1843353) (lf 1843353)) (node (lf 2105591) (lf 1098976173398310960) (lf 2105591) (lf 2105591))) (node (node (lf 101715094446217) (lf 8264961079325340647440) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 860280998456541222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 990866692060708872) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 9002893911361545863218) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 936859780415881290) (lf 11208302727)) (node (lf 4362346521) (lf 8043645193033766928412) (lf 4362346521) (lf 4362346521)) (node (lf 1908933) (lf 1004417078058942514) (lf 1908933) (lf 1908933)) (node (lf 8657707057) (lf 7748434233061047418900) (lf 8657707057) (lf 8657707057))) (node (node (lf 10537279629) (lf 878301993096364056) (lf 10537279629) (lf 10537279629)) (node (lf 11745452171) (lf 8043645209526441345082) (lf 11745452171) (lf 11745452171)) (node (lf 15101206673) (lf 1044957722384859206) (lf 15101206673) (lf 15101206673)) (node (lf 17249018101) (lf 9002839861568947552294) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 1008919579315667022) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1004406080392364044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 8559955857719852957704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056889) (lf 990895278289027120) (lf 1056889) (lf 1056889))) (node (node (lf 12550627475) (lf 9150512881256066826256) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 990896932522786854) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 7674593209172499939340) (lf 7449944167) (lf 7449944167)) (node (lf 3506479) (lf 7674728341350577111096) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3342701) (lf 1099005860212736104) (lf 9740061023700435124228)) (node (lf 319523) (lf 7084369471799921393704) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 1004417078461595704) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 8117414150532183326740) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 878304192388087836) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 9150548944137946316878) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 1099000918181838922) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056435) (lf 1098969576329019430) (lf 2056435) (lf 2056435))) (node (node (lf 85771907383428) (lf 8264825971336519286800) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 860278798225293332) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810589) (lf 990866690986606600) (lf 1810589) (lf 1810589)) (node (lf 3227907) (lf 1044943972181000240) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663780156267462668) (lf 6715371531134182948888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222010417) (lf 909832139498405930) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047274537) (lf 828739304498331660) (lf 7047274537) (lf 7047274537)) (node (lf 3408193) (lf 8117513249515194957880) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 8560235109484052758588) (lf 1138823)) (node (lf 778273) (lf 7896071238244798824472) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 111063492804656) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 747678905225494548) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 1035923583082487942) (lf 9150404811357684154414) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120960239304844) (lf 891820491177246788) (lf 120960239304844) (lf 120960239304844)) (node (lf 7986667575) (lf 936830093601931284) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849055752) (lf 1008901980485607470) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7718002739) (lf 882780300131205128) (lf 7718002739) (lf 7718002739)) (node (lf 12618104422856248672326) (lf 1099000918718709842) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 137455329837244) (lf 936842188229836842) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 31337759285257) (lf 6715398548333900709904) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184553) (lf 1004417076045676564) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 882780301003620360) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 1099005860212703280) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 945863681135755332) (lf 10000375941)) (node (lf 1237135) (lf 8264898035527627112476) (lf 1237135) (lf 1237135)) (node (lf 14027382981) (lf 134148203995184) (lf 14027382981) (lf 14027382981)) (node (lf 16040911023) (lf 891794094777827348) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 864770297789153296) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15637749927) (lf 7084387493895012302902) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 107759388057668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950943288) (lf 882796790993518630) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 927847081589628992) (lf 5570256915) (lf 5570256915)) (node (lf 4094107669) (lf 1099000913752653832) (lf 4094107669) (lf 4094107669)) (node (lf 51133398278219) (lf 6789032397843495747592) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 909828284765110320) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 7896044212248988041232) (lf 12416458905) (lf 12416458905)) (node (lf 7010609527555859234970) (lf 860288695038050342) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1098953083654602760) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 990889781804892210) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9002956978249003581520) (lf 11208417415)) (node (lf 6510092321) (lf 8043708243428550230044) (lf 6510092321) (lf 6510092321)) (node (lf 1712265) (lf 1044957721042681906) (lf 1712265) (lf 1712265)) (node (lf 13577380159482652917808) (lf 6936804515414115024916) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 1286285) (lf 878307490654584856) (lf 1286285) (lf 1286285)) (node (lf 102816082649227) (lf 8265105217603160948794) (lf 102816082649227) (lf 102816082649227)) (node (lf 7718264915) (lf 1098987168514957382) (lf 7718264915) (lf 7718264915)) (node (lf 16712114361) (lf 7748515307749944885286) (lf 16712114361) (lf 16712114361))) (node (node (lf 172051) (lf 1008926176385433690) (lf 172051) (lf 172051)) (node (lf 135802102669479) (lf 936853735249412108) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 6789149491433807593480) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056833) (lf 891820483057057840) (lf 1056833) (lf 1056833))) (node (node (lf 14698373275) (lf 8265123208911926280208) (lf 14698373275) (lf 14698373275)) (node (lf 1581245) (lf 105014501408806) (lf 1581245) (lf 1581245)) (node (lf 6912794663) (lf 846753699786522636) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 882806689282687032) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 1876137) (lf 8264979106917989695528) (lf 1876137) (lf 1876137)) (node (lf 8634058124478159274122) (lf 1044957721445335096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 7453367392674450538516) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 963877533110681628) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 9150566962934502342742) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852499027) (lf 1004423677142073424) (lf 7852499027) (lf 7852499027)) (node (lf 16846315739) (lf 882798990016774186) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 6715317483540607893520) (lf 3691192343) (lf 3691192343)) (node (lf 4362543129) (lf 81368088707092) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 6789203534629336137736) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 1044946171204288560) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230805) (lf 8264898033328603856920) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288176160) (lf 1044940128319766570) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196222757368004648) (lf 846753703007846412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522881) (lf 8560280143281303289912) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597587) (lf 3408207) (lf 9003056046445689634876) (lf 1597587)) (node (lf 778263) (lf 7896134288639582126104) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 114355585286192) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 7674593213570546450452) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 107215269134371) (lf 10403029131) (lf 10403029131)) (node (lf 31339370061863) (lf 7600923345159537033262) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644900102929465358) (lf 909834883244310596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 945837292856688660) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 878307492667850806) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 1004417075240370184) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650899) (lf 122610311331932) (lf 16577650899) (lf 16577650899)) (node (lf 1056879) (lf 882803388063301680) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598996) (lf 7895990169053459496976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116998273120780456) (lf 1044940126843371540) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 8560226073697495678984) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 9002839868166017318962) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1613957) (lf 3490139) (lf 9003002007648207601732) (lf 1613957)) (node (lf 1826959) (lf 7084333436405832597532) (lf 1826959) (lf 1826959)) (node (lf 15638077639) (lf 860290894866645042) (lf 15638077639) (lf 15638077639)) (node (lf 7449944113) (lf 990873288056373268) (lf 7449944113) (lf 7449944113))) (node (node (lf 1206980094170578948) (lf 963877532305375248) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12416524425) (lf 8043645207327418089526) (lf 12416524425) (lf 12416524425)) (node (lf 5436465169) (lf 1099000917779185732) (lf 5436465169) (lf 5436465169)) (node (lf 13872528070710125199416) (lf 1044926379994775590) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 1008911876090232867) (lf 12013707411) (lf 12013707411)) (node (lf 1387141674337452052) (lf 1004393985764278284) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 121510733439179) (lf 666607514862911496) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 1044936275599491120) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 7600923328666862616592) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 882810541465698342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 7231790286609372577804) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 1098976173398786098) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3211625) (lf 9003056057440805912656) (lf 1122313)) (node (lf 15100813469) (lf 8265123215508996046876) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 860290895269298232) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 8117396136133673811988) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 963877532842246168) (lf 3154255887) (lf 3154255887)) (node (lf 12684976269) (lf 8043744292016778559552) (lf 12684976269) (lf 12684976269)) (node (lf 63228026183699) (lf 1004418179181199434) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712016057) (lf 7674737338654227218470) (lf 16712016057) (lf 16712016057))) (node (node (lf 204821) (lf 6198790635077291409424) (lf 204821) (lf 204821)) (node (lf 9076653869361651826838) (lf 1044940126306500620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 9002758780282980319240) (lf 15101305051) (lf 15101305051)) (node (lf 2105537) (lf 990899676335603760) (lf 2105537) (lf 2105537))) (node (node (lf 33537050976269) (lf 6715317487938654404632) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 105014769352746) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1044912086343614476) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 7748542339243313807416) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907717) (lf 3375481) (lf 9731907717) (lf 9731907717)) (node (lf 30239724199943) (lf 8265006128515753967656) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832722117) (lf 1099000916973879352) (lf 14832722117) (lf 14832722117)) (node (lf 8121131109) (lf 8560172037099036901396) (lf 8121131109) (lf 8121131109))) (node (node (lf 26939175854089) (lf 878307491728326696) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 860264503768612872) (lf 35737416622097) (lf 35737416622097)) (node (lf 7852417045) (lf 114362027966544) (lf 7852417045) (lf 7852417045)) (node (lf 16846119099) (lf 1044928579018031146) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 7895909104260166680592) (lf 5838921751) (lf 5838921751)) (node (lf 8120639513) (lf 860285395295158292) (lf 8120639513) (lf 8120639513)) (node (lf 1827031) (lf 7748461248061741924360) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 990906273405468720) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 7600842268271616311320) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 1099000916034355242) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016101) (lf 9002893890470824935436) (lf 16712016101) (lf 16712016101)) (node (lf 3227973) (lf 9003056044246666379320) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 882808888305942588) (lf 548869)) (node (lf 8117414157133615939732) (lf 7084369463003828371480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 581699) (lf 105015977410608) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 9002947933666353479692) (lf 1925227) (lf 1925227))) (node (node (lf 11342585993) (lf 3539321) (lf 11342585993) (lf 11342585993)) (node (lf 96218610196615) (lf 9150548923247225389096) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832771213) (lf 936852082962071612) (lf 14832771213) (lf 14832771213)) (node (lf 136355885498596) (lf 891794097328144404) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 44533509398541) (lf 864786790262095907) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288670225) (lf 105012487651336) (lf 3288670225) (lf 3288670225)) (node (lf 1531287651155066948) (lf 990907373118521426) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 17248985277) (lf 6936804527508742930474) (lf 17248985277) (lf 17248985277))) (node (node (lf 14429642899) (lf 6715371526736136437776) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 1004406080929234964) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695200) (lf 7674692286165279014920) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 1044950569250865200) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 7674755369545411149892) (lf 4630585349)) (node (lf 1319055) (lf 8265123213309972791320) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 127556167467056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 909415) (lf 765693303735009300) (lf 909415) (lf 909415))) (node (node (lf 11476885643) (lf 878285499884830736) (lf 11476885643) (lf 11476885643)) (node (lf 57727112241161) (lf 8265069182209072152622) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967751) (lf 1004418178778546244) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577650871) (lf 1044916484659019796) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155217544) (lf 878307492936286266) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089973376620322962) (lf 1044909887320743944) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2040023) (lf 1099005860212703327) (lf 2040023) (lf 2040023)) (node (lf 974943) (lf 990889780730806320) (lf 974943) (lf 974943))) (node (node (lf 10268893321) (lf 7084369458605781860368) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 122605479493652) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 945830695786921992) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9002857882564526833714) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 936857581392625734) (lf 4765048839)) (node (lf 4362346525) (lf 8264979100320919928860) (lf 4362346525) (lf 4362346525)) (node (lf 1712325) (lf 1004411580500721714) (lf 1712325) (lf 1712325)) (node (lf 7315529777) (lf 6936777493816350752788) (lf 7315529777) (lf 7315529777))) (node (node (lf 1155211) (lf 878294296514854936) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 8265123229802647207990) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448465) (lf 990900776048754758) (lf 14027448465) (lf 14027448465)) (node (lf 136905775456441) (lf 7674674288259443916838) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 1116999922857476160) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 1004400582834143244) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 7674512142180183867400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1827007) (lf 909830483788398640) (lf 1827007) (lf 1827007))) (node (node (lf 10537361547) (lf 7896134284241535614992) (lf 10537361547) (lf 10537361547)) (node (lf 4362575901) (lf 936853736994242598) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 666609717912698892) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 8560136028093227171896) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 9003056058540317540434) (lf 22541666230281)) (node (lf 15100813457) (lf 7600842277067709333544) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 1004411580903374904) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662515) (lf 7453331363877431509012) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 1116999920173121560) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 9150593972437638709312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361344659) (lf 111057922941002) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255266907) (lf 9002956955159259398182) (lf 8255266907) (lf 8255266907))) (node (node (lf 702645114753925252) (lf 7600743184681767469072) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655833) (lf 122604942622732) (lf 3825655833) (lf 3825655833)) (node (lf 1843421) (lf 909801896485978120) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 936857579513495600) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 8264843990133075312664) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 1004406082405629994) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 7674674273965792755724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 8560226100085774745656) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8560226102284798001212) (lf 1138821)) (node (lf 270363) (lf 7600896311467144855576) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 107758515421232) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 9003001976861882023948) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3359103) (lf 1812045835) (lf 1812045835)) (node (lf 127005875364007) (lf 6863008546213539004462) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362766885004) (lf 105015977803836) (lf 114362766885004) (lf 114362766885004)) (node (lf 8121147447) (lf 7748569341049868779540) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429028706310520840) (lf 963877534318641198) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3959873587) (lf 1004403881100640264) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 115455969452114) (lf 1761367) (lf 1761367)) (node (lf 140754267570364) (lf 7453367404769078444074) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 1253401) (lf 7895963147455695224848) (lf 1253401) (lf 1253401)) (node (lf 136901614297257) (lf 891794096455729172) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445746397716005126304) (lf 7674728314962298044424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440913) (lf 120953527566384) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9002947964452679057476) (lf 9463472261)) (node (lf 1269903) (lf 7084306414808068325404) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 7248535600) (lf 15503909063) (lf 15503909063)) (node (lf 16040943823) (lf 828743699055116308) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 878301992559493136) (lf 1155085) (lf 1155085)) (node (lf 57728185999369) (lf 8265123225404600696878) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 1044942872669577284) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926621122665) (lf 8560054953404329705510) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570207763) (lf 1008913531397734458) (lf 5570207763) (lf 5570207763)) (node (lf 4094058517) (lf 122604674187272) (lf 4094058517) (lf 4094058517)) (node (lf 2039961) (lf 134155384815724) (lf 2039961) (lf 2039961)) (node (lf 2105583) (lf 846777889042399280) (lf 2105583) (lf 2105583))) (node (node (lf 10268876937) (lf 9150404794865009737744) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 105014500917286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 9003001974662858768392) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 9002920932959310135346) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8117513262709334491216) (lf 13355786375)) (node (lf 6509830169) (lf 8265006121918684200988) (lf 6509830169) (lf 6509830169)) (node (lf 1613961) (lf 1004418177570586674) (lf 1613961) (lf 1613961)) (node (lf 13577380159482921549904) (lf 8560090972305744085012) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1187981) (lf 878304192119652376) (lf 1187981) (lf 1187981)) (node (lf 15772016811) (lf 8265006138411358617658) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 108864469827654) (lf 1728595) (lf 1728595)) (node (lf 141303956283577) (lf 7231970444888118886438) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496403) (lf 1117005970372755534) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107957927) (lf 882810539720867852) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 666607518889443336) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034785) (lf 1044938474622779440) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 8043744265628499492880) (lf 14698111123) (lf 14698111123)) (node (lf 1548475) (lf 1004423674323501094) (lf 1548475) (lf 1548475)) (node (lf 7986815079) (lf 8560036924712169029644) (lf 7986815079) (lf 7986815079)) (node (lf 3522863) (lf 7748515317645549535288) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 352291) (lf 8264961092519480180776) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 1004418177973239864) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 8560136008302017871892) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 864776894858919964) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 8265123242996786741326) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970752647314) (lf 945870277333106768) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056427) (lf 801734195516145706) (lf 2056427) (lf 2056427))) (node (node (lf 85772108734596) (lf 9150269686876188377104) (lf 85772108734596) (lf 85772108734596)) (node (lf 31339772715033) (lf 1004393986301149204) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826911) (lf 1044909887320358920) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 108858899480624) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 6862945483724127797272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222010401) (lf 936842187357421610) (lf 35738222010401) (lf 35738222010401)) (node (lf 8121032805) (lf 9002839847275296391180) (lf 8121032805) (lf 8121032805)) (node (lf 3440961) (lf 8560235107285029503032) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 9002956967253887303740) (lf 1204359)) (node (lf 221207) (lf 8043645190834743672856) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 111057050353712) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 6789149498030877360148) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (node (lf 1035927981128999046) (lf 7084387489496965791790) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1695823) (lf 891820484734795844) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 9002947938064399990804) (lf 16712130803) (lf 16712130803))) (node (node (lf 114908697059469) (lf 1008913530592428078) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619585683) (lf 1004410478170505224) (lf 102816619585683) (lf 102816619585683)) (node (lf 12617996332616565440534) (lf 1044956066809110620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753864720572) (lf 1098971775352274986) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 31338296188937) (lf 6862972500923845558288) (lf 31338296188937) (lf 31338296188937)) (node (lf 136902151184537) (lf 1004418175557320724) (lf 136902151184537) (lf 136902151184537)) (node (lf 843811) (lf 9002893888271801679880) (lf 843811) (lf 843811)) (node (lf 3375385) (lf 134148204101680) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155205) (lf 3490135) (lf 9002956971651933814852) (lf 1155205)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 1630405) (lf 134155384815664) (lf 1630405) (lf 1630405)) (node (lf 16040714415) (lf 909808493555744788) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 878307490117713936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101716168335497) (lf 8043618185729653817398) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712209) (lf 122608700719172) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515448) (lf 891803990382477350) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 927848738507571264) (lf 5570453523) (lf 5570453523)) (node (lf 7852236857) (lf 860268902083624972) (lf 7852236857) (lf 7852236857)) (node (lf 104575551798932480008470554) (lf 6936606350433440595976) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056431) (lf 936849882931986480) (lf 2056431) (lf 2056431))) (node (node (lf 12416393353) (lf 8043618164838932889616) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029098) (lf 1004403883113906214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 6272559594774731063308) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 9003001997752602951730) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 990906274479308880) (lf 13355901063)) (node (lf 10805813401) (lf 8265069172313467502620) (lf 10805813401) (lf 10805813401)) (node (lf 15638077577) (lf 105015306715186) (lf 15638077577) (lf 15638077577)) (node (lf 13577380158383141290032) (lf 7231952420594004721684) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1171471) (lf 927825091356811288) (lf 1171471) (lf 1171471)) (node (lf 1053944579064422538) (lf 7896134310629814681664) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6107586579) (lf 1099000917913403462) (lf 6107586579) (lf 6107586579)) (node (lf 17249018089) (lf 8560172046994641551398) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946361877) (lf 1117012567442522202) (lf 1946361877) (lf 1946361877)) (node (lf 7010591510958326464662) (lf 936825694683004940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 7231871349203642138632) (lf 6241869853) (lf 6241869853)) (node (lf 8657838145) (lf 909834881834975280) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 9150593946049359642640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 122606687453222) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 882782497342357516) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 9002893914660080746552) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92919001325703) (lf 3506545) (lf 92919001325703) (lf 92919001325703)) (node (lf 15302197380) (lf 9150422822457658785832) (lf 15302197380) (lf 15302197380)) (node (lf 14027415749) (lf 105015709368376) (lf 14027415749) (lf 14027415749)) (node (lf 8121131123) (lf 7674728321559367811092) (lf 8121131123) (lf 8121131123))) (node (node (lf 1187857) (lf 981891931620196380) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 9150593984532266614870) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241804309) (lf 1044949475577888848) (lf 6241804309) (lf 6241804309)) (node (lf 16846315707) (lf 909820588183650346) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 6862891436130552741904) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 105013292957716) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 9002812823478508863496) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 111057922768944) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 9150341748868272947224) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268019740704) (lf 1044957720505810986) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712016103) (lf 7674728317161321299980) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 990893080339775544) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 873778601320824964) (lf 3457359) (lf 1098981670956924988) (lf 873778601320824964)) (node (lf 778255) (lf 8043708241229526974488) (lf 778255) (lf 778255)) (node (lf 56630687948871) (lf 122609505796144) (lf 56630687948871) (lf 56630687948871)) (node (lf 1126030764498567338) (lf 7748380189865518874644) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476770955) (lf 117660831105059) (lf 11476770955) (lf 11476770955)) (node (lf 26940786663433) (lf 7896071250339426730030) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929432590) (lf 936856481008582724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880279) (lf 9002956945263654748180) (lf 16577880279) (lf 16577880279))) (node (node (lf 7674566190327676371080) (lf 927848737836482614) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102266796662930) (lf 1004418174752014344) (lf 102266796662930) (lf 102266796662930)) (node (lf 14430134423) (lf 1099000919389798492) (lf 14430134423) (lf 14430134423)) (node (lf 1056863) (lf 891810587452260400) (lf 1056863) (lf 1056863))) (node (node (lf 10330428896601853558792) (lf 8043564121643404345360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116998273120780440) (lf 1044916484390510612) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 936823496532164616) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 7231970451485188653106) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3178845) (lf 1044942872938086468) (lf 1105927)) (node (lf 8191210140627507527822) (lf 8264925057125391384604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14027382921) (lf 1004406082942500914) (lf 14027382921) (lf 14027382921)) (node (lf 8657936489) (lf 1044916484390125588) (lf 8657936489) (lf 8657936489))) (node (node (lf 1206980094371930116) (lf 981891930814890000) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 15637881001) (lf 8265006136212335362102) (lf 15637881001) (lf 15637881001)) (node (lf 6510223377) (lf 909835982755938374) (lf 6510223377) (lf 6510223377)) (node (lf 136905775554793) (lf 91266713255974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 1008911876090257472) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460931514418) (lf 105012756086796) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 138003542139091) (lf 6567707497755597504520) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023647) (lf 101162317971504) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 7896071233846752313360) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 1004410480183771174) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 7674512144379207122956) (lf 7852564549) (lf 7852564549)) (node (lf 3162411) (lf 7231970454783723536440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3228009) (lf 1098992666073202768) (lf 13745036271623)) (node (lf 10805780625) (lf 9150593952646429409308) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 1004406083345154104) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 8560117993903508357140) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 981891931351760920) (lf 5301739535) (lf 5301739535)) (node (lf 1548429) (lf 8265105220901695832128) (lf 1548429) (lf 1548429)) (node (lf 102158438020456222074355730) (lf 1044946177043005514) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445854497302812360888) (lf 891803992932794406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 237589) (lf 6420151563962208682000) (lf 237589) (lf 237589)) (node (lf 9076653868811560468630) (lf 1044912086343999500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 801715503818473480) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 1044942872669356080) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 6862891440528599253016) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 860285396771553322) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 76973062094860) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 8117477220718175928376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10268778629) (lf 3408249) (lf 10268778629) (lf 10268778629)) (node (lf 88858040197222780681601030) (lf 9150449844055423057960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713357) (lf 882810542942093372) (lf 13624713357) (lf 13624713357)) (node (lf 8121131109) (lf 882786898073387028) (lf 8121131109) (lf 8121131109))) (node (node (lf 44531361898505) (lf 1008913530189774888) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477615) (lf 860268901815189512) (lf 4362477615) (lf 4362477615)) (node (lf 7852499013) (lf 114356457824336) (lf 7852499013) (lf 7852499013)) (node (lf 16846332125) (lf 93465736511530) (lf 16846332125) (lf 16846332125))) (node (node (lf 10268893331) (lf 8043483056850111528976) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 1004400583371014164) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 8117396129536604045320) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 1044949469739221040) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 7895990173451506008088) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 105015306240048) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 7674737324360576057356) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 1098979471933669432) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p32149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153e2bd854e8a9715ec2a545498af615222a6c57b0a99163e2bc858ea313103c8c451838722460a8a9c41322a5465e2e49104a22b096c88a50c587ce43128cac19d232721243cdc8830f35464617880ef01ce022a3d6c7ad044120de42788368fbb220c3ee518f80ce3582712c291052600342ce82769c333864712518d84b60ffa8c5c26107fd0bbe3a482ef047d462602c85e50865461e37986ed064d461607780eb003d460e1f3869d03060d6a76ac5710eae161a6edce3d1e9a07746ed4e1f8eae15640ac906321de460a276c41309d9386670c8e1f0a0a3b5270cc4fd09f238628c1c247078606f40f4503189fa40c28c0c50509fa40ca8bfc74f0aea45e426888391076224444688451066161c1088518a2fb1d3c2ac906322f709243d4c85103d21fdc3d4516984aa45a28bcc1c30dd6134429c51778de60eda2c5c5710b1545d61f3818306ad45ce124855922e315c43a785870d6645be424888191062202831c571049215642c3503d8bba1812773cea5207a13ec8314edb8e5a1cd438644ed8ce213b2712ce251dce13ec76d516d9756345427d8cbca02f39cc80b84fb201145ae7b18e4309f63e2a276c14909d945a62b887570b0e436c1fa5167837e134429b5165882218742d843b987ca0ee28b1c223045a06e28b0c033009a022a8afc22b047206e28aec13f09dd456e00980190115456600b808aa2af15f42bc8530a2ab013414b51538af615f427445e38bc617843a4515185960eda8a7c257037145361808aa4a297104c09f84eca2931bcc1dc51478c1e09bc8655145882613b28a1c5d1008a17d4037914190c21dfe421877ea27f1774149513d81ba0ba289dc25907a215b489b43bb87ca0eea89cc3e50de60eea89bc1c9041144d612c80cb02450bde1f482f6a2670f8c12d83f8a2634494164512f8b7217d2896c2f3225718d431885b0859309bc04882c888031d8c200512985620d6c14c512788ea128c24a5125a16a1e0a891d1231ac204146e95123820e042c69a51218072059288fceb5054e3d7a88ec3e50cc6199c1db508f84de02641644801908620026d1c5cb007a09da42bc8570a0613dc6d448579b4613f46d747c78bca423a3e1c15f03d11e463ae87128d2712fc12987530ae218ac1f080dd074e2114425889110ea1eac3e3888f0f2221cc88c82e90222044c3298655058a174c02180910046183c2da82c90f8a1f0c421887b0ee2215c3dc800b0b360a0c0bc869304421ca40dd86e10775446e3b1826907fd446631583e106020374173511781ce048a88ac3d722271d741ff51118ae21d4c25f8588a21f09941ff510d880a16f420b510b8122433a884c5bb0c41441e87687590e911b66207857f0afa10ca363c6c70db21d22093c099058d048609382270241441601c8276a2070bec1828998a203440481685bf20bd44062dd85bd205d13c60a484f086970f7c1a550ff804e105c03590fd8ef61fea87dc027004637da86bc3db21ad43e60138416a1ef103c02980f308653c0e13782711e0543d600f909506360d6a879c8910f8d43c62b8858903ce43be42387a3911a1e8a876c6ef0dda16c2875c6150c7143a61f1876107161002873c3e3080143962e086d30c09438e37885650e2543860df853aa1bf18ac17d8654896315fc07984b0a1bb15c412a90d70b12436e3f9884d909e213286cc3d50e1d435e12a83f6875b1bac0e183aca1ab19c40a48322841b19842d886990d0d082e10582230419432e2cd90cb0c41434e2ea8047084d1dee445877aa1a320c44488796a19f008c08280b8a19b1d9c3fc50cb90ca222442950c9882e431e31087fd10d321ec43450c58d4e06341ad4811902222243fc50c3849208842c387ab11222112860c81111121e0a35fc6bf0d961d2285fc1df017d42f60bb868d03421aec85dc79f109e221236bc227044a0bdc39e835c82df1bc42a5416982de00440b446c58d8a1b5c3a450b98bba0ae41a98055052d42de3068620a15b16c431c86630e91429609d8139047d12c631b84b085eb0fa417a47178afe18dc25a47158e2a1cac38b4007800e000c85647bd8afe12c23bbc7770f7920363dd884310191efe85287be900b222440847678ece201285ac8890f7d42ce4038812a163183c855482b8c1e1834787476f8ede20aa857c007000221762e884248ed71dac42e48078ed6201a856c60d08cd42ae43286208ee71dcc3e250a98c42429e40890a5911221923dbc88b0f6d205e2e285cb207d0bc61f482f08ee71dcc40b50a38f6e222c3e050a18e9a1ada3dac8890f69427e43d87c2a13b04fc0b6509b9096426643a8790a12f061c0c5801ea12b06240c2801ea12706040bf801e87ff0f8c1ff50918de2072c2a5508f80b20a5a1fac3db07e929c6847837706c60dcc538508fa11e2b041b28a7ea11f0da41bd8a6c9417282c847837d06d2281a847ca0b15820d9c50d4a0b86ee0d8c1ba8a0aa11b192c3238ffaa11704f4844c6670645421e112822d0411421684290871f360cc47f55087866e0ca47d850859f423f141969012a107089c1178208a10313fc2798ff2a0ff41d445b8301121541f617f907b8612265a83ccfb9065241de83b86470c823d3a83bcf510c96406a7dcd0771e56192c7dc50778c8e1904794507585fe0c24456507385fe0c244d15071806a05b2837c25507e5) (ReplayFast.packedGroup 6 0x153493fc22f0f7949f61c390e70e5a1cbc934527b8f4a1f641a152798f361eaa93bc1b102d149d61578654a4e70b3417a52718f4e1f0a937c1bf0a7149b6117854ca4d71dac2cd5267850a0bcc178873d24cd49a614282f724cf08d41ae52078792481a932c2cb22ff03cc8bf5263882e498605c925f8f16200a92ec803082d496e3b887c4a4b320543b652578bea49563b587faa4a70b6417a52518e761c4a927c2d3077549360d680312497440c04552498f361fbc1fb52478b821a1a8e1c6f12385491621684aea45309240ac922920c546be12a91aea487167c2d58686a45f0b449175241858a0eea91fc15903cd48f641d8846a4771e9c3f9523981be04428e5c75b239548de02e845aa46b171415f9104a40f481c16583ff0446089c90152338e6e476a918c22707fd48be18b801e838f0b2c89c41c5838a071c00f522d84ca444a915c58b2453464c0d152278b8e1a1a912c72d0e6a1c4a911c78b10d948869029110a43f1d6c3798712a43b0ad48cb521b8d3e1d2290cc62d093919ae3358748a42f18b417352158e5e0bda909c7f3109a162a908c02b0179483e378855f0e2548363308686a4170b2c8ed822f227148263ae918aa40f0b2c395872f077608bc8ed5205909621bc84c884521e60c1c06e862b21be21d415381128d270c043495203a3b61cdc1dd520182c6058400f51ff8eb615a28fed1a50ca51c76261871ca3f7162c8c981a0a3531d6c2b391a88f1f1e6c3c751f98ace43fe3ad90fea3ef426c2c551f5a1e61e328f9c235037147c6167861ea3df0fcc8d181a0a3db42541ae51eb81c2127a8f4c6fd0a9d479e130839321cd097e0ac819c8107020c12f811ca3cb12fc18491aea3c7060c1ad51ad8c5246b28f0c2fd01ba477e1fa91bb0221477637b81cd063a0ef28edc2cb05e947663d2879b0339475e41c87a08f5b1e8c3d651d588ea123a8e9c08702410ebe0e186eb075d47460c1835ca39f013414a51cd8bba0a528e5c25d0ad6163a8e4c5670b1d471e0e5854ca38b18a424e51c388d615328d9c249236543fe13490fea37b033412c91bca38311bc056471d88d612c22b4c25d0ad243fa32bc429095d194632b871d0ca146fe3aa83f4a37b03a409151bb8f261fca8dcc0e705e946de3ab83f4a36b00cc13b51b3a22243bc0f551b1909a1f328d7c75707ea436c2c451ad81be12728d5c86f0ca921e63fa8878a353099c266858ea34f00cc89647998f461e628d2d19b0b15468e3cf87f2a343134429c519f8c5219528cec5892337213443b517f8c6e0bd23cac1130f2a19528bcd11122cf426c089440187c610028a8c41710021ec289ec039225b171413b512982ee0672893c8531089440e024804b047d43fe264858ea1f31dc43d847958f2a21e287ac015011543c606f8112a1c313e471947e78fce214286ec1490ce20c92864c00d002e05b2349c3e50d250bbe1f482eea187104489350bfa2520a52837c3e721e9225e2b890c2912b101486448938d1a45fa448c3e92259223e12490f0911b101487f488b8ae6459a2c3c74f0b0d222601490be91070f6c86e487b8ae645e243ac3e1227921ce1f4915090bb0c1c881484f880a43e2093c613024d210e2b990e08daf08a436b483d880e21721fbc3db07ed0b9e1f082e6858f09bc16345898ae21622210c4070841109e2038426869b0f7c1a6428384da0a0a140c26d050109fe136827e85d30f8417444678812119a1a4c3df06911fde1ed906e87e70f6c1f943f187b60fc220bc405082d108e2038422884b101c21244df8816137a29bc5730a6d14ee2b9853a893b15dc24e47af8fee1eba3fac7f70fe91f9e3fb87e68fbf1fdc3ef47cf8fee1f3a3cac7f70f29088642782208f4f213c3d34821909e20823f4c84f10791e4e42787928f3f213c3cf400b8fd2002a3c5c7e90f151e063f487808ee3210c3b8478990861e22437c87510e5207e43a881e905f220c41747d991061f6241ac883106920ee446883a905b223441647e3911a1f8a3ebc88d0fad214e44888528eeb22443ba4839912220e2418c8911061206e448881a8fc322443f047db91221f6a420c86f1081209643d8824902b21ec40a47d390f61f4a3c3c87b0f0d1f4644587d08f6722243d9476591121d92413c889104d1ca644b872890b3224c3944855912a1ca2429c88f0e51166e42a859a8f67214c2cd47b190b2166a110c7b104411ebe3d982208f571ebc11047758f560882005c77500151dc63b8800a8edb1db400547698ed2002a3b2c76500150eae1ee83aa875f0f741d745398ae614e228ac5750a2914662ba85188a2f15d428b449f8aee127a232c40908c911a6204846888c7102423151998ae2161a2c1c5710b0516162b885849dab095476a517787ca45da0b7c57b02dd45861599160880309a4200514987ca452289dc0cd22754576209915ca223094c88850d78eae435a847c613211d445e132911689e319c427843ad87ba0eb2869c40721a542462b2909085e70fa417944b58afe12d22a3c57b0a8d11d62088474895f15fc25744ad8afe12b2259c57f09650d661f3835886bb0f9c1ae435f87ce0d7a274c41309d10ef61f283bc876f0f941db43b587ca0ed2275c41309d5148e2be852286af0f9c1ab435b87ce0d6a219c40f086513be20984ee87f70f8c1fd43fd87c60ff21fcc3e307f1)) (q (ReplayFast.packedGroup 6 0x2054233861305b62fe2664cb0325ae32cc0138b2a87470e8c664931d185a32cc89f848519fa192c690531d874644fc98e8c27265a303298eccc907464c5a092c4cb02494c5e3218cf7a27e32b4242864719ed332698b829b074644fc5818bb525ae4c746568cc9164a309c6908b5d008a040c3238cf708ee337c04980b9265f1e143bd806ca63b4c746598c2d0c96111c67e531da63a4cb6321932b8c82111c60d53278c862cfa98fd0b308cd4c663e2878917a14c5e58183e907ce38921d1cb0325ae44fc1d18b25160e2cee3218b2a87472c0c1f383e9264e4c645818415227e4c5c4278bb51676304c98f8415227e4c5c42788030f024c3c0c787fb0ed60e8a59dd31916762c0c5da8643199d4ca608180b896774c6420a913f262e213c3fd876b10061e0402292ed261e01b40c7830106122cec1d153199606105489f9317109e200c3c087f9216a2ed46648c2726322fd4022826f265201b4081810b16ba33dc23d8cdf0602049a994cb0307ce0fa4993c29b1c492f0e180830913f50e8e581913f07ce0fa41d18bc31c490e8e1f383e325da4bf415886ab074544fe58183e707d20ad489f53258cca4512991c09101262fa49718c9aa6430abc01388030ff61e043b5806f06e244ba98fc5d1004e0f9c1f188030ff61e043b5930f225e063c3558a0aa61b008c986531d981a190c659531b8d624bb297ed2fd18ed4c665da8cc925ae2c940228027047608a41f483e3082e200c3c082db16ba309c08e885d26194c5e98b8cad0b7a348298bc5b50b7232ca96bc2b325ad4c5609b8764a62742ec0ce53118a7a13a2987c04500dd4c36081806ca5e3063c978530b82061d943c180b4a61319948a55307801a005c0b552e587ce0f8c9725305808a0654037530387ca0f9c65c8bb918814c0604880b8a5fb190c60152fb8b4a0a6297cc801109d4b8e1f283e924d7187405582d697b349ac2fa4bd58c1e1eca5e6c2b122092f1e081810518352f0e1588c72977b201c3b44bb587ce0fa45d8c5e500b20a625d7c5d108412eb604c861308d12db604980bc96770f9c1f483e315220dc44fd432787ca0f9c0a48671064d2c0e5b68bc71676008c0158b03089e2ef25b6cbad17aa2db49718baf17624bec5da4bb187ca0f9c195833917b22ec45dcc66706412eb65ea8bc317b20f9c1f2928f17622ee45e18bd90b760f9c1f2928f17624b8c5e682df175a2ebc59d860f0122188443587890172040c58182bd065a2ed25e6cbd905b22ee61988bb897870f941f48bc3179a076497e8bad05b62cec05e808d01264be297ec1d917a2035459d4bd1812202f25e6d2e302d22f441cc81af17992f4601c816d003605a45e185c907ca4b8c1f486870b560b5c5d68bd101122c0a5e8cbc71676024405c8103175d2f1e5ea873b0e660b7c3898baf090e191c5e34bcd8da20b0a5e1cbd525fa1e2c4368783216a2ee41f383e5251e2ec45e68b3b05b62eb41d4908f17861cec39984810e252f365dc83e707ca4a3c5d89301179a4c0c5d6856d007205b400d8bd0a6070ea4164c60f05912f461f283e905ae2ebc3038bd0a6031cec39992ff8aa21c4a97ec78b10da0b645ea8baf175a183c5e8c6210b6a16f43238bd1177a11245e352fb857e190c5e852f99786187416b52f78cca491a97ac801082d4bce0ff9070a5e31aac1cf52ef8ba2109e0228426a5db174489752eb8a36452a974c13f02d54b96972839ca5cf19948ae52e58e660f9c3a083e325ca1b7a971d2dd17620f9c1f192e317b20ccc1968b6d176a4b960d8839aa5c74b745d883e707c6465c5b6832b176a1b541ce52e180664b7e2e48276a5bb0f941f38321063e4b6e2d092d9802209da96bc3e707d2013414852978c564a5a96ac7db0fd5477e3aa82510612477a272c4e50a4519ae337866a86931a3c1878369069149ce00f918524e54b4e17a82f7059e0a242d852d1898612c2967d19922de1af290cc0e124314b36052809b091d4a4e12980df2526162a965c0cd04b20822964c26107f14b1e0ea86fd0a95039607180e5003d4b1613191c98eb647228ddd1bb07ed4b0e1e79138a583159c960528384d24a0a960c75b079e1c4a95fc3d307fd48e612984bb24714aee1ca92baa57b05dc34685188fcb1f743f248598fc6216295dc76121cd4ae61b88175069b1a3c1a652b78422146295ad1e3052d467e2f9919ea567063429152b1849e06820a3c68d0d6d050e0a38143047d47ee12791faa55f0f940e4823ea55b07241dd52ab819a04824e6c9cd097e12f457849cd93ae12e44e652a98c6e03cc25951c181da4702943c17d250d4a9e0fc90a4a54b1f8c3f65257a4ae105a8dbc255236d4a8e2b68712a54307248a4529f86c626ba94ec6670d0d488612891190eaa43cc3f583f68f4306fc2ab87c2838f091425f87530ab248820ccd09b022103f60e481c681f706f41ee824501fa079407d81030f561e6c0cc40fd8f4a1e843cd877501fa066294dc04305054a2631b9288a533055c12181e8a52f0c043295295a40a1a4a8ecd1d903dd06160c28356a527127440fc81f10954a4606a83cd226d0eb618783aca51f04f418f47df8fbe1ca2554c0df01ba2aa2946d18505ed4a2e20984110a914a2607982f6a50f1a541a55285802e0592940c46b25011e663cc81e490471ebc41152838ec6163a940c72b0e5e) (ReplayFast.packedGroup 6 0x333467d849915de122425f811f139115be07f8d0d012e34a427a8d188213183429a846281ff15ec2be80971a524d345d0840d26bd025e57b867526c6338c204921701062bec2bc856f0afe113c59485911742457c097802506c21b54223843719f63334289851109320114614881910261e04403806b084a03dc08480ff0b2e273400586b9012e22043d54c29888e33ec9b18ce3086e333424c8d250c1a118c996853516c2122468c4591889e2ca49b18ce31a4a1834223843719f6333424c804526a21644038810b185116463bc877d0ece21a421285910c414d7e278935ea6c715f42bd93631a1a15fc9b28475003613aa9b2d3631a1a16ac8a95363a6c62d8423f848126c94d8e90b936317424dc439c87310e261c341ec9372912b16f444a5373847a4db43a182f5232e172401c874704721cfc2bd857f02da006c00b813d08ea16942d590bf0d0e0e640d782c2a6e34dc43858d2908fa13e46585371a6da4dbe05782e0a6db15ec2bf936b8156187423a5369827a4d9e3338324a6cb32c42798d18a6c713ec658847d09ee34629b0c4b9144d287e2bd857f09a2287a9afc33318a94d569a68d0ca42f485c2bf9355174215b49af919b196211f4671936102be278a9b0c499086e33329afd21726aa2e848cd8cfb090632c29aec8810d754d5690b92f58ada05a2562c3091589485e90b8ba126aa34642bc822b046615ec16f8b61040a4bd29adc57d0af64d2a90bd21702d14d6601d816aa6af04f40b553558e721cc438952f583be279c2a989e4a42f1ce43988ad493ff038490b43d786ba0c82041c08318ea15e42be857b25ea34649aa83d715e64d5c9a68d0d0a6a13cc6718cb108ee27fa9abcba122be14044e7c44f19610f5e68c87390e6215f42bd857f0aa615645748a5907ae03344e784bb19f612146588713233607f45d043d78afa34642a9857b0ab22964115823304120f5c56e83770a5e2bd29aac5790afa15ec511855314494bd62a892f526aa2d842be8579144a15fc50e91ab19f618a4265845512d22ca408187dea6ab121c8d58cfaa5eb4d5c65889ff08f2121c6718d250b7a2d8497a886b216d4bd601592f493ff33ec2bc857d0afe4d544ff8aeb097a033c4e853578906122467d91ab26ab4d549ab51ab8af215f42bf8a1d097228928cdc50509f634a457bd34f1a1927ce3c3877c8107020c4f94ad587b21c4a562c7550c52094425e89d3a3560fda3efc753097e44441d6d19b0ca9020e398822b01060d261ea83fe810730a457d823d0afa08ac04183490fbe0c141d6898e936b1e1c3b647df8afa30a457d8083069208f411589bf075b033c042811c86930c1c1848a7881070eb43a98743047a15f42b7857b0afe0e641c680830fbe0c041848a9f15ae2b745708abb05ee476c314868f04f20d2456547df8afa1f7c42cc2ff137d1f7e3a1823d0afa15bc2bd857f138e273c4ce89ab13a618a417b91db0d1e09e44da834986921bac3ef43ad847a15e42be83ad15be0c141848a8513a2020e0678082875b15fc2bc857d15d618a42bd8af30e6208ac2b78389072e0ffc1e48ac515ee0efc56a868f0e9a1bac42c83aca6ab08f42be822b0afe12e425f9355138d4d5e11e85790afa08ac2bf8aeb097a27449aac085023d27fe67d857d0afe27fc68c84891a4a32c42de84b9097e271c042845b23122ca45e98043111927fe2a985790afa15ec2bf8af309722ba24f9c57d13fe27cc3988c29060e0c144b48a1507aa443a8d5d1ab0fe127fe6148743047a15f415882bd17a60bdc59489ff26aa0b945b082db17ed4d56057823d0afa08ac02e811d020625a29a9c2e505014d4614d9196a69b15f42bd934ca24304f4890534f8cca454a9a6c13f09d54d2e20984f0a6931bf40ea83baa68f09841cb90e6a68b45bc35b5343871a0d729a0c04705014cfe2ee9326a67b1bc42a3533b8b4e0a5a99cc105017d4cde04980b8826b102c09a9335811e1d92999c1b5035208fa996c09326594cc62e8804508494cb63068466960717445815327869e0a5a98ec6f30e1d4c5e2e9929aa60717442fa52e38f6e1da296ec34f06454ace35392b2a153024c30690a908cd4b5e16881d1076944fe29e915c96930d1c5a450b38ea20fcc67286b6a15f170433286d10d0d34ae1a38c769a27023416b4cfd8c1e188267bc6d50d0d33963fa8886999f1d441fb47778eee200a5d4c19513d92cde1938cc919be2cdc6678ba909f6344a59bccc919ca0ce459b82df066e2e12672d2dd19ca332467b8b81057e2ddc3218b9c99ef14145a782df067631fa672ccdf1a56332465985051745337e1f283e71771333e186930299930f941f3928e976b183c8844b25812614d42344b03808a126421243a38c1e18345fa92e319bd001e89f8b030746001c5da8b5d25ae008c5924bb596064b5c1d1800719922ed40119326976b2ed4664400799920e8c89f8ccf000e009c5928bb58c862c1a003cccf199244fc5818bb519ca001c23f847b08b5339689f8cf7184d001e6648b03176a339400393171825339698b8c14800f33241d1800719ca12143218c0c99cb4c5c60d40078932001c85990ae999f4b5c5814cc987462c0c96b8cc9199d2bf657e802700462d3a57ecb1300562bf2667cb6300462caa664c003227e2c0c5da8cc9090a11fc67e8ce51a42333c24c90af1012))) (q (q (ReplayFast.packedGroup 6 0x15ec2bf8bc11a2234042758499025222e46714bc1880e2f5c2be857b0c1a190467884f109d6454c62681290cb209c487c4b679a3e120c6828d2e965f053439885790afa1cfc2818bdb26f22c668af912e943f16d42db8d2f138f08f4115934f143e3474244847d09062d9c5978d1119d2340408f89c6943f4d3c27b8d108db3006c23a40978bd2273c04b86d9143e4dcc6464a1f939e2f040a68b190e6215e42be873f0af6111c661937918ce457c0ca853123561b7c9a7935509a24d8450f46d98bd2273c36c935509f64dda9bdc4fd139d4dde21b8c8d8afa15fc6465371827a05b204bc443012d31d60a689ce812f2f0404b859d056646d204bc5e9012e2f049bd937126ee319c4e78cfb067231d29bdc09717824df467d833318e94dde04b937699f70acc9704c99802e0c8a5ebc5e9139e17442e98cfb18ea2f5c2828c98a6e315f42bf937099f717442e9937f18224dec67d537f8bd2273c2e885d318ce17442e9937f18ea4dee5eb8c99269e13ec9aa4bd78ba2174c21b937b18ce4dfc63a8bd726f94dfe2f48339139d4dee21b85d10ba64dea9bec5e9139d4dee5e093798562368a9b9c50509f64dcc63a537797820adc0269326a6e74d3c9aa5371988e46245d953558afa15fc5e5918919894956159915497af17449a78cc509f632642238cc30c822f5a58cc57d0afe2c648c48b04a25f1b7c2984c678afa15fc6339189176d431e3da877899af00d40b54ca184de0b940934c118daa335a5a1c781101d2ca61a78320814315ec2bf80a108e9273e4e78b43165230446508487091207fc8cb81690afa15fc044845b23120b0a650cb290e621ce4614c2df0e1d30465a18b2903fe49da5fdc65f0ba2432a594cb2917f52f5613785b517a92d0e59480830e721cc438982df16852fee0418b4396ce190c5a14bf181aa05a25f5c19d23460fca594c08317f62fac594936d16e630445c684770c822e525f5c08317f62ca49b98beb17e2190423c8ca097e34db45f88c11805616d420b860f218d2fc60578bf118622ff25f9d255225d2fc69a684f917e12fae9b9936d18222fcc5f5934d09e62fc2608d373010630a49aa8c109853020c9b9934d18524ddc9b884f31a294dde9b88d1e98534ddc27f8c28a6ef183c13785b5194e3264205865b21954dce9b9847708fa4d340418d050c8233c427a8cf4a6eb008c8a14bfb9652020c5d38bfb0b7216dc65b8d2f26e711f49b8c7390e621c4c1ec937302d130c638582e097f7020c5948bfb005630c25fdc08316522fec20b8c31986232da5fdcbfb186311dc6188d00a6cb0a6c6d14c318c9630c25fdc7fb0ed6200c3c58ba700722f5c9b68bfb0af615fc65b93650bea1aac9b88d2f0b921a1c2d58bd108ea076400d816ca6e31aac3588cd718f14d969a68d110536465c27c8d2e8faf1f5c1a14bd78afa15fc2e985d117ad4d8e0d6816aa6bf200c3c59300a6ab190c65b4d29840206b40b44c19827a0592594cb291832008c0158d29196e113c5974d29810634a40118483089e2c72931cca7089e2c7a694c02b1a514976227848ea42f12643b651f786022a5a60ccc191652020c6188ce90126192c6808483196e47dc22a8b2ea3ef16e48cdc10324c5306659480830b6a30643208643183e120c6928417182130663218c189a53190c6084d258c1a431a682c6411a093466018915902d5334e2e98043054e0a0258ec64116392f5e669918917ad343612a875707ee436c76a49cf939e020a26ec76509ba1eca67dc57d0afe174c2e88b6f23122e42671c769100e4cc266bc1b122ad208e411849c999b208424e4cb18976037c12991f7022532662be857f0ba61744646cbbf2312326205bd32f016d31d62be857f17b6462466b4c558926111c2484c2989f23422594c0af1652124a5fbc02b017a2e863c5925c9653111c5944b619a3a190c6124b29815e124257dc4cb023d273e5d3864316f5272609e83248adf0af48da40838ade2bec658934f1a1a08f4115844f088e10dc5948cfb199a020c68c848908fa2d8408f8ce3138f041424c89c68107020c39c873125fd020e2b78afb19624d3c686840b0106063c5fb8d1918522e8401d816b02d204a409e81fd18aa2d8413889cf1652008c223843719f63334082804526a201b43bc8765012602444e449cf95f6273a614c56f269e13dc6864bf78e1615ba57dc56f269e34342bc857d0106063c29886d518ea13cc68c919b174200e40b58169027a080462a83291919272657d8ce28edb011c2ea84248adf15bc3b68cb08db315f42bd84eb22a6005c2d386d88edb103469480830afa15ec4e48ba102b613f428181511a1a34642788c550912111c21b844f1a4a09c423e8b6119f633345948ce3080e011404984990eda205499649c99a5208f4115934d1a1a13d468c8489088e10dc2278b6119f6047c6668b29020a271c24c847d19c5271e2be857b0afe271c26889c895f74db45fb4af7827a00e40b54819840205a22cbc8350f5516468ca919881ff0e1485e4097809e1b62041cd25012e32c42de936319c6183490b8083233603fc5d08d29269a343426881af1652009c42793510ff2200c402878108d20024037456f9a5203fe28284f926aa2e8204bc0ff1a1a020c268856f01fe343404b8d2926c6338c90b823d0af208ac2bd857f09fa2e840d78437088e) (ReplayFast.packedGroup 6 0x146494384cf061a19ca35ec6650d0d1ae635e871b0d7150c626491c8a85f072c102542d827a4c12a15c0f5047d50a61248978a84f15842a64b2f90921a04597542582be142aa04d4090b09471e127817528352cbe3478b2e94db05d453645658aca471a4dac9b50179508e98986b6a8430d841c386b70d1e2582a0fc74f0b15507600d801701e9506e8ca8584a8331564125837d0e9e4fdca0bc10324514fde0ab837d0e9e4fdc9cc54158aa21612a09c18d06bd50460be8518a81f093c2c588470f46055c9cc922b042e040c0f2517ba2f61622a06c38b0dbd502e127824b13211e660de8798a81343bc0f55407808a4bbca02cb4300d9500e121825ea803013c25753ff8e5e1cf41ca86dea7fb1a0477353fb8f3e22149ae53f3837a4fca9fcc4d10a314fde10b888ea35705d48d5476980da1dec3b453f58a9a151c0e79144a7e705d40ab8798a7e3468c67153ef8ea6162a9f6c17503394fae3a985828f33090c3cc819ca7d3056452753e78abe15329f2c6810d6d193e3a9864f0b1549e693c819ca7c70f1c3fb53e185ca0ec48518126a7bf07540e684eea7bb1dfc03641a1834242ec35b53db8832116a9a0c2e51dc513360c6835c821b426c08643b18baa4d02107c145076107be13384cd024507b60f6820f03dd068e35e88850f3e067e0d18211033d4f660de93d782be45f20f4c21703d143de8c490f705e14f560008416a7a70da44d353d186ce29b29e7c75123dd4f369e6837d06d225829e6c9af06ce25ba9e5c98d279312e44c853c786fa27ea9e2d08d27873fa43218fe69aab4f0c6c082a11aa94f0e156829f1d9147be12691eea783158438653bf80b20a5287ed0fd00e54ef60219386a73b03ac9ce53bb8a5614b41cf52b98ea2093495c53b987e6339435d53b784a64ed63a7868f0d024d142c543b187620c929d9c24f0d1e05d43a7858b10924ec63cd87dd11024ec282ed05d0c86417a9d8d1ab033a0ccc35b53af8ef201b29d6c64320590d0e3ec8342a75731c49d4c169274b3a9c9d253938e6e1cbc9c953a79cfa34947544ea78c96191c75353a59d2a190c749434382ba0d0a9d1c04d00960d7a9d0c74f273f093c2c552d5804e2252909c25524254ae695c92d507e50d0e3408342a73b027c178539b82ae4e668ca858aa72f0f2c1925395833a085c0f253938ace1c329c8d0a502c91fde76a90db0fed484e3ab92130fed4e3e8a0806ca71b0994873538b8ba6495a893c6eb224d4e260ae819ca3b3090c8ec535d8d1e1aea05fc68f26b902ee05f800301754e1e013806d270b43f44275383a2de162a6d9ceeb053e36ca327c84b10de193a9c0c2ed0c714dfe863806ca6fb096410147778eee105a9bbc60d112932661a78c99264d4dce31b9152a687057c44752578b72495a969d12b25a548ae127922aa1871854861506f8b5e41ba5e2c55317894ce60158416a62f008c99c529389764a4a8f0c25123c132de1248cb68333094c0cc52218b7a42da8f2c309244144be12991e49117155c44545878ae2161a0c4c189225d4b0615393168d3f060c9a144e58d3e13928e1c6f3258103f61e780fc989b15848e1412784de049a3fbc7570fed13162628c4ca12315ec8484bd391722f4a9b0c223045e048a76ec5d10ba63b729aac5b9109d4d1e048860f058d4c1601c820102d94b96852816ca5b711bc07684aea57f00c40d7816aa4c7175c2ec8748a4ab096c95f51ab8d1e0d2a8d3c2cb2691127e2c4881f093d457e0e5854aa2a7185423a405380a608fa897c28b06b9349627f85051d4134162e982809a030b048d34cfba32e44142e292e499db19ac1924ce98afe03a411f4ce3849a0672661c40f0bca43b265bc5552331237646e85b0991b091c128824d12b532060ae89e898e3057c0ae89e098cf0f54916462f8c5e16c2626c55d08d64a042c78223044e153439b87bc83330c0406e84bf03324442441c7571105307e06f84bd0c52127a5e7c72f0e6e1c325e5c761268d2f2631487de978b21ec91e8584978309240f441eb849207aa5dfc74f028d2d9e42887f521ad2cf6676936d17f92cbe44086b696470c1c0894b198a5e1a1a4e3c5c9138d287e2e48037138f0ac413b48b98bd2273c278c8b90bd2287c4e3814d0afa15ec2788b230a0a45b458c8bda964715f42bd8bbf194e2c6615884eb25b6454a278c14d047215f439f857b16322efc2788ca69633053411c857d0e7e15ec282916d17b613c620984f122a62c641ad85a724a9271e50f88b9012e4d3c6538bcb0b7200b45918cfb18de053458f915f138d2c8e9a785c9005a15ec2bf82b1163a09dc2d5800f1a2211d466e8d25082d287e45c809709f613dc27e8bbf197a32ac67d8a1f163a1c2c3338c81065e311250fca1f0b6a32da58ec5c919ed287e58b8025029a457c63189c7a2ae0abc0ca86ab228522e622780971172271c2238a1f0c822f2250fc5790afa05349bc915f0a621aac22389c7269e287c20a8bd71b460a6c2fa88610efe2cbc27b8b2309122c740228025261e01b40ca912318d92c8e6388b0516452cbe9318c6f160b009498248b9812e287c0a685e9165e2d9c27e88b9179e4de458c48b9829a17a4244847d09062c649bc823d0456047c5828b3d178a009445c4b198e6215e42be873f163122e6049840d012e22e40818105183d22e602284070afa)) (q (ReplayFast.packedGroup 6 0x25e49fb939513571544327c3bf0e2515aea60872f0ad6479c839456ba982536406a856b0c9e22d639783d507f60e1c25f8581299d22ce127858528fe506a327c0d50ad61cbc327879f87aa0fea327d4c10ea6260c2b58361070e515c4d7456ba98241ca086c10d0b110aee15f82bb0e5e107e16f83fa85770afc2f494c120fe41cc20f856b06d20df41bb8bc329ce193c15d945c8c9f41cc1be8bc30a52532c25f82530e9e1a342c5884911021a04359456b883e5304839856b0c9e19fe296945c8c9f035439e864f056a1a7a327c5e9097e14a455d456ba9820afc839841f0ad617a406a8bc3049641cc18494ed02ae193c292914c8c9f05dc3cf456b8bd22f0ca2e90bd229a1cf497f80d5061253b418093fb1521107ea60907320fe180415f873d0e9a15ac94f93d306ee06240c182bb01122664a2e914f12f2107c2948858883f175c2f4868d06ee22d4459873d0c460924837862f0b6226f430384b90b16193c42488451102206c35991eb0cfe19e420f90ca8ad7530483982bf0bd215ac296945d0a52022483f873d299626ac0c4818329ba453e0629201229d53763a6868d0d76221c3fa8885109a51bca4bd06312f151bea3793b185fe25ca4d5c0d5135515ae2b594c117860afc2f4873d276241cc3a6868d02ee525ca778998a92f0934a3e53b190b24bfe15a84cc8ad753048398bc30bd215ac4d389990d1e05d4a77456ba98241cc97f945d0bd253740ba868f0ad6518491d52ff8e9a17a497f89a727f603544bc52ff849e1cdc39794dd29d64ec41df884925fe4662837c0c701a641ba15dc73d03121a7c0c191e304c60aeca4b81b9006a04f4900816ca9e3052427753d3a7a627141be8964a7a70dd41bb896ea53f4a7c9e989c4a53f0ddc94f54ef81aa5182a76c301147953ae347836d277153a6a6e89a6a9cf0c0454854e587aa1e42a71c7db250d5386111858ea7e70d841df83c927e5533e1808ab31482533c54a49ab8e9e48ec4d582ff110a25e4a6fc84d20c51e7e0ce879f110a1a0435c54dd85fe26529f9d4d90602290454a93f315354e5612181572729536e1808ab2a9af1cdc39790d8a99f1d4c9cd523b933225cc4ca82470d1e533a5f5c99912e61d540ab8beb042e48eaa30c2ff0e9a25e4a3086baa99b25cc9fd89948f3326bc4c189bb02ea055c1e28798a997453442cc85913395176a6594cca29b0c048a650bd8e9e093c85e868d0216517435d54cb8612535a8a6c309153d41cea65907322995366501830112dd2f0e5e1896505fe257aa6bc30115452aee3a794d704a6162c42488810d764d7434683091575535e3a789ab110a21342c594d584aa50a24d5c6bb26ba1a344d554d38c1a432aa68ca01060225b2a67c3c7277153364d082ff1385532e83989c4a99310b402d54c7837a5022a62d47506da2332a61c94706d62492a60c0871b6152f61e28ad0a89b055c6dd81e328992b5639b872f07b252f22b5c7370e5e15ac56a54bf8e6e1cbca5ec6870e1d52ee3aa83f2856f0d6c15b835ea973029ca5554b78a36116aa5ac5df086552ce63893a4a01f4044321900ea9431cdc3978b1d0e1d36c626594a09b3b367432586431b3d36766ce86471b6152c607484ae9903057c64053b98ea24ee2a57c5bd277952b612a8249049e2782a55c61705ad52a62ab8ae283d31d4c0f4549b8b3a526a145c015001a0a2c84a805a9f970cbc7ce4f999f9639541998f98a94f062483754a59432090c52754a382ee2faaa50c0cf0241527e17083b905ad52761c6818323c606e4838c13d20e1526e2cf8638a93316f49c3523b848e0f1ca37923b03c9523e3a287370e861cbca4754978e8a1d0ca4ac09d013608faa49c30f250d524622d85290865523e2f18298a91b175c2f082c2a917057c4f35489827e0592a43c01b02cd517e112945ea8d351a43cb54858ab2506aa41c175287d449e0df8220996f15c48938cb68faf1f5c43f48978aaa06fc44b548189722a72a3fc847042e1e8c0f3547d82ee1a34a3dc37d287d4c4e98986baa8c3090ca3047e7849206f49f787e7075551e639b872f0e1d51de0ba9454a2fb465410b815922f94ec60ba868f27615086340942086830c341a0547591aa0dc448e5473878e1e82a38c8210fe551be12383c707e551b612984bb0b1551ae2ac93e386ee4f8aa34c1bf0ee9519e2d385ab0c7149c612683c717d60fcc10b92710fe551960ba868f28451ea63ab83750f51518e1a187eea8c3055c989545f846a048a3d4c3c70f5151768b7941ea8b7088c1ff54598876148aa2bc17523291f0e0de83c50f85514e12c9452a8ab1d4c8ca545381d203342638122a7f7093c0ba874d2766055c32593fb033951060ba9440a8a345bc35c41e98486466442488470f361e8c0f4819ca89f175c302544d9cba163472c47a9849e055c8ca855920c6085c3d4462f8c6618baa25c74d02ea0dc4a2054498ab205642c291930335511e1ba8beaa88b39849d4c6431cbd15a626485692751510e13492baa17742ec6714beb849a2faaa20c68f287f05743409422a87b0a1c02d539b82ea093c1b3939a97d7055c1e38beaa87700d40b354398cea1ada93ec2ed05851b5e1c3927d050a1b5a9a2c681268950ce34a817d0e6e1cf441a87dd286546561278159232a418aa1bc6eb038614e2a1ac15d0be61d3434081a2a867) (q (ReplayFast.packedGroup 6 0xe0ca3a4ab7837e06f455b4e558eaa194a6ddd0e11c7534c63a991fc97d7095456ac7570b16436c8db49d788d612ba4d7c879237d26ae346851491cf52b4126824713cd22d6067848e90b30b2c0e483cd077507be06781ee8e8b04fc339469fa986239a31cc87d061e538a15dc74f27062efa0d1c089058506260d1852d068653040d1872f23ce41cc0c482bb28ba0c24a7687a523ed177e3a287430c2e0b5ca5c80a3047d0aee39781a323ce530483f82bb0d3e0f3c170827304ea0b442ef94bf0e6e1cbc38787450e86199c1dc8223045e0734972801f00ee458a2efc2bb29821cbc0d191e720fe0f3c17082d104e6424c30b82750e6e0ac415e8859077208bc0e6801f00b6177ca64863890b31cbc39b929d0e1d1a7e39b87430e7a095c0e483cd255a080c1dc82d102c6058490090930d3e4aba0c4d4c10e5e068c8f3945d03120d0ca60872f0346479c45a9073135e1e960de83c527ad0626a60872f0346479c0c4945c8d3f0144078869f28ce0c8a0c4d4c10e5e068c8f390730e9e41fc15d87370e7a0f3c387871305c219d42a8827304ea1e94a6a9199109222044d5885923c606249174859a0e64a7c42c49ab86c20e3442cc6b70d1e41ba3d2c7370e5e0f3c38792a10cce2b523cfc52312711c466f381031af515a602382828347068c1a1c3d90e6e1cbc95141a38e5e1c440d183870f3d068ea608bc320e60d0c15d837d06120c04a7681570f4a05a434093930ace068c2ab85691541068e3a68dc31d46040c32181a28f4b055c839874d06fa517425f922b020626aa1a1d4c10e224f4c5e18c2920e60a6c4d7885917d6275c1a187a50f4227049c98569898a15a25f5d4c10e220a6c42c8bc327a641cc3a6946328dd275e839874d22fa517242cc9af17864f4c1e383c51362470c4d783c702ae30a4839874d0c465174914855920c64654340947d1092211c10d821710b220bc44087a3247e142c35c8023099e192ca0392b3093e10a44de49afa76225e245ad07d13611c4638883d50e220efca609073178641bc4d783cf049605d41b888b529da055c0ce87970fb646ac18791f6935f53044d78bc28e230aeca608711223641cc5e1906f073e275c88d8bc306e205a40ae83091caa36eca7681072899275ea60911b135f30a4839944b20dd22d63478371277217a40ba8371279e4ae402e827917d51c46397871106c20fec5054711916a1c44a6089af29a2092c3a6830128822a4a4d7c8b50e2253044d784bf04a60c045e189f90d1e1d3c2c58849110250e4a6b49af8e2222d415d872f135e0fec15e914f020e042c0b4815d1a6126be45a8711298241bc25f93b2916b1c44a609073116a5362388d4c1279a26bc4eb94d1130226b4121871093af26bca60872f279a275c1ff822507f61cf4a5094d728ce199485ec53120e310a429149d7978641bca66868f02ea4ecc3259460935f53049e689ae916b22d4a6d49afa9b2275c4d79477130541be8a694e899cb0f1c1e0897697d70e7c161479981be0374553467f8c96191c8364569a8ce526c343441f99ca051a15dc2bb29821cbc8f3841f0cfd0aee06a841f015e5304397879905760f541fd911b07fe0d841c394d104822fac3a68301147e15a45494beb8e5e0f541ff8241223653441fd8361135a1c463a694408ad305d40ab87370e5e51940ce86750f2e1c443ed855123560cc48ec42bba9820aec20f872f28ba2f0c5f5830929da055c2b44beba982107ca2e872f015e1cdc9e9856723861c4c9c983bf0cea2f0c6148beb05fe25e44d88157037a49ec0f24c29849a090c4bc4799a0e65364057879929b6100488d838727e51e664eb840122360d841c383c90f312cbe21d92b28ad709542c5441f8e5e107c8f38b2f185215ac39e827520e20da483750719852107c13a8b2f0e5e479c2b5873d217a41be8a68abb253a478a597c0d518525304397841f23ce41fc2b5873d165e41c494f8377031212e483789bd04ea18ba838d4c10e5e107c8f394d50ad61d3c2c588470f462cbc39b873d253e0ddc4bc808905be0b6ca4e85590f86088c1dd89b0965f0aec614908d29821cbc20f91e729aa15ac3a7858b10a21fd415d8c290e7a2cbca3794e912f2478c0af9071288930a6397841f23ce15ac1b0838d1852453485ec4bf276d30a620f856b298230a406a872f23ce0e34a7483610e9e192c597923b05fe525a614c0d50ad6530420f872f23ce53541c694e906c24ed255dc7370e5e30a220fc72f1576107c85e84bf157642f41b08387259e15ac129874f0b162124440830113f21a3c9f252cf8e5e49542b584bf229f0c049d99419147142f655d838706c21cbc92a856b298242f44b0895b229e192c3a7935d29be22128a7cabb298215ac85e872f24aa256c124874f0b1621244409420a17b0d8485e824f0e9e1cdc32583d528f21e4433a8551259d42f6127838706c21cbc92a80af0e6e507c42488470f361e8c9d9897527ee4e542a883bf0f212aee2b594c117862aec06a837d0e9e02bc8a74abb81aa42f4a608bc30ad60aec05793d3211a2aea85ec0d506c215aca608bc30e9e02bc85e914f861253b44d5810b245126ae127874f0e6e1cbca0789ab27ed453618494e6a17b530405782bb0ad60d845e18beb157612dc17f93aa9577093c3a787370e5e507c424884710a21e6c3d187f528de) (ReplayFast.packedGroup 6 0x511c511515f8ae615d42628a5899a3198c332915e8a9315cc2b885750cae2bcc26084b70ac215cc2b8857515e61bc423593f50cca152237ec1d50dfa0ee2563c39704c20ff24ebcd0f09f632d232bc65713ae14942b985710a4e2be24ebc4b70ae21c7c10e82150ae61c9c26086570a4a10a44eb852909821c9c2b98215043a1c7c2b88a27158e1aac35e92b293af19d42e385c108b614a402e8a2706fa068232bc657045e313232bc4b70cae10a44eb4657896e195ca4384c10cea1c9c2b98215043a1c7c2b884b7082214942948527085250fc57c8a2709663a6431785c70b82116c02e8cd10341521e26087270ae6085410e871f0ae21994a1fc5250a52149c2148a2715f24acc563cac706e250fa989c1cf003d1306a6285730aea15c498984c1290e2bca93fc4ad095e1cf485dc2350a45130685d84c1298a12dca70927f29ba12b42578737045e153a93fc4b72176538493f856124d949fe26094c5088210dc2218caf164e16fc27f94d91a2d49b625684af0e6e49b22a4c5470a921cdc93f51e983aa47a2a70d313298a15d42b8857715d6149c3408af0a9ab15842a353138a561494a6285730aea4c4c3408af4a62742ec25b91eb8eb6157ca7091eaa58b1bd437c85b0a17715dc2ba8571217611aca738aeb258a14ac57652c5a9aa13049898d17217611ac2ba94e70aee12dc2b88aeb25062b5c96294c4a62742ec235857529ce15dc25b94d50ae22bac9418ad709825314a778aed0a5a113450e94e9262553be2ba85710aee14ac57552c58aea15c42bb8aeb0a064b1450e931387064c4aa73d4e7217611ac2bb85710a4a53ae2938af0a9d31414a6fc503195142eea6a90bb0a4a537a989c727042a087438f9312a9bf15cc2b894df15f2539e34094c4a9c703a425954dfa9aa149c85dc5750ae612dc2b88af325062b7426094df15ea15cc2b8857515e61c9c10e871f258a472c5118a5902b20e0c85d86baa9bf15cc2b885750a562bcaa6ac5730aea15c4a6a94df0ace2bcaa6fc5770aea15c42ae846b15d5537621b8441195e13e468554d58ac253142b985710a4a521e293868115f133461b08c2f86e243145634b2d801e521a412c643181d130632094c50b6e130465a84ff0a0a13e468d8ba51a1e209428d8cd1175e1d9c00187f919ce105c01594d4904b04fc2b084ea800715dc2b98002898315dc2b8844f165a10dc6688baf1012209461784c0a9ab1174a6a54db900e2eba408c02b299e204420b44658aee15cc2ba857115e610a4577400390121d9c40a87f908ca000c20b54cf8aee15cca674c2f821630baa6cc53d19c2213c3fc880529a2348aa6acd1b16ca120467354d18aee15cc3068462975f15dc2ba8baea99f024c2324ae98a4a2ba2a66c0450845531e32f84dea98b30d43238d2ca83315b4a0c54c38eba0fea234c60d08d152fe011806ca643174c02187f926421ed494d54b9a36a16748e754ad8d061a1431754a587ce1a743a440ff8496019c07f466b8cd60c82a4ec2f501de0a5aa4bc66d0cd21d22a42c6d3248d520633186610e91107e1288751083e0fda868c159033a434428c547f8d321a5c2d854778c5212f432951bb84a246ea1c8c39123a1430699b90c1265946ee8dd811286970c441a5538d861245328d1c761271917f68d1914c8bef17dc2fe50d78ea6435a2fec5fd21d951d621492a8a8df1d3425f90d71092212c440886f0d661c963928654a1af094c25f858a80e70e0c86b407189ce153a000c073000201c2a32c36920dd518ea31830905fe2612a31ca650602262aa30c01f230a013417b545794fe0c244c9407780ee50f2a27c411081a124a1fac25107e951368dd8110a897060c0dc54418cca13a2a1ccf591efa140471c5067a0ce41029dbd3b71eba3e442828e3ca84314047ad51df897a477aa0fcf871ebe13ec71f541b9eba3e1427d8e3ca8330f6438a540f84c250261ea83f8a7f7035410553f385620e929f3d0771e9122e645c8082a7cb28ac17f8a2ea7af077c0f18e30a3ef0beca404a4d8ab2154c52651d9a3ee47629e7c29d05563b429dfc29d05563b829dcc5bd2671224e2a98892a703185c9c0527b83fe49ea614c24b185147ae37893e6a3570dc48d5462d8c5a47aa2b2c6f10ac9133635384cc89cb17949df4187830e1392950c3d12541137620584dc904715dc411535f805648be9af8416a2d73cac1998f969b2f01346cb4df989fa37e2833d06709f63aa26ddd22f1b7645aa9dbd3b71c8613fc71953b78a0614047b153b5870228a29d5c5e1052547de18291f6a33b1d4c8ce8652a3b3476453e539393e20bfc4f5487990f245329c1d2b30a614e062f09380a6bb358479e82a71d613c26306860f1e114bfe2e2944ea59f09240ac9484a37f46fc43cc8791ca943e6021937e9fe7011c87c4da99cae398c27c8e5a9b2f178414a4d919f2e14147204d519aa2141427d8ff29aa33f5c27e8fce9a8736446a18d4909f235426c8cd910a0a13ec6d44d919b2e13f46c852b98c8235c293dc035291148ee3fc880508d148be8b584fd0a0a3d6a8fec249281147de17d8aa2a3b30bfc53451b78c1a3bda87ec84f004e43f276fc04500863b7a74cc67129e1239e4738e98a29f0924a6350e186e2519274cd4ad29491a7e870869e9cf73a6427c8e7a978306fc2aa8bc0a29b1d541fb50e1a98a))))) (q (q (q (ReplayFast.packedGroup 6 0x123238bc0f30e2d399e7338e6d0a6a39aaa62d36721ba05140b7549587160feaa43c38b0d3a0d6c11290e8a8d319b427454578f8e4a22957c257255d512e1c490e6a85f095ca17543f861229f2a15c2490aaa45eaa11ce9709f64152a09c0a908e94f461ba93d0a7eb26441808a68a7af5254a155363862e0e82991c9eb0602257285dd0bb07fd49869308307060a259298ec4bf12fd4c6639690e6a627056451b40c1838a096411f812301824252971c157033d4a96113872f05e949be00d816aa4c3257418489f0a4931a0c34285b0a47b0f4c899521ba436192c9d6521ba056191c81f426784ce048a8fac3671529477ea2b8307060a2712807d077201d475e535830113251a6e34d86a70741472e3ae931c9943328478851bf857a4b828afc3d524112ba65748bc2a24f00c49b1459b8b56166a85dc22705ed423e01684169d8f0a847634af98b72041c57c4ff38056024405c87830f1642d440182c70b26105a7d9c0e705ed3936371875e9b5309242aa85889aa315b424a4d1f8d4e504a5f9cbf326a9347629e8e989a134c6416447b184c2512a2cdc2cf1121136e022840b0ece1d9426d92ee89a701142e8840b004616d413780910c1e166c3d888070ee2134c97741d78a8a075a3f8c0df048e0f6c2bb938d158a1fcc89387f087231a741c847f18fe221bc3f988210f260c243aa825128ee18a406f85b5093a044430680b10c42429c2344cfb87264b223dfc6210f7e423a563c761158d33d612485550b0a48f429c4cb985ca4d1a659c0d5041132b629e92e69957010c0819386994709840db90e687574a941d54c9b8afa486a64ac309097a46fa0f7c0e703dd084e0de83aa822b011414f85d500da431c94d410f821e084c08a47258e9a1fbc3f8888110de1c9435d4c7f87be05d43d74c61a332143441688469883037c8ef4c2f8d420e941ae453b8b1248f429d4c25898651d23c8c6f30f2130361ea94c284f70c1c13d80dd0c5621d48fa811297d30c0431583ad8ea6435c25f83ac8a7f14fc2744b9b9aa236a25c4ce9925652d8626892bc969f067c1269248962717e42ff85b095fb16f42dc85bf20d92be65d080ba95bb16942cf8604951f16a42d186048fa31a741ad4445a5c60a0213ec00707ca0f9c1f48c0d04fa2fa456e8445169e2cdc6208af90fa22c4c14f82df18fe0ea45478a63068e0afc6304af9981a32cc3218cac8fa31f442228b3718822d3c606827d15ba2fa41f283e905be0b0463f83a914c51f466068007054230ba222cc0d000e326c13e8be91966303456e93470f821edc00383b1192a32cc6068643195a111413e8be91966303456e93470f8a1e2499180af16262bf4994427d981a0b6c5a7827d02062c4c16c8c7f184a31046518b8884fb09f416c8c7e84fb32ac13e800707ce0fa46128c4117121f445308cfb16c11f4616d8b4f184a31045c493230fa202e46518afc8fa332ac13e8c0d0f061e143da87d117362be41854b89865e2e22655cc0d000e326e14f82a1162630be6808cac84fb3034180827c90db00a40ee80bc84fb0fa41f2926b193632cc16d8b4f0c1a0b6463f8c25188209f457e8c2f266e32e43c5886d221109f616c8c7f04fa328e65183311971328e8cb82bd0652318213ecc7f07d20f949358c9b05b62d3c9918409181a001c136822904620f9c1f18b89040600a409681dd266e1e0c3b2827d05fe290a617c3e907ca49ac64d8cb305b62d3c9918409000e09b45898afd00864cdc3c188050eca11a409b812d0a66328c9738b88984b337c6648cb906762e225cdc007057a0afc5898cd319592d861a38c6095f30fb46304add800e0b945f44ad7849a09444b641e1a7ae36e40f08dd4814302842454a539a3a294c3238c2494a733d422989cf15ae32ac52984fb15ba347a576c26f01221d92574c36720dd2b769a78d0895af2d842248082958709b47f94a538a0a13e45cd934d1a112876930884e910f221c72984f91c99221e28284fb1f6520ee0e7814a9067435c86d938c8ebf155c937471b8aae1e848eb887a89831c6c38c84d10a3214e41fbc83b10650976a34819c840f0fa431a8748834315dc10381a10ae60fdc2ba8ae8840f0fdc0d084c10cea1c9c2bb8215043a1c7c2ba84b70aba4a0c292852b0a5a2b5c5768a1d07062b74a1186b714a60534443825d0396081c3fa83bf2975157e2af816e87ef15d42b8857703422bac29385750ae215dc0d08aeb0ebe295c1fb84c10e4e085410e871f15e21a1c33a86670a5228845618adc83a7074c9894add82b2508a561c36106e24314561475f834215dc2b9857115de158c26081a10aee15cc2b88aef0aea2bac1fb8cd10a93149c34343f78b9213020d0c1a10a92130425b8705250106862a483f70ec606843af85250a5a2b7257ac26507f10fde25b85490ebe06842b985710aea2bcc1b0872f0e5a10a429490bb144e3a6461741a18ebe152439784c10cea1c9c2b98215043a1c7c2ba8571096e2bd457984290a5212cc51380e90d6e06844ea888702161fd41fb875d15c52bd63ad85488ebf152457c85730aea15c4579875f15e92be62928549098215cc2b886cd15f142ee85d84b28caf11ac214926c8a9312dc32b85492396457c2a48567096e195c2a4858f04c64fd256ec5730aea2b741c18a22a7eb12dc9418573043a1c7c2ba84c515ba) (ReplayFast.packedGroup 6 0x23c2457c91d02ea2352263c4c729611b86043845a821b043436bc40d0822132c45a436f81ce16bc00e85a300260b2c1e782f122ee09dc1428322821b04341b788af0dae44542d1801304ee1b846068361072a0e4c47d88c50d1e1d341259482924b092c0338b2291d70c1c47547958e9a1e5236bc8af021a1b5c1b7479581be12f431483070be61e52475c5f30fbd23a6491838911c91e7e129919c8daf1b5c3ae9115118a23ac130944a8daf1b5c492879e8daf1b8483086d7222a23a41be80672869418688a88ea924b1b5c47589251cd7096c95d4e6784c20e240c1931906b524a639e82f291fb237c8f488ce915f04343ae83d507fe0894606836122be481c1b785670dc209142a884b50b5e168c2d685a9081e104c47e80af0ac2399c2b884bf115e39ac46f88cf178a1bac3a9862922220f744944e6b82b222ca733c245129a24bc472857701be0f740de8bc10f5b1eb491f48fd821a1d741ea83ff044a30341b0915f240e0dbc2b386e1048a154425a840d0822158424784b7115e15dc06f88fd125e23941ee81bd02b249e45e0c40f082605d40bb8a8f92464acc4a948fd803a07640098167151e23f44674a8f87ba15dc00e81d90026059c12285af0b4616b42d4840f082623f446f8bc50dd61d4c31491111253237442285230d12214a47ec361048a16bc206841302b2161445988490f36067c0818b1d1b7522be2078413125225344a588db178a05644a491c72566247a370c6e123f22302370c56d1152092425a88bb0aa218a43a984b90b12211c42687a311fa230c3b084b5117615dc2078413240e2f2c45888a707ba06f437088550d122a3ca4a83ff115e089434a852311792a3e1df929891fb1d4c2a8856d1152092425a88bb0972162442686290aee103c209920711620f7437088550d1e1a34455c8af256622f2370c41108261b8437588bf0eba0f54a2d854e87bf1d3c2c1436f821a23f425a88bb07be14ac46084b906de22bc29788a71cce4fac42387a30ec243a4a4a822304b60efc94588a9117e05645e0436f87be2a3c1b78bcb114d0dbe455852b118205d41b78bcb0ec21d4c92a88a7232a22a2547c3df0ec212d445d92bb072a2f2ca2182410446096c1fd88a711824a2c45483bf0ea612e445f81bf0aaa055c8bd43df896a22ec73583df151d39ae46184b5117639ac2f988ab07bf1b5c1ef88c120c243fa1efc8c30e9a15dc45783df0c521a3c9fe8853108a12e48308582a7fb16bc00e841108261b842a388bf0dd622c419181eaa1ff230c2d7801d0b46103400984130a5a1a1c0b593fca0c3399c8304e6b9cd6418687f88c09cd716bc2d1840d0826399c830903909f21a1c8344e678ab2154c4548e6b117d23f60868e6711f950ee3a6875312b14fde84182f69ccf007400983d31cce33ec0b593fa9ccf035492a872f04b60f4c1fc801d003216a4009908304160bdc14b838902d523f6086944f11fa399c2d780190b4616a43ae94e5181a0f541ff87370e2a089c17b829707161a1a9d9c3d50e29399e8fc8245240e02bc25a94e91cce4ecc32793f70aaa24b29fbd15f181a233c1ca93f712614ece25a94e90dae06f41e293b30aaa46ca9d9c64f22be303449088df06c20e549d989569ccf481c497801d0822104c327915f07aa50ec4aa88e502ae0f1473354e9897e12f44a648fd896a23cc47e91f911f212ec36b88eb11f253a447d94ef872a3032a74d4d922be2312a6cc371276523f625a944f081a104447e848a9b5f23ac95988f491fb02bc26488f311d20c1c47c923910b3426442590d68f3f168c009827681ff1d342f980fe8c9f1044209933c8a2318a469841eb8eba0f2ca2d914882a7383c6d781031f21043645b85110e5e1cdc086815311e207ac4a0840d0822366a0f5c4130822151c49d81bf048a12d449b84bd0ea615542c488470f46513c057864f03d5054e1a18510821b144445b87370e7a12d449b80df0aee103c20985510ace25041299111108a214441c810d11e2158c42c893b124e0f740e1887b0f3e1eba086c4b5126e144445b84bd01be154447e856712824444422881b238a211c3d182530c461d4c24f889d0806158449d8461037e5364057810d247e079c022802502a6539e3b2877900dd53663d087c3077e53629a1c40f08261a3c346891d256624e2288c5112417132467ac40d0822159c2454511916e2504a7088f10a221d4c25a8937097a1034208848b091e15442b080af127606fc9a14511916e2504a7088f10ea6094c25a8937097a10342088511092615442b085891276211c0af87a317821f0c1df920b124d14462088413015e121c288933d127514463a98253096a24dc31484bd01be15dc2078413037e15546d491b3093e211442683bf244a482c49383dd0dd621543ba8cf50a221e7e0b8879ea9c3035420684110ada124aa6cc2e10596249a6cdc4c9091523f647e94d5127523f6a7088b7053612d449b8d9b11fa53744a083070a5e251c2a985f31791366e25a8937097a037ca6c89410ace103420984c91b1e36642798d9aa9c322dc14d84b5126e12f406f805d22b653644a094dd84c650c2a6cc30729aa24ec12981132132212c2a99110a9ab104420986f129a912d631b840f082203cc25a48fd916e235403388fc9cdb03542494e6b83964a2a72ac3091ca9123620684110992)) (q (ReplayFast.packedGroup 6 0x22fc3158253097e435c1808be9108a34c42f585ef10a61b9437490ca838715c422f83dd0c52070c42986e50dd2118447b84dd8492156483184d5908e1e8c3e14461897218a4450856d1b3211841849171117d11862b5884b10de09542018d310caa17ac26e41c389722114831856b1b3223da05fd43b07ba0dbc20784130ae61bac0e180bf151e24ec42988550fd620dc3f484d512464acc4a984d1257a1d7c28c88f908c2084426588c10b9e0f441bb938c8b9f23a491e44d58ae650ec49d836f151e215441b88530f2e1ca4066895309aa118429488e506e205d4a0144d58996230449c852911ca092c63f4461923a4672066c4d1282102fea1d836f08c2135426380cd0c5218ac48688930aa6043448f836d1daa3434424863d017d0336a1d846109aa173c25c86eb0ae60f741b785530b06211442388530f46132c066895104921f0a316c40d081e1b822e7c4c70dd615cc1ee836f1126154c48f868f10a632dc42288f30b0612dc06644d58dd615cc1ee836f081e104420988930aa622f4455868f09aa214c42283df096e12e493f88ba89ab18a431588bb096a22b2230c1c30dd60f7412984bf178a0dbc86b8845107212fc12985730aa614ec29c84d508c2242c44f85cf0d1e214c314862b129212d448745cfa1ae212c4378845097e100c2e788530ca61f7c345860d09bb17bc8654461a1ae21444228253081e104c23085cf10a61a2429181710f5e037406f84dc8b9f18a431584dd923e12d44824461a1ae2114129868f10a618a43158461021a0db44194461881e1044209890d126e49fa22fc40f08261a34347892086df4b2c90589590ae22294201840d082250ec32794d512ae154c9458845109643cc40d909910de48fc1b7885308be246436b88c304a644640cc929701ba0c045f492050c1e02bc08985b50b9e123c26185f5129e216c31687670f661a44977445f914a482c4ac943b0c9e53544ab928b109220bc422881b1096426443788510fea48fc08684b5129e117c36b88c288bf09542a98309271a395491c80df183e4a4c3ef81130ba2117c23085b50046011415785f522862fcc42d819509ba14221b7d23f2516212c43788451036482c4ac94d512ae154c32788a508061b9c371922d096a04344a7836f11860c2472a8c1f0fbe17442da90ca86df48b4a6a89570dd60dbc498522da9aa255c37589310dce48fc945884b10de211440d90f3241625642a9864f2876229448c922d07a2095417f9169128234c41df85b5252a230c263894f24321efc4ff522d923253544ab86eb126248fc945920b2876256445283cb252a48b446152958806094c94a52cb87b60f840868918a47f482c4ac84bf247d4a2e905895929aa255c2a9943b21ae160c91fc8c30972131c4a75029881a104c814850520a93a2e74b84f91ced3a16207841108263a2c74784991d09471e27c8e06a33b1034208848aa2e3103420880cf092543fe3ae91e696cf2d9c2b550e9849e4e6283fd23d07a141861b094c29c9b464c2c34daf914e131c46d48cd8b5e168c2d685a9081e104c346868f11ba4acc4664d9b84a6459a547c40f08261a343478a8e9273037c06e893891fb104420988fc923f103c209891f25662522455c40f082622aa482c40f08262414959890e92a3103c209868d0d1e36ba490c951256624826ccd11507a132569cb83f886931d741a44b238c5232524a3c3db07c2043448b49418eaa0bfc32a493b8c5218ac49cc94d096a245a49bc4c31219249e1848301021a0f444648bcb1231242e1848301121524762b688f89217043448748fb81ae12ba478c92b23d2254246ac69d06b1137e2ba857309bd23163c18805164922de3b0910e916b0074009816c915f1a4c25f9204913b040c04985bd1439225e3b083fa90870ad414b47ad8b7a213a327c62b0c52253c25a89188ad34e1403744db8baa15a2260c6df091b1cd438743d189b625042b8848d021a242c1f0840d0822131c49b80e109960f4444b80cd11e20924260848f127202bc294864f0f5a2352066c40d0ada033424a44c1912e210c42284c0912f1234a6a893b0996136c4a0840d0aa2155445a84948983136c4a0889711aa05dc1e894d5127613048cc4897a9aa24ec26d89410a5e251c2a985869087123426383d1021a242c49b80e109b625042b883e110861dd40bb88d487a3535449d848d037606fc0e188f1124e15b41e892ca908720e44188019091a131ca6a893b09960434485893701c2136c4a080f707c210342d4818f010a52442f4852f128e4d0c3a784d11126154c4d5892722e244ec4788897081a104c10b817b0a6e126482985bb1b32223481444c7881e1044263464f881e104c9598529115d136e8d4848d881a104426d848d1b362502246c4db0c9e24ec24680af021a242c45b81990aaa035447844db891a02bc45b810d121615442b381991281123626d89410ace136c246894089b722dc086890b289e15440cc84db0ac224ea26dc8b7021a41fc25f8253121618ac2a8919d09b644443ef85b52152211487988750ba644643078839113a100c2b690cb11e21b8c42144db916e12fc1298753021a242c315907f01ba22742018551233a44443ef849f108a212c2da85d121e6206c41c90992232471408980910c26008c86586210ada158443288f11276136c72648b5819a) (ReplayFast.packedGroup 6 0x742068013081e1044209846112a62554297816b11ca05742688e851cb63a3c4a686dd0daa131c256845b1d36456c9ff805d0c9619245a783d088c303f42a88403003205ec05f85af003a168c2d6840d0b52004c20784130a5e05ac08684b508b60174230830311ba237c6d784d11d0a3f8c36a9028896b02fc2d1801306df180c13b410d897212fc6d7810d1292131c45e410d8ea605ec127817702ba164207ec411081a122c00cc0bf0a5603f425b817b017e100c297845512a623940bb815d0996230449c824b033a1e743cd90990fde24949c688ff021a00641e840fd896e12d402e84cb0026168c07e810d07a209dc00cc0bf003216a41ca836f05320ff225ac17b017e00742068013082614bc22a816b1a861b546bc8d7d09f63502230c75302f60574915445f88aa0ff207ec17b04aa484c22f8833078e0f0445480fd1161117e83a817b06e10f761e091ee86e31d5c5b3436f817e1d841fd83c907b9033634a80cc84bb15643e1417b86de09740bd436f82f602fc2978371114e117c1b0836f06e2482c47280bf0d56249c207840d0c06116c25b825315aa0dc42d685a90806168c2d788dd003a004c209816b07820cd447e84d11c75117e1b8920b11ca017422a8371114e0c0e12980bf0d56103c208875321ae249c25f884b0606426446d88fb022505ee05f852b02f602fc2978371017e1aac46388e5114e435c25f8253124e1d4c425920510de232425a88db060618a493a417b82f6117c29780be88bf0dc41b988c682f70d840bd83d08807149c05f43fd8c060b0a1eec0bf0b5e0074192948686e30d841ba836f981a0f42181c0df0976459ca36425d817e180c265862c82fb1a741ae417ba34602fe1b7817b017e05f41c1830282fb104c20880bf23d20dc40bd825d049e0dbc3a7920b07ba25440be93450b0d0f7605f92a102f6063c90585af003a103c2099383064502fe1b8817b04ba093c1b780bf11da0ff4a6a892d0aa6161c424879b271205ec1b78361070641fa1b8c36f04ba1d3c0bd80bf07ba418ca6a8849125a20d41fe919506e22d8422f43fd82f602fc0ba817708bd0f76379841306de09743a7817b031e482c20783fd070645f48ca81710a620efc291872d07b90ff637983d10eba0f2c18183dd86de09743a7817b031e482c207841320c62124440919502e214c429186890d6e19d4387430387a20f2c830425d82f6482c1b78947178253544aa83031182092c49c83dd06fa09721eed20b11f224741ee425d8ae60972181d20b02f62f0405f892f06de44ec47c83030ea2511a181d20b29aa255405f892f227623e40df817b02b2090c263894d0ae62f044a3810d07a2245c3ae83cb04ca03841fe836124f105ee36b94e102f509863408377083d05eea6a920b02f605f60be85530ab223da0bec8f90aae25520bdd4d524160dbc0bd8261128e2a3c47288c111f2255449c8461037e09142b98303124603340be85968607482c46080bf125e0dbc10883d108060d841c688ff0d020c0c20f4403817e482c497821107a20dbc2d7801d0b46103400984130d0e05b41bb8b9a84c31d3c2c3906304a622a2108c2610712141a0bdc40302f60844a6a836f09a223dc340836f241653544aa80bf11fa21244408bbf06c24f8c1e882610a0f1d741e583fc880705ec1088849110202fc2838529080615aa283c36f241611843a785af0b4616b42d4840f08261462201c529117a23d40df850902be482c230825306de1d3c425886f108e1e8c422881b109220bc20684110a1a079c05780b3091e12dc26189491216037c314865326ee4712108d4d5017e24b446784d10a5224aa0bdc8451072212441a94d5241602fc1b7817b113624bc476892d119e1d3c3af85290e421b8c373892b0a2a1a04440882f06de100c283417b90922204905836f0b5e168c2d685a9081e104c0bd84610e9e084428cc8dd119a4acc28486b706c21a7c1e594c284230dbc0bd88490a5223d4340821088c31184472417b908a20e44248881105e20d4a6a920b06de100c346851502f6228c47c895511161d7c30887190dc61424283c6b30a16141c2e885b9005a4542284c68106dd05ee1b794d502f623dc3408849042320bca12417b86de212441a868d0a32085c42288390a6e14e430885cf0a1205ec282841308aa22d46a48027112a3a720bdc5cf109220d41b7868d0a32085c42288390a6e1424282867d0e9e05ec10881710a1e211c3d188812416103420785310bd61aec2f4863d035e116a2f5c36f0d62482c20985310bd611640d78e9a8bd70d8400e801302da17aa2b4c0270ad117ae207841108263a3c7428d49037222341138105095e079c47945098cea0dbc3a788350d1a14640b885150a1e2204417920b081a103c20884130a1214c40a685eb2052126431e86bb20660d8422c81b9044e12bc25f88ba8c7b19d4206840f082617a4358845b036e2e6a2f5c413081a114c81990350c863d6a2e7c36f0d1a2124440874f106a145435985d1108a20e428c82170a721b8c29b8611105e100c2858507005a16e420b87f90f66057c44c425d82b209722b5c411082623c2230c52912a5117e207841312564acc48d40bfa9aa02fa1eec40d082239b20e1cdf7238e380205fc0bf19ea132405fd43b07ba0dbc20180bf1142255422f85710386252c25a84c71222))) (q (q (ReplayFast.packedGroup 6 0x31645f0802709b3183c44a41258072171490e80a114a60e4411e874305ee0d8439f823906ba1c2c398822b21ce34045dd8c3f068e0494837405789e217146808361047a08e4398822b0e7e247c13c835d1236441487384d9065a0cdc02b82df023a24c45a38c01125a2c2a498c0a1285a294a496c1030c064a7a02bc36100721cfc11c835d1a021ce41198057187d13661b084f112364d3401c873f0472247c13c835d1a021ce41198d1509b2324c1948c5b00af04f494783bb05a2007c220805689b3102c59a8043186e09e411e874305ee09b42be822b0af60b7c16c811d16d62ff469780230206024465c82e50f8a267c4ce84d90ee1246e1b0873f0472247c13c835d09e23404398822b037224b44988b3512360a8c4f6836321ce27c2498c92d1b4615f42bd8339065a2e345bf934b125f13e45cb492d845608e42788d0106c206e439f891f04f20d7439890e70c06282a48fc4f10142294c48f8339065a0cdc495891d176650b45dd492b8b8a1d0c11e8b6f170e0ad42ee82d904ee0bd4493c00d0529247e27885c50e8608f45ed891d056a17745d58277066a00346499253052913c604189cf09e2020c4e78339123e248661b86431a5d247e4e7832b066a1724041827906c2247c49089239802190c62c49218142294c2e4873f04720d743a187390466199c19183210e1600441dd827705a622fc161844303c1247e0508a530e161a1c3338c3e923731f448d8baa923b171415a91049237065459a4919923200b40138b0092332e340128b16908715f42bf84328bb7177442144338bb610ca092c23d0456049248bc367157d05960188164922316948e7490f8c8630da47fc105143923ee2be857b18924d2c66e47518afa15ec62c934b1a21047e2fd85b081430284226811f09ee273a050c11f09ee273c48885510b821b4434385ab08a6028424a411f8e721cc42a8871312224d3c47d811f194e14045cb8c1102d231bc0d78b1f0ea20b7c47f4751810622e42bcc75126a9047e48b891111f6243c9a7844f088e2c7c678811f16b211fc66e8499086e331208fc23d0af208ac2bd80af03be041408f89810aa625fa48bc44d139d24462a887390e621c32487c90f0aae15e42bd857f14aa1564577490f8af215ec2bf8a570aa62952486c04129cd242e11c822b0da2455c22c81b8920b01e400f48ff8aa21134229849491f70f6447d48fda46a31d247dc551045608cc65948f982ee43a247bcc59066634ba04bc043008a025a47acca726b63112479c69528210e4694e813d21160e440b548f18de24f02476c78317a1236e3b592c1068a236a474cd1f073d2396129811091bf33f48538bac91bb132424848db8bea4bc40374057847208f402d405380ae014a2f1c2790bc6177445c48cf81e2007a466c70b0cca4f7c8a448c9897e094c8bc48c7897a4f22461c6f10e1d230639e872f0dbd0fc60ae837502ee4fc41f840c381862bea365c3d904151afe2ee85c10d961afca40861b0b6121fe3da8d050eca0b8c689482d8d1a154c26892b70b0d0fde35c850b105a21fa060c3f70199004e00980c0917f004c92448bd80264a322cdc0130b3522ee0098b12916b004c96241d38026074a458c01328c1071600981c48bef004c2fb48ad802651fa455c01323d922a600994ac8517004c145462f802618ba453c01324e5039600980e4914b004c96948a380264802450c013225522460098890913f004c883420d8026083244dc01321d9226600990ac90ab004c84a48538026424a428c013212d007e009801e8b63004c2d848338996517a392c5f30e491fd62de888c8a331464247425d849209723f6c62b12811d46151932086970954419417982f20d2a03bc0ef00ed16a63a885a88f631d84a4a453f8cda14fa3d7c6f1284d1dde1c487b08ebf095456b475784a24e32374c2b3297101c60e780708dcf06845c946e583423072370c1a1193d1b5e0d08b1a8d3f068467c4691834233ca345c1a11895194e0d08c6a8c9f06845f7464983422d5a31ec1a119fd18b60d08cd88c23068467745fd8342340a2f5c1a11981173e00991848b5f09248bd45ad848651222d4c3832945168e35094a68b2f0dd4938459181e253222b5c24728e514de8bf90f68a3312542b184748a1306dc045426384c6163a283c75b241d131e0d08c86897700ac5e844b5872a225a230c5f30ca9104e397923088230bc4397822721cd103e1288b2287ef0fdc43d419f82ae019c0cf440d8f461fb41f844038b7e009c1a3877709b50076314801c87bb1b04366874887a3140427d8fec8607089c117847d08fe08120f0c6990bcd05ee2ea8ac2821b07846ed40fd8492091c12289c2817f2174a31401d8eaa274a00cc24d0bfa338a009c019017e0074009840301fa1544295852f02d60c0c0bd8953021a057425d417b8606004c05f84610a5e00740b5852b082610448f4801902f610342078177096a24bc0ae84bb098e2e6c36e845b00ba0f740cf83d10f2e0e2c3ed949312450f760bd875507b9131e0bd80bf0daa1b4472f86411cc112ee0bd80bf081a104c7478e590daa3a2a25ac303017e100c07e852f0aa2043425d919327d50c0e00980bf0a5e14ac00c85a3081a103c47284b508b6017418188a70c5a09da25dc01902f6103420792b1096a48da230c0bf0a56100c00c817b017e) (ReplayFast.packedGroup 6 0x1c324a0c8b5124124ee1b48abe927311d449bc1d30a9524c6114823b024524be45a854692573cec0ef8dd2924f101c2058f6892474c0457687829243186423a47bf8c1e1efa238c4710c3d247e24c90c09237048c9b0814b01c907460e88919839a007a485c195055243f247fc023265123f611391f280e74e8486d807291f7459424748f785aa0744901405580aa014411f48f5897225b245cc02711fd227e7388d8b2016227c3c0880311ea22e480348f5a6aa362a45cc8b9089e362a45cc5cb032a0ce41958da3203e3e94226866720361a1ca608447086e22e4295852f2022402c3bc80450ece20f425c84bd12d922e622684372036402c44fc2af1609152698486650a91227644e889f1d3e13fc73c489f89e613d4740489d9cf63a9244cc0a7047d015e34e940c80a7015c029488d80ae492a35fc0570d7d0f7602b83dc8cd7015c335487f80ae4e42421c05727ad1f5602b92ae8027015c00946c580ae1b123b8c0572665081e02b82068ea3015c676474980ae525a3a1c05729011cfe02b94a48e73015c972473180ae498a363c057254d050e02b81428aff015c926457d80ae440a177c05705dd15ee02b86c68977015c44f446780ae2262222c057214910fe02b8748847f015c11f443982b24382206c247078e10342b542b78b4e19a41af82b7239d0f4e2ca8466867f12fc540430d820a223215cc1bf285508f62d08604847311e422d422b8cb62f52092c5a70d0d02861e983a481070afc6d140578472015c1df88fd125604940508a53047a113423e937901062f4c5eb822b04da13f42db867b0ea223ec20494d28457020c1158920847b08e447e822b024a15f42bd823d18b64d2c8b6423d8472015c1df88fd1256049427e850511e908ce1009276845724dc02b409785724cfa02bc125061a015c9a7935b18b5015e1868239024a015c62d8c4f187e46fc2e48b0b012e248c0414097847223f40928b7f004a04bc20582bf1b4609dc622800d006e210c5a38c4703ba011404b8be126da312462c889d1801025e57687830975015e39c823300ae0eec18680a114a6025c24482e0812f08e447e916d0472199c2e4843880af015c186822b0106273c04b8667163a08e204bc2db058a08e447e8b3d16d6025c59a82bd0479025e0ee802901263454097840b047223f404b823d05622f6c61b826d261508f66d1916c84570b6c162830d047223f468082bf1b4624641158b3d16d62cd465e8d2f113a30da115c2390cce521202bc30d047223f46448b871926102c0978667290a10fc16d8b4d26da3214049823911fa2e1c1868c93237e2c44012812500ae0cfc3ea87db047a1cc42be822b010622e45eb8097054e09b4222877105c61eec94d928718120ffc08e94ca887f0c3464985c90cce08e439c8233077610e69b38321002209dc1b7c38f25390c362bd857d047223f421c934b061a0dbc4e74439824a30fc19d8b7e861b0c341b7c33b09fa3222186c239057e23f46d1892f171908e639c873104721c3c16c8057061a34045878125187624c45c180250af615f49a58c6f025e171416f8b4b08161d0c11e8be518f2301417a826f176e0ad42ee892704ed09be048826f0086246a186c0570af615f40928c3b269631bc11c937b18f908e602b81251876199c39f8239061a22e413c835d0646004419085c904ee24dc3a1873904661cfc1dd836f26da0b6c2d882c30bce10e421f848e86df1ce4119924e861b242c02b8125123e30ea092c125065e015c198836f061a273c6808b0f170624745db8043180a1b44226915718c6063c2298c7918da16f4085888c86df2eac1b78c74861b273c36985c108b23044220915716022e440c7844d08a60afc5d38045171a2e5413b85bd006e22340828b38824b0c3413880570e7208cc092812d066623dc62f83b919264d3c8df8c891622197c012857f010622e48df8b1100860a9c5eb934f1912102c36a9157163a063c2d58c9100de1de45ea887f17cd15fe2e4857b0afe0afc6d18277001e00dc58e84530b56475247bc12511ee015c199893718f924b61618da291ef04940508a530e1623da487c15d178523de496808306660c3448788f6925b0ccc1868d01057e0b6416f8da3126e24b45b5493781421c2c529492d829a246447b8bfd186e32f459a85bd0122466a092c057024a24b45c1892b939e1d0c11e822b1a020afc16c8b0105be24ac17a8b7316722dec08e82e5053e040c4c2492d84e2015c9a68c7511fa31bc20581371a02247458782df05b231e45db8b4b17ca301402180230122246e92d8cb889e30034942436fa46a31f2092cb8700ae317c91a8c75170d015e0508a5300ae13c4092891b1802247c5bd833506dd247e2e28039243a0e4248dc12500ae0284529832906df1c2c60441258e6208ac1b090e700ae13c468082390e7e04940dc836f06b61b44505474792c20d8c4b2436f80ae13c42e287470e861ce411e873106de178c15a8277001a004414a91db26cd0dbe02b8667045613c4680812504720d840dc873121ce171439f835d14160c8c008836e824b1cc4115836121ce015c27885c51a0202845298739047a08e42be82330e7e15ec01c921d0e160d741c883b9024a0ca41f68b0b123604745a38103134e26c44e080c1137d246e68080390b8a48740508a5307222c2c24482db188a)) (q (ReplayFast.packedGroup 6 0x52c29e84948afb49741d2839b07ce185415b8443197a02fc9548033011614642a2826b84d615f26aac92122a61cfa62dd2a918b6148a15bcda307360f9c1d2925d0a4e355430a82b724ee4afc8de86198036146215bd45f0daa12546dd83e70a7a14fc9888e8515ae0adc00d93728c2b185430c8ad69d1714f46dd4d55874a149c36a925d0ee6346424a8e851b7520f667c8d551d1620f43b387f9082e3a7e3208f609d1738d47b8833b1e893a1629e84ea99f333e4016802b1b7122de170910f05ae1cac1dc88b726c530fe8da91610b923ae47c182a52635301661f8c0506ea0df453f4e818d0a12ea47ac76124a9186e47a89668bbf12bc25692a9044e08d42ef46178c36185c3614e7b9492486451e4d25a74e349428090689cf31d645474e6d8e7a22c272dd457255133ce679830527c9376e6ed8e559f2a0ce471f45439262125424794e3087e150c23a4ced859e33b2700c23f05d605f247dc5a50b3e23ea6f8d0c51a3a4aca6edc2a51c2a0ce47604267892a099c0718bd29b933cfc79b86411e7936f637e82e099e30c1c6784daf9c820ccc7954d99839231e237ec6fd24d5039607281b29aab3e5471f833b1e9d34be25986738e7a1cdc339862e9a2b3d4c71885051e851bf637e936a82f70244307817a963f123c58f8494847b169c11e4d138a7a4e0a688cf411c5e14147984d059e6238bc27d8f38916332f43b988b1017d33c618289c2982b00cc67880be98272f7460980991829231e46391d695a712fc25e8ad29a07261c1808a60918f0bec18389a2867f4f2c463833e99ff18bc2594cf99bae00a47194cf58be63cf2679d3e505f628f2666d0410a0640e2540d4bb23de484c3f9821b199a2a02678d161232133be68f853099db0a3c2d84cc18d4222aa5d6cf6d1d7a2eb47bf4bfd97fa3c6a5d6cefd01323dd23b9c01122b114de27285e50a6d15fe0938773175907ce66081f30afd10e6121843899bb093c9c44af98486337215bc671056d030e07180c291ef00ac57c459b8b3e166a075c0eb11ed1bd63a79062830312f48d64077830201da038c6f500e1338e040807b003d178e13c85e28fe312f43f84a1d804e287266ec17721a1336618291f6998b1d348cf471b878a1c6a660c165027615fa65ec00f21e932de00f831d839a0c7247dc5ab11f515162a2848e98db199c6364cb3837a4a62653cca714320de453e4ca786ea0dcc4fa4c9f90aa0d6a604cc09193d2b0e4518ac296d713dc5b59036981330241bf838515cd327e53e8a8d070627d248bc91706ea0d8c504431d863a0eea64dc145047d324e4ec8375145d32466aa935c99134f3c75982a51e9d321e7628f2f05423f1a642cfe71d8e3cda63fcc7f078e0f145674c7f949e0f045234c7d878a2ad218ec2d3063a0ee263cc0a705ad1aee34686ba96cf3b9c5b3903111392d865b0843e98eb12042a54c6fa2a612042734c6d8cca052a2c3d16f0b0d31ae3a7868128a2418a631c6f1087d317e39b871298b73a6415b84ee98b3141427e9002989f141ca204c4b84f20a4c2f1c0070bc5312668f84e525650fc612683f0988f3bcc7a48eb31e8a02647a3454d885e10c42a640ad845a02b442a4c45836e1b7a61fc37906e60dec50d4b598b621a8e3518b5889cf139c0b74c3b9f0638e41998f22986f0f9411f4c1d9de23cdc7588f3501323cca309c8bf0e1d151623a8545092902a605481d308e90266309809909324c7c90b4c11812605ee203817a98134ed450c4c0593e20ddc4fb4c01a18a282a5fecf53066638c25f7c5b90b6a3d825f3c24b13012f965f2832d0672392a5f2ce9706563ec25f0c6a106b52f6e35091e297af116447e4bd5846a42e417b4bd38aba47525e0c55d26d52efe350835e9777042c87e4b8d971a0df48fa4b8d971a280a5dbc61f0b612ece39890e497570a7c70c4ba78e9a1aea5cbc15d02be276a37dc3bd0dee1bea5caca5106d2290a5c9c1bf15991ef639a87bc97232124a0a4b8d86d227e23dec61f0d4108ee23787bc823b08a411d811c80af1d8402b4b87803603d2354c7430d0e16743544b8380aa0a42384c25904091c0e381870896df0fa417982f500a22dba5bfc051052d2dee22d852729692dce3ac873e96df178c14b4b6b8a0222725b3c89d0a0a3b9a48bc91714312d8664d86a30b6124ee49d8ae696b310bc2f34b57a18e01ba5a6cf9b1fd60ccc72c4b4b849e25925a3c8bf11811bee37d85b0967b040c87e4b39a0be1ac482d4b3582060002591c75911e12c7e29e936a96374dac58bc56109292c4e27d85051c152c460a19144961f36f46e484f91b811c26384843e961745942454b01960214042818fd696033f442828ff88d9f13fc72e46a18d4a1a842d8454d916a074c2a646c38d861b3c21f40c98192007a57dc14b0b9d2b5e36486db087d2b5605180f49587095c101489f913e3f22547c8ad0dbd29560d281ab047d294e1fc83fb044e485240bc81720ca13e483649d38bce226a4e7cdf1020e040c6c3499f89fe407244fc89f203526763ac870e92b33ffc7fb85031cc1255e1d892f90f75255639a872b0dbd0c7618e85b092a71d7485d49518e8616c20d9c2650245069e0d381b3047d145e09e801e8a2b212442288351072145428b8721042e14e24a7c049280125360ae815f12b5252e9a08f80929344c498049479136) (q (ReplayFast.packedGroup 6 0xb6c7a08bb51de115f600982db2559151642884430a4505060a08c9a8a871a8c44d404b802600bc045804d009639b41ae451d96ce22742818b6a89d727b41b189f080271154009428f86f24f420ebc28f03c1039e07381d687674dac170439b888a05aa1b2c6ff0de22484249426b9c6613cc71d420f841e0c941d982e084d342243338145028230dc19041b39c5e3d041998f1882472db471b403186f20dcc1b28a068027368c0098c670061004e680801281c70b64529401381c6110c3b98cbd0062004c01991b522c2022c2cf8049257e048c0d992a909661cbc92a93a503af4c8c0ab8971060228aa0d9c4950b3e32f492e856108e9048e09181b309661cbc92a80e68367146407341239d260a8470e40e7860e2532071c031002649746ec8f590056039c07b911701c62bd40918ef91f0216f491740e590064ee2071c0e7006206cc071911726c203dc0098f59080a37640158033236a110c37480e50b3e3d9c75c8129116e011c16c89231df1039e0098f591bb200ac0738f371f0216f420b8033225a1fec7bf84430ed630fc7b340e78ee632f40098f591bb200ac92e8f810b7a105c3fc876708863d9c8da9161237e167c75c876d092e039a018c1d7088600cc8968031236a17246028361118222c4a71859f073605a44aa859d04d209ac67942699f662dcc8aa4031806200cc89681d7088613ac13493c489d74aa4a298cf302d209ae0af93a484d309a48da80310a56167c019912d03ae0e6c4738169274a3b1c63882ff172e004c92e845d00ba09ac055857c84d71d5417091b9077e188c540921313e909a6019912d03ae0e949e24031a36a167c01981d724ba32f405f8031182a022c1f485190a8a12545e0826a84cf1d6436f41d784ce0d84019912d180a46d42e488c10b3e004c7bf8bef03ae03dc6ec8f5900564974221841729c6200c3c580b9011a2c5c23a426780263d6492e8f37236a46fc2d08f830a0a13fc27c8e391efa44fc7bd41d780263d640eb8c050ee646d42d085c90a4e45147c184f91ef5075e0098f37074a1dcc8da91bf0b42149c8a291271b75004e6d18459002630340eb41f384d23cf20ebc01303ae07cc221826729c646d42e488c1180a4232133c1f303ae24c492e91b50b3e1254133839b09d646d42e48c050b42149c98886470c96205a275c443092a05a48da85c90b42004c92e84eb0a4e4c445cd44eb892a05a48da85c90b3a49742988df122aa13ac1708b1f173513ae2e4803305b246445cd949b0a3a1c0a1cdd13501c6146215bd3a71a4a33320f9c1d7002607cc8da8dc90b923014460844329c507ce00991b50b3e16842e48dc9180a49742938495262236ec0f992be83af004c22181d7092e00c415b8033236a022c2e48049118212ca15bcc051e62374c79e8f33005616e420b87f90ece1db48b08eb083af1dcc00981d724c20adc29592bf067e05741bc864b1cbd0ade0eb8013180a46d460a85c9163e34645cd41d780260adc295833f03ae372215bc013180a3722134c6411e7d099611e924683e718640b441d786f20dcc4b284bd142501d63ae8c628063110c95480be802749740098031222e01d43b082650366038c1f1945f26c233a4364844f088618548da949b0a85048e1e4926a81d3519c3a140318026110c0188033236a022c2d0804909660f54a50403180ea346492e801307c6185422786d50dba14ac0188cbd067e11d48da9161092a14f470c4031802601d407484970dba1b542278443006200cc8da808b0b6600fc1ea883c81d31dcc65e801300ea0f8c92e86d5089e1854073d2bf19b211d203ec531031a316a03ac01300ea01f407481b280fb004c92e807d2506446c3b1826901cd01f63b9807508860e8492e846b0a6206343538c5a80631dcc1f1803102ca022c12d804903e612cc397918c80eb113c1d0801307c6497403a928322361d8c13485251a52048ca2f807d0366038c2ae8bd31242454c2d5843f09d20d4448d412380264a0c88d82690ec64974073c773197a0f8c019888d24aa0f240eb4075a4ba01d400983a10a6206cc071911700fa517c22186a70a460394271814908ea244468f40758886113c1d0925d197a46d424a859f1a2611d2009cd0101ce0e941cd869d07ce13ac22182b728be01d403e812301d2538c95480131b2e4e4c9f2835f02ae30647534123874a14ac03e807526c20e6c1f3836124ba113c293857d01c611cc05581230026090424a82e10aa20efc961859714e628bc53d871b14f1165e3fb89f5146a19342cb457d874a0e6c1f3861508ea0e9436a86db11e10ade22180bf25520ada275c3a507361a7492e857d28be01d403e84eb28a611bc00f86d5089e110ca7192a902d2365c1af8e8b829236ea275c3a50736497436a844f0a4e3a2c00d8473257e13aa745c3e70c2a113c36a86db1aaa336428c927699b33a2c9db457d874a039c92e8773056e11ac36a844f0a4e3464275c4eb1b750ade295833e84b30c6c1af40e79a0246fc6d182b707360f9c1d2852b0afa4d84a2f807500fa3a9493b8259002633a40738cd923b13a9615b83a50a5615f403e807507360f9c75280e91da93a9615b83a50a56149c2be807d00ea0e6c1f38ea501c63b560098ec7860a52ca752d45f26c249741d2839b0db6007c6aa8ea5069e13b48da8e199c320a8432388169d4b) (ReplayFast.packedGroup 6 0x4a941fc4f99886e12b2707c91b0b1530de90388c6948f25dc25f8a4696c32d8425f8c3716c138262ac85532639370e6e18e0f09fa3822163c09117a244941634f718852116a78cc1390a453c368408fd69e0f2e3418093cc919f3cc46e98ef11ac23d044678f3686b702b41ad491b849e246a773c3230642051489c4905860226c203fc07f120926ee39689ba9d6340f411e889088070a8c2014ea584a650a26beceb11d492c0615a828929212b366c28d7909f235f255bcb011f310db655b81bf037a0db45664ed580721ce2763cf2f1e820cc478c4ec598e20c244a64eb19d62390c19a8f529d630cdc19c8e309d5b41cc1be8bc29d4b3cbc7a0833b1c5d18ce215863309593916722850309ea3a3a73ec2ed239939ce18494ec9cdb0a9c70a4e579f06140c7be4e4b895a12bc028948e9c8f391482784fd1d21391674b905509ee416269bc2871a6d229e14388a687870f0c4e24e3b8022387696e85a7264d386685a87b5024e3c341d88eac9bf306dc6fc4b1381da12ca0e9c1d3162537f61668d5c8477007c076823a9bf30af40094087810e02140094af5912247746ae441385e2104c17949cf939e2bd26f8c2250a4532de93585de987f30fc4e140aba4d602ac65b4dd5801a44b203ec39f00fa23a202dc05b003d2eae6dd8bab1a85365e44881871abb173c1784d3785da229a494c9291cd2404c1998fa09a530a1c00f4d2585420ab46ae4d1f8e9e1ada5c3d0c90e722e1c0b64d199a86040c58746e99ac63d3c75982a70dd131e692f93548413082489b8c789a273d6c7b184f51eb9012e025845a9a1b506c27b942099d305dc9674cd980122872666c0e90d0d32f61e08a2c9937146c2764c638a36462262dca0100ce29a257dc039179a1d1257bc1b115ed24a64948e4b06763ec2494c32f06623a5a474c8e90a611ba67a78d631e861ba475945b38b663d2242ac2f1045e08d457d4259925209623a2c2f311220bc439e87370b9e04f43a2435f985e05ac42a813d06bd096644882f1046a09642e74c478126287260ac591182930fe25c84bf13792f0625e8ad88c37186c25e8a20919f16fc5e040ed81da233a61dc72f0bcd30de25c897a83eb07ec0fa823e985f003c9374c15a382007a5e9c85506bd2f1637894689783024445c45438e6e150a4cfc99f200919b69a48e99076e0ed433693de942b281c5068a17018228524eaca09144e28440608a2493a326e44d689d501822742328c5f30ca12eb62f990de96db1bcc3354b6b9d324d2486e4b679d32469c86e480d901a136a5b0c981097a295a4ddc7350e7a1d045b043c393760f0c4c14ab195622f1454d4b1fa78e2a9258dd06723023a6c27c8e7c962722d42a74b0f961e2c4c6fc8dfc87df03f41f7825312f12c5e0818f2c96032c0419c832d1c8d2c06739832b1f4d2b2644d870e927724ec1b183771591273e4e78107021634da57acdd51e9204146b1405b90a6016a567c6a123a12afe2ac8d0c9133028c44c4a81a4d60b82533c70107b9294e6dc81051c71284e4c5921313211b3e5808e570d9e398a056c2350159274e50989d31431284e1be837515cd27b6198833b1c89274e1bb8a28929f1cd42f34931848a25b248dc2530492256a488c22d045e016a45bc5852136239491c80dd14cd034606880c5115522c646a803081333c1c7e18ec51f8a02647e0489d8e9213a2446c2d30b6113ae01b912c806300c427546058b8a1812290c521162120f601d8738902f1564897457f8862016a29ac5350afd1c4689187111e6d1ef6350835c8f2b08941fc47738d420d623b1cf631c660ccc78e47518b7216f47fd471b80ce092c3ca4703849a4532374c5d317e513ae14784ea8d93056415c46a38c5634c20a0c1410649193631784ac87732a3425f899285ab0edc1dc82d51231039e34e88a101cd18663cc91ba8b2f0b3c3504511979e274a278cabf15c62b7c0608ace82cb12e428840e783ae12ea045cb1b091d012e25891888027004c025802f2259013e25f861a8097013c025404d916a152a025c04d0096004c01787730116012422784550a4e13c43b0925502ca165c16d82f101ce4e922cbc76124aa1dcc0b285968c2b190472044f1802600bc3b984f101aa059a278c04b0a4e113c3b984f10b2f4b848da85a1228a36ea026c013005e0134067808a8097368c025457d8e7a1ef2025c04b009f033c009404b80960e84606804f09e3004c017808b009a012405f82db05e1013e22a804e891b0cbc78c404f980a012c1d08dc88097004c067804f002600bc65e808b009a012c2cb848d11561cb41fd448d8026013c3b9802f0116012c2cb91b5237e168424691cb064912369d183578e5a123203ecb890a61012e1d2804a809f004c06783e7002600bc65e877301162154026857d009e0d5c455872d0e7a0fec1e48750809f11548da85a10b3e004c16d91bf005e022c65e87730afa165c06a84f12236013c30a86190c9a0d44192934900f91936024804f27461cf4259833f18751866026804f129e311c19f85b28c2b013c278911b009a18541a88325269201f44a78bad188e16cc2f989cc80fb01f423a4615809a446c67745b39c720cec7c1459785be004a2bec013005e022c0268cbd10aa1dcc1d28c05185e0d5c4558f3d1e620c9439a85b905be15f42788e2f211e3cfc3fe886925c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb42f182928097121c0254873a46621ca1aed46520e502b6056857d06b92c5e02294be92173e44298469d8d3a099a47bc7ff05be0b647de8de51e5a3c1447b8d770046040c9808783216a32e49a386431d860b8c6688fba8fff3cb47de87ff0c8e3ec23ffc7ff1bca121c38a47ff8ffe35dc47bcd01162e3eea3ffc7ff1f3a3ef4796810311ee3eb42de86431f763494761891d1216394a692cfbd1e5a23dc7d687ff1f3a0aa408194ae91ef3cb408180231f4e1ffc7ce8da30c863eec15a8ec31a4a1df43c380bb266e078c47b4d2580860aa49864cd1856a37548e64ba193e601a24e4c105221627cca5f47ff9f7a1ffc91a89c88fff37e46bb8fbd0ffe3e9c16f8de5162e3eec15f82d91b463c147968fad0122040c83047ff9f7a1ffc01b89c9163f0afc8964b179f7a190c79647ff9ca637e46bb8fbd1bca077458b8fad0b7a213c401878b0ffd2c5e7de8da3057e272679686431f7523de7d7847d1f6d1ffe58b80ba8eef21a467e47519a4a36ca2b2c7771392399a03ed3f300f9034621f83dd241902f606a854901a202f47ea8ded005608243a88ba1017a03440ec8ded04123fec2a48fd51e7e23dc7f480bb020611546c140bd817a03442a482091fa6190c79840bd81aa03441048751283215241ec81d90aca37ac01589ed1fc22f44785856d04164ce43fc88030ffe1ff43b3878b108221a405e80bb0c4200242ca860919a22c7c24a4cd184123fd41ec81d90a6642448718cd10ab64bac3a59293084a3f622b2c3d905c2034410487510a9207642b2862110d620049aa8d5108ba27b469a8455091d35462b28d510ada506406883d904163f2c9738fdf163e13cc7ee4fcba1224ba401088949aa315246a845658a92354430680d128320f642b6820b1fbe13cc7e5856525ce3f727efc0d107b2082c7ef8fcb963e2a048484e6389262c7e261936a950300e497449ed8126488491192108ddf27b47e58e6281a348f410483d901a2282c3ac84c1247a03440188a0b0dde0f642a48b1f0de61bfc06a8a8109252c7e91e80d121ca282a377c6830d0a1d641ec88a501aa420c17086ff059e22b236fc6ef23e11b2e58f837706ea280a068c56d247a034460291ff0a62133414690c507b21c5492186670b9216c2068c20907b21d6434e86df0d0a439437f889b01a20a348cb86ca81a31a74068908702f91b2e80986caa1cb1d641ec92a2959346c488c454981aa152485245ff914252aa2a4d4190ada0354223849107b2420c2e383430a9210dc84882e109664daa2fcc7590bf217fc5644209a83203541ec856d210e420c3658c5f244a3f5c1708603056a0afc17b835d21164a849218208a1bf51449d050db8222239480150a587b242927ebc3d901aa50648cb90a4957b2ad4a1b8abc8413082416b8257185d254609285c912a13e1638a8713024a172444d48bb8e1a434437786ed1175147e28f823e9a27344c7eb8f84a1a3255438650c78daa4a725e8cbd1244633f264cc5a10b3a3262115c40b045543060df91a09d0309e40038e80a17716ec33c90ca99bb05d41b38cdca1731c0435450ad8ea612e48d28cc4824302148e980130241429e3a9874d151939361278e4d033926be88a816886b30d6433385b0916322c460247ed85fe26bc3f64c5f8e5e317a4a9c3d512a542962b6820a8093012407a5029845e40a2149c3550525426ea2c85309b2336447b0509780da45049814b6d8eb251e45b6899ca12b43bc3d0503589121c52723ca4d206939167228e46a127190c6d54b11a96e14c228fc51f16211da620380450ed1422601180291a7941fe2dd85b51f2914463868edb0a210a0e2e98282a0eb183c8db506d91e22484386494fa8f2253a834d38f0be9419e3688264810b02146d8500fa01e4f9a832c13f25e541862de8a1c885b10b451b503b96360ab46a15039a072190c81d4c85990a4efc7bf82a51d7139b671f8e6d1a79415619b83291f59413e7188f4b09f63d0a820ce211dca13ec76b4b899712431281fc0e9163940de3bd88128d531aa421f4e5d9fa20f4472e41258b3a04922d7c5590b5d40d6a548a4e937726ec29150338666407257ecafd206641042dd903ea06716d42db904296972d2c73f50318e6649425a5c33b20851d7e3af8b4aa0071d7c801824b138540a611a814b01d924c61218930a043298c18089889ccb40247cf83331cc9404e01b8276a0170a9c7ca50038ebe2d2c50c494f8e1e253c56448b784a622da7f3ce051d2a07748084df19e2602446fd4dd1850a4a221ffc39307fe37c42984c3f9b7237841998dd0978330fc25f8bc09697094c5a54fd789fe13cc7c541ad835a004a7e4c1b700253aee1538eba9827001c6098c1a9f8b10142039020991b32344f04fc389ee3f3a575c5710aea15dc5754da19b42381c0818f82915b22fc45682069f833f947e684f31fc50c7600d831d05ad1236797848d1c5d30ee3968c3a92330ed496b89189f67040c6df4f9182d64ba478c4f859f0a13e47c84fa58c0644f256ac2eb15a910ae2158cfe9f43292c1e28aca9c971c5c72546358da2491a0ebc63503ad03c6078924489cf073c273407587c601d2644c3cb2395321e0438db0915f1d4c45746a98e5a1aa2137c02304dd31166448c868c271d643094a8b8eb23112216ca8b0aaa2a3211dc4c3047610b45894f9b87f6) (ReplayFast.packedGroup 6 0x35bc0828f7e8f3f169c2ce8cf68c0f4a242f292a888673aac30384331d2d1b7e02185bd26aa0a9c2e987f9270e15a45f987b50c7e092c87092c08c0f3aac22986071d51184e1be85688c0f190c72145cf820615162dc854483ef024c011810503ee4eba2a7c05d1b61151666c93868867191c7214425912e2ba21f7c4790e2d0bf6638894d05fa2e5a1e9c045177a4bba1dacb7709f630821c8c22f044e08120fbc8050ece011424c83d30849072642889ba818b09c498a409b81363c347fc409b81363fb427c8fd08137420427a8fce80970ed416f804b19f62fc2025cbf10362012a029c7f910061fec3da878111b5012e06a816901aa031433a805300960ed413a82db05be0fdc01a937102da43240e4801b027e04ec0fb8391013606ac5c38c4d0a5e049414c82c30bd214a42968db312760fbc94f8be9097e51bc5588aac813710cc1fe82b51762026a219cf511de6183c6b1812505320b0c22692d51e850e462d191830d0d07de04483b483e316f43df40ef8b7a15a2062c2df009603145238098818b00d442182df00962eea029c2db22fe0b8c02583b504ea0a6c16f803500a61d142cd889107220bcc6ae939d0cca08342d38017027607dc23a80c51e5e3c6c7798f471d66049c1a387c10f6e0ec413f8f45008652d42a28d62818b014c9ce859b05b645fc1da8275006a357409d88910b4e1d1433281f708ea012c16f81f1006a357409d88910b4e1d1433281f7002e0bcc3118659273a2bd41c8926722fe317c2a881ff02d2121c2b380c518fe249c60e929f0fbe12fc3cf8edd1e0603ba029c3b505b6012c13a82df056a0acc5f8828900a607c61fb889b0c72184c24086310dbd014e029803502da04ec144813f03ee0a1c01a937102da04fc00d818f22fe0a6c062809b03e23cac7948d5f1e3e3ee42da80451e4615a42428f1c83e3249c13881f10a9e173c21980ee8b9f0ca479e454f86523cfa077c5b501dd10ce2e883291e6507c632c865d0cbe1a1c7c540efa196451c303860d08ea3bda04dc9271e363d447798f4f1e963d14138860f0b6a2fea04ccf2f1e360cb47a9404b818e026c1da82db006a0264025822f027634a4178409983562fc2025c3b501362fc4029803510a60b6c933917f05c609d416f83f7015e053411f85cf01de04f409f887301320ad415982890a5a14a429781f703e2012c219847f08f65242219c433090a4f12219c36d0866190c7f08fef0a6a3c2a219cfd509e63fc21b6cff50c863fda025c4890902012a0fbc8b518ea153a0f8d29f127607c41848a4c81330b6c1da809b17e200d442983f7047e03bc06282df0b9e04f4439805324ce45fc13a889105e60224057814d058614bc22684530a5a317c63785510ac207c404c81f7178235ec7e68fe9004e3c2444a41f798fe0d2c67241f1a53e24ec0f8912f12762e545e0914f23fa0db456841f187da1d4c25f8b95297a0db444740c5a2fe0224294918908660b0a029c3f703e207dc06288a300a601da48cc4bf29b10ed65f881b1148e00d4896852f035e0b7c964919705b602bc5968bbb123107260e483b497773b1c541c329066e23da48ccd631e5e3d3c7a982af0d6229fc4c990770eaa47846208a6b22fe2a0a439c91901de21ca596c2df2592026c8cb82db165a51e41794b2d85be465c06a901306ae167486492b486bf0e7c1d282b106bd026e04d8a47806a210e06a93708fff15f48f14639a44a317c25d409d9ce625e204dc0d507ee18e404d809d14aa2cb231cc639006a0fdc0b481ab09862e1a31cc0bf04ea0b6c1fb80350c72113423f844f02d249dc21b81ab17760b0c7258b868c7343243ff80bf04ea0b6c16f8035003e246409c813b0c711a5657487d11d5918e62458035213a0fdc0b49277035606bc52a8843095611b44dd8bdb29961c5483786950cea14b4297845b28ba41cc1ae85e922e61ae47e08639148d1ffe05f827505b60fdc01a81ff09021ffc979801b02d249dc5dd852f0a521c1437f81890d51034639687350e7a03425ddc57d193d1ffe24481ff05be05a424387ff036242145dd90550c8e3f525ddcfbf1f3e0cb480447ff82d214bc0b4818f10ba41cc34087ff24ee06bc8428bbb0652191c7ff4bbba03e36342de8bba87ef0b7c1fb873b0e661c3a46fc00704f2113416143f7819e465c5ec82bf0bd20b6c16f8675046e1ccc1f3874107d20f8c0a6844d0da209f497b8f850882114c2a884810a46304c839835d29960fdc63b8be318d213442de88de97b32f648df82df232e021c04483e72116306c79692fd18e53cb61f383e907c62ba4782c32917fd306e1f383e907c631745748c0697b3033c0038279232e0b0c14d82db07ce422c13683e3006a2fe46138bff17ba30b460d85d30b6a183c0c792e9073e3084355840b0cbe2f625fcc0071e0a0b945fc864317e93c161f383e307d241bc76a830f18ae190c6294ed587ca0fa41f1907b152d306e8cb829b000e309c5838c2d008616d43208c1b090a15a413e43a387463482761d2fb05ad394e16682ed0e7a09cc45541c987ca088c11781c91da937961468ace9bab00e42e493570a5e4a726d9c4591ac2113479880271b663cec7988f3f112a18342408f349b67113479886d125ee35de2798f389aa3035428c4d3588fa3e62692c3391c8107460e8913899a31c2c13342938e6a)) (q (ReplayFast.packedGroup 6 0x300a188c2e104df1754137831305be0c441b7436384fe2f7c1b18be286df09fc11b822907ce0fa41f180bf058206e45e18ae902ba2e021b1c00707ce0fa41f1834720dd0c4e1378b770baa0c4c66f8c33067209fc601431397fe2ddc13f832b180509fe15f839c84df001c1fb85d504de2cfc61685c5220a0a6c6648bff246a300c1a382d917ba3404583804304fe09f42de84050c1e024445c802b077e0c4c080836e84ff09fc9a3431392920c4c491426f87ee0c44664827d080a001c1f383e907c648d468082d920de177c1ff826f068e0d8c5ef8b0905ca040c4cc426f800e30e45f1826f1619177e0038b4916890c46043811c84df0c44137435d86ba021450545d584fa1754613800705b234845fa85bd197242d485845d585be2d722bdca0b010a4a7a29ac043004e16e42e9906887ff001c6958c56873b0f9c1f186dd07390dbe003826d07ca0f9c1f187ed156a0c4c3b290b084d31994975423b8dfe1c142f140a78a364c92051c6b1055e4c0a03ec54924ee2c74341807d0cc6539433385ab26f2172c051839f177e0894a1888e881470dbc6d18b1d190e1a0c33286630cce01f411d9379007a025c1c6852901460b64383885504d21aa40c48f8f1f1213dc72040a3a062317c17083ff014e028c3b843ff8b56214c16b88bd05ee08bc636436f963a321c03e866329ca1524332937905be0b6c025847f090a1c4c62f836f0eb63e645b08bc102be0f1c738407d963a321c6d185cb08fa120c244855104760a6c2b780970cc2199438586d5086e152438285670ac20b841ff85df24ee01f41c685290f06367460d88931fce27345e093e313a1119e59a89f311fd09a65fc8c2c847714d411d8269007a172c23e848305a6083416582d907ca1e7c21b86f30e0a0c7423384af81da12ba134c5490af608ec29a82cb05a20b4c16c826907ca368c14d85cb0ade00f404b8c870da6169c37b831d003e49dc241847d086e03c42ea946715ae1dec3c1cd711bbe3e047b781f71eed1dee487907302be14b43408b6120bd1b4e04b93790b9614d416c82d30b6210dc61d894e8c13377c0828f808bab4e94720457b8b9614d416c8da3096a322494e81ea847714d413485cb05b21c5437983e518be1b0c35e92c705960b4c01e879f218e0c7422391490476504c248453584d20f3c17040b9804a02e2134c5cb05b60b7c1348da286df3c54826894b20ae14d48294269a27245dc111822f206a0dbc13445098066142208ac0cf009502d601c81b10daa26bc068835e812f340415f8b1f1b4613ac00680110042025c3698d951bf615ec16c8f611e2637c408180b50f061ed408a8fab1c3a3b642ea8608822b0afc6d186d30ef6410c19981148ef70afc6d186d30af609f43bd457b857e368c27586d304fa045404b8b1f002248d48038b4b12823d842bd878496972d2c8034941857e13ac1704785865e3eaa369cd010f0a04542e28bb30da625025d9cd010f0a04542828db48af72fec9b3820b059615ea4a0c4fb0d0e19946d347858b8a1b743c2929d163e003415f8441022a00842758da31a02250408a8bb30a0a407a5d9c2bf09d62c7c00680110f0a38742208115012e008419d8edf1c263e5c7768103053e2e8e99780ba8f0b28743c24b179842377c0828c1c943b0afc83347858882045415f8b1f004200342758da31a021e144a0c2d90a0a304a3c2c1150a0a23dc197901e8ef71c1c3808bb28af71e446794115857e48d42e281151c461b7481e41159a0248d46a782bf09d6371c04b8e4102060a7c05d878508821dec58b8e86812f0afc27592351a02057c6a78dc7012e040c7204097a46a057c15f8c591a02353c58f80211c82025c71184410dba3a1c08a8345074248241ce4097a46a057c04b84411d0d0fbe1988432812f48d40af8c691c560afc2e28b1f001a176c8e68ced012e31647288da31a02353c2758dc71ce2078c7518e411cfe2e8c010841d008a0fbc2bd8e8d012623fc50e87830b7e031421986651d3915ee15f8b1f001a39f42ee800f0b8a25042bd903c87df0fbc9544c73853e1db45a18b1698d30afc2758c59058a0b8262cc2bf09d648d40af8dc71b4639fc6808d4f163e003416c8e411c56040c7f982e305ca47347114c2188a6306a609cdb51c26410c8258f171f2e040c0228c131dda0a7c9bf85d4983b114c7c04c1b8206042c7024c13a39a0b8c7f94bfb8e0a1bfc5d94609888240922eac0450baa0a7c9a945cd8b9a18248654bf1886e17aa4bfc60d01264424911886c8f8f0ac43e3497d9b4204140858de0801702c402f800a912725dc4bf89831302224c4be4bd998b2405a5dece6309292e0e26192a88b9f0ab42e74b2d808a425a56ac479276d01ae08280230f021e2c0358009219d2ac61a98b8285d318ac17444618e9a1182556c2a31c2907de02281f6948f226c38949318c1e008c44a427fa14609fa062c40b0189155e2ab90c08a430894290479187961e423afd0030b021d7a493c2491261239e0288ad48187021c06148db88123f12457c2550b02239c0428ea4841f094c45740e787ce039a0a2c145041d228e1f48e00833f0de40cf4521846a1482406c80d0ed9223e2b3871490e70c3400488b890a300ec84e411f8c02047a421c243048a091c4b247c19b861f0421984f71c151f0627a85031b811efe27a8d488f6f) (ReplayFast.packedGroup 6 0x65472043ef865e0fba1f4c24327d90f8e00783e284df0ac413a827304dd0f9e1e2939487cb0a1c58043e3803637f21e1c8a711790ed63a984dc863b19d464442a3870e3032150caed11d9069e6b284f31ad50516049860d2475012614d82a31f920a6c151801300f2012439e91d125c223043978da3054206bc2948ca3076a29c42768d0480930a6c15192e1028a01241508013010a017417982f705b60b6416582cd01ae08bc62292c9158631fc38a83570aa2474454588c914e233d41e1414585460a6c076c52d0025012614d8da30546115400383e505be0f8c18e82a300660a8414d801300920f9c1da82770b4205140d38e8b01d90f9e151829b035e004a024c2a30536004c0d7831d07ca0b7c1f182a300660a6c00983b504ee16840a28007010a069c966804887cb0c741f182a305420a6c00981af1af90f8e15183bb85364b821dac2a11bb606ca1cec52909d90d8e261849485430a6c1518013036e0a8217cc34521a90a8614d8da305420be47fd829d1dd10be614d82a325c22bf41b182a1073a0a7476b8dcf1dd600ac20b87f9100642d43c583b505b23abc9a382f926010ed619b8ed0873b0a6c15192e115fa0d8c1508fd31d9237ac01584170ff21ff485a886919723c2c16c9221278a1c5423c8fe086c70a8c150829b002602140258363053a397c16f8c4525c20cec7fe436385420a8c77484550c8e3212150c2a105560c743218eca863b0a8c14d8fc885470c74151829b06c60aa4156829f19220e747108039232e1d4427c83271dc90e7620a814d0a0a41041b7875086c70c7415183631ab60a74648839d1a9a141427d875106de36921cec29b0072465c3a884f9064e36921b1c31d05460a6c15582a119220d8c69d8039232e1d4427c83271ab10d8e28284fb0ea20dbc6ac431d85460a6c18e82ad053e368c76b431d85460a6c18e82a11b46355a18ec29b1b46364a151c3630536368c88f8363054632441da8e6d0a0a13ec18e836f07390ed61b182a319220a6c01c9197063a13e4193839c85470abc1518ebc873b3aec7c343638536354c6b782a51922368c6b283631ae6465c73684fb1ad60dbe3328b1c86c70a6c6d18d650cea0d8c2828e6c86c70a6c6a98d6f054a32446d1831d0072359427c8d6b064f06c4974431d9ae6402c76043118562326413b42fd8b620b5c37b831c85cb39c471882e50c8639ba172c2e508a639a2172ce710c8e38c213ec2b5207909be1658af4839b121c17040eb859603ac1dd81cd04e6007c11bc2871ab902665dd809884673cdc7c183391c7108c67bf85d11ecd08a66928f968373489c22d411d82be276207bc84318523232003c1b901ee001c13c8233023a08dc114844d034508a6399822906c20e64137858f07d202141f1945d07ce41bc839868f000e1cec1f282310d02347c294888510fa532c426883721e61f6c41688f32926133c76a854b05ca44644db426f888e03da11bc237023a08cc003827904de0b0c1f383e304fa0e7a13fc52b28b909f639d87330daa1c3208ec1b907d20f8c05f8085019e004c08e42338aa203dc0dc8233190e09fc227827c84ff1b541b083e707c60fa4837867501ee0e7c839852d0a921d34347945d0d6e22bc2c3427d81ee237c6d1423381ee368c14d81b907ce0fa41f18c87091211f4241827d04662cc46fc808915d231ea119c3e907c603dc6d1873b0e661d0434090730c061524133870f1bf20e6411982fd15fd09f60dc827d16c6191c5aa427d800e010c0dc873b0e66008c5e394bf0efa1e1c47f930101262fb416c870e837303dc0dc8c0304fe309c9958c2c837306e4613826f889a03da0dcc3e507ce06e45ff8bb903722ffc664836316ed06e600382a50bd20d8407b827907ce0d1c0dc83f7167e113c22382c3160e04745e389868373001c1a3823716ee001c15285e906c206e211bc44f01ef03dc1888c0304de2cdc59f8bff07ee0dba0dcc279046e08a41f382c3160e06e45d4426f84de001c07b8311180609f41938579160d0c9e07b832718660e748cb827d005609bc003831118060a942e983e707c6022450586ab24ad0e7607b831118060c9c6198cdf17fe0dbe1958b76864f09f407b831118060cb45ff832719920ed21b1c33918650c466fc80f7000e09bc2e9827d0b720f9c1f18b0700860a9c5f992f10ad103de13785e906c602bc16d8b3717f209bc1888df9000e0a8413e83e707c603dc042839f0d5614d459d431186c602bc1fb8b3705b609bc16f831107fd0d8e1ce8363010e0dba1ffc643191d0dbe1f4826f073a0f9c1f1836f07d20f8c05f839d01120d8a1d1c68f1a3d0e766fc826f000e0a8413e85b9073a2d8c6558b2a873b190c137436f95d2190c63b436384de17a4003827907d20f8c161811d017d0c4e1e289b086230e745b8832f17bd09be13e826f06220c4c1b18bf505b62d740158d21074622521b1c36305b60fa41f2926b06dd0fb64828a9686df114c247436385c202bc59b80cf06c50c4e1378c27062648d46038313180633247824313980e2ddc13f831286230b14137831107ee0b82188c2c504de0dbc13f8c8b173a0c440578b37065e314a1b7c2c504de0dbc18880af166e0e745c28c5d065630f21cec00705ca0e745c0832f18710e7600383e707d20f8c1f6833515220d1c5be436f84de2ddc6038313866a))) (q (q (ReplayFast.packedGroup 6 0x105424a412981e2068431e81cb0d3e08142f58119025218440788665082a146c988848e840b140c078802b1059072e08c81290c22140c078863d0b7a199401585c10dfe1c1438586d3098e16c40ee8bd113da193c30e862c83431404348412989f603c607884c308ae04a4078841b087a11245c581190cea068439385770ae6085410f871f0ae22bbc0e584651396158c105942f040a0efc510825b15b20c241fa87f30f26044c0ca90b329d5119609480f1083611242b9857108ae15dc57781cb02321c24385937c88af13240784449971613242bb85710986115a21ec0f10992130c575441b888e03c609485030dc21b9c21e80f10d22077c08c85c70aee15cc2ba8571083600fc52b8a5d14b611ac2a6926c81e31b9c2bb8571089203c422bc15f14ad03c623e81190b8e03c421484ad24fe199431740f188fa03c4319841b0232171c2b985750ae22bcc0e986650c5e34d2224c5730aea15742928a5902b214b4511443d83b215b4348844f0dae10f441f8767106e2fc221ec5730ae2156a094c503025210f421b86e0887b140c094843d023210d401c85c90892124a21ec503086a10f42bb8479193a32d42da90a888931284264847908ca2bac239842f086222d42884129825217ac2238c96825315cc2b884490dc2113434f8baf101620243b78841102a533c316847d0d2204a40ec855a825300ec2b9857510a24dc40b686110d1604a4a6344498dca112440784571629203e22481190046011441b880f0f02303c081935100d91b962248caf0c93209465a444988ee112422585fd10122054a678ce119ce190c60b45fd975e20dc5934541a6a24c3a26fc65f026e137a281cb650c92114c5af86431681108640a94d08233046422385408233108408c86e5107a17f45a88ca90a06012c5c54857a9a232722fec83d0dca108408c84ff0bfa012c5ad484380962e7a41ec83d010a1b942a0842110862d445c5811b022e00d41cd4843810a108408c84ff09f217f45ad8d07006a4ba241ec6e50232537c08c814d0bf91b962a08421090e11e45b28b530c1a5344402886508422d9488481188a83108408c86490a821b94308883d0dc2141483286e6907b108432484890a811b9627c84890dc11506348863d0dca0462210c119084218f42a086910dcb13fc370844d0d3e190c37245418842046431e85770a821414370847d086e18b422685eb265a1a7ca6d88128a83108408c863d0a8218442dd85770dce165426390a90c5a3474198868a8b2b04fc982454189f21b842a0862d09ea11f4348454189f21b842bb932d1026201c226869f086e2ebc2f544218842111c65a84530a82348a210c44708a604642bb8575107a32bc015843b221a332c3fc87fd0ece21a42108595221120f62a08824887b10d421e8cae905b20b48864541887604642df88110a82339c27f84791a3515062df8811005644343fc8767175e32fc23c84ff198d147e2a0851e905b43345d747c180961b9a2fec4ff0a0a2e6208ccd2d186a17f408c86431079046666a87c1166620b43b387f90bfa112c65d811927722da2416c8430bf904663e08b330bfa04640258433105a1fe43b38843975e115c693482d805a44323e0c5770aea011421187670ff21eb44168b690f8217f2416c5770aea011421187670ff2202440a85fd00464cb4675910d105920f621e8d26906f15dc2ba94cc905b11dc65d47c1890a32ea3dfc0310fa23012398c5bd19b2526224cc49904c5080e6cc82028ddb1d5ca388c1e8c0f0944a264313862625e22afc5e90091132e04384cb2555151e23f85468a23007c2718936885736b48498d6c85170f146594263a6620114a02403f8a56132401f40b5a44a179c523403f8ace10ac3ad84190d0e1cc462f858f044a088c13191ff02d231b411391f9089e106c21b8da305be0b6414d80b5031203a496d8c15003e4de401f828b14163bc46e98d6113923cda215c44d23fe53740b484192352159c8fc875b1b46223c264852b286223c4386894705be089c3768491089e10dc29284e9085614442af8e450f8241b49bc828d020a006c8c38a0b129a06cc9d489588abf215c21987bf1a9502d68fc81ef0a9202d46d184c90a5a14aca188169044e113422782f1050a4de45058711129a511471740b58b8e159c3ad82cf059a157c380820d115a081c35e80b50b8e0b342af82cf0eb61c04106843f0c6e159c8a988dc8abf159c3ad85070e2a1c4c2e3889b0992181c4908490816b157c497822308ee4722003c00701691fb60038ab081a3001c068439b800e0e6a31cc0070c711f6e00388988f3f001c4a84785800e42e23c1c00716d91dee0038ccc8ee3001c81f4751800e20f20fac00703e91d260038b868e87001c5334741800e2272290c0070a41050600381408c2f001c30b40e9800e03a239dc00714a91b0e00386c280ab001c02a43dd800e0f72335c0070cd51ce6003887e8d8b001c3624733800e1d22398c0070e851bde00387388da7001c39846c7800e1b1a0a1c00702851afe00390be8977001c25d4445800e111221fc007087d08fe003823e8d530c24330c4bf17d5147e003851e8bbf001c17686be8bab01142b4457982be14d6340843289cf006c921868709ce11d226ec3c505c90ffe773917685530654172429d853a2ab469e429d85520a7469d43f79ae2) (ReplayFast.packedGroup 6 0x1c71c84fb09ee3d647be84890ca600a2324c0a71efd18ce3248d68829337e479b864d1c7218f43268e3902923e0c31992e08c9b06bc177c0bd02d1052679b832d0c9a3c8a003c5c9000d029e2f4845b1eb2029c71c803902923e0c27c8f7b064e326c7918f8304d30cb479b41498072465c13485c91baa118c0688f7b000e006c09d8139193e13cc1618bb11efa02f4661870502d206ac17740a78bd2116c7ac850509f63e0c7bd836f014e3cdc0a4863c8c9b193471c813d257d020e72b80299bb200a43458691092a020c7bf82d91f0216d45e88ef88d2317247a490c7065e3c8a345c5c9218e1c2c791832f1e91194e6ec814d03be07747be870b1e91193e7c185051eb1193619c8f368c934c3c7b344b198c6146c5d89311096118f61958f228c670af40a686330466172494e46338d560acc75c82c11efe174c14d844f1eb200b492b462d810e458230ec17d006104860b48c710ad9033e06781208c3722bc07e8a4e8c2f05a42b64611841e435a304c337066a10ca2ffc5b5215517f62da826d0ba2101c865404f809e186a1e8ce5d07a23f0a2f5c235044a02f43a8459394160e7c2b641df83be376229ad073121e14d22bbc7410e662d622bad2a9196d15ce5e580128ae3190c7ff456d9c5e39842b68e5908a64ea22b6ce610c8e38ba2b1c59d0b4a37922adc1590ab222ca288c5110dba303214ec29d1a820a7c70b454da1ce0fec11384568a230a6c6d18bcb00261d84024851100ae495429381690ab616742d08297002e15322adc76100920a6c02b9255179605a46d1801304ee003400882970b4e15368a2903a8a231b54606450386c209cc15988ab1415137e2828f5e899b3e5c3588f92899705dc9fc425f8dfe1c1421f424384860df412f44c789da133486a44a1946225c451a825302c911ee7bf82af1ad111ce32586471c210a662d3866305de0a62232c03908c702f40b6445785b20bc208ec15d0239112e2cd8cc08893306c304410b94a6042c7d9443d8d0a1a0c4508b7288473a6446644219ce64ec220dc41b145e0f14539441b878e32f21afc157078e0b92135c4c9092903ee13585c90cce0f3c192801b0e165314190868701f60d0e16f849284d70b7c38586670b8e0f3c1928321298a006c343844701f6124212bc46d0c9908864f4837713c1077e0ef8e38843f27341bb8bc081f71c1c380873f11523552001c00301f5087600187aa842b000c110420b80061dd2102c0030e5107fe3838701087d058e79b8e39046235a47b3842716862c120b0d0eb092502f60b080bd283244540b181cb00721724921820d06bd072ea0c8161017a058c3428bcd02c2058ca0c80bd185e1a0c34283d90996375402592a105c217fc30b86c305ae1bfc9fb416381aa42920b0c2570a920f642b680d527f63f5c1a1929105c2124c0b08163078649aa0d0c329066a3c8c6ea8e3882531d6445d40538086174c029411b9a1a09aca0d4119845e0bac8a48ec2822f05a48ff923d180214c2084c5d11d6d03c62f98c6a8197380c3218e04806b0d3c62540038212110400180f10bd6121464b8035171e140406541098232042407882df022e194c26383350dcd046608a80f0822f042407882df000600d421d8b8f19060cd463241098212045c08c836f023613ec685411b89f6308c20a864313ad0426084864901e2000c2428bf0822f045c01a8b9f16f2190c5d241178232172400386e6821303c465784850d3d032e2438cc6806b03c4017c0350096021408d811701961ce2001c02f02520684078800308f6336a001c02f025204246528d0f0aee15d42de94d10006201421187f927a904a608481a10252072c58a883710122054078847b10ae32d20e5c12903420424078847b196a3274a688813100e2ebc22c8cae8253072c08c8665025216e42e88baf0ece216c07881190d0e404c355829b0be904a60d080f1025220243b388150ff207fc1028843173e00dc04292e8840b42bc08c41ff8aee15cc84785930b7a118c078847b19cd072e2e481188343042437080f103421164043869f0b722ebc3b387f9211e1f020d0c1090dc21b5c01388370ece1fe420b85bd0c79042607881090896114434f81a1175d042607881090dae20dc0d0c47f101218f4210862c82131214078402f81e200bc242844f02121b5c4098807106d00be01786e101e2072c0d084f703fd072e01786e1099e107407884870396137c4148807106e115458a41cb829a04642b985750ae2310c845813d26d24acc0e592c70a5a2bca0ffc4871951042607884890d2215dc23f863d021218b20e5c0f119ae06860788b8b090a1b9a017c4f309f600bc26f8829100e04a2017c02f106e1d9c3fc935501e2068401a81cb090e07fc9b8868a8397046468b8c510b821b4494e41a1834203c2017c1cb01e20684078802f035e11549ab868a839703c436b8487164106863738487173104a65d78129106e17f422986d68253115422c869e81e304a40e580f1082a158424941298ae615c4094857703422bba0e5c1290342072c1024129899204a2102c5730aea15c4575846b15e5072e3938577042a087438f85710a4e14a42928af128f628820d0c4c3025303c431e85bd034204a437385030056046488688110ff218b441382050d16137c0e5420582521b9c6ea8118839732b430841a181e2)) (q (ReplayFast.packedGroup 6 0x2742ac8a81099e243c5e18849108e20bc3d1850b051619d41f6853509171bcc1e7899c87db41f41f6444b81964a7a208c01f0fb635721b2c6dd112d0d4e73283ef11ee0cec724432788220bca110c22106fa0c9a16ec9eb17d22572116c15d2915072634188a1097503a61b183648187517483982bb2995016e36880c320ce42bc226845308b2016c2208b8325b6170404f82b5057e09cc07485ab0392199c3b980bd181a05a42c98531141625343ad85670e220b7c7c240e98cce198c2d588530b22007c074811502761254385949e81d3458c63640d386a64a7a04fc257023d016e11680d500b605a406980c7013e116422990af089a419c22082b50c6a16ac331866705ba21540748705091611d4488854a85bb16ac331866710aa03a438289390915016e11680c708b2419c22080c30b822c6415a82bf04e6012c4298bd722c631b402d422d813e114c2268c310929061e385844a815327345b0804f02ae0df42b6409f88a6113404f82db091d027e04f856126d5027e22c8453215e113483384410b82061c24a848b0b56198c333809f05ba1bf423a854b01a608b4117943d01510f461e8856c8d8740a467f46b1817e00a20c3c4530bf62c2a061d1a90882021436885c10d0e490c2988665030e26ec11280c28d3f360c2298d7b0d27191c6b0444582d206ac2224691879e487a345c8a903fd19ce2a887908ae7019c2b98d3c8cab1c6439186548cd3409c6508ed28cbf02f4428465d924e246c5f344c18eb217e4260465b82d225342b64653879e4522148c1691a79058e72d816282ff05fc0a54163852201440b1464f854e01ba0a4c5ff029119361e48ac688434ae46b740cb9b3a040c065409d88420272324c6290ea64a4a1b5c9bd12ce0dac4d4463d807217f2319c89b0eba43622cbd2690b2e499a18cce5324cd0b5e2d5831905ad161e2c386b888974bdc08d418b8c8600a2064d267059a112a061c18b1066030c064461d88e6111c701447388e637722ffc1ef163117f609e846286230c440068e3a8b6735340818dc48817102c55b45ad86fa079a2bfc4bf0b5a086c46444cb8aae1c84265457d9b7237842828dd689bf3e5426f8e3e8ac71874602453f8eba41b20a3c587028d148619d8e2c8a130fbc5fe44e587de0ccc17244d589aa10cc17283311c9d135626a8fa3067623da26ac32f2065134e89e804884ab095412989c488df11bc261848e84631d6411841ef8b4207ba23dc74d175911a60c5857e846f003411b40a38b6e028a232c22d0fd910b615e850888171824377427d8b8a09f2203c38d0ac50fc6334852087a703a42d843b9880e0f4a1adc36111610bfe3ac90d083df16ac3338bda8283089411a814083cf079c54691f914fe0d6c17f8a6b23be079c0f78a8c86b70d6c0f38a8d0a5a27dc1df8a7f07e21494543435b83ce2a348ff8a7f03ce2a3451b83c70a5a05a41ad82e483cf160420583b908d229fc0f38465017a0f3c23d91a7085a28dc259c3c7235d11ee0f3840b13260f3c05e8a371206240453586930ab24442234c40b1326079c1e786f3120624049038a6b0d2644442a894e488cb30dc8ef440b98ce29fc04289f7017a1ea451b41e7817a28dc124855914ee079c4c984d52221079e53b80bd146e021463389f71c3e29fa0cec849108e1e6c3d1819d042e079a1add31313ed0d4e25f893a864f27a41ba8a508593183496a426993120c24539423f86a60bac11f42338f460972118c6851159077e9db853f1b7506e622182c2803305dc00c4135826a208a0d6c6431a9d058e27293ab0965052622d81b90cca00fc9c14145895a12bc09e8672814f15f41ad4083857a06b2014c231005238e40a2814901063cdc31e84ed0a363d9c2878d69032a009414d86330ef2058c3b382b521a63ae2041ce39028a052415f8f7f014e05141588eb900520dbc7c182bf1efe020c21b848908fa3d9c7c08dd91ee618344bf8f490bfa0b6432e85ff1df23c8c85a82c9074e4372041c0290462077c1b7808305be16ca0efc2330052113421b82311c72051414d81491e6e058c0ef863c846750e4118c17b0051087601c832682f704fc2324145805208742268f59028a3df427f817a828b00a410e90af1f0605143388f2304621b741344231828a08f410e41459f0208c410e844d1eb200a40a48d692296457489f85290a663dcc93d87ad028a3762118c21d089a3d640148e390a0a05ea10ec1491efe368c05341df8a1e13b20d0c835043905ee8578f828233172480940839efa38e40ef8082805300a47c18f7b023213e47ac41199f0210dc226823100523e0c7bf85b71ef6196c20581191e920b648a38ef88233046471c85cb00523e0c19b8f37179a046471c80390b9609dc0148f83089a05241618af706623c8a08cc02902321134327411980523e0c7bd81491ad200940a68f7f0466029c2db9379086e3ae47b38f810232376416f833b1e910466097865b06763d2416c817b1df100a67bd81491ad200a479b81191c7213ec27b8f591efa1134244847d08f610dc6ec8f811ee6058c7b3809309a22c1481b84688233172479b81491ad2465c01c8dd501a23c8c32f81a11efe0b0c324843708c604547b3801b002e04ec7c08dd9193e134c77c82d902321cec177464982923cdc32481a1889a3d642798f7d0e1606847a440299ef6) (q (ReplayFast.packedGroup 6 0x321c4b9473f990e265239dcc8713311ce664389a08e67321c4d94731990e2632394cc8713951c9e643899a8e47321c4b34721990e26f238fcc8713211c6664389ac8e13321c4af46fd990e268a377cc8712d91b9e64389688dcb321c4b046e1990e25ba36bcc87134d1b4e64389788da3321c4bb4695990e256a348cc8712e919c664389828cd3321c4c04635990e25922fecc87137d171e64389c28b27321c4e24591990e25ea2c7cc8712d5153e64389c082872b7481e87bc81af1b3c5cd814301ad148e75a8f551eae20ac60843ed813a0fb40af84dc88af02fc22b840a8a3f113c24a43479b16358c1a38643009514663fe886924410d1e2298518850719c48a24047868e011c14145199b0e358c3238d8a89770dcc1bb81e686ff0dfc8c7442d86723e5a0b2c3790ad9039687c92c08097012c7e380e5237e12ea072cd89203603940b290052772200c3c5858f01ca10b480c900f0126147a25dc0830a324072216c165133e12ec172803900963f1c80d80e502ca40142de9197237e271c14d8d891da210b49de40e59be600be807802f090a4012017d00f090e148c01782e48097012c0b290050a9e37cc80d80e50f16153c6f9900f08f240340498f4f11fe11546c4454fa01e121c025d01902ca4014025850105c912ee0b2850120090596223900e810f024c09792591649012e2a784bb20363624043804b1be6008c14d900f1e9e040c2c8901902ca403423b873120090596043804b1be605940bd90148b23021c0258df3201e164424190048b233624081900f0b7a11e4623900c8b1f23fc7a744bba32e12ec80e454f88aa403a2a4cba12215148e28090188a3314646fc8fc68a3f11e480644bb8976146619c82e489770cb431e8fa2885b040c7a74087810e153c6c443d18d9e4c941e84425a84613e42828e8e880700dc58f42018e0a070e921879e8317062c10081c3246a36fc50e84248387070c02d8e06838708040e185051b7d070e6f38201082a340469c805b1c0e070c2208dff123a373420184c71bc510962828e0686230ac4188428b8a5e05a2100cdf7089a062e702818b1c0507d66a18105161d033e02e80810052021c2978bc1009e0dd40ae8f3f0c8a2d3a040c45b0a56021c29780130c5a0204a7781f5178604a406741f5a512166c1f1804f1aa205740b48ea6819f243c75340818a5e116c3168087002601ec2168081053612ec2128643019e3a4c0fa894d1d8a0c043b0854d172d07d6735890f2512166c1f18d50819f012c0b58c2f019e04e40b48495030a39ac10081f505160b8407988fb0a311096355904720b6147c7f48ee30ba2216c02387b526a60a041418f1505c60d1416c84248a3f411c976905a897712ec28ed21b1d3e3d7a28bca1d009113d660683d522260b8411382f5006e271c55d40c984e609d414280c88007055c1e2800289df45d446a8cee89db13b41f78353910e0d4a276cbd905c90f5e2d385dd07ad12464fd81571479112e9f48a1886d70dc416bc169045a15b20fec0bd14a107e67208d3d293238ca0b3cc790175059630688c5266d052635181651539035e28f84ee810b059ca448f190a6100ee03482d726f201a416b891d029210dc22780d705be021401d80bd02da006c2fe8c9f05b23b6c2e5847d014d02160fc81ab010a07f40149409089507f69e1802883f300ec2fe865f02d24d64617881903f204e40fe85312506163c3968c9f14163fac7f284f51fc507f695985230e5a00a48738a0b2785035e01d85fd086e113c297852b02d24d6409c86c701ae1f440fc81fd1032124422e8da300524f0c95d89170ea6245c3df94c10ebe162c422881b238a00a40658ae925520daa0a4c149066f14bc17741498b8e034421b844f007605249138707007e242c05e81ab034a05b4864813b05310c2e45a893685af01a416b854924ed0b5e034844d089e24b2160d36500d10a7e16b888d064904f6048925b268d01a625d844100d1033e01c851680d300a490d813d019e01a401482c11b1e02fc14f8c0c858300a403480cf027a02fc8af8012827b04f401482c1205a190c815413d88b60afc7e680cf00b640bc19c8337065a39dc8008fa9009604f4982849480d300a4034830b057e486a185c06906163f246c7430b8052486c034829f943a40bc91a8e7709d637dc816833306763ea4800831105b20a7c788406980d20c2c22d8fcd227a39dc19c9067205d0c2e0348029006644b490d40699f9a4aa4171902300520a6c139827509760ad41608ed307c6363c02183b10f761ee43bf909f0fa601a416d8d5d05e222441798669045e31ba034c0291bee43ec081806906ea0c2a25dd02b275a00a214fced30086008c0148103053e32e49ee87c4887f060440f911087e34f146e4428b95d24f1213fc0dd060223220d9c1b306720cb47164129831e0bba07bc15d031e02fc05e809d025241cc0c48ead0a6a15b41cf80f707da1a44a2e827f18d503de0c780bd01ee02740ae83c505ca07fc35394cb0e9a51f213fd45d0ab20fc2094c15d031e02fc145827f0a3a04a436e8447274909fe05e809d087e156413f443f82ba016c75186431d410fc63218ea285170a2ca2e852509da532c2678bc3017a10fc04e868907e22be41b08694887f02fc5e2875b087e14ac0c4428b817a03dc04e855905161d4c8cc428b817a) (ReplayFast.packedGroup 6 0x316c39c42a5905a22ea023c2a5008d0d0626186568643287434f40cb8b3e032a11bc017046d0c7e112846485fb000c40f42a7831e19720c4c1890019014e15380528533003445b405580aa0a6217dc0890a05045e1b0811685ef02241f242eb8b6a1732005c0630015006e00d82fc851f040c639425780ba25f2065c5ab04ad00be044802906c20324147852f0af6190c02d80cb05be0454017829d866a039a147c36101920224134852f0af509a66cf844905be40446cf8449022a0cd474a42478162539a117c4bf10b2239207ec0fd115e22a430d420789a217f2101cbe51699075e3528011003609dc14688aa839b12fc6cd90d683931d1c1ba83670dad052e22184552551048614483210b622294175822f046a052c27486f908e1039e9d286151c7d00c60ce852f0d821b5421d84530a5612dc2e481cd0d06039c0e488a10bce0a24001803106d604820e6c52f088e1b340b48527039a1c4c3798bc507da046a0e6c52f08aa111c36a86cd0b9205a436085270d1607fc07d85e121d60d0a07dc7370e2603ec16f849321d6523413b835b00220f420cec6c1017a14bc0b486d50cea111c22a845319a2097c0e6845f009206720e6c4c3270207320cec003023a390471f8d3d1c661b7c70a40bf80960d1c32181031be9015e903841316523e6a006c19d05f602f402b80bf223620f400181d7107e067418090a703c20d843de91130446055c101885311f221243e287d9001a0b941e2885d1912194c33a8340801b000c0f083a10072003460c8c488407067418087bd03ae20fc0ab820303c249dc753420380ae02fc88d80031052080c0f085e906c20674103883d060231ac3de420383c2015c00180bf15ba096c201923504060b820f0c19d06020782103c2fb033907860f08057040e530c40a4207981a1ee20f0c3eb017d06760ce8057017e446c0f083070e7107860ce8307017a0674001882903ae1c241c285f318d61dba0ebd15f017d067605f915f0006079c0eb8a69017e1f0425f883f06fa4e8442488470f361e8c05e8a2b033a4b8c08181eb07ce21720cec1d714d21f0402b800303ce02fc25f883f274221243cd837d04a628ac890815725c60b9408183c5033a19cc42e41d780ae446c05f4003800602fc6068003017e0f5400180bf1796144441f838b111a05d41b081d72236515441e41d7800602fc28888f514560c043de405787aa02fa006c0392911000e6d180030dba1b5436d800d11ea2f2c2888057023a49dc219852707aa535c461878309ca1d041a9400d80063f2436d86d50dba368c1b0852f0a56149c409875f02ba075c16c917f066e02f40068049105a22d481d853722522f14040879b0e1a12dc5c8400d9166003419f8ce91175075e001852f10261b54177815d05ca02f42458246801b29e418487c48007075c00680030d821b341ee82070c622d1a0ebc00d00061cdc0eb859b04d2078445f42698876075c001873705ee08bc113852f0e56439c1798235114600c49e241d780061cdc39a852f001a02f46068e810d0a330c0b488131126075c147856c848f115c20d400d800623044aa800d04d20bca006c0030d3a000c4aa88c1001a091c134c2d91339091e17a8b7f0b3a4412006c0031182255400682cb23b608bc5bf83bd0b3a169c96c8322801b000c4608955001a102c16c875916dd003618f8321002e4cea001c00d00061d842a64003801a166c05e852f00061cf42eb829d0b820d64018816907e5000e2978813017a003417982f7058a0b2c11a817d0ac60eac20d82691166091c001830914d90a762978813002602f4006852b02d2224c2b6829d06ea329c649848b076a29ca006c05b225a00342ed85dd05b245fc0078da309d61d64229848f11e235522eec5dd09d644f42e282e1059e177c17685b1081619bc36248bba87e1c7a45ac307060a17f2459c7bd061228ba458c0bd0edd1efe1a382ad0095115e183830506250eae1d584d307e7224c2b643ab89a6012405f82cb059e340402488fd225a171402d8011159e0c7c22b42478f7a1ee43df81bd0eaa091c1f9830f075522b6828864320a515be2e2856e8c2b185401442eb85d62292454c2510cd102d662f80b48cff19fc82e43ed990e0fb222bcc8708ad229e64389d08d63321c3584747990e1d1a054cc87015122766438e0885bb321c16e40f7990e03da061cc870185034e64380d28cbb321c32e465b990e196a12acc8704a9087e643821e84d3321c134461b990e186a44ccc87283914d664385349127321c76244a1990e1282189cc87062522366438d02813b321c04e4887990e436a3afcc870ebd21fe643892690bb321c8104857990e2f02429cc871c1d214664388e69087321c7834841990e3ab241fcc87264520f664393f4809f321c0274749990e1d2241bcc87123520ce6438a12905b321c678482b990e2d82414cc87118d0cfe643833e904f321c4a64825990e243a07ecc8701f9207e64391de902b321c42e4813990e498205fcc87017d20466438ce4901f321c9e9480b990e532a404cc871785201e643945c900b321c83947ed990e502a3edcc8727991f4e64389cc81eb321c07a47d1990e265a3e2cc87131d1f0664389848f7f321c4c347bd990e25c23dccc8713151eb664389a48f57321c4dc479f990e26c23bacc8713111dce64389628edf))))) (q (q (q (ReplayFast.packedGroup 6 0x76c6c041df9af213fc6bf81ff03be15b20ffc5051af1077e33a8acd0c7a16546ba8331068d076e3218d60838f0104021834c8373010c0cfc02300de1ddc3be40eb879e1bcc075419d8da612fc527419980621d649e0417d83561d220b0c0311645048618a90ca81d300c43ac870d0bee0bfa05ac0bd006203a44ce80b5072a0e3c2fc93bb0de61e0c1cc92770562048449480cf25120fb42848fb8824302d40748031071e1e0c4ce852724ee2f1422384ec81d302d401884c081c335cc19d8d3c816b02f400180310a5e149c4ce81691b46077a018c05b017a0a2c34280e9016a0f3c380827729de0384341852f006203dc21e823111420f0c2cd8527024100c6018868501d209dc29780b5079e0b6401f94ef05361aac0b08e3f1c82389c2da864119fa00a4433876b086a4c0c71a4161817a209c638822d097e0d6205ac031007e1a14074827729de038434180bd0eb20cdc62f87130c7214bc3798527178a111c21b80b5051a0a2433583ed0d86033c01440fb9126039a067c04f10560d7c42b403181f603843ac87130daa1a1405e80cf01d209dca77803108b6330c0dc40fb8d0a03a416f8277019e038434186c103fe1a2c45086d5291a0582074c6c10d061a1407481ff11421a2c3808037007200f4008800f019e03843ac86d5092643ac86185e30a4e4c942a5916307aa03ea074c03d001e00dc070875901d21c4a067c0cf07ba113c02d80e1017a1154293852f08862f140b480810235033e22a80e10d0a1a0c317844f0daa016c2958443019e0f5462f40f781ee2022070c0e10dfe1c2c2a886830d0a02f40be84b700b60f7436a852f0a5600c422a843b009622840b483f905ca227c1208827172e08b431f8585240a53bc08e417d8a5e066400180e10e1602f40be8028833303843858603201d05f60b482e5104e12fc2b3822c8293057c7208e3326ee38da070c52f0ace066405e816906b603840a4817d0d061a1431780bd1056067c153815d1142154433a94ef033a28d45188299094219243a989ed18c106760cf815d0ae505f6385814906ca0384341868506b618bc1e2817d15a653bc0e3833f270201220bec35b0292067c0708199017a0a9c311870b0aa20674103817c833f53bc001417d81c20d6c0cc8149078a067406e815d0d061a14317870b0602067c0ed827b04fe05f49c081c729de29d213fd4ef14dd09ee1b383e883b703741f080bd054e0d6c311870b0f2e1e74879909905ce21d408882c504f2076c0e3817d041605d455c419d817a0a9c3418685114218bc0ce879929de29a40cfc9250f1e067a0cec6830d0a228438585510b0a21243cd819f19ba1ec4a778a6082fb0e2c3ca817c829303840cc80bd054e0574341868506b6228431786230e16154433a8149078e0f1442b819d0b0a2124422879b106a20bc40d883919ba142c267827b152e2a4454e843f183e117420e91e925662a842658a9e84f70c04103c0dd0b0a212c84c884521e60b9c47282c526dd067633a80bd0aa20d6c31186850d0618bc450819901c205241e38c7f10ae05740b48561084606742938ade833b158457184d1033a3a3a0a4c2a702ba20ac04e8149149e28fc3cc83c106ea1d545a791e510f2181c0318d08829302740ae858510922114425882f1036426428682071492052473d816593da48e2070c1990d061a141ad88a10c5e188c2a880bd0cea059407086d3105619a404e820786ea220a070c2a702ba0f1c2e3885706261cec39087530b0a4e6c0708849108a1b5c24f882f10361074285849d099e11748f492b3040e153a0b2c1990d061a141ad88a10c5e188c05e81650e521c9c2c88753078a418c399884529de071c87980030e620b141bc82e7043646520b2c199017a05740b486830d0a0d6c317870b0aa209ec0b283c504fd05963d586d10ea612e49cd87ad29de0e2c0b2877484f7066405e815d02d21a0c342835b114218bc3858551038e4e0413d827f854e20ac334858510921e6c66e87b10d2109eea77827b067e0de41d5427b80060b141b2827b13fe01243e0427b8f961f343cd884d27d61c7c1bc856d07d20e2c38c41c78dfe1c2c34183ff076e44e418b838b044632520ccc6830d0a0d6c450862f0c46154405e86750332209c34a87090e460f1c1e280e10c6a53bc0018567009e1bbc43f85850ea634c44228c6121e6206c4ff81f1093906662b386830d0a0d6c450862f0c46154405e86ab009e071c4f389db13c6094c2c2875304fe06645f480dd0602127c9028023228616d469841c78d061a141ad88a10c5e1c2c1e281c71442235c46c89fd0c22283a0e3c245078a057c1e386830d0a0d6c317804f017a05a445086230e1615441b581c7140253bc3a9800313d632c41da87de838f154438586830d0a0d6c45083c7048a18bc02783c506d6037c31186ff0d560c040e38a1129de27d41de827b022628243c6838b21e60fe488c822324810ef6355855106b6188c34186850c5e013c0e3870b11420f1c12283c506d653bc508815f13ea1c2c1b280bd02d215845138423076a3a6c29384d114490ed615783ab8daa15b20e3c30101be09143a987df04fe06640e38d31093e16d49ba436b943218d44fd88d111a628343a9820e86b71bfc1ee420f841e16221acc0bd17d60dc41e083c706ea277a0a3c74f028d0d4e21d84b08687) (ReplayFast.packedGroup 6 0x1c54a3c84891a2a36ec05a84870ac2159c24080291d3214c428d84ad03fe1f4a02bc11505be0b6c06a8057016e01d401b871528f202d424481170a6a446c6068b1f057a121c0348b110849045e05c82f311260ac41428a0b0ad902e620982b11f3502de06a8115020a0b6c00682df016d015e05c800d01aa0b6c16f8115202616742d081050826015c8c58e670e5e5272082c2fd0d0210cc080c15f019f22cc18383050da502e629780d505b60b7c08a8cfb01720ac40728abb05e502e604482df19f6035416d811522c623f405c92c307d902e616d8abb05e901d655d82df019e02e413a8037022a1c541ab94c30c6632243ae848900ea2c7c15883870b4a19ac2bb84ec819f02e416f81150e2a02f405a8489019e039604e85791009033e16f9479017a12dc16d811522fe040417982f7019d02e616f82db01720394080c2df111d039616d800d22fe0cfc18288568173003405bc4f50825025625a875d1f09023e88e86868107129444c4047889a016c08a8039163e171402380290106247416c912d07fa233c2fd8633092a4c1440c863d030a14b40694085a5920212041c039163e18f402d804701310176257813f0289011e2e29105089a045401c8495091e18f402385c500b60ad402e808b0e89017631e8039022a015440c8dbc80ab02f40be40478b8a2c7c220805b092e4aa400682b50bf6180c0c48b13030a18cc1ae880503b61a046f78ecd051e3f6a000c001008e35c402a81af0c5901560238d71089e000408a8ddf1ec200ac0418f3f1d7e06bc22c80131f2601249c586ab099a172406889af185e0bea023c00100ba023c35580b7008e172402a807d0bd6490c79f803f181a2f84069857b088e09a202ac001008e05ec7c485c9016e023c35580391ec202545e68f3f0d0e034405e811702da06940d581ef027613cc02a87051f1d011e0478001022a377c0238f97099a3cfc10e8f89017213e47b040b9804604546d19379088e49dc14d84370892076476f8ba2816f18f40004095808e012475f8001022a377c7c98f6117de04cc9de408f808e3e4c0478f61012a3cfc9aa87fb0ed60abc9768f6f000204546ef85450876112204ac08f1ec2000408a8ddf004600e40238f93012a3e5c8cb89c705364e2c75f4095811e3d84000821d09f23e22047c0471f26025479f8da300fa0a6c7cb85b7011d0256000863d0002197c7c480471f260abc08a8ddf004600e47958271026e111c21b8463005211247b7813b09321da41318f770122125c23e8eff02de4daa047c001022a377c01180471f26111c2248437165a3dba02fc361008e017400082c32209011e22685e9000211047b78105053644f2000c001008e025c7c94047811e36440478bef008e3d84720908f0ff202dc20280011ae2009402f829b0abe018408c83111bbe1124795850104e204b47c78765012611e47bb405f8cea023c5f780471ec2390484788030f021fe43da80b7080a00041b08d71004a30ac02f8ebf04da010c9c592c119a604cc327874d068a1a3c06e8ddf0322064c0db86b705b61d944428eff012a085202fc001011e2fbc0238f611c82423c401878b0f0202dc6b880250622287c7958ddf089209c4096805f00de14040048f8f10da1c2c7a8405f8ff21d9c05b808f1ec2101472080471ae2009402f87650876040205bc0011c8202dc1888f2b0172377c16f832f1ea102e60238d71011e2fbc7b08e41211e200c3c580b901223bfc16c816703ba3d4205cce41008e02e46b840b7811e2fbc02385e91ec235c475f80492779023e0008e41008e35c40128c2b012e368c9bc8f9305363afc1368043086e3dbc1148191032609ec223802904fe377c0ba8263280e039424d88f3016e023c0d040b7804a1da40a780b684ff000403e8f971c820b7c19d8f5084f7000403e8f9709fa3902114c00100fa3e5c720822909fa3e22114c0471ae210dc7b78001012e3e4c6d1829b26f23afc7208025261e1de43da92c1068a01f47cb90d51b5d06de097812d1f12435479540019c82011c6b88f3f00020abc7c9805b0859000672080471ae23cfc0ca8025036e09ec4018781261e00047b7843b08920b7c19a8f50836f06dc2268f92836f39040238d71032a009421b8f6f261e1de43be87670f0e111c0148b031eee11fc23e8ddf089222247c74047836e113c02341b7811208a40db84590a5e3cfc0f3827f099908a672082290ade01248df831122d508a679f822904ff0224970404780260a6c7b08e4108b23e4c15e82b31e7e3afc2218f6f008e1eec400827a808f011c26d8f2b068a435427d8f8884f73d84720802d0a0a3e5c02d8f9317de105a082cf93008a3d8402e805b1f2e16fc2b49387012e3cfc1fb8115162d04060498f7708ee3dbc7b0808f17de4bbc99884791f1e04040bb85130ad214047c482af1c82087479f410181f204040828c2b0c52208a0bac4491d7e377c2af84470267174c07c8101020a008c021826d18562fbc7b0840524ae213c2b4874d0ff21ed4960828102ea4a5c43888770fba08548d58133266908c605a81c2840f06f45c940db81b6044a0ffc68107de23da084c5d3021103d605280f480e7037c06e8aa90f3201cc4fe41df817a293a05bc023016d021644b83fb0e5a02120edc1db1af2077c2238d7a83bf1a4c6c141db9b0610540ef8d850642)) (q (ReplayFast.packedGroup 6 0x5162358c4d11e2158499e81cf06824c920a1c03111e104f63ab87f3104206043068023158a1bb402285b5027a0b1c0cf81730fe104fe01581da818f031c237413387aa02d2097ccd300862d5a096c4a72969046601782e081db3a0c6a28e7512ae386a040c03105fd00fe264803f0ace0202057c1fd015e2b9c2c984bf0ea603b40dd81d5297a041e0af85ae81db02bc57385930f5e313422e8adb0ab210fa057c4c515b6164c2ae91c315a247fc52881bd0a0e0efc076845d030220743d1815f0b2647fc5288245007e0794057826a81db13248f540e3809e0dd442b407f81c60c9a03cc1b3005900ae22a844f005600bc247402b80f200ac14d80130a5206bc22c8df9089e0eec03f4081805e125203fc07f02324edc36782ab056d01fe5cd8dbb05562c6a03cc02b0536004c03c8459009237e4221845525b6052c0b1807f052a16740eb402b805e11542278459025a1474096844f08aa03b40448df908861164159802b016e11ca015c0b7005642340408647020e203c3ed90491dd248f4200834502d2203424b80a8805702dc015800103e63db475e85bd221a1fe43b387b50eda136c25e834503924d7c3ed8efd05b212d205bc64b016d04b62278455091e125407680891bf2110c22c8069031600ac014808105664f140968edd0c86495c0558b38825b416c8228ee127721fe43da84db07620d14094c2e3108503b622a80ed0252052c00680288253113c22a80ed00d211640098029035e14a49d2802f0a3e123c08c84fb115903b609480ed067d04a600981af0296003422784590002190497084de82470df4850411b8e0e1e1208cc53d26223a142d586d8810b44cc0424117822a1252085c70b01df1af408d404788b2114c02340538562014c70a40e1838e036a035d0f303720ba200cc15d06ea0062013c0290002190401380291ade3d7c01793790c3a012475e84370f6e010c7b694bf139207dc3be8efd1eea1e1c16c847d262e403c0f18f8c804f00040148027221a200c3c58641084200bc6ee806b262e063c0ec815702d2039a013c02b004e00bc69940d782be20aa06aca35097e1ef205dca7d150a107c38f40ab80b601ee01984810ac21c14385823109520eca019c031024a12042b084790dfe1c2c05d85c9006646d434382e100f6199c9b5857505aa02aa05dc47d047102660948808812f02e42238029089e35bc79e84371eda01149b2802f1bba272477e8e550c7a0b6404c408780020efc0168d7d0b760cec6dc80871c7e02ec22780972112190401480d50c4221ac23b87890245035630684771c6d02ee016833b077e35f40438e3f00ae0c4470a85d304da00046dc804916ea16ec67c8e3301aa101420b88950cf21abc35682eb228e1fe4401860b040a37e43da878b0f9e038404b8cd3223202ea04bc001005a015c086833b062236e470a9089010e38fc2e986410052025c024848301ab495c71940978d0200b2043c2bf1b460352010c0870042025c15a80d6815b02b471340d7898e36ea04bc087004235f48968011012e36ec2938282812f44b400885c5047a09f43028323064a17640a191d10792089411a8c0501ad00860438b1f0806025c188802101aa03bc01685bb276e11046dd81550afa141433d8d1d0a4503be01680d506760b6468a40d5805a025c0438311080634047198d3d1b7238549dc804310061ff43c58869015a389c16c91090c1a38dc06a81f90176043468e8baa81ab38dc56a810a815b4ee43fe88691769021e680802d00ae1d8c0d982df05b216fc04b8c3f27721ff4434808719fa389a043c3331abe24c4777405f8ba61ed411592c105f23d6a016c05f010e00b47a9802f00023e542198f630c8200a42dc8de103ba2fdc0498ad51ef100b616c8f0100be3d8c219802d09b20002043c00100be17146808087202637846b98f6308664ee449888031e021e2c16c8f5303ba114c98b8028810f34046b9805f1ec610cc14d82bf056a3d047608195008603bc000405f886603542288d73004a00f46d18b1f05360ad40178d7d1e823b046f082d9032a0cac0218f0111ee017c23b802904ae152202fc5c308a235cc7a0805f1e02183c760804304da378401280ad1ef243542048f8b025e021c49181530906095a06acf950173111c01480b78c820002047c89b176d01d67468e231d0e4f84715405797fa142429088f6805f035401740378ab2051a017c057006e4b7c16f82db00ae023c05a8075022a00bc0c483ed012b1d740e1402f85be025402b80b50b921a1c333866505b601d401b811522fe02e442a82b105660ad405b8c5f090e4e949e28893043e00ba05bc2f511fa045a04ac0b50ace1d6c7c2407585be0b6c02b80b50002172408a86870cca199c03a8489025a0464240904f07520cbc71981f11c6d01d608a803700ae172416f80b50d0e199433181330cce4b7c16d808f017a01d404a811b090a00a405b82e51e9a13dc7a540b798fe227405b41338ac2151c08d411982323bd2096cf1d1e4a13ec71641199df613ec71340b79c7a0cbc793408f816a1724047407580ae0b7c2928c4f00ea045401f811a80eb163402b848905be0b6c08a805b00520004320941f06de2dac83c81f280af01d429682df00ae01d406a82db022a1c548af9035090e34546dd80290cda31fc25f8811062501d602b82df022a) (q (ReplayFast.packedGroup 6 0x2d405e80fd015e03640c88003019a01842aa8585108e1e8c07940618a6602d41df88ef21ae073411783cf108a01940308a45149a1f8441c9437075e135c15040cd800a02bc05a80bd01b2036c10c8533007e03f41e780ff148a1d4c06686eb149a117429d40ff815e02f406c803f01fa15542c288470f4600fc00280b5017a03f4079c3bf0f41036e06f80b5077e29243a9815f0571036600280af0006064406c852f02c2285c03381cc81b3001405781910a5e086c018875911e2285c3a9806706f247ea066c4c325a21ac2057c0cd007e329c2e381911432019c09f8013015e07642258005000649dc69e40cd8a5e0012057c03f03bd001601f800503be001401f819115ce17cc416815b015e2b7c06c80cd08f6195455180db110a1fa42ab871d15c5036e01f800503222b9c0ad80af15be033441684610c4e1894328868d0e9a17cc49f893d21761aca066c74d0be6033206cc74d0be620b456c8cc5019b21c444081ae815f001401f80af0a522862057c03f000a2b9c2e3819102b6063c07f819902ce2b7a002c15b0322001405785f3070a1a0486f40af82b6001412793ef10964264424879b03220bf40578943128a164c06d8ae500ce24942a9810f043603642bf8151033500163a9815b032206e400282fd015e250c4a2859304aa2b942a99111108a481441c8aa5036617c42f680cd030614a4570887b09a22b4428a841d029e2b6c07987170faa11744458a50829f13442a991111096426406d886f108a20e43a990f1247210fca3b80650126053c2ab8539038226d2066c1b9000a164c0578ae50aa644444248835019906ce2c980af15ca154c888884b10de211441c8849106a2f2432a8adb01e606cc066cac10a52033457041b3815e2b940c1852915c221ec2ab8ad10faa2942002c1b9000a06ec2ac81b283771d4c0ad83df109222040c885f3035e14a42fe41af86f61aea002c19102b600120b3c429035d001612983070be6435c85683ad28de212c31286270cfa19dc43786510376432c0028933112a059a0ddc40502ce24d20dcc15b0322286c02788d11026234c86b85f310960eb4a37886f0c4a189c33b867d219619420ccc5c714321c6c56c415b8322056c25f85930be6066463581b3817a1b4a0ccc15b097e164c1bd819082b700fc0c88ae706f600fc0ef8ae7032217cc42b815b184a2b7c3468ba7096e00fc42b8c2515be1c745718637036621f20adc191007e2a8c0ad81df0b8e2b9c3a685f30a522b7c35d887d21e644641628119077e06620adc03f0b8e06446048a1900ce06e20a8c15b02a106e61d2813e8367134441888391356222c20e845d095906463dc819114fa14b44f8824b03661d34292947d14f106460c880bd145d06460dc81d9083606e41df81bb023104ae07c820b032204ac48641b9817a06e408c81bb14e60b143dc8a2f037a156488891b3108a1f841d7802b14f60d1c2b081031e9906ee16287b90596023c53241b9879e02f453981b327b228ba0dbc3bf02c6106a0d9c1b313e2079c3dc803f016a1d6453e83bf017a1d4c25f8a2f02861b2453d41b38a5e079a0d7cb8309861ac2047cac921ad01e622986ab0eb2020405a80310d3a099c4608169079e1a5c34c866b05b201e417e827508f2023a0d2c68114a1068607e8a4f14a20aec525419982be1a043eb86b8831b2e0c21b836282cb05cc1dc415386c2203c0e487430d39047e4aa861f151d032e1bc85ac818311ac21480cb25b649fc25684e109c618bc08f8ce327b5013e01f8153033206342c781651012204c0d084b7009e374493294750dca1dcc06086e68343054c37786350eaa02f40c6858f0d2a36a442387a30ad50596377816502a618d40cc80b5077e45a20a9c03f0266054a0ccc18d0b1e02f434a8555007e1bba0a2c561098605120cac561007e12dc0278145a50205120c6c6f1007e06640a9c1530dc10596370803f02a71bbc35585810a6205f43408153017a1a5486b8849108a220440d817513ba1a9c0c692b3083a307c83889e282a702f40b2817d0d021a5486b8193109231c4440817513ba065486e90c506c20e1c0a986b8832b1e4464485610845064e1bb834a82cb05f435581650aa2154c05e869513ca1bc4a7289e104420d2a0b2c6ab0d0205f40ca874f0b06212c84c8849105e14342858165110205d42c080bd099e2774597853082cb068405e84150b021a540b48e911d2a016c0558193274a3a240b289e2834310cc97a9058832b067c0ca82ef0865067e05e8836832b160402784b70e9e1aac6308415032505f63a785810d021aac0ec815f049215640b4843318c210540be8185009e064e298802b00b63dc20c2c15f03b205a47488e95005602ac6a382c91d1105f62ac82490dea211c3d187c30d02212444081750e9e057c630840527c612dc0c984c3030a05f43b9419384921b9450288cb140e0f2c107920713f10616355868103b205a40af84330ab209242c0805b030a161c75083610ac214c421d8b88830b1a042ac824902be07640b4843327c616042f984b7074e0f3c0c289f101d60daa0c2c3cf0eba481c3b883fa82fb28342618a0f0c52281415188eb13dd05d61b483a282df00ac161416789860b020a8c1511369036e03080da82c70b2c08c41558ea6505c2ad41538be604720a7c60b0dc6432a0a5c4b50005) (ReplayFast.packedGroup 6 0xa8c9cd8a94814b029405e8a410f52280a052c0bd00ce02941c1834a817312fc03340a782ae0df4041407b803202141ea8cfb017a01ec052c17d13b5026e1e283ae80f7006404280bd07aa33ec1518b8d0e9e019c129809b00c7055c0b486810ab231ac91484bf02aa00b463085e900c638f403d84150291026e48c8a3880cf1bf4033873b28d622c2033c6810e9a006404283d500ce0a8c67d873f017a013c5cb90e080cf09244584035817a290200cc29b0032457c01a4021889a008201ac09b00ce0064042875d03d6303464486f3006a145a033c0850032029401f8133017a0f541a18067172e05a417283c501e22a6a033c76f00ce276a052c3611819026e00c83d50135008691a80208137006490480bd0026003404d40a3817a28fa04dcb970521024e05a83bf102d0066049803f000a003404d852f14020064050c5271555026e0028085001a02841b9809a8143001404283730695024e04980af001a021400280a106961bf2050c3810696026e55f88b0812700143aa803f010a003439c8ab304a217cc1c08ccf0fde220435d8aab0a52004c50083a506fd0216042803f14d102163e0800d097e021400280bd145612cc05e85591455021604289eb0f8212fc1298753017a28ac2ac8589108e1e8c424888104ba298c32681e70d0205d41088a60810b1f0425f82530ea602f451585590b12211c3d18849110220bc2c0818f02b2097453183c9016a1e4464481e70196158433a84231c9a048c28681710d12426c0c24083801215b2040c60300063e9402d806d889a0082030c3190b2d01763508bd280b317640a083d680a302d43ac83cf0cd5011e00488fc8077079c00284bb06e21a0405d401795462acc1308aaa801300fc0158009002e00ec028807f008e0032028c009002e00ec05e863d09de0144001913d09a600340028a71036e423490982a480a300ac023c047058500ee0d882ee807328543fb89d4802f002401c8017036205a41589307038a000c1d283a1001a028412d823f0231005e48e80170056002401c80590076000c13b859d0b42014400282fd09761a040264051807248f404283c902d243242b28296809b15c47fe403b923a013422383f1009a197c20c844700b218f400b81150012017462a803b031a11b4697823517c202f40b4852f22be0d7201dc4150072018402880a501ea21441428119007602f40b4852f0a7e034a030c06d02d605a4363923d01c6421202ec04d0832111c02c8017007211f402e806100da05a40fd839a80db02f40d5875080c3105431e811510a2029c08c8819007614bc60680d2809b18f400b806115060132030c009007202f484e802b123a016422d801715fa0a6c04d802b03b600e40b481ab0dee063c48e8115098611e442880550206119c87e809301223c3a02acded0c8637aa026c009007202f40b481ab0dee09d40b6813b0a5e063c84e802b123a016422d863d002e04540268551007205a40d586f702da04ec29790c9213a12dc261847900aa21443ff82890df6074c606893b0af61d4c89780611729013614d849301060a24142804d00da30342bd83091c8d01b657e903900da190c6d58b3d1c1901b6835832d1f69016648e8115005600e421d843700b2179424780bd086e10ec0b4816d292212ac222401780b600ac0039197058618f408a803908c604e4036863d0072001c2e480d108c604e400b805b0056465c161823b0d7e1c2c055825f02324b449c0406d802e1724068805b18aa02042738125031a1afa004c0c5017204540048495007e05ec0158009008e01b40d3842a80db002421d806d1ed63d542798f6880db000406280db001218ec25b806d1e7635dc798406d808a03142e88bef055e01b43098bf280db031415780450ba22fbc08a80011816375c7ad80230146216c430885f0ece1dfc4349331084e01bc0368621216e037c0bb81970b3204d2051c0091eba03141578bef01b600e498180a30d563d8c2e480bd024a43240b4830b281e0ddc72340db843a001c004802b008e009c2238d12818b00ac0628009088e036c003821d1a25036e0238f3d018a111c7af81151ade00042de80f30ff2200c3c0863d1e52036c21d8f6c81b701142028047022a377401180db065a063c2a08f9481b7011c08a8ddd00724ba41948f87009604dc16c8aed1df903160238d6f001200a40138f3d022a377408b8437012e18f47b691971e52011414d89c906523bf416c804a8013031401480b7022a0314014802b008e009c0008d6f1bba3cf401187b700123d7c21b847d1eda247c7ba4009822a37740158d6f0b7a22e4004830d06f24e1a062c483022a00ac0008047018a3d7c2de80f30a3211e47ba40c5890610ec23c88db17de18f408a802b0002036c7ab8d651bae3d5478e860d0046024c8558271008a17443b387b3018a4bbc32c8f5b0a1e452a06dc1150056000407987fb01b61dac6b38f650ba2011407f8f79000e465c79a829b0c2617d207fc63d1e4200ac6b380a31e6a06c440c83311e8d03ce9dc884f1a65036e28c800081b31c4432d40cd8b8a3ac2057c4bb0009019605a83bf00621d6447883cf00c3081c0834005815e001401f80bd01fa018442b819d028a12fc05a83bf0a9e1d4c84a906280c300fc00280b5017a03f405780610da64fbc1e7884704661e7a030c03f000a)))) (q (q (ReplayFast.packedGroup 6 0xbc015818f096e14a4296803b05fa033c18483c728d601ca01dc0fd001210ec25b8005000200ec67c914d1a7a38fc71a8db91c661fcc02293b9104222543fc87f50c1a1d9c07c91c52661030e05c8681018501ce416883280cb01cc03281a08017058c00540cd819a002a007c2e3001d0186030800a81330b8c04c401385c6004a07bc2e301ed01fe03f800a81cb0b8c07240eb81d6002a006c2e3001904ee17181e082730b8c1f640c98192002a09bc4110015030e17180c2826b0b8c1e9413385c614d2098c8a1001504ae137800a824708dc005412187c6002a08fd27d00150476171831e822f0b8c149409d85c6027208ac2e306b9044e171877a82233ac4005410f90aa002a083c2e3108103fe6ae800a81eb365c00540f39a6e002a078cafb0015038e5b3800a81c3096400540df97aa002a06dc2e3104903562cd800a80ef01dc00540d1a512002a065c2e303110316171880a81830b8c40440bb85c6201a05cc2e3100902de8bf800a81670b8c71240b19122002a053c2f100150296179800a81470a1c00540a1859e002a04dc2cd0015024e176800a811f0bd40054085850a002a037c2a9068d010e057829b0af6034c49d80dd17d218ac86b86a3039a08bc42285b5004643cc43a80430ba601bc3bc87810f6a218c96083690be901ee1b4837718fa2e52039c371034100ee00280fd229a12dc1b8803b02be1c9452f406b88160e745cd4067816a1a1a032c66914be107c52d4063845a209c1a58c70808f020411e4021943a0082009c00d0026009a020c049003500d6903800a803b254c005401b803600fc00e800506ea02f402083a5006a0b5a020c00506ea1d5401f87ed000601048a687f3109a1ea406a939e80831d6401f8143000a28d42068a88806b006c00e800506ea02f401a815706961ef201ac01d017a006c00283750c2d007605e803f003a006c3f68a3502ae04cc1ea90a703ce30348898225006a15840b4868128fa0b942198a85078a287434d8a7501ce108c84d4035807e30341ea8791276629d400384dc803b1d4c00d803f0fda02f400e83d5016a079c0658035145a018c3ba403587aa00fc05e80b522260894a6183a10f2232240f5856104ca001c08e83511d32426c073401d87aa02f43a9803f003602d4a6181e701960e840b4811d05ca0f1406a88f90d0228cc219826501ce0dbc597401b807e27d400d81e7017a05f44ec401b8266006c1df80b503ce001401f89f50326013a00dc813000a013c01f866113e90066460811e802f0a6c0c792c923ce003c16c872f008e0bd200ac0971a21003e8af803f0016013c06e800f001a27d4315819f097e0b7486b81cd045e023c69885b500d62112007c03f07aa046416294c306c202f41518133009e002c180911900021f2c3e488810fc6003c25f8195016e19145148a0913ce289c347809b0d6a0c74508400f807e0f5408c82c50016013c88c87cd0f2621343e587dd06020d2412094c306c202f415181330eba03740888113001e44442a88f84801f008c02788e311c228a450489e70d1e03840bc8246801700fc00b804100160efc0078019154a0f641e78a3d27b2005200cc041002e003c39d84bf0ea6072c0328a3c801f0074005c017001600d402080b5014a005405e87a51479002e0338041016a002c00c8085002e0294340873b21ae212444081751522003c203838d02320b4c13a801b053e2f6a033c019010a12d4020807b00cd010600b8019010a2a8c01a80410176019c67d8c890e9a280433a80bd147e10e40498a928083005c551801d879200d200bc0a107d601040c7800b002e00fc4034017807e005c0508041031e002c0514017807e0284020818f00160dd438187f30f4e02e4050803f0082063c00580670b52244c39c83750e061fcc4108793049a1d541f58145002e01cc5538619003a221c3f88c1f016202cc0b240418142029c29680a10082019e0528ab2808301041bb80a10696019a00bc3eb100e1ce40508019010a12dc25e8aa70182005a020c0bd147e1ce41bb8041042e06fc3f88aaf028a2a9a020c0bd147e0f1c00c808501120fac0688015079e0d1c1bb87390eae1fcc3d38913122a03f402080c5154d01063ab87ef0fb21fac1e383db18821fc405880b30256010419e813129cd03461bb87390eae1fac3f087f310421e4c3d380bd147e0f1c1f588071226245407e801901a22a9c25e840f1882060460f90f1158a04f430685d10bde048410940d1947e03160a280b98ad62aba053c00b007e2802050c0b50142029c2958738814314ac053852f0eaa0efc18483f50fde1e6c1288a0106ea057489480a0814f0efc35481cb0ede1ea4297804e806b02e401f8035014e280205cc0b90176005400c8085007e2acc15183d5152602f408c830f147e0b148d583c50fca084a05dc01929de021205cc18f014f04cc0054093870e029a00ac01515361f4401f8a9900f6064c54b4015802a02f451d401580320214a778a970fa200fc0498a98801f003c00a82d103a1029603380a5154a02f45208559078e44ba052c00b006b006487f808480170064042800b0d960a8c5c6400b814a02e40338253006a1d3c03d8907121227ec9d088490f3602f451e849104864b8c0b9868118d615642ad85ef18c2002c401884e806b00d43a980a5154a280c05c8019010a) (ReplayFast.packedGroup 6 0x6c0098049022e047405983110716015c1b7909a800f0004002818f0712003c059804880030014000802b0032046488d814b013600541c982b104ea09cc889801d0446089411394d7000e04c200ac14b0056457c00d83a100921efc1a780930eba070c1f784d511ee0ab400a401987aa0012000c00500020e4c1c3839500560ac413a8273024200fc1ea91130032088c112822700ce001e636801f08d214c2000c001000a00ac0178da319f2008c1cb80070036116c02486d506224edc02b876308f2225416c9074804700148af83d50eba006c1d081191f0a01241a783550126097c02b40198eba0f5464494d70cd6015a00ac33b1a7d001e1cb83950716006c3e38048800b00240028031000a008c0018025002a001c00c802b118209d401780bd098203a473c869d00a2224c03c85ab040615b422d835303ea054a011c0050062000400a80190052344200ac0050daa001400a8361004a14ac05e80b511260efc01180f7018202ec04e855103d1008e00280250032005400182b10a4e00bc05a82d9017a224c36d88f115fa00ac14d80d10242035409180a508ea2dec096807501da1834310886510d642d470c8801024e4ee46db4015800a1b5400c802f19f200ac0008361004a001429580270876005418880570ec602f416c8022802b000400c802f010e00540168afd19f200ac00286ab00921ba408482d90bea495c42d8d651d6a3bd402f876280472254031860f1c4d00660048025004600ac223802f003200ec14e83f08033001401185cb05b21d64074803108fa0062011c025000a368c0158527004614ac22380b526f200f42e5802f071e0d841df82d901f60f3407380db014e03fc0588391060601c42a8815d007100ee17289cf006f057402740258a5e00160048025000a0d8401b800704f2203c08380dd05d21f3442690d7007e274a01bc025000a0d840578275006e04542ff80bd01c900de00280af06c209d4296818f004a000401485ff017a03f40214029805e0d8404b802d1afa0ce416c8db9015a38ca012c009000a00941b08007180a02145054025800a0d8401280af01120324296802f0af624ec18490d7108e1e8c01480bd001602fc5ca807b297900a61b080af019215ec184802f12760efc01480bd172900a60af855903da16cc08181ac804b063c0028361000202bc14d808904ea032429680d30052111c21d8025023235f408f820101dd00961df80150b6a009419c810b0059009669e8e330baa38d2002c0090009001e0b78040800b00dc0128005073e0e949f9827504e600ec003863d185e026402e80a101e100ee00283a504e609d49f9839f004a011408c803b0142026c02e803f01c614c49598431085e007c18d85b0807703dc065803b0265011616c80e101ee1c2c0994025804a01140a68082808b009401bc0050ada00fc05e8062804b002400283a504ea4fcc01f8025253a23a2012c0bd007e00bc00283a5004a000483f8063006d0056017802b00960b6400a403799f200ac69e8e3f1b7238cc02993b880671a0464040258056008e2238026802b3d7c6ee8d6f12623bf2002c009017a00540028025034609cc13a802b22c6008c58c86670cca194c0bf8033023204e40794033804600ac0028275004a2c6433391630cca05fc2ff85290ada00540d1813f04e60a6c017818f0e16046c06580a3003e0db404684f708ce37a2011c025004601ac0178005017a005401580e501d60094064852911fa15b401f813f0536063c1df82d9016e023c06b872f179e0134478855106660154022810308ce13c4369879f01221f9a011c44707e100560048025027e00bc6e980231e7e3cf42da800504ea15b400a8b190cce123416c870b1de224ac5e84025800a09cc13a838d056214a429680090066009405e80fd00ca19d41b790c700ee01cc04e80b9017600dc0624073823219d405e82b1005e04ac068900f011631fc03e93a500e6191c0af81a080ef0b6408d80cb021d019601280330012019480793a5067619fa032c005056202f4019800901ca04ac012852d0a520e341df82d9014a1cbc5e7855111e24e9433f804502be0692012c033035206d4004852d0a520014158827304ea00ac14d802f031e12dc21d8447017a03f40618077025604dc032867506de431c41d810f177a0b642a8802518fe01cc7d081a1028e52f2032c52d000a0ac40158529096e00cc05e80fd018606a413981b5087601dc09b812b088e00241c68275053600bc0c780650e2a253c01285510ac21d2c1f78c7f0b16212442287dd107201cc1898fa11a324a1c2678abc80e70d2c4084065896e02f407e80c3077e0b6405280b1179e11e40388551008a13c43a9858b10920194a198a4315824f6455a406594962b849ec8aca808b1fdc18488a6806702f4004802f0056009c2238cf9087612dc2968529000a0ac41c6827304ea011433a806500e60434019814880e7431c1b78009005e0b64385811b0e0e043c24984a302250116017802b004e00242238cf908760014158829b001200b426f8dbb0d0204241ce92570ec500ee906825e804b0d1c02582e5004a04bc6e585cf1d9d001605e8005005e00ac0c785290a5a00242b68da3020204fc79f8f3d1ba600ec79885b510e600a2002c0bd1b4600bc01580050362009c082848f01561252002cda3000a)) (q (ReplayFast.packedGroup 4 0x20413e807f00da0a6c0078273005e180491e844d05b2114c220800d0152031c2d1809e801b01a40c5910106024d7c33881571c51002e0018001000e002491e802f002e114c06c400980060004003808100da04ec13e807e800f00ac00482ef0002016c0008003010217140178007001201b4205800b001a15b42298711006d002e00080030102011c302813b00160162004c0070002000c040802f0b8a09f408c801100120204226805b08a618244e788fb159e15ea008c0010006001c004844d00b601aa006ca0b020e0182003c0090002016c00382d9001a09cc000808104fa17140088441026600fc07a85308023001c16c80010006020413e88fd014e0824072400d8002000c040813b0199001e0008081089a061c03640038002001c3018002800f001c0008a1d089a48d415f85c5225a4bfc13e802115ba08f400681110022037c01a82d9064a2efc1d08529228a13b2003c001246a02f400082bf000d000e0018020800f000450e81050041001600b8168800300240008c0d0009000605e80050002001c006839501960f541588275012a446c006839507261d7438785430a61001e0008005000e0e4c1ca8019223600bc13a80132486083409280670eba444c09a8665044a42f2009c02d010e00cc17240078002001400c911b000e) (q (ReplayFast.packedGroup 1 0xe00480070016000c91e80048017002489e80008013001c00080030102002414d806d0016182413e801700fe003c094837d00de000c00384010002) (ReplayFast.packedGroup 0 0xac001805b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32149 : (runProg 6 (evenMask 217) (s32149,get4 s32149 0) p32149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h56 h82 h86 h88 h90 h100 h102 h106 h108 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u118 := (R u126 (R u102 (R u86 Z2799 86) 102) 126)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7690,(R u1 Z3 1)⟩,⟨Z716,Z4962,Z716,Z716⟩,⟨(R Z1657 u88 88),(R Z6352 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2689 100),Z7016,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3860,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z940,Z5288,Z940,Z940⟩,⟨(R u102 Z1959 102),Z6496,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7136,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨Z364,Z4245,Z364,Z364⟩,⟨(R u56 Z1192 56),Z5960,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u42 Z2154 42),(R Z6648 u118 118),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u126 Z3210 126),(R Z7410 u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z543 79),Z4764,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1412,Z6122,Z1412,Z1412⟩,⟨Z2454,Z6826,Z2454,Z2454⟩,⟨Z3359,(R (R Z7550 u88 88) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7733,Z35⟩,⟨(R u15 Z741 15),Z5032,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R Z6378 u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u62 62),Z7065,(R (R (R Z2778 u22 22) u38 38) u62 62),(R (R (R Z2778 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3954,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z977,Z5459,Z977,Z977⟩,⟨Z2004,Z6544,Z2004,Z2004⟩,⟨(R u127 Z3057 127),Z7167,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4452,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6015,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2231,(R Z6702 u118 118),Z2231,Z2231⟩,⟨(R u63 Z3237 63),(R Z7493 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4809,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1444 u90 90),Z6160,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2527 113),Z6868,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,Z7581,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,Z7767,(R u1 Z90 1)⟩,⟨Z758,Z5100,Z758,Z758⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6410,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u56 Z2871 56),(R (R Z7093 u88 88) u118 118),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z275,Z4036,Z275,Z275⟩,⟨(R u82 Z1012 82),Z5606,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6575,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u108 Z3100 108),(R Z7319 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4540,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R Z6047 u88 88),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨Z2328,Z6736,Z2328,Z2328⟩,⟨(R u127 Z3259 127),(R Z7511 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4854,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u26 Z1501 26),Z6260,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2569 113),Z6895,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3519,Z7634,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z147,Z3799,Z7837,Z147⟩,⟨(R u79 Z790 79),Z5209,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1886,Z6454,Z1886,Z1886⟩,⟨(R u113 Z2940 113),(R Z7116 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4105,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5741,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2121,Z6619,Z2121,Z2121⟩,⟨Z3124,Z7380,Z3124,Z3124⟩⟩,⟨⟨Z486,Z4738,Z486,Z486⟩,⟨Z1394,Z6092,Z1394,Z1394⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6794 u88 88),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u127 Z3297 127),(R (R Z7529 u88 88) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,Z4910,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6300,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6958 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,Z7664,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7696,(R u1 Z8 1)⟩,⟨Z721,Z4987,Z721,Z721⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6360 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),Z7023,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3866,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z950,Z5303,Z950,Z950⟩,⟨(R u102 Z1968 102),Z6512,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3018,Z7145,Z3018,Z3018⟩⟩,⟨⟨Z371,Z4327,Z371,Z371⟩,⟨(R u56 Z1202 56),Z5978,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R u42 Z2158 42) u44 44),Z6660,(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R u126 Z3219 126),Z7426,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4772,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1426,Z6130,Z1426,Z1426⟩,⟨Z2478,Z6836,Z2478,Z2478⟩,⟨Z3378,(R (R Z7555 u88 88) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,Z7748,(R u1 Z40 1)⟩,⟨(R u79 Z745 79),Z5052,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),(R Z6392 u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7075,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3980,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z987,Z5486,Z987,Z987⟩,⟨Z2015,Z6555,Z2015,Z2015⟩,⟨Z3068,Z7171,Z3068,Z3068⟩⟩,⟨⟨Z406,Z4484,Z406,Z406⟩,⟨(R u26 Z1289 26),Z6020,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6708,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3247 63),(R Z7498 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4830,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1452,Z6166,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z6873,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,Z7590,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7794 u118 118),(R u65 Z115 65)⟩,⟨(R u15 Z762 15),Z5140,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1856 100),Z6420,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2876 56),Z7097,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u102 Z286 102),Z4064,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1048 u22 22),Z5648,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6590,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u108 Z3107 108),Z7340,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4628,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1363,Z6054,Z1363,Z1363⟩,⟨Z2343,Z6742,Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z7515 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4878,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1528 86),Z6268,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6900,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3538,(R Z7641 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z162,Z3813,Z7850,Z162⟩,⟨(R u79 Z794 79),Z5218,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z6462,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2952 113),Z7121,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1154,Z5823,Z1154,Z1154⟩,⟨(R Z2130 u106 106),(R Z6624 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3139 63),(R Z7395 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4745,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u26 Z1398 26),Z6099,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2389 102),(R Z6799 u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3319,(R Z7533 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z694,Z4919,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6310,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6976,Z2647,Z2647⟩,⟨Z3613,(R Z7671 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7716 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z727 15),Z4998,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6364 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),(R Z7034 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z964 u81 81),Z5432,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6528 u118 118),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z3030 63),Z7154,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z377,Z4352,Z377,Z377⟩,⟨(R u26 Z1238 26),Z5988,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2203,(R Z6668 u118 118),Z2203,Z2203⟩,⟨(R u126 Z3226 126),Z7446,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z567,Z4780,Z567,Z567⟩,⟨Z1430,Z6136,Z1430,Z1430⟩,⟨(R u49 Z2509 49),Z6842,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7563 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7755,(R u65 Z63 65)⟩,⟨(R u79 Z749 79),Z5065,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R (R Z6396 u88 88) u118 118),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),(R Z7084 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,Z4004,Z249,Z249⟩,⟨(R u82 Z998 82),Z5501,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2027,Z6560,Z2027,Z2027⟩,⟨Z3086,(R Z7308 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z420 1),Z4508,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u26 Z1295 26),Z6026,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6713,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3251 127),(R Z7502 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4838,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1479,Z6242,Z1479,Z1479⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6881 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3465,Z7617,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7820,(R u65 Z126 65)⟩,⟨(R u15 Z766 15),Z5146,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1860 100),Z6435,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u56 Z2882 56),(R Z7105 u118 118),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u86 Z290 86),Z4077,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1057 86),Z5661,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2084 42),(R Z6595 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u108 Z3111 108),Z7350,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u42 Z463 42),Z4676,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1371,Z6063,Z1371,Z1371⟩,⟨Z2348,Z6747,Z2348,Z2348⟩,⟨(R u63 Z3271 63),(R (R Z7520 u88 88) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4890,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u126 Z1536 126),Z6282,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2597 49),(R Z6946 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3546,Z7648,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3828,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5245,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z6480,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),(R Z7126 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4148,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z5833,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6632,Z2135,Z2135⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7399 u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z512,Z4751,Z512,Z512⟩,⟨Z1404,Z6110,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6804 u88 88) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3325,(R Z7538 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z702,Z4926,Z702,Z702⟩,⟨Z1627,Z6328,Z1627,Z1627⟩,⟨(R u56 Z2660 56),Z6985,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3617,(R Z7676 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,Z7727,(R u65 Z27 65)⟩,⟨(R u15 Z732 15),Z5008,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6372 u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2743 113),Z7058,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3902,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z969 u81 81),Z5450,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1978,Z6536,Z1978,Z1978⟩,⟨(R u127 Z3049 127),Z7159,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z392,Z4364,Z392,Z392⟩,⟨Z1274,Z5996,Z1274,Z1274⟩,⟨(R Z2212 u44 44),Z6692,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3232 63),(R Z7489 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z586,Z4802,Z586,Z586⟩,⟨Z1440,Z6155,Z1440,Z1440⟩,⟨(R u49 Z2520 49),Z6863,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3433,Z7567,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3733,Z7763,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z753 79),Z5089,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z6402,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2855 u120 120),(R Z7088 u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4017,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1005,Z5594,Z1005,Z1005⟩,⟨(R u56 Z2038 56),Z6566,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3095 u44 44),(R Z7313 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4532,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1304 26),Z6032,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2318,Z6724,Z2318,Z2318⟩,⟨(R u127 Z3255 127),(R Z7506 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z612,Z4845,Z612,Z612⟩,⟨Z1496,Z6250,Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R Z6887 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,(R Z7630 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7829,(R u65 Z130 65)⟩,⟨(R u79 Z786 79),Z5178,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6444 u118 118),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2912,Z7111,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z4091,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5728,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2096,Z6603,Z2096,Z2096⟩,⟨Z3115,(R Z7360 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u42 Z472 42),Z4716,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1389,Z6080,Z1389,Z1389⟩,⟨(R u42 Z2361 42),Z6773,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7524 u88 88),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z671,Z4904,Z671,Z671⟩,⟨(R u126 (R u86 Z1546 86) 126),Z6290,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u113 Z2622 113),(R Z6952 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3566,Z7657,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3832,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z917,Z5262,Z917,Z917⟩,⟨(R u102 Z1952 102),(R Z6488 u118 118),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u26 Z2969 26),Z7131,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨Z354,Z4176,Z354,Z354⟩,⟨Z1188,Z5864,Z1188,Z1188⟩,⟨(R u42 Z2144 42),Z6643,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3164 127),(R Z7404 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4757,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1408 26),(R Z6115 u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6819,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,(R Z7545 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z709,Z4953,Z709,Z709⟩,⟨(R Z1653 u88 88),(R Z6342 u118 118),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2682,Z6995,Z2682,Z2682⟩,⟨Z3632,Z7684,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7691,(R u1 Z4 1)⟩,⟨Z718,Z4964,Z718,Z718⟩,⟨Z1659,(R Z6354 u88 88),Z1659,Z1659⟩,⟨(R u100 Z2693 100),Z7019,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z941,Z5290,Z941,Z941⟩,⟨(R u102 Z1961 102),Z6499,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u126 Z2992 126),Z7137,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z365,Z4247,Z365,Z365⟩,⟨Z1199,Z5966,Z1199,Z1199⟩,⟨(R u42 Z2155 42),Z6651,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u126 Z3213 126),Z7416,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z544 79),Z4766,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1413,Z6124,Z1413,Z1413⟩,⟨(R Z2475 u44 44),(R Z6827 u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3372,(R Z7551 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,Z7734,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z5042,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z6379 u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2806,(R Z7066 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3958,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z978,Z5460,Z978,Z978⟩,⟨Z2006,Z6546,Z2006,Z2006⟩,⟨(R u127 Z3061 127),(R Z7168 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4456,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6016,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2241,(R Z6703 u118 118),Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R Z7494 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4811,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1445,(R Z6162 u118 118),Z1445,Z1445⟩,⟨(R u113 Z2528 113),Z6870,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7585,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7768 u118 118),(R u1 Z91 1)⟩,⟨(R u15 Z759 15),Z5116,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6411,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u56 Z2872 56),(R Z7094 u88 88),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u102 Z277 102),Z4044,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1021 u88 88),Z5628,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6576,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z3101,Z7331,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4545,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z6048 u88 88),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2329,Z6738,Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R Z7512 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4855,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,Z6262,Z1503,Z1503⟩,⟨(R u113 Z2570 113),Z6897,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,Z7635,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3800,Z7839,Z152⟩,⟨(R u79 Z791 79),Z5210,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1892 u38 38),Z6456,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2943 113),Z7117,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4107,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1129,Z5743,Z1129,Z1129⟩,⟨Z2122,Z6620,Z2122,Z2122⟩,⟨(R u63 Z3136 63),(R Z7381 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z496,Z4739,Z496,Z496⟩,⟨(R u26 Z1395 26),(R Z6094 u118 118),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u102 Z2383 102),(R Z6795 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3300 127),(R Z7530 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z691,Z4913,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6302,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),Z6964,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3591,Z7667,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7703 u118 118),(R u1 Z18 1)⟩,⟨Z722,Z4989,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6361 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z7026,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨Z951,Z5305,Z951,Z951⟩,⟨(R (R u102 Z1971 102) u118 118),Z6522,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z3023 63),Z7146,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z372,Z4328,Z372,Z372⟩,⟨(R Z1203 u22 22),Z5980,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6663,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u126 Z3222 126),Z7431,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4773,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1427,Z6131,Z1427,Z1427⟩,⟨(R Z2479 u44 44),(R Z6837 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3380,(R Z7556 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,Z7751,(R u1 Z42 1)⟩,⟨(R u79 Z746 79),Z5058,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),(R (R Z6393 u88 88) u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z7080 u118 118),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z988,Z5495,Z988,Z988⟩,⟨Z2016,Z6556,Z2016,Z2016⟩,⟨Z3071,(R Z7172 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),Z4492,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1291 26),(R Z6022 u118 118),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6710 u118 118),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3248 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4832,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1468,Z6168,Z1468,Z1468⟩,⟨(R u113 Z2534 113),Z6878,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7595 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7796 u118 118),(R u65 Z116 65)⟩,⟨(R u15 Z763 15),Z5142,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1857 100),Z6423,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2878 56),Z7100,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u86 Z287 86),Z4069,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1051 86),Z5657,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6591,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨Z3108,(R Z7341 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z455,Z4632,Z455,Z455⟩,⟨Z1364,Z6056,Z1364,Z1364⟩,⟨Z2344,Z6744,Z2344,Z2344⟩,⟨Z3264,(R Z7516 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),Z4879,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1530 126),Z6272,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6921,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3539,Z7642,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3816,(R Z7851 u118 118),(R Z163 u36 36)⟩,⟨Z810,Z5220,Z810,Z810⟩,⟨(R u102 Z1899 102),Z6467,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z7122,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4140,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,Z5824,Z1167,Z1167⟩,⟨(R Z2131 u106 106),Z6627,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z7396,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4746,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1400,Z6100,Z1400,Z1400⟩,⟨(R u126 Z2390 126),(R Z6800 u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3320,(R Z7535 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z695,Z4922,Z695,Z695⟩,⟨Z1606,Z6312,Z1606,Z1606⟩,⟨(R u56 Z2652 56),Z6979,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3614,Z7672,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7717,(R u65 Z23 65)⟩,⟨(R u15 Z728 15),Z5004,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6366 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7036 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3882,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z965 u81 81),Z5439,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6532,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z3031 63),Z7155,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z378,Z4353,Z378,Z378⟩,⟨(R u26 Z1241 26),Z5990,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2204,Z6670,Z2204,Z2204⟩,⟨(R u126 (R Z3227 u118 118) 126),(R Z7451 u118 118),(R u126 (R Z3227 u118 118) 126),(R u126 (R Z3227 u118 118) 126)⟩⟩,⟨⟨Z576,Z4782,Z576,Z576⟩,⟨Z1437,Z6143,Z1437,Z1437⟩,⟨(R u49 Z2510 49),Z6845,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R (R Z7564 u88 88) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3718,Z7756,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z750 79),Z5067,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z6398 u88 88),Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z7085 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z4005,Z258,Z258⟩,⟨(R u82 Z999 82),Z5504,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2028,(R Z6562 u118 118),Z2028,Z2028⟩,⟨(R Z3092 u44 44),(R Z7309 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z423 1),Z4521,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u26 Z1298 26),Z6027,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2295,(R Z6717 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7503 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4841,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1490,Z6244,Z1490,Z1490⟩,⟨Z2541,Z6882,Z2541,Z2541⟩,⟨Z3467,Z7622,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7821 u118 118),(R u65 Z127 65)⟩,⟨(R u15 Z767 15),Z5166,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6438,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u56 Z2883 56),Z7106,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4079,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 Z1058 86),Z5683,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2087 42),(R Z6596 u118 118),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z3112,Z7355,Z3112,Z3112⟩⟩,⟨⟨(R u42 Z466 42),Z4680,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1375,Z6071,Z1375,Z1375⟩,⟨(R u42 Z2349 42),(R Z6765 u88 88),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7521 u88 88),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4892,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),Z6284,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2598 49),(R Z6947 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,Z7649,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3829,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u86 (R u82 Z902 82) 86),Z5247,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1906 102),Z6482,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2961,Z7127,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z5853,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2141 42),Z6639,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7400 u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4753,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1405 26),Z6112,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3326,(R Z7539 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z703,Z4931,Z703,Z703⟩,⟨Z1629,Z6336,Z1629,Z1629⟩,⟨(R u56 Z2665 56),Z6989,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3618,Z7677,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7730 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z735 15),Z5010,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6374 u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2744 113),Z7060,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3926,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z970,Z5452,Z970,Z970⟩,⟨Z1984,Z6538,Z1984,Z1984⟩,⟨(R u127 Z3050 127),Z7160,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z394,Z4424,Z394,Z394⟩,⟨Z1277,Z6003,Z1277,Z1277⟩,⟨(R u108 Z2217 108),(R Z6695 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3233 63),(R Z7490 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4805,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1441 u90 90),Z6156,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2524 49),Z6865,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7571,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7764 u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z754 79),Z5090,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6404,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u56 Z2860 56),(R Z7089 u88 88),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4020,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1006,Z5602,Z1006,Z1006⟩,⟨Z2039,Z6567,Z2039,Z2039⟩,⟨(R Z3096 u44 44),(R Z7314 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4536,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1307 26),Z6038,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2319,Z6732,Z2319,Z2319⟩,⟨(R u127 Z3256 127),(R Z7508 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4847,Z618,Z618⟩,⟨Z1497,Z6252,Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6889,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,Z7631,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3793,(R Z7830 u118 118),Z139⟩,⟨(R u79 Z787 79),Z5179,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1867 100),Z6448,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2920 49),Z7112,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4092,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5730,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2099,Z6607,Z2099,Z2099⟩,⟨(R u108 Z3116 108),Z7361,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u42 Z474 42),Z4733,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1390,Z6087,Z1390,Z1390⟩,⟨(R (R Z2372 u38 38) u62 62),Z6776,(R (R Z2372 u38 38) u62 62),(R (R Z2372 u38 38) u62 62)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7525 u88 88),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z679,Z4906,Z679,Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6292,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6955 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3572,Z7659,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3854,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z922,Z5263,Z922,Z922⟩,⟨(R u102 Z1954 102),Z6490,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u42 (R u26 Z2975 26) 42),Z7133,(R u42 (R u26 Z2975 26) 42),(R u42 (R u26 Z2975 26) 42)⟩⟩,⟨⟨Z356,Z4184,Z356,Z356⟩,⟨(R u56 Z1189 56),Z5942,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u42 Z2145 42),Z6644,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3165 127),(R Z7405 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4760,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1409 26),(R Z6116 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6822,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,(R Z7546 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z710,Z4955,Z710,Z710⟩,⟨(R Z1654 u88 88),(R Z6344 u118 118),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2683 100),(R Z6999 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3633,(R Z7685 u118 118),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7694,(R u1 Z6 1)⟩,⟨Z719,Z4979,Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2695 u120 120),(R Z7020 u118 118),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u100 Z185 100),Z3863,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z948,Z5299,Z948,Z948⟩,⟨(R u102 Z1963 102),Z6504,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z3002 126),Z7139,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z366,Z4320,Z366,Z366⟩,⟨(R u56 Z1200 56),Z5968,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u42 Z2156 42),Z6652,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u126 Z3215 126),Z7422,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4769,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,Z6126,Z1414,Z1414⟩,⟨(R Z2476 u44 44),Z6828,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3373,(R Z7553 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7739 u118 118),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z5043,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z6388 u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 (R u56 Z2808 56) 63),Z7067,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3966,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z979,Z5462,Z979,Z979⟩,⟨Z2007,Z6547,Z2007,Z2007⟩,⟨(R u127 Z3062 127),Z7169,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4464,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6018,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6704 u118 118),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3241 63),(R Z7495 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4826,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1446 u90 90),(R Z6163 u118 118),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2530 113),Z6871,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R Z7586 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7779,(R u1 Z92 1)⟩,⟨(R u15 Z760 15),Z5127,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1854 100),Z6412,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2873 56),Z7095,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u86 Z281 86),Z4052,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1023,Z5639,Z1023,Z1023⟩,⟨(R u102 Z2058 102),Z6580,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u108 Z3105 108),Z7332,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4547,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z6050,Z1341,Z1341⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,⟨(R u127 Z3261 127),(R Z7513 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4857,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1506 26),Z6264,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6898,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3524,Z7636,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z153,Z3810,(R Z7840 u118 118),Z153⟩,⟨(R u79 Z792 79),Z5211,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z6459,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2946 113),Z7118,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4108,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1130,Z5745,Z1130,Z1130⟩,⟨Z2125,(R Z6622 u118 118),Z2125,Z2125⟩,⟨(R u63 Z3137 63),Z7385,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4740,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 Z1396 26),(R Z6095 u118 118),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u126 Z2384 126),(R Z6796 u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3317,(R Z7531 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z692,Z4916,Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6304,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z6970,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3593,Z7669,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7709,(R u65 Z19 65)⟩,⟨Z723,Z4991,Z723,Z723⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6362 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7031,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z952,Z5308,Z952,Z952⟩,⟨(R u102 Z1972 102),Z6524,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u63 Z3024 63),(R Z7150 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z375,Z4340,Z375,Z375⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨(R (R u42 Z2162 42) u44 44),Z6664,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨(R u126 (R Z3224 u118 118) 126),Z7444,(R u126 (R Z3224 u118 118) 126),(R u126 (R Z3224 u118 118) 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4776,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1428,Z6132,Z1428,Z1428⟩,⟨(R u108 Z2491 108),Z6838,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3392,(R Z7561 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7752 u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z747 79),Z5061,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R (R Z6394 u88 88) u118 118),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2826 63),(R Z7082 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3992,Z244,Z244⟩,⟨Z989,Z5497,Z989,Z989⟩,⟨Z2024,Z6558,Z2024,Z2024⟩,⟨Z3073,Z7297,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),Z4496,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1292 26),(R Z6023 u118 118),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6711 u118 118),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3249 127),(R Z7500 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z605,Z4834,Z605,Z605⟩,⟨Z1470,Z6234,Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z6879 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,Z7596,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7801 u118 118),(R u65 Z117 65)⟩,⟨(R u15 Z764 15),Z5143,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6424,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u56 Z2879 56),Z7101,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u102 Z288 102),Z4072,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u86 Z1052 86),Z5658,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u102 Z2071 102),Z6592,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u108 Z3109 108),Z7342,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z459,Z4636,Z459,Z459⟩,⟨Z1366,Z6060,Z1366,Z1366⟩,⟨Z2345,Z6745,Z2345,Z2345⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7518 u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4881,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),Z6278,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2595 49),Z6925,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3542,Z7645,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3817,(R Z7852 u118 118),(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5236,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z6468,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),Z7124,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4144,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,Z5826,Z1168,Z1168⟩,⟨(R Z2133 u106 106),Z6628,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7397 u118 118),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4747,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,Z6106,Z1401,Z1401⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6802 u88 88),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3321,(R Z7536 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z696,Z4924,Z696,Z696⟩,⟨Z1617,Z6318,Z1617,Z1617⟩,⟨(R u56 Z2654 56),(R Z6980 u118 118),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3615,Z7674,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7720,(R u65 Z24 65)⟩,⟨(R u15 Z730 15),Z5006,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z6370 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R Z7054 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z966 u81 81),Z5441,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6534,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u63 Z3037 63),(R Z7156 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z379,Z4355,Z379,Z379⟩,⟨(R u26 Z1242 26),Z5991,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2210 u44 44),Z6672,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R Z3228 u118 118) 126),(R Z7472 u118 118),(R u126 (R Z3228 u118 118) 126),(R u126 (R Z3228 u118 118) 126)⟩⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨Z1438,Z6144,Z1438,Z1438⟩,⟨(R u49 Z2514 49),(R Z6846 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R Z7565 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R Z7757 u118 118),(R u65 Z66 65)⟩,⟨(R u79 Z751 79),Z5069,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1845 100),(R Z6399 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 Z2850 127),(R Z7086 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4007,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u82 Z1000 82),Z5587,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2029,(R Z6563 u118 118),Z2029,Z2029⟩,⟨Z3093,(R Z7310 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),Z4523,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1300 26),Z6028,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2300,Z6719,Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7504 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4843,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1494,Z6246,Z1494,Z1494⟩,⟨(R u49 Z2542 49),(R Z6883 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z7628 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7822,(R u65 Z128 65)⟩,⟨(R u15 Z768 15),Z5167,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6440,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u56 Z2884 56),Z7107,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4080,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1063,Z5694,Z1063,Z1063⟩,⟨(R u42 Z2089 42),Z6599,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u108 Z3113 108),Z7356,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z4696,(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,⟨Z1376,Z6074,Z1376,Z1376⟩,⟨Z2352,Z6767,Z2352,Z2352⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7522 u88 88),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4894,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R Z6286 u118 118),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u49 Z2610 49),(R Z6948 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,(R Z7650 u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3830,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u86 (R u82 Z903 82) 86),Z5254,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z1923,Z6484,Z1923,Z1923⟩,⟨Z2965,Z7129,Z2965,Z2965⟩⟩,⟨⟨Z349,Z4168,Z349,Z349⟩,⟨(R Z1179 u88 88),Z5855,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2142 42),Z6640,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3162 127),(R Z7401 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4755,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1406 26),(R Z6113 u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6806,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R Z7543 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z704,Z4933,Z704,Z704⟩,⟨Z1630,Z6338,Z1630,Z1630⟩,⟨(R Z2671 u36 36),(R Z6990 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3619,Z7682,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3682,Z7731,(R u65 Z32 65)⟩,⟨(R u15 Z737 15),Z5030,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R Z6375 u88 88),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z7061,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3930,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z975,Z5456,Z975,Z975⟩,⟨Z2001,Z6539,Z2001,Z2001⟩,⟨(R u127 Z3051 127),(R Z7161 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4428,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1280,Z6004,Z1280,Z1280⟩,⟨(R u108 Z2218 108),(R Z6696 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3234 63),(R Z7491 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4807,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1442 u90 90),Z6158,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2525 113),Z6866,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3436,Z7577,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3739,Z7765,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z755 79),Z5091,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1850 100),Z6406,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2866 56),(R Z7091 u88 88),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4028,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u82 Z1010 82),Z5603,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u56 Z2040 56),Z6568,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R Z3097 u44 44),(R Z7317 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4537,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R Z1309 u18 18) 26),Z6040,(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2326,(R Z6734 u88 88),Z2326,Z2326⟩,⟨(R u127 Z3257 127),(R Z7509 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4851,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z6254,Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6891,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3506,(R Z7632 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7831,Z141⟩,⟨(R u79 Z788 79),Z5183,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z6450,Z1871,Z1871⟩,⟨(R u49 Z2921 49),Z7114,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4100,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u86 Z1110 86),Z5738,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2102,Z6608,Z2102,Z2102⟩,⟨(R u108 Z3117 108),Z7363,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4734,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1392,Z6090,Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6778,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7527 u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z688,Z4908,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6294 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6956 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,Z7661,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3858,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z934,Z5264,Z934,Z934⟩,⟨(R u102 Z1955 102),Z6492,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u42 Z2979 42),Z7134,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z359,Z4212,Z359,Z359⟩,⟨Z1190,Z5954,Z1190,Z1190⟩,⟨(R u42 Z2146 42),(R Z6646 u118 118),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3166 127),(R Z7408 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4762,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1410 26),Z6118,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6823,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3353,(R Z7548 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z714,Z4958,Z714,Z714⟩,⟨Z1655,Z6348,Z1655,Z1655⟩,⟨(R u100 Z2687 100),Z7000,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3635,Z7686,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7695 u118 118),(R u1 Z7 1)⟩,⟨Z720,Z4980,Z720,Z720⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6358 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z7021,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z186 100),Z3864,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z949,Z5301,Z949,Z949⟩,⟨(R u102 Z1965 102),Z6507,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7143 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z369,Z4325,Z369,Z369⟩,⟨(R u56 Z1201 56),(R Z5974 u88 88),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6659,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R u126 Z3216 126),Z7423,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4771,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,Z6128,Z1425,Z1425⟩,⟨(R Z2477 u44 44),Z6832,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3375,(R Z7554 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,Z7741,(R u1 Z39 1)⟩,⟨(R u79 Z744 79),Z5047,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R Z6390 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z7068 u88 88),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3976,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z980,Z5484,Z980,Z980⟩,⟨Z2009,Z6548,Z2009,Z2009⟩,⟨(R u127 Z3063 127),(R Z7170 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4472,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1287 u81 81),Z6019,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6707,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3242 63),(R Z7497 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4827,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,(R Z6164 u118 118),Z1447,Z1447⟩,⟨(R u113 Z2531 113),(R Z6872 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7587,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7780 u118 118),(R u1 Z104 1)⟩,⟨(R u15 Z761 15),Z5134,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6416,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u56 Z2875 56),Z7096,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4056,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1046 u22 22),Z5643,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z2060 102),Z6587,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3106,Z7336,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),Z4548,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,Z6052,Z1343,Z1343⟩,⟨Z2342,Z6741,Z2342,Z2342⟩,⟨(R u127 Z3262 127),(R Z7514 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4877,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),Z6266,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2575 113),(R Z6899 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,Z7640,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3811,Z7841,Z158⟩,⟨(R u79 Z793 79),Z5214,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z6460,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2947 113),Z7120,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4116,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1153,Z5748,Z1153,Z1153⟩,⟨Z2128,(R Z6623 u118 118),Z2128,Z2128⟩,⟨(R u63 Z3138 63),Z7387,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4743,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u26 Z1397 26),(R Z6096 u118 118),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6798 u88 88),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3318,(R Z7532 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z693,Z4917,Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6308,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,Z6975,Z2645,Z2645⟩,⟨Z3596,Z7670,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7715,(R u65 Z20 65)⟩,⟨(R u15 Z726 15),Z4994,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6363 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7033,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3880,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z961,Z5431,Z961,Z961⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z6526 u118 118),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z3025 63),Z7152,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z376,Z4348,Z376,Z376⟩,⟨(R u26 Z1236 26),Z5984,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,(R Z6667 u118 118),Z2189,Z2189⟩,⟨(R u126 (R Z3225 u118 118) 126),Z7445,(R u126 (R Z3225 u118 118) 126),(R u126 (R Z3225 u118 118) 126)⟩⟩,⟨⟨Z565,Z4778,Z565,Z565⟩,⟨Z1429,Z6135,Z1429,Z1429⟩,⟨Z2504,Z6841,Z2504,Z2504⟩,⟨Z3394,(R (R Z7562 u88 88) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7753,(R u65 Z62 65)⟩,⟨(R u79 Z748 79),Z5062,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R (R Z6395 u88 88) u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2846 127),(R Z7083 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4000,Z247,Z247⟩,⟨Z990,Z5499,Z990,Z990⟩,⟨Z2025,Z6559,Z2025,Z2025⟩,⟨Z3082,Z7304,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z415 1),Z4500,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1294 26),(R Z6024 u118 118),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6712 u118 118),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3250 127),(R Z7501 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4836,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1471,(R Z6238 u88 88),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6880,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3463,Z7611,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7819,(R u65 Z118 65)⟩,⟨(R u15 Z765 15),Z5144,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6428,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u56 Z2880 56),Z7104,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4076,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1053 86),Z5659,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,(R Z6594 u118 118),Z2083,Z2083⟩,⟨Z3110,Z7343,Z3110,Z3110⟩⟩,⟨⟨Z460,Z4644,Z460,Z460⟩,⟨Z1369,Z6062,Z1369,Z1369⟩,⟨Z2347,(R Z6746 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3270 63),(R Z7519 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4889,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z6280,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u49 Z2596 49),Z6929,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3543,Z7646,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3823,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5243,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z6472,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),Z7125,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4147,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1174,Z5828,Z1174,Z1174⟩,⟨(R Z2134 u106 106),Z6631,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7398 u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4749,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1402,Z6108,Z1402,Z1402⟩,⟨Z2401,(R Z6803 u88 88),Z2401,Z2401⟩,⟨Z3324,(R (R Z7537 u88 88) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z697,Z4925,Z697,Z697⟩,⟨Z1618,Z6323,Z1618,Z1618⟩,⟨(R u56 Z2658 56),Z6981,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3616,Z7675,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7722,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z5007,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6371 u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2739 113),Z7056,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3886,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z967 u81 81),Z5443,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1977,Z6535,Z1977,Z1977⟩,⟨(R u127 Z3045 127),Z7157,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z383,Z4356,Z383,Z383⟩,⟨Z1273,Z5992,Z1273,Z1273⟩,⟨(R Z2211 u44 44),Z6691,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 (R Z3229 u118 118) 126),(R Z7488 u118 118),(R u126 (R Z3229 u118 118) 126),(R u126 (R Z3229 u118 118) 126)⟩⟩,⟨⟨Z582,Z4801,Z582,Z582⟩,⟨Z1439,Z6148,Z1439,Z1439⟩,⟨(R u49 Z2517 49),Z6847,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3432,(R (R Z7566 u88 88) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3722,Z7758,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z752 79),Z5071,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z6400 u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2852 127),(R Z7087 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4008,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1004,Z5593,Z1004,Z1004⟩,⟨Z2030,(R Z6564 u118 118),Z2030,Z2030⟩,⟨(R Z3094 u44 44),(R Z7311 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4524,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1301 26),Z6030,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2317,Z6720,Z2317,Z2317⟩,⟨(R u127 Z3254 127),(R Z7505 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4844,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1495,Z6248,Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6886,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z7629,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z7828 u118 118),(R u65 Z129 65)⟩,⟨(R u79 Z785 79),Z5168,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1863 100),(R Z6442 u118 118),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u56 Z2885 56),Z7108,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z300,Z4089,Z300,Z300⟩,⟨(R Z1075 u81 81),Z5726,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u42 Z2090 42),Z6600,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u108 Z3114 108),Z7359,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u26 Z471 26),Z4704,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1388,Z6075,Z1388,Z1388⟩,⟨(R u42 Z2355 42),Z6769,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3274 63),(R Z7523 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z4899,Z669,Z669⟩,⟨(R u126 Z1542 126),(R Z6288 u118 118),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2621 113),(R Z6949 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3564,Z7651,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z175,Z3831,Z175,Z175⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5256,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1951 102),(R Z6486 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u42 Z2968 42),Z7130,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨(R Z1180 u88 88),Z5858,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2143 42),Z6642,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3163 127),(R Z7403 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4756,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1407 26),(R Z6114 u88 88),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6817,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R (R Z7544 u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z708,Z4935,Z708,Z708⟩,⟨Z1631,Z6340,Z1631,Z1631⟩,⟨(R u100 Z2681 100),Z6994,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3620,(R Z7683 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3684,(R Z7732 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z739 15),Z5031,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1782,(R Z6376 u88 88),Z1782,Z1782⟩,⟨(R Z2750 u118 118),Z7062,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3950,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z976,Z5458,Z976,Z976⟩,⟨Z2002,Z6543,Z2002,Z2002⟩,⟨(R u127 Z3056 127),Z7162,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z401,Z4440,Z401,Z401⟩,⟨(R (R Z1282 u81 81) u90 90),Z6008,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2219 108),Z6700,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3235 63),(R Z7492 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4808,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1443 u90 90),Z6159,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2526 113),(R Z6867 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7578,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3742,(R Z7766 u118 118),Z88⟩,⟨(R u79 Z757 79),Z5098,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1851 100),Z6408,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u56 Z2870 56),(R Z7092 u88 88),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4032,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u82 Z1011 82),Z5604,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u56 Z2050 56),Z6571,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3099,(R (R Z7318 u88 88) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),Z4539,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z6046 u88 88),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2327,Z6735,Z2327,Z2327⟩,⟨(R u127 Z3258 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4853,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z6256,Z1500,Z1500⟩,⟨(R u49 Z2549 49),Z6894,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3517,Z7633,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3795,(R Z7832 u118 118),Z146⟩,⟨(R u79 Z789 79),Z5188,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1885,Z6452,Z1885,Z1885⟩,⟨(R u49 Z2932 49),Z7115,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4104,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5739,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2109,Z6618,Z2109,Z2109⟩,⟨Z3119,(R Z7368 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4736,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1393,Z6091,Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R Z6793 u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3296 127),(R Z7528 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4909,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6298,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3579,Z7663,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3859,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z938,Z5266,Z938,Z938⟩,⟨(R u102 Z1957 102),Z6494,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2980 26),(R Z7135 u118 118),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z360,Z4240,Z360,Z360⟩,⟨(R u56 Z1191 56),Z5958,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u42 Z2153 42),(R Z6647 u118 118),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u126 Z3209 126),(R (R Z7409 u88 88) u118 118),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z539 79),Z4763,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1411,Z6120,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6825,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z7549 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z715,Z4960,Z715,Z715⟩,⟨(R Z1656 u88 88),(R Z6350 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,Z7002,Z2688,Z2688⟩,⟨Z3637,(R Z7687 u118 118),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32149 ok32149)
